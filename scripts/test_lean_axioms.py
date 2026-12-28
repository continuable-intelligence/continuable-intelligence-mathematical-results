#!/usr/bin/env python3
"""Run lexical and transcript fixtures, optionally exercising stock Lean in a fresh directory."""

from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_lean_axioms as guard

SMOKE = '--lean' in sys.argv
if SMOKE:
    sys.argv.remove('--lean')


class SourceTests(unittest.TestCase):
    def test_rejects_active_tokens(self):
        fixtures = {
            'sorry': 'theorem t : False := by sorry', 'admit': 'example : False := by admit',
            'axiom': 'private axiom x : False', 'native_decide': 'example : True := by native_decide',
            'ofReduceBool': '#check Lean.ofReduceBool', 'unsafe': 'unsafe def f := 2',
            'extern': '@[extern "example"] def f := 0',
            'implemented_by': '@[implemented_by f] def g := 1',
        }
        self.assertEqual(set(fixtures), guard.FORBIDDEN)
        for token, text in fixtures.items():
            with self.subTest(token=token):
                with self.assertRaisesRegex(ValueError, 'forbidden token ' + token):
                    guard.inspect_source(('/- explanatory comment -/\n' + text).encode(), 'Example.lean')

    def test_code_after_literals_and_in_interpolation(self):
        for source in ['def x := s!"hello {by sorry}"', 'm!"{ { p := by sorry } }"',
                       'def x := r###"-- raw /-"###\nexample := by sorry',
                       "/- outer /- inner -/ end -/ sorry",
                       'def x := s!"{if True then "a" else "b"}" -- line\nsorry']:
            with self.subTest(source=source):
                with self.assertRaisesRegex(ValueError, 'forbidden token sorry'):
                    guard.scan(source, 'Example.lean')

    def test_literals_and_boundaries(self):
        for text in [
            '-- sorry\n/- nested /- axiom -/ native_decide -/\ndef without_sorry := 3',
            r'def text := "ofReduceBool \"unsafe\" -- admit native_decide"',
            'def text := r##"unsafe "axiom" /-"##',
            'def text := s!"sorry {3} ofReduceBool"',
            r'def text := s!"\{unsafe} {3} ofReduceBool"',
            "def foo' := '\"'\ndef axiom_free := 42",
            'def «a string with sorry» := 42',
        ]:
            with self.subTest(text=text):
                guard.scan(text, 'Example.lean')

    def test_incomplete_input(self):
        for text in ['/-', '/- nested /- -/', '"', 'r##"a"#', 's!"{2', '«bad']:
            with self.subTest(text=text), self.assertRaises(ValueError):
                guard.scan(text, 'Example.lean')

    def test_rejects_incomplete_or_inconsistent_transcripts(self):
        row = 'AXIOM-DECL ["Demo","Demo.main",["propext"]]\n'
        end = 'AXIOM-END [1,1,1,"4.33.1"]\n'
        self.assertEqual(guard.validate(row + end, ['Demo'], '4.33.1'), ([row.strip()], 1))
        for invalid in [row, end, row + row + end, row + end + end, row.replace('propext', 'sorryAx') + end,
                        row.replace('Demo', 'Other') + end, row + end.replace('1,1,1', '1,2,1'),
                        row + end.replace('4.33.1', '4.33.0'), row + end.replace('1,1,1', '1,1,0')]:
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                guard.validate(invalid, ['Demo'], '4.33.1')


@unittest.skipUnless(SMOKE, 'pass --lean from a project directory to exercise the installed Lean')
class LeanTests(unittest.TestCase):
    def exercise(self, bad):
        with tempfile.TemporaryDirectory(dir='.') as tmp:
            work = Path(tmp).resolve()
            env = dict(os.environ, LEAN_PATH=str(work))
            source = ('namespace Toy\ndef Statement : Prop := True\n'
                      'theorem main : Statement := True.intro\n'
                      'theorem extensionality (P Q : Prop) (h : P ↔ Q) : P = Q := propext h\n'
                      'end Toy\n')
            if bad == 'transitive':
                (work / 'Support.lean').write_text('namespace Lib\naxiom extra : False\nend Lib\n')
                subprocess.run(['lean', '-o', 'Support.olean', 'Support.lean'], cwd=work, env=env, check=True)
                source = ('import Support\nnamespace Toy\ndef Statement : Prop := False\n'
                          'theorem main : Statement := Lib.extra\nend Toy\n')
            elif bad:
                source = ('namespace Toy\naxiom extra : False\n'
                          'def Statement : Prop := False\ntheorem main : Statement := extra\nend Toy\n')
            (work / 'Demo.lean').write_text(source)
            subprocess.run(['lean', '-o', 'Demo.olean', 'Demo.lean'], cwd=work, env=env, check=True)
            (work / 'Inspect.lean').write_text(guard.program(['Demo']))
            result = subprocess.run(['lean', 'Inspect.lean'], cwd=work, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if bad:
                self.assertNotEqual(result.returncode, 0, result.stdout)
                message = ('Unexpected axiom Lib.extra in Toy.main' if bad == 'transitive'
                           else 'Unexpected axiom Toy.extra')
                self.assertIn(message, result.stdout)
            else:
                self.assertEqual(result.returncode, 0, result.stdout)
                rows, _ = guard.validate(result.stdout, ['Demo'], '4.33.1')
                profiles = {name: deps for _, name, deps in
                            (json.loads(x.removeprefix('AXIOM-DECL ')) for x in rows)}
                self.assertEqual(profiles['Toy.Statement'], [])
                self.assertEqual(profiles['Toy.main'], [])
                self.assertEqual(profiles['Toy.extensionality'], ['propext'])

    def test_project_receipt_and_replay(self):
        # Exercise actual .olean imports, a private theorem, an empty top-level
        # aggregator and stock leanchecker without any external dependencies.
        with tempfile.TemporaryDirectory(dir='.') as directory:
            project = Path(directory).resolve()
            (project / 'lean-toolchain').write_text('leanprover/lean4:v4.33.1\n')
            (project / 'lakefile.toml').write_text(
                'name = "Toy"\ndefaultTargets = ["Demo"]\n[[lean_lib]]\nname = "Demo"\n')
            (project / 'lake-manifest.json').write_text(json.dumps({
                'version': '1.1.0', 'packagesDir': '.lake/packages', 'packages': [],
                'name': 'Toy', 'lakeDir': '.lake', 'fixedToolchain': False
            }))
            (project / 'Demo.lean').write_text(
                'namespace Toy\ndef Statement : Prop := True\n'
                'theorem main : Statement := True.intro\n'
                'private theorem aux (p : Prop) : p = p := rfl\n'
                'noncomputable def pick : Bool := Classical.choice (inferInstance : Nonempty Bool)\n'
                'end Toy\n')
            (project / 'All.lean').write_text('import Demo\n')
            tracked = b''.join(os.fsencode(file.name) + b'\0' for file in project.iterdir())
            lib = project / '.lake/build/lib/lean'
            lib.mkdir(parents=True)

            def fixture_git(args, **kw):
                if args == ['git', 'ls-files', '-z', '--', '.']:
                    return tracked
                if args == ['git', 'rev-parse', 'HEAD']:
                    return 'fixture'
                return original(args, **kw)

            original = subprocess.check_output
            with patch.object(subprocess, 'check_output', fixture_git):
                key, _ = guard.snapshot(project, inspect=True)
                for name in ('Demo', 'All'):
                    subprocess.run(['lean', '-o', str(lib / (name + '.olean')), name + '.lean'],
                                   cwd=project, env=dict(os.environ, LEAN_PATH=str(lib)), check=True)
                output = io.StringIO()
                with redirect_stdout(output):
                    guard.check(project, key, 'Demo')
                lines = output.getvalue().splitlines()
                self.assertIn('replaying Demo', lines)
                receipt = json.loads(lines[-1].removeprefix('AXIOM-RECEIPT '))
                self.assertEqual(receipt['input_sha256'], key)
                self.assertEqual(receipt['leanchecker_module'], 'Demo')
                self.assertEqual(receipt['modules'], 2)
                self.assertGreaterEqual(receipt['theorems'], 2)
                self.assertIn('Classical.choice', ''.join(lines[:-1]))
                with self.assertRaisesRegex(ValueError, 'Replay requires'):
                    guard.check(project, key, 'Unknown')
                (project / 'Demo.lean').write_text('-- changed\n')
                with self.assertRaisesRegex(ValueError, 'inputs changed'):
                    guard.check(project, key)

    def test_positive_module(self):
        self.exercise(False)

    def test_transitive_dependency(self):
        self.exercise('transitive')

    def test_forbidden_axiom_module(self):
        self.exercise(True)


if __name__ == '__main__':
    unittest.main()
