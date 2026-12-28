#!/usr/bin/env python3
"""Scan tracked Lean sources and inspect selected, freshly built projects without invoking a build."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


FORBIDDEN = frozenset('sorry admit axiom native_decide ofReduceBool unsafe extern implemented_by'.split())
POSSIBLE = re.compile('|'.join(sorted(FORBIDDEN)))
ALLOWED = frozenset(('propext', 'Classical.choice', 'Quot.sound'))
TEMPLATE = Path(__file__).with_name('LeanAxioms.lean.in')
IDENT = re.compile(r"[\w][\w'?₀-₉]*")
CHAR = re.compile(r"'(?:[^\\'\n]|\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.))'")
RAW = re.compile(r'r(#*)"')
MODULE = re.compile(r'[A-Za-z_][a-zA-Z_0-9]*')


def scan(source, label):
    """Lexical guard for the catalogue's Lean dialect. Check expressions inside interpolation."""
    length = len(source)

    def fail(pos, msg):
        raise ValueError(f"{label}:{source.count(chr(10), 0, pos) + 1}: {msg}")

    def block(pos):
        i, depth = pos + 2, 1
        while i < length:
            if source.startswith('/-', i):
                depth += 1
                i += 2
            elif source.startswith('-/', i):
                depth -= 1
                i += 2
                if not depth:
                    return i
            else:
                i += 1
        fail(pos, 'unterminated block comment')

    def string(pos, interpolate):
        i = pos + 1
        while i < length:
            if source[i] == '\\':
                i += 2
            elif source[i] == '"':
                return i + 1
            elif source[i] == '{' and interpolate:
                i = code(i + 1, True)
            else:
                i += 1
        fail(pos, 'unterminated string')

    def code(i, embedded):
        braces = 0
        while i < length:
            c = source[i]
            if source.startswith('--', i):
                j = source.find('\n', i)
                i = j if j != -1 else length
            elif source.startswith('/-', i):
                i = block(i)
            elif c == 'r' and (raw := RAW.match(source, i)):
                end = '"' + raw.group(1)
                j = source.find(end, raw.end())
                if j < 0:
                    fail(i, 'unterminated raw string')
                i = j + len(end)
            elif c == '"':
                j = i - 1
                while j >= 0 and source[j].isspace():
                    j -= 1
                i = string(i, j >= 0 and source[j] == '!')
            elif c == "'" and (char := CHAR.match(source, i)):
                i = char.end()
            elif c == '«':
                j = source.find('»', i + 1)
                if j < 0:
                    fail(i, 'unterminated quoted identifier')
                if source[i + 1:j] in FORBIDDEN:
                    fail(i, 'forbidden name ' + source[i + 1:j])
                i = j + 1
            elif token := IDENT.match(source, i):
                if token.group() in FORBIDDEN:
                    fail(i, 'forbidden token ' + token.group())
                i = token.end()
            else:
                if embedded and c == '{':
                    braces += 1
                if embedded and c == '}':
                    if not braces:
                        return i + 1
                    braces -= 1
                i += 1
        if embedded:
            fail(i, 'unterminated interpolation')
        return i

    code(0, False)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inspect_source(content, label):
    # A forbidden name must have a literal occurrence before we need to lex.
    source = content.decode()
    if POSSIBLE.search(source):
        scan(source, label)


def check_sources():
    tracked = subprocess.check_output(['git', 'ls-files', '-z', '--', 'problems/'])
    sources = sorted(Path(os.fsdecode(p)) for p in tracked.split(b'\0') if p.endswith(b'.lean'))
    if not sources:
        raise ValueError('No tracked Lean sources')
    for file in sources:
        if file.is_symlink() or not file.is_file() or file.resolve() != file.absolute():
            raise ValueError(f'Invalid Lean source {file}')
        inspect_source(file.read_bytes(), file)
    print(f'Scanned {len(sources)} tracked Lean files for forbidden source tokens')


def snapshot(project, inspect):
    tracked = subprocess.check_output(['git', 'ls-files', '-z', '--', '.'], cwd=project)
    hashes, modules = {}, []
    for raw in tracked.split(b'\0'):
        if not raw or raw == b'README.md':
            continue
        path = Path(raw.decode())
        file = project / path
        if file.is_symlink() or not file.is_file() or not file.resolve().is_relative_to(project.resolve()):
            raise ValueError(f'Invalid input {path}')
        content = file.read_bytes()
        hashes[path.as_posix()] = digest(content)
        if path.suffix == '.lean':
            if inspect:
                inspect_source(content, file)
            if path != Path('lakefile.lean'):
                parts = path.with_suffix('').parts
                if not all(MODULE.fullmatch(piece) for piece in parts):
                    raise ValueError(f'Unsupported module path {path}')
                modules.append('.'.join(parts))
    if not modules or not {'lean-toolchain', 'lake-manifest.json'} <= hashes.keys():
        raise ValueError(f'Incomplete project {project}')
    if len({'lakefile.toml', 'lakefile.lean'} & hashes.keys()) != 1:
        raise ValueError(f'Missing or ambiguous Lake configuration in {project}')
    return digest(json.dumps(hashes, sort_keys=True).encode()), sorted(modules)


def program(modules):
    if not modules or len(modules) != len(set(modules)):
        raise ValueError('Missing or duplicate project modules')
    if any(not MODULE.fullmatch(piece) for mod in modules for piece in mod.split('.')):
        raise ValueError('Invalid module name')
    imports = ''.join(f'import {name}\n' for name in ['Lean', *modules])
    names = '[' + ', '.join(chr(96) + name for name in modules) + ']'
    return imports + TEMPLATE.read_text().replace('__PROJECT_MODULES__', names)


def validate(output, modules, version):
    """Require a complete transcript even when the Lean command returned zero."""
    rows, final, seen = [], None, set()
    allowed_modules = set(modules)
    for line in output.splitlines():
        if line.startswith('AXIOM-DECL '):
            mod, name, axioms = json.loads(line.removeprefix('AXIOM-DECL '))
            if final is not None or mod not in allowed_modules or not isinstance(name, str) or not name:
                raise ValueError('Invalid declaration record')
            if (mod, name) in seen:
                raise ValueError(f'Duplicate declaration {name}')
            if not isinstance(axioms, list) or not set(axioms) <= ALLOWED:
                raise ValueError(f'Unexpected axioms for {name}: {axioms}')
            rows.append(line)
            seen.add((mod, name))
        elif line.startswith('AXIOM-END '):
            if final is not None:
                raise ValueError('Duplicate summary')
            final = json.loads(line.removeprefix('AXIOM-END '))
    if final is None or not rows:
        raise ValueError('Missing audit output')
    count, checked, proofs, actual = final
    if count != len(modules) or checked != len(rows) or not 0 < proofs <= checked or actual != version:
        raise ValueError(f'Incomplete audit or wrong toolchain: {final}')
    return rows, proofs


def replay_module(project, module):
    # Stock leanchecker replays a prefix. Require exactly the named leaf module.
    output = subprocess.check_output(
        ['lake', 'env', 'leanchecker', '--verbose', module],
        cwd=project, env=dict(os.environ, LEAN_NUM_THREADS='1'), text=True)
    if [row for row in output.splitlines() if row.startswith('replaying ')] != ['replaying ' + module]:
        raise ValueError(f'Unexpected Lean replay output for {module}')
    print(output, end='')


def check(project, expected, replay=None):
    key, modules = snapshot(project, inspect=False)
    if key != expected:
        raise ValueError('Project inputs changed during the build')
    if replay and (replay not in modules or any(m.startswith(replay + '.') for m in modules)):
        raise ValueError('Replay requires one project module without submodules')
    directory = project / '.lake/build/lib/lean'
    for mod in modules:
        obj = directory.joinpath(*mod.split('.')).with_suffix('.olean')
        if not obj.is_file() or obj.is_symlink() or not obj.resolve().is_relative_to(project.resolve()):
            raise ValueError(f'No compiled module {obj}')
    version = (project / 'lean-toolchain').read_text().strip().split(':v')[-1]
    with tempfile.TemporaryDirectory(dir=project / '.lake') as tmp:
        audit = Path(tmp).resolve() / 'CheckAxioms.lean'
        audit.write_text(program(modules))
        run = subprocess.run(['lake', 'env', 'lean', str(audit)], cwd=project,
                             text=True, stdout=subprocess.PIPE)
        if run.returncode:
            print(run.stdout[-5000:], file=sys.stderr)
            raise ValueError(f'Lean rejected the axiom audit of {project}')
        rows, proofs = validate(run.stdout, modules, version)
    if replay:
        replay_module(project, replay)
    transcript = '\n'.join(rows) + '\n'
    print(transcript, end='')
    print('AXIOM-RECEIPT ' + json.dumps({
        'project': project.as_posix(), 'input_sha256': key, 'lean': version,
        'commit': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
        'run': os.getenv('GITHUB_RUN_ID'), 'attempt': os.getenv('GITHUB_RUN_ATTEMPT'),
        'checker_sha256': digest(Path(__file__).read_bytes()), 'template_sha256': digest(TEMPLATE.read_bytes()),
        'leanchecker_module': replay,
        'allowed': sorted(ALLOWED), 'modules': len(modules), 'declarations': len(rows),
        'theorems': proofs, 'transcript_sha256': digest(transcript.encode())
    }, sort_keys=True), flush=True)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('project', nargs='?', type=Path)
    cli.add_argument('--all-sources', action='store_true', help='scan all tracked catalogue Lean files')
    cli.add_argument('--after-build', metavar='EXPECTED_INPUT_SHA256')
    cli.add_argument('--replay', metavar='MODULE', help='also replay one leaf module with stock leanchecker')
    args = cli.parse_args()
    if args.all_sources and not (args.project or args.after_build or args.replay):
        check_sources()
    elif args.all_sources or not args.project or (args.replay and not args.after_build):
        cli.error('use --all-sources alone, or PROJECT [--after-build SHA256 [--replay MODULE]]')
    elif args.after_build is None:
        print(snapshot(args.project, inspect=True)[0])
    else:
        check(args.project, args.after_build, args.replay)
