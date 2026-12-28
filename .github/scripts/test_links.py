"""Offline checks, including simulated registry responses. Run with python3 -I -B."""
from datetime import datetime, timedelta, timezone
from email.utils import format_datetime
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import tempfile
import unittest
from urllib.parse import parse_qs, urlsplit
from unittest.mock import patch

spec = spec_from_file_location("check_links", Path(__file__).with_name("check_links.py"))
app = module_from_spec(spec)
spec.loader.exec_module(app)


class Markdown(unittest.TestCase):
    def targets(self, text):
        return [v for _, v in app.links(text)]

    def test_code_and_comments(self):
        self.assertEqual(self.targets(
            '`[ignore](fake)` ``literal ` [ignore](fake)``\n'
            '```lean\n[ignore](fake)\n```\n'
            '    [ignore](fake)\n'
            '> ~~~demo\n> [ignore](fake)\n> ~~~\n'
            '<!--\n[ignore](fake)\n-->\n'
            r'\[ignore](fake) [real](actual.md)'), ['actual.md'])

    def test_nested_and_escaped(self):
        text = (r'[![image](figure.png)](note.pdf#page=2) [`[code]`](a(b(c)).md "Title") '
                r'[link](file\(a\).md) [caption](<dir/a book.md>)')
        self.assertEqual(self.targets(text),
                         ['figure.png', 'note.pdf#page=2', 'a(b(c)).md', 'file(a).md', 'dir/a book.md'])

    def test_definition_and_autolink(self):
        self.assertEqual(self.targets('[p]: guide.md "read"\n[paper][p]\n<https://doi.org/10.1000/a>'),
                         ['guide.md', 'https://doi.org/10.1000/a'])

    def test_invalid_link(self):
        for text in ['[bad](no end', '[bad](a(b)', '[bad](<no-end)']:
            with self.subTest(text=text), self.assertRaises(app.Invalid):
                self.targets(text)

    def test_headings(self):
        self.assertEqual(app.heading_ids(
            '# Main title!\n## Main title?\n~~~\n# Ignore\n~~~\n## See [this](doc)'),
            {'main-title', 'main-title-1', 'see-this'})


class Files(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(dir=Path.cwd())
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        (self.root/'README.md').write_text('# Home\n[guide](sub/#data)\n', encoding='utf-8')
        (self.root/'CORRECTIONS.md').write_text('[note](sub/note.pdf#page=2)', encoding='utf-8')
        folder = self.root/'sub'
        folder.mkdir()
        (folder/'note.pdf').write_bytes(b'%PDF')
        (folder/'a.lean').write_text('def x := 1\n#check x\n', encoding='utf-8')
        (folder/'README.md').write_text(
            '# Data\n[declaration](a.lean#L1-L2) [home](../README.md#home)', encoding='utf-8')

    def test_scan_offline(self):
        with patch.object(app.http.client, 'HTTPSConnection', side_effect=AssertionError):
            counts, _, errors = app.audit(self.root)
        self.assertFalse(errors)
        self.assertEqual(counts, {'README.md': 2, 'CORRECTIONS.md': 1, 'links': 4, 'relative': 4})

    def test_broken_and_escaping(self):
        for value in ['../missing', '/README.md', '%2e%2e/bad', './.git/HEAD',
                      'sub/a.lean#L3', 'sub/a.lean#L1-L3', 'sub/a.lean#L2-L1',
                      'sub/a.lean#L0', 'sub/note.pdf#page=0', '#not-here',
                      'sub/#missing', 'sub/%0a', '%QQ', '//outside', 'file:example.md']:
            with self.subTest(value=value), self.assertRaises(ValueError):
                app.inspect_link(self.root, Path('README.md'), value)

    def test_source_symlink(self):
        readme = self.root/'README.md'
        readme.unlink()
        readme.symlink_to('sub/README.md')
        with self.assertRaises(app.Invalid):
            app.audit(self.root)

    def test_target_and_directory_symlinks(self):
        (self.root/'note.lean').symlink_to('sub/a.lean')
        (self.root/'linked').symlink_to('sub', target_is_directory=True)
        for url in ['note.lean#L1', 'linked/README.md', 'linked/../README.md']:
            with self.subTest(url=url), self.assertRaises(ValueError):
                app.inspect_link(self.root, Path('README.md'), url)
        with self.assertRaises(app.Invalid):
            app.audit(self.root)


class Citations(unittest.TestCase):
    def check(self, value):
        return app.inspect_link(Path.cwd(), Path('README.md'), 'https://' + value)

    def test_ids(self):
        self.assertEqual(self.check('arxiv.org/abs/2405.11354v3'), '10.48550/arxiv.2405.11354')
        self.assertEqual(self.check('arxiv.org/pdf/math/0103058v2.pdf#page=4'),
                         '10.48550/arxiv.math/0103058')
        self.assertEqual(self.check('arxiv.org/html/2501.16314v4#S7.SS2'),
                         '10.48550/arxiv.2501.16314')
        self.assertEqual(self.check('doi.org/10.1016/A%2886%2990068-7'), '10.1016/a(86)90068-7')
        self.assertEqual(self.check('doi.org/10.48550/arXiv.2405.11354v3'),
                         '10.48550/arxiv.2405.11354')
        self.assertIsNone(self.check('example.org/paper'))

    def test_invalid(self):
        for url in ['arxiv.org/abs/2413.12345', 'arxiv.org/abs/2402.9999', 'arxiv.org/abs/2402.99999v0',
                    'arxiv.org/abs/1802.00000', 'arxiv.org/abs/quant-ph/0704011',
                    'arxiv.org/foo/1403.9999', 'doi.org/10.000/no', 'doi.org/10.1016/',
                    'doi.org/10.5281/zenodo.bad', 'doi.org/10.1000/%0a', 'doi.org/10.1234/abc%20def']:
            with self.subTest(url=url), self.assertRaises(ValueError):
                self.check(url)


class Registries(unittest.TestCase):
    def service(self, responses, host=app.DATACITE):
        self.calls = []
        self.delays = []
        def fake(domain, path):
            self.assertEqual(domain, host)
            self.calls.append(path)
            return responses.pop(0)
        return app.Registry(host, fake, self.delays.append)

    def test_access_rules_and_backoff(self):
        replies = [(200, None, b'User-agent: *\nCrawl-delay: 6\n'),
                   (429, '12', b''), (200, None, b'{"data":[{"id":"10.5281/zenodo.1"}]}')]
        client = self.service(replies)
        self.assertEqual(client.lookup(['10.5281/zenodo.1']), {'10.5281/zenodo.1'})
        self.assertEqual(self.calls[0], '/robots.txt')
        self.assertEqual(self.calls[1], self.calls[2])
        self.assertEqual(self.delays, [6, 12])
        when = format_datetime(datetime.now(timezone.utc) + timedelta(seconds=120))
        self.assertGreater(app.retry_seconds(when), 110)

    def test_disallowed(self):
        client = self.service([(200, None, b'User-agent: *\nDisallow: /dois\n')])
        with self.assertRaises(app.Invalid):
            client.lookup(['10.5281/zenodo.1'])
        self.assertEqual(self.calls, ['/robots.txt'])

    def test_unknown_robots_features(self):
        for directive in (b'Disallow: /*private', b'Crawl-delay: 2.5'):
            with self.subTest(rule=directive), self.assertRaises(app.Invalid):
                self.service([(200, None, b'User-agent: *\n' + directive)])

    def test_retry_limit(self):
        client = self.service([(404, None, b'')] + 3 * [(429, '11', b'')])
        with self.assertRaises(app.Invalid):
            client.lookup(['10.5281/zenodo.1'])
        self.assertEqual(self.delays, [2, 11, 11])

    def test_fail_closed(self):
        for status in (301, 302, 307, 308, 403):
            with self.subTest(status=status), self.assertRaises(app.Invalid):
                self.service([(status, None, b'')])
        client = self.service([(404, None, b''), (302, None, b'')])
        with self.assertRaises(app.Invalid):
            client.lookup(['10.5281/zenodo.1'])
        self.assertEqual(len(self.calls), 2)
        with self.assertRaises(app.Invalid):
            app.fetch('example.org', '/robots.txt')

    def test_batched_requests(self):
        group = ['10.48550/arxiv.2405.11354', '10.5281/zenodo.2']
        client = self.service([(404, None, b''), (200, None, b'{"data":[]}')])
        self.assertFalse(client.lookup(group))
        q = parse_qs(urlsplit(self.calls[1]).query)
        self.assertEqual(q['query'], ['doi:("10.48550/arxiv.2405.11354" OR "10.5281/zenodo.2")'])
        self.assertEqual(q['page[size]'], ['2'])
        self.assertEqual(q['fields[dois]'], ['doi'])
        client = self.service([(404, None, b''), (200, None, b'{"message":{"items":[{"DOI":"10.1016/AB"}]}}')],
                              app.CROSSREF)
        self.assertEqual(client.lookup(['10.1016/ab', '10.1016/c']), {'10.1016/ab'})
        self.assertEqual(parse_qs(urlsplit(self.calls[1]).query)['filter'],
                         ['doi:10.1016/ab,doi:10.1016/c'])

    def test_missing_and_duplicate(self):
        seen = []
        class MockRegistry:
            def __init__(self, host):
                self.host = host
            def lookup(self, batch):
                seen.append((self.host, len(batch)))
                return set(batch) - {'10.5281/zenodo.1'}
        keys = [f'10.5281/zenodo.{i+1}' for i in range(app.BATCH_SIZE+1)]
        keys += ['10.4230/lics.x', '10.1016/x', '10.1016/x']
        with patch('builtins.print'):
            self.assertEqual(app.resolve(keys, MockRegistry), ['10.5281/zenodo.1'])
        self.assertEqual(seen, [(app.DATACITE, app.BATCH_SIZE), (app.DATACITE, 1), (app.DATACITE, 2), (app.CROSSREF, 1)])


if __name__ == '__main__':
    unittest.main()
