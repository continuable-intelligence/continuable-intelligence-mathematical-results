"""Check catalogue links locally. Only --resolve contacts the two DOI registries."""
import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime
import html
import http.client
import json
import os
from pathlib import Path
import re
import stat
import sys
import time
from urllib.parse import unquote, urlencode, urlsplit
from urllib.robotparser import RobotFileParser


class Invalid(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Invalid(reason)


def prose(text):
    """Mask fenced blocks, indented examples, comments and code spans. Preserve line numbers."""
    lines = []
    fence = None
    for line in text.splitlines():
        content = re.sub(r'^(?: {0,3}> ?)*', '', line)
        if fence:
            if re.fullmatch(r' {0,3}' + fence + r'+[ \t]*', content):
                fence = None
            lines.append('')
        elif (m := re.match(r'^ {0,3}(```+|~~~+)', content)):
            fence = m[1]
            lines.append('')
        elif content.startswith(('    ', '\t')):
            lines.append('')
        else:
            lines.append(line)
    text = '\n'.join(lines)
    result = list(text)
    ticks = re.compile(r'\\.|<!--|`+')
    i = 0
    while (t := ticks.search(text, i)):
        i = t.end()
        if t[0].startswith('\\'):
            continue
        if t[0] == '<!--':
            end = text.find('-->', i)
            i = len(text) if end == -1 else end + 3
        else:
            # A run must close with exactly as many backticks as it opened with.
            close = re.search(r'(?<!`)' + t[0] + r'(?!`)|\n[ \t]*\n', text[i:])
            if not close or close[0] != t[0]:
                continue
            i += close.end()
        for j in range(t.start(), i):
            if result[j] != '\n':
                result[j] = '_'
    return ''.join(result)


def destination(body, start):
    """Parse inline destinations, including nested parentheses and optional titles."""
    i = start
    while i < len(body) and body[i].isspace():
        i += 1
    if body.startswith('<', i):
        end = body.find('>', i + 1)
        require(end >= 0 and '\n' not in body[i:end], 'invalid angle-bracket link')
        value, i = body[i+1:end], end + 1
    else:
        depth = 0
        begin = i
        while i < len(body):
            c = body[i]
            if c == '\\':
                i += 2
                continue
            if c == '(':
                depth += 1
            elif c == ')':
                if not depth:
                    break
                depth -= 1
            elif c.isspace():
                break
            i += 1
        require(not depth, 'unclosed parentheses in link')
        value = body[begin:i]
    end = re.compile(r"""\s*(?:"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'|\((?:[^()\\]|\\.)*\))?\s*\)""").match(body, i)
    require(end is not None, 'missing closing parenthesis or invalid link title')
    return value, end.end()


def links(text):
    body = prose(text)
    tokens = re.compile(r'\\.|<https?://[^\s<>]+>|^ {0,3}\[[^\]\n]+\]:[ \t]+|\[|\]\(?', re.I | re.M)
    opens = []
    i = 0
    while (token := tokens.search(body, i)):
        i = token.end()
        raw = token[0]
        if raw.startswith('\\'):
            continue
        if raw == '[':
            opens.append(i)
            continue
        if raw == ']':
            if opens:
                opens.pop()
            continue
        if raw == '](' and not opens:
            continue
        line = body.count('\n', 0, token.start()) + 1
        if raw == '](':
            opens.pop()
            try:
                value, i = destination(body, i)
            except Invalid as exc:
                raise Invalid(f'line {line}: {exc}') from exc
        elif raw.startswith('<'):
            value = raw[1:-1]
        else:
            match = re.compile(r'<([^>\n]+)>|(\S+)').match(body, i)
            require(match is not None, f'line {line}: empty reference definition')
            value = match[1] or match[2]
            i = match.end()
        yield line, html.unescape(re.sub(r'\\([()<>\\])', r'\1', value))


def heading_ids(text):
    seen = set()
    fence = None
    for line in text.splitlines():
        if fence:
            if re.fullmatch(r' {0,3}' + fence + r'+[ \t]*', line):
                fence = None
            continue
        if (m := re.match(r'^ {0,3}(```+|~~~+)', line)):
            fence = m[1]
        if (m := re.match(r'^ {0,3}#{1,6}\s+(.+)$', line)):
            title = re.sub(r'\[([^\]]+)\]\([^)]*\)', r'\1', m[1])
            slug = re.sub(r'[^\w -]', '', title.lower().strip()).rstrip().replace(' ', '-')
            key = slug
            count = 0
            while key in seen:
                count += 1
                key = f'{slug}-{count}'
            seen.add(key)
    return seen


def decode(value):
    require(not re.search(r'%(?![0-9A-Fa-f]{2})', value), 'bad percent escape')
    decoded = unquote(value, errors='strict')
    require(not re.search(r'[\x00-\x1f\x7f\\]', decoded), 'invalid path characters')
    return decoded


def internal(root, source, path, fragment):
    require(not path.startswith('/'), 'absolute path')
    parts = list(source.parent.parts if path else source.parts)
    for part in path.split('/'):
        if part in ('', '.'):
            continue
        if part == '..':
            require(parts, 'path leaves repository')
            parts.pop()
        else:
            require(part.casefold() not in ('.git', '.lake'), 'reserved directory')
            parts.append(part)
            require(not root.joinpath(*parts).is_symlink(), 'symbolic link in path')
    target = root.joinpath(*parts)
    require(target.exists(), 'missing file or directory')
    if target.is_dir():
        target /= 'README.md'
        if not fragment:
            return
    else:
        require(not path.endswith('/'), 'trailing slash after file')
    require(not target.is_symlink() and target.is_file(), 'missing file or directory index')
    if not fragment:
        return
    if target.suffix.lower() == '.pdf':
        require(re.fullmatch(r'page=[1-9]\d*', fragment), 'invalid PDF page fragment')
        return
    match = re.fullmatch(r'L([1-9]\d*)(?:-L([1-9]\d*))?', fragment)
    if match:
        lo, hi = int(match[1]), int(match[2] or match[1])
        with target.open('rb') as stream:
            require(lo <= hi <= sum(1 for _ in stream), 'out-of-range line fragment')
        return
    require(target.suffix.lower() == '.md', 'invalid source line fragment')
    require(fragment in heading_ids(target.read_text(encoding='utf-8')), 'missing heading')


def arxiv(s):
    key = re.sub(r'v[1-9][0-9]*$', '', s)
    match = re.fullmatch(r'(\d\d)(0[1-9]|1[012])\.(\d{4,5})', key, re.ASCII)
    if match:
        ym = int(key[:4])
        require(ym >= 704 and len(match[3]) == (4 if ym < 1501 else 5)
                and int(match[3]), 'invalid arXiv date or serial')
    else:
        old = re.fullmatch(r'[a-z][a-z0-9.-]*/(\d\d)(0[1-9]|1[012])(\d{3})', key, re.I | re.ASCII)
        require(old and (int(old[1]+old[2]) <= 703 or int(old[1]+old[2]) >= 9108)
                and int(old[3]), 'invalid legacy arXiv identifier')
    return '10.48550/arxiv.' + key.lower()


def citation(host, path):
    if host in ('arxiv.org', 'www.arxiv.org', 'export.arxiv.org'):
        m = re.fullmatch(r'/(abs|pdf|html)/(.+)', path)
        require(m, 'invalid arXiv path')
        return arxiv(m[2].removesuffix('.pdf') if m[1] == 'pdf' else m[2])
    if host in ('doi.org', 'dx.doi.org', 'www.doi.org', 'api.datacite.org'):
        prefix = '/dois/' if host == 'api.datacite.org' else '/'
        require(path.startswith(prefix), 'invalid DOI path')
        key = path[len(prefix):].lower()
        require(re.fullmatch(r'10\.[0-9]{4,9}/[-._;()/:a-z0-9]+', key), 'invalid DOI')
        if key.startswith('10.5281/zenodo.'):
            require(re.fullmatch(r'10\.5281/zenodo\.[1-9][0-9]*', key), 'invalid Zenodo DOI')
        if key.startswith('10.48550/arxiv.'):
            return arxiv(key.removeprefix('10.48550/arxiv.'))
        return key
    return None


def inspect_link(root, source, value):
    require(value and not re.search(r'[\x00-\x1f\x7f\\]', value), 'empty or malformed URL')
    url = urlsplit(value)
    if url.scheme or url.netloc:
        require(url.scheme in ('http', 'https') and url.hostname and url.username is None
                and not re.search(r'\s', url.netloc), 'invalid external URL')
        return citation(url.hostname, decode(url.path))
    require(not value.startswith('/'), 'absolute path')
    internal(root, source, decode(url.path), decode(url.fragment))
    return None

def documents(root):
    def fail(exc):
        raise exc
    for current, dirs, files in os.walk(root, onerror=fail):
        dirs[:] = sorted(x for x in dirs if x not in ('.git', '.lake'))
        for part in dirs:
            require(not (Path(current) / part).is_symlink(), 'directory symlink in checkout')
        for part in sorted(files):
            if part in ('README.md', 'CORRECTIONS.md'):
                path = Path(current) / part
                require(stat.S_ISREG(path.lstat().st_mode), 'non-regular Markdown input')
                yield path.relative_to(root)


def audit(root):
    counts = Counter()
    cites = defaultdict(list)
    errors = []
    for source in documents(root):
        counts[source.name] += 1
        try:
            data = (root/source).read_text(encoding='utf-8')
            for ln, value in links(data):
                counts['links'] += 1
                if not value.lower().startswith(('https:', 'http:')):
                    counts['relative'] += 1
                try:
                    if (key := inspect_link(root, source, value)):
                        counts['citations'] += 1
                        cites[key].append(f'{source}:{ln}')
                except (ValueError, OSError) as exc:
                    errors.append(f'{source}:{ln}: {exc} ({value[:180]})')
        except (ValueError, OSError) as exc:
            errors.append(f'{source}: {exc}')
    require((root / 'README.md').is_file() and counts['README.md'], 'missing root README.md')
    require((root / 'CORRECTIONS.md').is_file(), 'missing root CORRECTIONS.md')
    return counts, cites, errors


DATACITE = 'api.datacite.org'
CROSSREF = 'api.crossref.org'
AGENT = 'SOTA-Catalogue'
BATCH_SIZE = 20


def registry(doi):
    if doi.startswith(('10.48550/arxiv.', '10.5281/zenodo.', '10.4230/')):
        return DATACITE
    return CROSSREF


def query(host, batch):
    if host == DATACITE:
        terms = ' OR '.join(f'"{doi}"' for doi in batch)
        return '/dois?' + urlencode({
            'query': f'doi:({terms})', 'page[size]': len(batch), 'fields[dois]': 'doi'})
    require(host == CROSSREF, 'unknown registry')
    return '/works?' + urlencode({
        'filter': ','.join('doi:' + doi for doi in batch), 'rows': len(batch), 'select': 'DOI'})


def fetch(host, path):
    """One HTTPS request. No proxy, ambient credentials or automatic redirect handling."""
    require(host in (DATACITE, CROSSREF), 'unknown registry')
    require(path == '/robots.txt' or path.startswith('/dois?' if host == DATACITE else '/works?'),
            'unexpected registry path')
    conn = http.client.HTTPSConnection(host, timeout=25)
    try:
        conn.request('GET', path, headers={'User-Agent': AGENT, 'Accept-Encoding': 'identity'})
        reply = conn.getresponse()
        limit = 512 * 1024
        body = reply.read(limit + 1)
        require(len(body) <= limit, 'oversized response')
        return reply.status, reply.getheader('Retry-After'), body
    finally:
        conn.close()


def retry_seconds(header):
    if not header:
        return 0
    if header.strip().isdigit():
        return int(header)
    try:
        when = parsedate_to_datetime(header)
        return max(0, (when - datetime.now(timezone.utc)).total_seconds())
    except (ValueError, TypeError, OverflowError) as exc:
        raise Invalid('invalid Retry-After header') from exc


class Registry:
    def __init__(self, host, request=fetch, sleep=time.sleep):
        require(host in (DATACITE, CROSSREF), 'unknown registry')
        self.host, self.request, self.sleep = host, request, sleep
        self.delay = 2
        self.rules = RobotFileParser()
        text = self.get('/robots.txt')
        rules = text.decode('utf-8-sig')
        # Older urllib versions ignore wildcards and fractional delays. Stop rather
        # than assume permission if the registry introduces unsupported directives.
        require(not re.search(r'(?im)^\s*(?:allow|disallow)\s*:[^#\n]*[*$]', rules),
                f'{host}: review robots.txt wildcard rules')
        require(not re.search(r'(?im)^\s*crawl-delay\s*:\s*\d+\.', rules),
                f'{host}: review non-integer crawl delay')
        self.rules.parse(rules.splitlines())
        self.delay = max(self.delay, self.rules.crawl_delay(AGENT) or 0)
        rate = self.rules.request_rate(AGENT)
        if rate:
            self.delay = max(self.delay, rate.seconds / rate.requests)

    def get(self, path):
        if path != '/robots.txt':
            require(self.rules.can_fetch(AGENT, 'https://' + self.host + path),
                    f'{self.host}: robots.txt disallows this API request')
            self.sleep(self.delay)
        for attempt in range(3):
            try:
                status, retry, data = self.request(self.host, path)
            except (http.client.HTTPException, OSError):
                if attempt == 2:
                    raise
                status, retry, data = 503, None, b''
            if status == 200:
                return data
            if path == '/robots.txt' and status in (404, 410):
                return b''
            if status not in (429, 500, 502, 503, 504) or attempt == 2:
                raise Invalid(f'{self.host} returned HTTP {status}')
            self.sleep(max(self.delay, 4 * 2**attempt, retry_seconds(retry)))

    def lookup(self, batch):
        obj = json.loads(self.get(query(self.host, batch)))
        if self.host == DATACITE:
            return {row['id'].lower() for row in obj['data']}
        return {row['DOI'].lower() for row in obj['message']['items']}


def resolve(keys, service=Registry):
    missing = set()
    for host in (DATACITE, CROSSREF):
        group = sorted({value for value in keys if registry(value) == host})
        if not group:
            continue
        reg = service(host)
        for i in range(0, len(group), BATCH_SIZE):
            batch = group[i:i+BATCH_SIZE]
            found = reg.lookup(batch)
            require(found <= set(batch), f'{host}: unexpected DOI in response')
            pending = set(batch) - found
            # A registry can return a partial page even for exact matches.
            # Retry the missing records in smaller batches, never successful ones.
            while pending:
                subset = sorted(pending)[:max(1, BATCH_SIZE // 2)]
                pending.difference_update(subset)
                result = reg.lookup(subset)
                require(result <= set(subset), f'{host}: unexpected DOI in response')
                missing.update(set(subset) - result)
        print(f'{host}: checked {len(group)} unique identifiers')
    return sorted(missing)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--resolve', action='store_true', help='check DOI registrations')
    parser.add_argument('--root', type=Path, default=Path.cwd())
    args = parser.parse_args()
    try:
        if args.resolve and os.environ.get('GITHUB_ACTIONS') == 'true':
            require(os.environ.get('GITHUB_EVENT_NAME') == 'schedule'
                    and os.environ.get('GITHUB_REF') == 'refs/heads/main',
                    'CI registry requests are limited to the weekly main run')
        counts, cites, errors = audit(args.root.resolve(strict=True))
        print(json.dumps(dict(counts, unique=len(cites)), sort_keys=True))
        if not errors and args.resolve:
            for key in resolve(cites):
                errors.append(f'{cites[key][0]}: registry has no result for {key}')
        for message in errors:
            print('Link error: ' + ascii(message), file=sys.stderr)
        return int(bool(errors))
    except (ValueError, KeyError, TypeError, OSError, http.client.HTTPException) as exc:
        print('Check incomplete: ' + ascii(str(exc)), file=sys.stderr)
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
