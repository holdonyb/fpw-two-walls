"""Offline integrity, index and replay-record checks for One wave, two nodal walls.

Run with Python 3.11+. No extra packages, network, Git checkout or Lean installation
are needed. This checks the published evidence. To run Lean, see lean/README.md.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path, PurePosixPath
import base64
import gzip
import json
import re
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
PROJECTS = {
    'primary': ('lean', 164, 7194, 5841, 7173),
}
SECTIONS = 'results paper proof lean history review supplement notes school college background'.split()
MATCH = ['Neutral', 'LocalMatch', 'LayerCheck']
MATHLIB = 'fabf563a7c95a166b8d7b6efca11c8b4dc9d911f'


def check(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(maxsize=256)
def content(path):
    return (ROOT / path).read_text(encoding='utf-8-sig')


def digest(path):
    with (ROOT / path).open('rb') as src:
        h = sha256()
        for chunk in iter(lambda: src.read(1048576), b''):
            h.update(chunk)
    return h.hexdigest()


def manifest():
    files = {}
    for line in content('SHA256SUMS').splitlines():
        match = re.fullmatch(r'([0-9a-f]{64})  (.+)', line)
        check(match, 'Malformed SHA256SUMS row')
        wanted, name = match.groups()
        path = PurePosixPath(name)
        check(not path.is_absolute() and path.as_posix() == name and '..' not in path.parts
              and not any(ch in name for ch in '\\:') and name not in files,
              f'Invalid or duplicate path {name!r}')
        local = ROOT / path
        check(local.resolve().is_relative_to(ROOT) and local.is_file(), f'Missing file {name}')
        check(digest(name) == wanted, f'Checksum mismatch for {name}')
        files[name] = wanted
    check({'tools/verify.py', 'README.md', 'README.zh.md', 'catalog/records.json'} <= files.keys(),
          'Incomplete manifest')
    print(f'Checksums match for {len(files)} listed files')
    return files


def markdown(files):
    # Examine inline repository links outside literal examples. Resolve with
    # case-sensitive names from the manifest even when running on Windows.
    listed = set(files) | {'SHA256SUMS'}
    folders = {p.as_posix() for f in listed for p in PurePosixPath(f).parents}
    checked = 0
    for name in files:
        if not name.endswith('.md'):
            continue
        mark = ''
        for line in content(name).splitlines():
            start = line.lstrip()[:3]
            if start in ('~~~', chr(96) * 3) or line.strip() == '$$':
                start = start.strip()
                if not mark or mark == start:
                    mark = '' if mark else start
                continue
            if mark:
                continue
            line = re.sub(r'\x60[^\x60]+\x60', '', line)
            for link in re.findall(r'!?\[[^]\n]*\]\(([^()\s]+)\)', line):
                url = urlsplit(link)
                if url.scheme or url.netloc:
                    continue
                path = PurePosixPath(name).parent / unquote(url.path) if url.path else PurePosixPath(name)
                parts = []
                for item in path.parts:
                    if item == '..':
                        check(parts, f'Escaping link in {name}: {link}')
                        parts.pop()
                    else:
                        parts.append(item)
                target = '/'.join(parts) or '.'
                check(target in listed or target in folders, f'Broken link in {name}: {link}')
                anchor = unquote(url.fragment)
                if re.fullmatch('[tq][0-9]{4}', anchor):
                    check(f'## {anchor.upper()}\n' in content(target), f'Broken anchor {link} in {name}')
                if re.fullmatch('L[0-9]+', anchor):
                    check(1 <= int(anchor[1:]) <= len(content(target).splitlines()), f'Bad line {link}')
                if re.fullmatch(r'(?:folio|lesson)-\d+', anchor):
                    check(content(target).count(f'<a name="{anchor}"></a>') == 1, f'Bad lesson link {link}')
                checked += 1
        check(not mark, f'Unclosed code fence in {name}')
    print(f'Resolved {checked} repository links')


def documents(files):
    for language in ('zh', 'en'):
        for stem in [*SECTIONS, 'volume']:
            base = f'{stem}.{language}'
            doc = f'docs/{base}.pdf'
            check(doc in files, f'Missing {doc}')
            data = (ROOT / doc).read_bytes()
            check(data.startswith(b'%PDF-') and data.rstrip().endswith(b'%%EOF'), f'Invalid PDF envelope {doc}')
            if stem != 'volume':
                for path in (f'docs/{base}.md', f'docs/tex/{base}.tex'):
                    check(path in files and len(content(path)) > 500, f'Missing source {path}')
    print('Bilingual documents: 11 pairs with sources and 2 collected volumes')


def displayed_equations():
    """Compare displayed TeX in the two editions, excluding translated prose."""
    fence = chr(96) * 3
    def blocks(name):
        article = content(name)
        check(r'\operatorname{' not in article, f'Unsupported operator in {name}')
        items = re.findall('^' + fence + r'math\n(.*?)\n' + fence + '$', article, re.S | re.M)
        check(len(items) == article.count(fence + 'math\n') and '$$' not in article,
              f'Malformed or unprotected display in {name}')
        return items

    def normalize(expr):
        # The English translation sometimes ends a display with a full stop.
        expr = re.sub(r'\\(?:text|textrm)\{[^{}]*\}', '', expr)
        expr = re.sub(r'\s', '', expr)
        return re.sub(r'\.(?=\\tag\{[^{}]*\}$|$)', '', expr)

    total = 0
    for chapter in SECTIONS + ['README']:
        files = (['README.zh.md','README.md'] if chapter == 'README'
                 else [f'docs/{chapter}.{lang}.md' for lang in ('zh','en')])
        zh, en = map(blocks, files)
        check(len(zh) == len(en), f'Unequal display counts in {chapter}')
        for i, (a,b) in enumerate(zip(zh,en), 1):
            check(normalize(a) == normalize(b), f'Check display {i} of {chapter}')
        total += len(zh)
    check(total == 364, 'Unexpected display count')
    print(f'Matched {total} pairs of displayed TeX blocks after removing prose, spacing and terminal periods')


def readers():
    """Cross-check the data shared by the plotting script, diagrams and offline lab."""
    directory = 'docs/figures'
    data = json.loads(content(f'{directory}/plate-data.json'))
    check(data['script_sha256'] == digest('tools/plates.py'), 'Diagram source changed')
    check(len(data['plates']) == 14, 'Diagram inventory changed')
    for lang in ('zh', 'en'):
        check(data['papers'][lang] == digest(f'docs/paper.{lang}.pdf'), 'Paper digest changed')
        guide = content(f'{directory}/README' + ('.zh' if lang == 'zh' else '') + '.md')
        for name, pair in data['plates'].items():
            for ext in ('png', 'pdf'):
                path = f'{name}.{lang}.{ext}'
                check(pair[lang][ext] == digest(f'{directory}/{path}'), f'Changed {path}')
                check(f']({path})' in guide, f'Missing guide link to {path}')
    rows = json.loads(content('tools/reading-paths.json'))
    lessons = json.loads(content('tools/background-paths.json'))
    check(len(lessons) == 24, 'Missing background lesson')
    check(len(rows) == 16, 'Expected 16 questions')
    for lang in ('zh', 'en'):
        check(len({r[lang][0] for r in rows}) == 16, 'Repeated reader question')
        book = content(f'docs/background.{lang}.md')
        blocks = book.split('<a name="lesson-')[1:]
        check(len(blocks) == 24, 'Background chapters')
        for chapter in ('school', 'college', 'proof'):
            check(all(isinstance(r[chapter], int) and 1 <= r[chapter] <= 43 for r in rows),
                  f'Page outside {chapter} reader')
            text = content(f'docs/{chapter}.{lang}.md')
            pages = text.split('<a name="folio-')[1:]
            check(len(pages) == 43, 'Reader pagination')
            check(sorted(p for item in lessons for p in item[chapter]) == list(range(1,44)),
                  f'Overlapping or missing page in {chapter}')
            for n, item in enumerate(lessons, 1):
                for p in item[chapter]:
                    check(f'(background.{lang}.md#lesson-{n:02})' in pages[p-1]
                          and f'({chapter}.{lang}.md#folio-{p:02})' in blocks[n-1],
                          f'Missing return path in {chapter} {p} and lesson {n}')
            check('/releases/download/v1.1.0/lab.html' in text and
                  '../tools/worked_examples.py' in text, 'Reader missing exercise links')
    lab = content('docs/lab.html')
    check(not re.search(r'<(?:script|img|iframe)\b[^>]*\bsrc\s*=|<link\b[^>]*\bhref\s*=',
                        lab, re.I), 'Expected a self-contained lab')
    shifts = re.search(r'const inner=(\[.*?\]),outer=(\[.*?\]);', lab)
    check(shifts and [json.loads(s) for s in shifts.groups()] == [data['f'], data['g']],
          'Wall corrections in lab disagree with figures')
    steps = re.search(r'const steps=(\[.*?\]);', lab, re.S)
    model = [t for t in data['examples']['correction'] if t['truncation'] == 18]
    check(len(model) == 3 and all(t['test_count'] == 3072 for t in model), 'Wrong test series')
    check(steps and json.loads(steps[1]) == [[t['epsilon'], t['original'], t['adjusted']] for t in model],
          'Lab residual table and plotted examples disagree')
    print('Checked 14 diagram pairs, offline lab data, 16 reading routes and 129 lesson round trips per language')


def research():
    data = json.loads(content('catalog/records.json'))
    check((data['snapshot'], data['contract'], data['historical_positive_graph'], data['resolution']) ==
          ('PI529', 'TS-FPW2D-v1', 'open', 'refuted_in_lean'), 'Different scope or snapshot')
    nodes = data['nodes']
    questions = data['questions']
    ids = {r['id'] for r in nodes}
    check(len(data['imports']) == 201 and len(ids) == len(nodes) == 1725 and len(questions) == 58,
          'Unexpected catalogue counts')
    check({k for r in nodes for k in r['requires']} <= ids | set(data['imports']), 'Dangling research reference')
    for prefix, group in (('T', nodes), ('Q', questions)):
        for i, row in enumerate(group, start=1):
            check(row['key'] == f'{prefix}{i:04d}' and row['zh'] and row['en'], f'Catalogue entry {prefix}{i}')
    check(Counter(r['historical_status'] for r in nodes) == {
        'author-proof': 1657, 'conditional-author-proof': 64,
        'inherited-author-proof': 1, 'open': 3}, 'Historical classifications changed')
    topics = [content(f) for f in (ROOT / 'catalog/timeline').glob('*.md') if f.name != 'README.md']
    check(sum(len(re.findall('^- ', t, re.M)) for t in topics) == 803, 'Timeline coverage changed')
    print('Historical catalogue: 1,725 entries, 201 input references, 58 questions and 803 topics')


def search(files):
    page = content('catalog/search.html')
    prefix, suffix = content('tools/search.template.html').split('<!--INDEX-->')
    check(page.startswith(prefix) and page.endswith(suffix), 'Search template mismatch')
    packed = page[len(prefix):len(page)-len(suffix)]
    rows = json.loads(gzip.decompress(base64.b64decode(packed, validate=True)))
    check(Counter(r[0] for r in rows) == {'a':7194, 'h':1783, 't':803}, 'Offline catalogue incomplete')
    check({s for s in files if s.endswith(('lakefile.toml', 'lakefile.lean'))} == {'lean/lakefile.toml'},
          'Expected one Lean project')
    sizes = {}
    for r in rows:
        src, _, key = r[8].partition('#')
        check(src in files, f'Missing search target {src}')
        if key.startswith('L'):
            if src not in sizes:
                sizes[src] = len(content(src).splitlines())
            check(0 < int(key[1:]) <= sizes[src], f'Bad search target {r[8]}')
        elif key:
            check(r[1].lower() == key and '## '+r[1]+'\n' in content(src), f'No search anchor {r[8]}')
    print('Offline catalogue: 9,780 targets checked, one Lean project')


def formal(project, files):
    base, modules, count, theorems, distinct = PROJECTS[project]
    check(content(base+'/lean-toolchain').strip() == 'leanprover/lean4:v4.31.0', 'Wrong Lean version')
    packages = json.loads(content(base+'/lake-manifest.json'))['packages']
    check([p['rev'] for p in packages if p['name'] == 'mathlib'] == [MATHLIB], 'Wrong Mathlib revision')
    target = f'catalog/lean/{project}'
    metadata = json.loads(content(target+'.json'))
    summary = {m['module']: m for m in metadata}
    check(len(summary) == len(metadata) == modules and 'FPW' in summary, f'Modules of {project}')
    sources = {f for f in files if f.endswith('.lean') and f.startswith(base+'/FPW/')} | {base+'/FPW.lean'}
    check({m['source'] for m in metadata} == sources, f'Library source list of {project}')
    combined = []
    for m in metadata:
        name = m['module']
        src = m['source']
        check(src == f"{base}/{name.replace('.', '/')}.lean" and m['sha256'] == files[src]
              and len(content(src).splitlines()) == m['lines'], f'Incorrect index at {name}')
        group = json.loads(content(f'{target}/{name}.json'))
        check(len(group) == m['declarations'] and sum(r['kind'] == 'theorem' for r in group) == m['theorems']
              and all(r['module'] == name and 0 <= r['line'] <= m['lines'] for r in group),
              f'Declarations of {name}')
        combined.extend(group)
    rows = [json.loads(line) for line in content(target+'.jsonl').splitlines()]
    names = {r['name'] for r in rows}
    check(len(names) == distinct and len(rows) == len({(r['module'], r['name']) for r in rows}) == count
          and sum(r['kind'] == 'theorem' for r in rows) == theorems, f'Counts in {project}')
    check({(r['module'], r['name']): r for r in rows} ==
          {(r['module'], r['name']): r for r in combined} and len(combined) == len(rows), 'Index mismatch')
    check({n for r in rows for n in r['uses']} <= names, f'Unresolved Lean references in {project}')
    required = {'FPW.refutation', 'FPW.real_plane_counterexamples', 'FPW.farFieldMap_not_injective',
                'FPW.physical_counterexamples', 'FPW.explicit_counterexamples', 'FPW.Solution.sameData'}
    check(required <= {r['name'] for r in rows if r['kind'] == 'theorem'}, f'Entry points in {project}')
    print(f'{project}: {modules} modules, {count} declaration entries, {theorems} theorem entries')
    return {key: item['sha256'] for key, item in summary.items()}


def evidence(project, source):
    folder = 'lean/release-checks/'
    _, modules, decls, thms, _ = PROJECTS[project]
    label = 'FPW_VERIFICATION_PASS Fresh=True'
    check(content(folder+'PASS.txt').strip() == label, f'Missing final marker for {project}')
    check('4.31.0' in content(folder+'toolchain.log'), 'Different toolchain')
    check('Build completed successfully' in content(folder+'build.log'), f'Build marker for {project}')
    check(content(folder+'trace.log').strip(), f'Missing trace for {project}')
    audit = content(folder+'audit.log')
    check(f'FPW_AXIOM_CHECK_PASS modules={modules} declarations={decls} theorems={thms}' in audit,
          f'No axiom audit for {project}')
    for file, prefix in (('audit.log','FPW_MODULE '), ('kernel.log','replaying ')):
        got = [line[len(prefix):] for line in content(folder+file).splitlines() if line.startswith(prefix)]
        check(sorted(got) == sorted(source), f'Coverage of {file} in {project}')
    check(content(folder+'fresh.log').strip() == 'replaying FPW with --fresh', f'Fresh replay in {project}')
    print(f'{project}: build, coverage, audit and fresh replay records present')


def bridges():
    for name in MATCH:
        base = f'lean/release-checks/contract/{name}'
        check(content(base+'.pass.txt').strip() == 'COMPILE_AND_REPLAY_PASS '+name
              and content(base+'.kernel.log').strip() == 'replaying '+name, f'Bridge {name}')
        log = content(base+'.log')
        if name != 'Neutral':
            check('depends on axioms: [propext, Classical.choice, Quot.sound]' in log, f'No printed axioms for {name}')
    print('Found the three separate compilation and replay records')


def diagnostics(files):
    report = content('diagnostics/tested.log')
    runs = re.findall(r'^Running (\S+\.py)  ([0-9a-f]{64})$', report, re.M)
    check(len({name for name, _ in runs}) == 13 and 'CHECKS PASSED (13)' in report, 'Diagnostics incomplete')
    for path, sha in runs:
        check(files['diagnostics/'+path] == sha, f'Diagnostic drift at {path}')
    print('Identified 13 diagnostic script digests in the test log')


def main():
    files = manifest()
    documents(files)
    markdown(files)
    displayed_equations()
    readers()
    research()
    search(files)
    primary = formal('primary', files)
    diagnostics(files)
    evidence('primary', primary)
    bridges()
    print('RELEASE FILE CHECKS PASSED. This command does not run Lean or the numerical examples.')


if __name__ == '__main__':
    main()
