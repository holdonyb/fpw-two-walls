"""Build the self-contained bilingual research and Lean catalogue for a local browser."""
import base64
import gzip
import io
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CAT = ROOT / 'catalog'


def read(path):
    return path.read_text(encoding='utf-8-sig')


def rows():
    history = json.loads(read(CAT/'records.json'))
    for entry in history['nodes'] + history['questions']:
        code = entry['key']
        part = 'questions' if code.startswith('Q') else f'{(int(code[1:])-1)//50+1:02d}'
        dependencies = entry.get('requires', []) + entry.get('lean_endpoints', [])
        if entry.get('by'):
            dependencies.append(entry['by'])
        texts = []
        for language in ('zh', 'en'):
            value = entry[language]
            if 'reason' in entry:
                value += '\n\n' + entry['reason'][language]
            texts.append(value)
        yield ['h', code, entry.get('id',''), ' · '.join(entry['pi']),
               entry['historical_status'], *texts, dependencies,
               'catalog/records/'+part+'.md#'+code.lower()]

    for path in sorted((CAT/'timeline').glob('*.md')):
        if path.name == 'README.md':
            continue
        section = ''
        for index, line in enumerate(lines := read(path).splitlines()):
            if line.startswith('## '):
                section = line[3:].strip()
            if line.startswith('- '):
                if not re.fullmatch(r'(PI|GI)\d+', section):
                    raise ValueError(section)
                zh = line[2:].strip()
                en = lines[index+1].strip()
                if not en:
                    raise ValueError(f'No English equivalent in {path}:{index+1}')
                yield ['t', section, '', '', '', zh, en, [],
                       'catalog/timeline/'+path.name+'#'+section.lower()]

    for key, src in [('a','primary')]:
        modules = {m['module']:m for m in json.loads(read(CAT/'lean'/(src+'.json')))}
        for line in read(CAT/'lean'/(src+'.jsonl')).splitlines():
            entry = json.loads(line)
            name = entry['name']
            module = entry['module']
            path = modules[module]['source']
            if entry['line']:
                path += f"#L{entry['line']}"
            yield [key, name, '', module, entry['kind'], entry['type'], '', entry['uses'], path]


def render():
    catalogue = list(rows())
    counts = [sum(row[0] == k for row in catalogue) for k in 'hta']
    if counts != [1783, 803, 7194]:
        raise ValueError(counts)
    packed = io.BytesIO()
    data = json.dumps(catalogue, ensure_ascii=False, separators=(',', ':')).encode('utf-8')
    with gzip.GzipFile(fileobj=packed, mode='wb', mtime=0, compresslevel=9) as dst:
        dst.write(data)
    template = read(ROOT/'tools/search.template.html')
    marker = '<!--INDEX-->'
    if template.count(marker) != 1:
        raise ValueError('Expected one embedded index')
    return template.replace(marker,base64.b64encode(packed.getvalue()).decode('ascii')).encode('utf-8')


if __name__ == '__main__':
    page = render()
    (CAT/'search.html').write_bytes(page)
    print(f'{len(page):,} bytes written to catalog/search.html')
