"""Read the declaration file printed by DeclIndex.lean and rebuild the formal catalogue.
Usage: python tools/build_index.py primary.log
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CAT = ROOT / 'catalog/lean'
SOURCES = {'primary': ROOT / 'lean'}
COUNTS = {'primary': (164,7194,5841)}
TICK = chr(96)

def save(file, contents):
    file.parent.mkdir(parents=True,exist_ok=True)
    file.write_bytes((contents.rstrip()+'\n').encode('utf8'))

def make(which, path):
    src = SOURCES[which]
    bymod = defaultdict(list)
    records = []
    for line in path.read_text(encoding='utf-8-sig').splitlines():
        if line.startswith("FPW_DECL "):
            r=json.loads(line[9:])
            records.append(r)
            bymod[r['module']].append(r)
        elif line.strip():
            raise ValueError(f'unexpected output in Lean declaration export ({which})')
    files = sorted([src / 'FPW.lean',*(src/'FPW').glob('*.lean')])
    names = {r["name"] for r in records}
    assert not {n for r in records for n in r['uses']} - names
    assert len(records) == len({(r['module'],r['name']) for r in records})
    assert (len(files),len(records),sum(r['kind']=='theorem' for r in records)) == COUNTS[which]
    meta = []
    for f in files:
        path = f.relative_to(ROOT).as_posix()
        m = '.'.join(f.relative_to(src).with_suffix('').parts)
        rs = bymod.pop(m,[])
        lines=f.read_text(encoding='utf-8-sig').splitlines()
        for r in rs:
            # Compiler-generated helper names can be shared across modules.
            if r['lookup']!=m: r['line']=0
            if not 0<=r['line']<=len(lines): raise ValueError(m)
        rs.sort(key=lambda r:(r['line'] or 10**9, r['name']))
        meta.append(dict(module=m,source=path,lines=len(lines),
            declarations=len(rs),theorems=sum(r['kind']=='theorem' for r in rs),
            withRange=sum(bool(r['line']) for r in rs),sha256=hashlib.sha256(f.read_bytes()).hexdigest()))
        save(CAT/which/(m+'.json'),json.dumps(rs,ensure_ascii=False,indent=1,sort_keys=True))
    assert not bymod
    save(CAT/(which+'.json'),json.dumps(meta,ensure_ascii=False,indent=1))
    entries = sorted(records,key=lambda r:(r['module'],r['line'] or 10**9,r['name']))
    bundled = '\n'.join(json.dumps(r,ensure_ascii=False,separators=(',',':'),sort_keys=True) for r in entries)
    save(CAT/(which+'.jsonl'),bundled)
    introduction = {
      'zh':f"""# {which} 工程的模块索引

[目录](../README.zh.md) · [English](./{which}.en.md)

这份索引按 Lean 编译环境中的模块原样计数，共 {len(files)} 个项目模块、{len(records):,} 条声明记录，其中 {COUNTS[which][2]:,} 条的种类为 theorem。按显示名称去重得到 {len(names):,} 个名字。计数包含编译器辅助声明。模块名链接到源码，数字链接到该模块全部声明的类型与依赖。无自有声明的聚合模块也保留。

[全部声明 JSON Lines](./{which}.jsonl) · [模块清单与 SHA-256](./{which}.json)

| 模块 | 源码行数 | 声明 | 其中 theorem | 可定位 |
|---|---:|---:|---:|---:|""",
      'en':f"""# Module index for {which}

[Catalogue](../README.md) · [中文](./{which}.zh.md)

The Lean environment contains {len(files)} project modules and {len(records):,} declaration entries, {COUNTS[which][2]:,} of kind theorem. There are {len(names):,} distinct display names. Counts include generated declarations. Select a module name for source or its count for types and dependencies. Import-only modules are included.

[All declarations as JSON Lines](./{which}.jsonl) · [Module manifest with SHA-256](./{which}.json)

| Module | Source lines | Entries | Theorems | Located |
|---|---:|---:|---:|---:|"""}
    for lang, intro in introduction.items():
        lines = [intro]
        for r in meta:
            lines.append(f"| [{r['module']}](../../{r['source']}) | {r['lines']} | [{r['declarations']}](./{which}/{r['module']}.json) | {r['theorems']} | {r['withRange']} |")
        save(CAT/(which+'.'+lang+'.md'),'\n'.join(lines))
    print(which,'modules, entries, theorems',COUNTS[which],'names',len(names),'lines',sum(v['lines'] for v in meta))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for key in SOURCES: parser.add_argument(key,type=Path)
    args=parser.parse_args()
    for key in SOURCES: make(key,getattr(args,key))
