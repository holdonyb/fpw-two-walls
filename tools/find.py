"""Offline, read-only lookup of statements, Lean names, and their direct dependencies."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
CAT = ROOT / "catalog"

def get(path):
    return json.loads(path.read_text(encoding="utf-8"))

def ledger():
    data = get(CAT / "records.json")
    for node in data["nodes"] + data["questions"]:
        i = int(node["key"][1:])
        part = "questions" if node["key"][0] == "Q" else f"{(i-1)//50+1:02d}"
        name = node["id"] if "id" in node else node["key"]
        key = " ".join([node["key"],name,node["historical_status"],*node["pi"]])
        title = f"{key}  [historical / 历史]"
        sources = f"catalog/records/{part}.md#{node['key'].lower()}"
        fields = [node["zh"], node["en"]]
        if "reason" in node:
            fields += [node["reason"]["zh"],node["reason"]["en"]]
        refs = node.get("requires", []) + node.get("lean_endpoints", [])
        if node.get("by"):
            refs.append(node["by"])
        yield [node["key"],name,*node["pi"]], title, sources, fields, refs

def compiled(which):
    modules = {m["module"]: m["source"] for m in get(CAT / "lean" / (which + ".json"))}
    with (CAT / "lean" / (which + ".jsonl")).open(encoding="utf-8") as rows:
        for line in rows:
            r = json.loads(line)
            path = modules[r["module"]]
            if r["line"]:
                path += "#L" + str(r["line"])
            yield [r["name"], r["module"]], f"{r['name']}  [{which} · {r['kind']}]", path, [r["type"]], r["uses"]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query",help="T or Q identifier, PI number, Lean name, or text")
    parser.add_argument("--from",dest="source",choices=["all","history","primary"],default="all")
    parser.add_argument("--exact",action="store_true",help="match an identifier or name exactly")
    parser.add_argument("--deps",action="store_true",help="show direct references")
    parser.add_argument("--type",action="store_true",help="also search the pretty-printed Lean type")
    parser.add_argument("--limit",type=int,default=8,help="maximum results to print (default 8)")
    args = parser.parse_args()
    if args.limit < 1 or not args.query.strip():
        parser.error("provide a query and positive limit")
    query = args.query.strip().casefold()
    hits = []
    for source in ["primary","history"]:
        if args.source not in (source,"all"):
            continue
        entries = ledger() if source=="history" else compiled(source)
        for keys, title, path, fields, refs in entries:
            exact = query in [k.casefold() for k in keys]
            matched = query in title.casefold()
            if source=="history" or args.type:
                matched = matched or any(query in x.casefold() for x in fields)
            if exact or (not args.exact and matched):
                hits.append((not exact,title,path,fields,refs))
    hits.sort(key=lambda row:row[0])
    for _,title,path,fields,refs in hits[:args.limit]:
        print(title,path,*fields,sep="\n")
        if args.deps:
            print("References / 引用", " · ".join(refs) or "—")
        print()
    print(f"{len(hits)} matches / 匹配，{min(len(hits),args.limit)} shown / 显示")
    return 0 if hits else 1

if __name__=="__main__":
    sys.exit(main())
