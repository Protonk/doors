#!/usr/bin/env python3
"""Read the checked environment. No theorem statements are copied into the registry."""
import argparse
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
BASE = 'https://github.com/Protonk/doors/blob/'
FOUNDATIONS = {'propext', 'Classical.choice', 'Quot.sound'}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def environment():
    subprocess.run(['lake', 'build', 'Doors'], cwd=LEAN, check=True, stdout=subprocess.DEVNULL)
    out = subprocess.check_output(['lake', 'env', 'lean', 'Inspect.lean'], cwd=LEAN, text=True)
    env = {}
    for line in out.splitlines():
        if line.startswith('DOORS '):
            e = json.loads(line[6:])
            unexpected = set(e['axioms']) - FOUNDATIONS
            require(not unexpected, f"{e['name']} uses {unexpected}")
            env[e['name']] = e
    require(env, 'No declarations returned')
    return env


def closure(env, name):
    seen = set()
    todo = [name]
    while todo:
        current = todo.pop()
        if current not in seen:
            seen.add(current)
            todo.extend(env[current]['deps'])
    return seen - {name}


def catalogue(env):
    rows = json.loads((LEAN / 'claims.json').read_text())
    result = {}
    rev = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    sources = {e['module'].replace('.', '/')+'.lean' for e in env.values()}
    for rel in sources:
        text = (LEAN / rel).read_text()
        # Conservative source guard in addition to Lean's transitive axiom check.
        forbidden = re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|extern|implemented_by|'
                              r'ofReduceBool|ofReduceNat|trustCompiler|allowUnsafeReducibility)\b', text)
        require(not forbidden, f'Review trust extension in {rel}: {forbidden}')
    for r in rows:
        key = r['id']
        require(re.fullmatch('[A-Z]{3}-[0-9]{3}', key) and key not in result, f'Bad id {key}')
        for field in ['scope','title','assumptions','informal_source','implementation_correspondence']:
            require(r.get(field), f'{key} missing {field}')
        require((ROOT / r['informal_source']).is_file(), f'{key} missing informal source')
        result[key] = r
        if r['status'] != 'proved':
            require(r['status'] in ['open','informal','finite','external'] and not r['declaration'],
                    f'{key} invalid status')
            continue
        n = r['declaration']
        require(n in env and env[n]['theorem'], f'{key} is not a theorem: {n}')
        e = env[n]
        source = e['module'].replace('.','/')+'.lean'
        require(e['line'] and e['statement'] and source == r['source'], f'{key} stale source')
        deps = closure(env, n)
        upstream = sorted(row['id'] for row in rows if row['declaration'] in deps)
        r.update(statement=e['statement'], axioms=sorted(e['axioms']), upstream=upstream,
                 definitions=sorted(d for d in deps if env[d]['statement'] and not env[d]['theorem']),
                 link=f"{BASE}{rev}/lean/{source}#L{e['line']}", check=f"cd lean && lake build {e['module']}")
    for k,r in result.items():
        for dep in r['dependencies']:
            require(dep in result and dep != k, f'{k} bad dependency {dep}')
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('action', choices=['show','dependencies','audit','json','index','tex'])
    cli.add_argument('claim', nargs='?')
    args = cli.parse_args()
    env = environment()
    rows = catalogue(env)
    if args.action == 'audit':
        print(f'{len(env)} declarations, {len(rows)} claims')
        for k,r in rows.items():
            print(k, r['status'], r['declaration'] or '-', ', '.join(r.get('axioms', [])))
    elif args.action == 'json':
        print(json.dumps(list(rows.values()), ensure_ascii=False, indent=2))
    elif args.action == 'index':
        for k,r in rows.items():
            label = f"[{k}]({r['link']})" if 'link' in r else k
            print(f"- {label} · {r['title']} ({r['status']})")
    elif args.action == 'tex':
        print(r'\newcommand{\DoorsClaim}[1]{\csname DoorsClaim#1\endcsname}')
        for k,r in rows.items():
            if 'link' in r:
                print(r'\expandafter\def\csname DoorsClaim'+k+r'\endcsname{\href{'+
                      r['link'].replace('#',r'\#')+'}{'+k+'}}')
    else:
        require(args.claim in rows, 'Supply a known claim ID')
        r = rows[args.claim]
        if args.action == 'show':
            print(json.dumps(r, ensure_ascii=False, indent=2))
        else:
            print('Informal map', *r['dependencies'])
            print('Checked upstream claims', *r.get('upstream', []))
            if r['declaration']:
                for name in sorted(closure(env, r['declaration'])):
                    e = env[name]
                    print(f"{e['module']}:{e['line']}  {name}")


if __name__ == '__main__':
    main()
