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


def source_of(entry):
    return entry['module'].replace('.', '/') + '.lean'


def trusted_sources(env):
    packages = json.loads((LEAN / 'lake-manifest.json').read_text())['packages']
    for p in packages:
        require(p['type'] == 'git' and re.fullmatch('[a-f0-9]{40}', p['rev']),
                f"Unpinned dependency {p['name']}")
        folder = LEAN / '.lake' / 'packages' / p['name']
        rev = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=folder, text=True).strip()
        require(rev == p['rev'] and not subprocess.check_output(
            ['git', 'status', '--porcelain'], cwd=folder), f"Inspect checkout of {p['name']}")
    sources = {source_of(e) for e in env.values()}
    expected = {p.relative_to(LEAN).as_posix() for p in (LEAN / 'Doors').rglob('*.lean')
                if 'Examples' not in p.parts}
    require(sources == expected, f'Unexpected or unaudited modules {sources ^ expected}')
    for rel in sources | {'Doors.lean'}:
        text = (LEAN / rel).read_text()
        # Conservative source guard in addition to Lean's transitive axiom check.
        forbidden = re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|extern|implemented_by|'
                              r'ofReduceBool|ofReduceNat|trustCompiler|allowUnsafeReducibility|'
                              r'run_cmd|elab|initialize|builtin_initialize|addDecl|setEnv)\b|#eval', text)
        require(not forbidden, f'Review trust extension in {rel}: {forbidden}')
        for name in re.findall(r'^import\s+(\S+)', text, re.M):
            require(name.startswith(('Doors.', 'Mathlib.')), f'Check import {name} in {rel}')


def catalogue(env):
    rows = json.loads((LEAN / 'claims.json').read_text())
    result = {}
    rev = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    trusted_sources(env)
    dirty = subprocess.check_output(
        ['git', 'status', '--porcelain', '--', 'lean/Doors', 'lean/Doors.lean',
         'lean/claims.json', 'lean/lake-manifest.json', 'lean/lean-toolchain', 'lean/lakefile.toml'],
        cwd=ROOT, text=True)
    claimed = set()
    for r in rows:
        key = r['id']
        require(re.fullmatch('[A-Z]{3}-[0-9]{3}', key) and key not in result, f'Bad id {key}')
        require(isinstance(r.get('dependencies'), list), f'{key} missing dependencies')
        for field in ['scope', 'title', 'assumptions', 'informal_source', 'implementation_correspondence']:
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
        require(n not in claimed, f'Duplicate claim for {n}')
        claimed.add(n)
        source = source_of(e)
        require(e['line'] and e['statement'] and source == r['source'], f'{key} stale source')
        deps = closure(env, n)
        upstream = sorted(row['id'] for row in rows if row['declaration'] in deps and row['status'] == 'proved')
        r.update(statement=e['statement'], axioms=sorted(e['axioms']), upstream=upstream,
                 definitions=sorted(set(e['references'])), line=e['line'],
                 check=f"cd lean && lake build {e['module']}")
        if not dirty:
            r.update(revision=rev, link=f"{BASE}{rev}/lean/{source}#L{e['line']}")
    public = {n for n, e in env.items() if n.startswith('Doors.Results.') and
              e['line'] and e['theorem']}
    require(public <= claimed, f'Unregistered public results {public - claimed}')
    for k,r in result.items():
        for dep in r['dependencies']:
            require(dep in result and dep != k, f'{k} bad dependency {dep}')
    done = set()

    def visit(k, ancestors):
        if k in done:
            return
        require(k not in ancestors, f'Cyclic reading map at {k}')
        for dep in result[k]['dependencies']:
            visit(dep, ancestors | {k})
        done.add(k)

    for k in result:
        visit(k, set())
    return result


def show(r, env):
    print(f"{r['id']}   {r['title']}   [{r['status']}]")
    print(r['scope'])
    print("Assumptions    ", r['assumptions'])
    print("Context        ", r['informal_source'])
    print("Correspondence ", r['implementation_correspondence'])
    print("Reading map    ", ' '.join(r['dependencies']) or '–')
    if not r['declaration']:
        return
    print(f"\n{r['declaration']}\n{r['statement']}\n")
    print(f"lean/{r['source']}:{r['line']}   {r.get('link', 'uncommitted Lean changes')}")
    print("Check          ", r['check'])
    print("Axioms         ", ', '.join(r['axioms']) or 'none')
    print("Proof upstream ", ' '.join(r['upstream']) or '–')
    print("\nNames in the statement   (tools/claims.py definition NAME)")
    for n in r['definitions']:
        e = env[n]
        print(f"  {n}    lean/{source_of(e)}:{e['line']}")


def definition(name, env):
    require(name in env and env[name]['start'], 'Supply a declaration with a source location')
    e = env[name]
    path = source_of(e)
    lines = (LEAN / path).read_text().splitlines()
    print(f"lean/{path}:{e['line']}\n")
    print('\n'.join(lines[e['start'] - 1:e['end']]))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('action', choices=['show','definition','dependencies','audit','json','index','tex'])
    cli.add_argument('claim', nargs='?')
    args = cli.parse_args()
    env = environment()
    rows = catalogue(env)
    if args.action in ('index', 'tex'):
        require(all('link' in r for r in rows.values() if r['declaration']),
                'Commit the Lean changes before generating revision links.')
    if args.action == 'definition':
        definition(args.claim, env)
    elif args.action == 'audit':
        count = sum(r['status'] == 'proved' for r in rows.values())
        print(f'{len(env)} declarations, {len(rows)} claims, {count} checked theorems')
        for k,r in rows.items():
            print(k, r['status'], r['declaration'] or '-', ', '.join(r.get('axioms', [])))
    elif args.action == 'json':
        print(json.dumps(list(rows.values()), ensure_ascii=False, indent=2))
    elif args.action == 'index':
        print('# Doors claim index')
        for k, r in rows.items():
            label = f"[{k}]({r['link']})" if 'link' in r else k
            print(f"\n## {label} · {r['title']} ({r['status']})\n")
            print(r['scope'], r['assumptions'])
            if r['declaration']:
                print(f"\n```lean\n-- {r['declaration']}\n{r['statement']}\n```")
                print("\nAxioms  ", ', '.join(r['axioms']) or 'none')
                print(f"\n`{r['check']}`")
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
            show(r, env)
        else:
            print('Informal map', *r['dependencies'])
            print('Checked upstream claims', *r.get('upstream', []))
            if r['declaration']:
                print("Local declarations in the kernel dependency closure")
                for name in sorted(closure(env, r['declaration'])):
                    e = env[name]
                    if e['line'] and e['statement']:
                        print(f"lean/{source_of(e)}:{e['line']}  {name}")


if __name__ == '__main__':
    main()
