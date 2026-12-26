"""Read the Julia construction witnesses on stdin and compare every turn."""
import json
from pathlib import Path
import sys

from python.doors_core.solid import solid_plan
from python.doors_core.weave import at_length, check


def words(cases):
    for t in cases['solid']:
        yield check(solid_plan(t['rooms']).build()[0])
    for t in cases['mitchell']:
        yield check(at_length(t['rooms'], uniform=t['uniform'],
                              neighbors=t.get('neighbors', False))[0])


def main():
    cases = json.loads(Path(__file__).with_name('cases.json').read_text())
    total = 0
    for i, expected in enumerate(words(cases), 1):
        actual = sys.stdin.readline().rstrip('\n')
        if actual != expected:
            raise SystemExit(f'construction {i} differs ({len(expected)} rooms)')
        total += len(expected)
    if sys.stdin.read():
        raise SystemExit('unexpected extra construction')
    print(f'{i} walks agree on all {total:,} turns including exits')


if __name__ == '__main__':
    main()
