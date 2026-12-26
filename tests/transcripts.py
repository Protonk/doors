"""Rebuild the portable reversal and Cantor examples using the Python reference."""
import argparse
import json
from pathlib import Path

from python.doors_core.cantor import appraise, hallway, message
from python.doors_core.reversal import decisions, history, path, supports


def reports(disks):
    return [None if d is None else [str(x) for x in (*d[0], d[1])] for d in disks]


def transcript(word):
    p = path(word)
    rooms = p[1:-1]
    disks = history(rooms)
    return dict(word=word, turns=decisions(p), forward=reports(disks),
                backward=reports(history(rooms[::-1])),
                omit_one=reports(appraise(rooms, [1])),
                witnesses=sorted(sorted(s.rooms) for s in supports(rooms, disks[-1])))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    words = ['LLR', 'LLRRLRRLLR', 'RRLRRLRRLRLRRLRLR', hallway([0, 0, 0]),
             message([0]), message([1])]
    data = '[\n' + ',\n'.join(json.dumps(transcript(w)) for w in words) + '\n]\n'
    fixture = Path(__file__).with_suffix('.json')
    if args.check:
        if data != fixture.read_text():
            raise SystemExit('Python transcripts differ from the shared examples')
    else:
        fixture.write_text(data)


if __name__ == '__main__':
    main()
