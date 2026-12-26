"""Compare radial filling among all valid door strings with the same n and D."""

import argparse

from doors_core.search import groups


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="*", default=[3, 4, 5, 8, 11],
                        help="small room counts (tests all 2^n sequences)")
    args = parser.parse_args()
    if min(args.n) < 1:
        parser.error("a run needs at least one room")
    print("Extra area in square units. Split = before + between.")
    print("Ties use the smallest 'before' at min and largest at max.")
    print(" n        D²   runs    min       split   example        max       split   example")
    for n in args.n:
        for d2, runs in sorted(groups(n).items()):
            print(f"{n:2} {str(d2):>9} {len(runs):6}", end="")
            for added, before, doors in (min(runs), max(runs)):
                split = f"{before}+{added - before}"
                print(f"  {str(added):>5}  {split:>10}   {doors:<11}", end="")
            print()


if __name__ == "__main__":
    main()
