"""Count distinct complete flag histories under each rim certificate."""

from itertools import product

from ..doors_core.certificates import all_flags_for_history, flagship_word
from ..doors_core.reversal import history, path


if __name__ == "__main__":
    print("word    strict  closed    wide   once<  once<=   (distinct full histories)")
    for n in (1, 2, 3):
        seen = {}
        for bits in product((0, 1), repeat=n):
            rooms = path(flagship_word(bits))[1:-1]
            for mode, flags in all_flags_for_history(rooms, history(rooms)).items():
                seen.setdefault(mode, set()).add(flags)
        print(f"{n} bits", *(f"{len(rows):7}" for rows in seen.values()))
