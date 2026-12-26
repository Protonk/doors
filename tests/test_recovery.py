"""Check Julia's two illustrated walks with the independent exact Python geometry."""

from pathlib import Path
import unittest
from xml.etree import ElementTree

from python.doors_core.reversal import history, path
from python.doors_core.walk import corners, squared_distance


class RecoveryTests(unittest.TestCase):
    def test_illustrated_flags(self):
        figure = Path(__file__).resolve().parents[1] / "docs/figures/recovery.svg"
        records = []
        for panel in ElementTree.parse(figure).findall(".//*[@data-word]"):
            rooms = path(panel.get("data-word"))[1:-1]
            self.assertEqual(len(rooms), 74)
            forward = history(rooms)
            # At the prescribed precision a retry detects an eligible rim contact.
            flags = []
            for room, (center, r2) in zip(rooms, forward):
                eligible = all(v.denominator == 1 for v in center) and r2.denominator == 2
                rim = any(squared_distance(c, center) == r2 for c in corners([room]))
                flags.append("1" if eligible and rim and r2 > 1 else "0")
            self.assertEqual("".join(flags), panel.get("data-flags"))
            records.append((forward, history(rooms[::-1]), flags))
        a, b = records
        self.assertEqual(a[:2], b[:2])
        self.assertEqual([k for k, (x, y) in enumerate(zip(a[2], b[2]), 1) if x != y], [42])
        self.assertEqual((a[2][41], b[2][41]), ("0", "1"))
