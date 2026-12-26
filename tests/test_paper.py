"""Cross-check printed examples and links without the typesetting dependencies."""
from itertools import product
import json
from pathlib import Path
import re
import unittest
import xml.etree.ElementTree as ET

from doors_core.reversal import history, path
from doors_core.walk import corners, squared_distance
from examples.certificate_compare import all_flags_for_history, flagship_word

ROOT = Path(__file__).resolve().parents[1]
TEXT = ET.parse(ROOT / "paper/doors.xml")


def table(section):
    text = TEXT.find(f"section[@id='{section}']/table").text
    return [line.split(" | ") for line in text.strip().splitlines()[1:]]


class PaperTests(unittest.TestCase):
    def test_word_recipe(self):
        parts = dict(line.split(maxsplit=1) for line in TEXT.find("section/pre").text.splitlines())
        self.assertEqual(parts["T"], "RLRRL (RRLL)^(4N+2) RL")
        for n in range(1, 5):
            for b in product((0, 1), repeat=n):
                body = parts["J"].join(parts[f"B({bit})"] for bit in b)
                word = parts["A"] + body + "RLRRL" + "RRLL"*(4*n+2) + "RL"
                self.assertEqual(word, flagship_word(b))
                points = path(word)
                self.assertEqual(points[-1], (1, -3))
                for j, bit in enumerate(b):
                    u, a = 7+4*j, 2-2*bit
                    self.assertEqual(points[41+28*j:43+28*j], [(2*u-2, a), (2*u-1, a)])

    def test_tables(self):
        for word, room, distances, true_radius in table("review"):
            rooms = path(word)[1:-1]
            self.assertEqual(room, str(rooms[-1]).replace("-", "−"))
            self.assertEqual(distances, ", ".join(
                str(squared_distance(c, (-1, -1))) for c in corners(rooms[-1:])))
            self.assertEqual(true_radius, str(history(rooms)[-1][1]))
        rooms = path(flagship_word([1, 1]))[1:-1]
        readings = all_flags_for_history(rooms, history(rooms))
        for name, _, first, second in table("certificates"):
            flags = readings[name.lower()]
            self.assertEqual([int(first), int(second)], [flags[41], flags[69]])
        pairs = {}
        for y, messages, costs in table("submission"):
            for b, c in zip(messages.split(", "), costs.split(", ")):
                pairs[b] = (y, int(c))
        self.assertEqual(pairs, {
            a+b+c: (a+"1"+c, int(b == "0")) for a, b, c in product("01", repeat=3)
        })

    def test_proof_links(self):
        registry = {r["id"]: r for r in json.loads((ROOT / "lean/claims.json").read_text())}
        published = ROOT / "docs/paper"
        html = (published / "index.html").read_text()
        proofs = (published / "proofs.html").read_text()
        used = re.findall(r'href="proofs.html#([A-Z]+-\d+)"', html)
        self.assertEqual(set(used), set(re.findall(r'<section id="(.*?)">', proofs)))
        self.assertEqual(used, [k for n in TEXT.iter() if n.tag in ("claim", "proof")
                               for k in n.get("refs", n.text).split()])
        for k in used:
            self.assertEqual(registry[k]["status"], "proved")
            self.assertIn(f'<code>{registry[k]["declaration"]}</code>', proofs)
        # Check that the exceptional rule still exposes its external premise.
        self.assertIn("Doors.Certificate.BeukersBound", proofs)
        self.assertTrue((published / "doors.pdf").read_bytes().startswith(b"%PDF-"))
