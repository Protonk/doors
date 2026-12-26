"""Cross-check printed examples and links without the typesetting dependencies."""
from itertools import product
import json
from pathlib import Path
import re
import unittest
import xml.etree.ElementTree as ET

from python.doors_core.reversal import history, path
from python.doors_core.walk import corners, squared_distance
from python.doors_core.certificates import all_flags_for_history, flagship_word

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
        walks = {name: path(word)[1:-1] for name, word in (("A", "LLRLR"), ("B", "LLRRL"))}
        transactions = table("review")
        self.assertEqual([(r[0], r[1]) for r in transactions], [("A", "A"), ("B", "B"), ("B", "A")])
        for actual, proposed, distances, flags, correct in transactions:
            rooms = walks[actual]
            disks = history(walks[proposed])
            center = disks[-1][0]
            self.assertEqual(distances, ", ".join(
                str(squared_distance(c, center)) for c in corners(rooms[-1:])))
            retries = all_flags_for_history(rooms, disks)["strict"]
            self.assertEqual(flags, "".join(str(int(bit)) for bit in retries))
            self.assertEqual(correct, "Yes" if disks == history(rooms) else "No")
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

    def test_reviewable_proposals(self):
        # Hide the middle bit. For each proposal the verdict must agree
        # on both messages in each class, including off-policy proposals.
        def accepts(b, y):
            return all(bit <= submitted for bit, submitted in zip(b, y))

        rows = table("submission")
        proposals = {"".join(y) for y in product("01", repeat=3)}
        pairs = [messages.split(", ") for _, messages, _ in rows]
        reviewable = {y for y in proposals
                      if all(accepts(b, y) == accepts(c, y) for b, c in pairs)}
        self.assertEqual(reviewable, {y for y, _, _ in rows})
        self.assertTrue(accepts("100", "100"))
        self.assertFalse(accepts("110", "100"))

    def test_proof_links(self):
        registry = {r["id"]: r for r in json.loads((ROOT / "lean/claims.json").read_text())}
        published = ROOT / "docs/paper"
        html = (published / "index.html").read_text()
        proofs = (published / "proofs.html").read_text()
        self.assertTrue(set(re.findall(r'href="#([^"]+)"', html))
                        <= set(re.findall(r'id="([^"]+)"', html)))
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
