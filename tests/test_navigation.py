"""The research index and README links should work from a fresh checkout."""

from pathlib import Path
import re
import unittest
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
SITE = "https://protonk.github.io/doors/"


class NavigationTests(unittest.TestCase):
    def test_note_index(self):
        index = (DOCS / "README.md").read_text(encoding="utf-8")
        for note in DOCS.glob("*.md"):
            if note.name != "README.md":
                self.assertIn(f"]({note.name}", index)

    def test_local_and_published_links(self):
        pages = [ROOT / "README.md", *ROOT.glob("*/README.md"), *DOCS.glob("*.md")]
        for page in set(pages):
            text = page.read_text(encoding="utf-8")
            for link in re.findall(r"\]\(([^\s)]+)\)", text):
                if link.startswith(SITE):
                    path = DOCS / unquote(urlsplit(link[len(SITE):]).path)
                    if path.is_dir():
                        path = path / "index.html"
                elif not urlsplit(link).scheme:
                    path = page.parent / unquote(urlsplit(link).path)
                else:
                    continue
                self.assertTrue(path.exists(), f"{page.name} links to missing {link}")
