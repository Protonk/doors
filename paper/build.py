"""Build the article, proof companion and print edition from one manuscript."""
from html import escape
import os
from pathlib import Path
import re
import subprocess
import sys
import xml.etree.ElementTree as ET

from reportlab.graphics import renderPDF, renderSVG
from reportlab.graphics.shapes import Drawing
from reportlab.pdfbase.pdfmetrics import stringWidth
from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph, Preformatted, Table, TableStyle

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUT = ROOT / "docs" / "paper"
SITE = "https://protonk.github.io/doors/paper/"
REPO = "https://github.com/Protonk/doors"
TITLE = "Doors · Recovery and review of minimum disk histories"

sys.path.insert(0, str(ROOT))
from figures import WIDTH, INK, TEAL, figures
from tools import claims as lookup


def registry(article):
    """Pin links to the last change in lean/, even after committing the edition."""
    commit = subprocess.check_output(
        ["git", "log", "-1", "--format=%H", "--", "lean"], cwd=ROOT, text=True).strip()
    os.environ["LEAN_NUM_THREADS"] = "1"
    env = lookup.environment()
    claims = lookup.catalogue(env)
    used = set()
    for node in article.iter():
        if node.tag in ("claim", "proof"):
            used.update(ids(node))
    cited = {k: claims[k] for k in sorted(used)}
    for k, r in cited.items():
        if not r.get("link") or r["status"] != "proved" or not r.get("statement"):
            raise ValueError(f"Cannot publish {k} as a proved result")
        base = f"{REPO}/blob/{commit}/lean/"
        r["link"] = f"{base}{r['source']}#L{r['line']}"
        r["sources"] = {
            name: f"{base}{lookup.source_of(env[name])}#L{env[name]['line']}"
            for name in r["definitions"] if env[name]["line"]
        }
    return commit, cited


def ids(node):
    return (node.text if node.tag == "proof" else node.attrib["refs"]).split()


def content(node):
    return escape(node.text or "") + "".join(ET.tostring(c, encoding="unicode") for c in node)


def rows(node):
    return [line.split(" | ") for line in node.text.strip().splitlines()]


def svg(name, drawing, caption):
    xml = renderSVG.drawToString(drawing)
    xml = xml[xml.index("<svg "):].replace('id="group"', f'id="{name}-group"')
    xml = xml.replace('id="clip"', f'id="{name}-clip"').replace('#clip)', f'#{name}-clip)')
    xml = xml.replace("<title>...</title>", f"<title>{caption}</title>").replace("<desc>...</desc>", "")
    return "\n".join(line.rstrip() for line in xml.splitlines())


def page(title, navigation, body):
    return f"""<!doctype html>
<html lang="en"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(title)}</title>
<link rel="stylesheet" href="paper.css">
</head><body>
<nav>{navigation}</nav>
<main>
{body}
</main>
</body></html>
"""


def companion(claims, commit):
    blocks = [f"""<h1>Lean statements</h1>
<p>These types come from Lean at <a href="{REPO}/tree/{commit}/lean">{commit[:10]}</a>.
Each declaration opens at the proof. The assumptions below summarize the hypotheses.
The displayed type gives the full statement. Linked names within it open the definitions.</p>"""]
    for k, r in claims.items():
        def definition(m):
            name = m[0]
            url = r["sources"].get(name)
            return f'<a href="{url}">{name}</a>' if url else name

        statement = re.sub(r"Doors(?:\.[\w']+)+", definition, escape(r['statement']))
        blocks.append(f"""<section id="{k}">
<p class="key">{k}</p><h2>{escape(r['title'])}</h2>
<p><a href="{r['link']}"><code>{escape(r['declaration'])}</code></a></p>
<pre>{statement}</pre>
<dl><dt>Assumptions</dt><dd>{escape(r['assumptions'])}</dd>
<dt>Scope</dt><dd>{escape(r['scope'])}</dd>
<dt>Axioms</dt><dd>{escape(', '.join(r['axioms']) or 'None')}</dd>
<dt>Inspect locally</dt><dd><code>python3 tools/claims.py show {k}</code></dd></dl>
</section>""")
    nav = f'<a href="./">Doors</a><a href="{REPO}/blob/{commit}/docs/FORMALIZATION.md">Checking the proofs</a>'
    return page("Doors · Lean statements", nav, "\n".join(blocks))


def browser(article, diagrams, claims, commit):
    def cite(match):
        links = ", ".join(f'<a href="#ref-{n}">{n}</a>' for n in match[1].split(", "))
        return f'[{links}]'

    def crossrefs(s):
        return re.sub(r"§([1-9]\d*)(?![\d/])",
                      lambda m: f'<a href="#{article[int(m[1])].get("id")}">{m[0]}</a>', s)

    blocks = []
    ref = 0
    for section in article:
        blocks.append(f"""<section id="{section.get('id')}">""")
        for node in section:
            tag, s = node.tag, content(node)
            s = re.sub(r"\[(\d+(?:, \d+)*)\]", cite, s)
            if tag != "ref":
                s = crossrefs(s)
            if tag == "figure":
                name = node.get("name")
                img = svg(name, diagrams[name], s)
                blocks.append(f"<figure>{img}<figcaption>{s}</figcaption></figure>")
            elif tag == "table":
                blocks.append('<div class="scroll"><table>')
                for i, row in enumerate(rows(node)):
                    t = "th" if i == 0 else "td"
                    line = "".join(f"<{t}>{crossrefs(escape(cell))}</{t}>" for cell in row)
                    blocks.append("<tr>" + line + "</tr>")
                blocks.append("</table></div>")
            elif tag == "ref":
                ref += 1
                blocks.append(f"""<p class="ref" id="ref-{ref}"><a href="{node.get('href')}">[{ref}] {s}</a></p>""")
            elif tag in ("claim", "proof"):
                links = " ".join(
                    f'<a href="proofs.html#{k}" title="{escape(claims[k]["title"])}">{k}</a>'
                    for k in ids(node))
                text = f'<p class="links">{links}</p>'
                if tag == "claim":
                    text = f"""<div class="claim"><p><strong>{node.get('title')}.</strong> {s}</p>{text}</div>"""
                blocks.append(text)
            elif tag in ("abstract", "note", "eq", "subtitle", "caption"):
                blocks.append(f'<p class="{tag}">{s}</p>')
            elif tag in ("h1", "h2", "h3", "p", "pre"):
                blocks.append(f"<{tag}>{s}</{tag}>")
            else:
                raise ValueError(tag)
        blocks.append("</section>")
    blocks.append(f"""<footer>Lean revision <a href="{REPO}/tree/{commit}/lean">{commit[:10]}</a>
        · <a href="{REPO}/tree/main/paper">Reproduce this edition</a></footer>""")
    nav = '<a href="../">Doors</a><a href="proofs.html">Lean statements</a><a href="doors.pdf">PDF</a>'
    return page(TITLE, nav, "\n".join(blocks))

# Each section forms one page. The print edition links straight to the pinned proofs.
SUBDUED = colors.HexColor("#415d61")
RULE = colors.HexColor("#b3cac7")
H, X = 828, 65


def paragraph(s, size=12.1, leading=15.7, font="Times-Roman", color=INK, **kw):
    style = ParagraphStyle("", fontName=font, fontSize=size, leading=leading,
                           textColor=color, **kw)
    return Paragraph(s.replace("<sup>", "<super>").replace("</sup>", "</super>"), style)


def tabular(node):
    data = rows(node)
    style = TableStyle([
        ("FONT", (0, 0), (-1, 0), "Helvetica-Bold", 9),
        ("FONT", (0, 1), (-1, -1), "Times-Roman", 11),
        ("LINEBELOW", (0, 0), (-1, -1), .5, RULE),
        ("TEXTCOLOR", (0, 0), (-1, 0), TEAL),
        ("TEXTCOLOR", (0, 1), (-1, -1), INK),
        ("TOPPADDING", (0, 0), (-1, -1), 5),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 5),
    ])
    widths = [12 + max(stringWidth(col[0], "Helvetica-Bold", 9),
                       *(stringWidth(s, "Times-Roman", 11) for s in col[1:]))
              for col in zip(*data)]
    spare = WIDTH - sum(widths)
    if spare < 0:
        raise ValueError("Table too wide")
    return Table(data, colWidths=[w + spare/len(widths) for w in widths], style=style)


def print_blocks(section, diagrams, claims):
    ref = 0
    for node in section:
        tag, s = node.tag, content(node)
        if tag == "h1":
            yield 0, paragraph(s, 43, 46)
        elif tag == "subtitle":
            yield 2, paragraph(s, 20, 24, color=TEAL)
        elif tag == "abstract":
            yield 17, paragraph(s, 14.1, 18.3)
        elif tag == "h2":
            yield 0, paragraph(s, 27, 32)
        elif tag == "h3":
            yield 11, paragraph(s, 15, 18, "Times-Bold")
        elif tag == "p":
            yield 8, paragraph(s)
        elif tag == "eq":
            yield 6, paragraph(s, 13.5, 17, alignment=1)
        elif tag == "pre":
            yield 8, Preformatted(node.text, ParagraphStyle(
                "", fontName="Courier", leftIndent=16, fontSize=10.8, leading=14, textColor=TEAL))
        elif tag == "table":
            yield 8, tabular(node)
        elif tag in ("figure", "caption", "note"):
            if tag == "figure":
                yield 12, diagrams[node.attrib["name"]]
            yield (8 if tag == "note" else 5), paragraph(s, 10.7, 13.3, color=SUBDUED)
        elif tag in ("proof", "claim"):
            if tag == "claim":
                name = node.get("title")
                yield 11, paragraph(f'<b><font color="#007369">{name}.</font></b> {s}',
                                    leftIndent=14, rightIndent=5)
            links = " &nbsp; ".join(f'<link href="{claims[k]["link"]}">{k}</link>' for k in ids(node))
            yield 3, paragraph(links, 8.35, 10.5, "Helvetica-Bold", TEAL,
                               leftIndent=14 if tag == "claim" else 0)
        elif tag == "ref":
            ref += 1
            yield 4, paragraph(f'<link href="{node.get("href")}"><font color="#007369">[{ref}]</font> {s}</link>',
                               10.3, 12.6, leftIndent=19, firstLineIndent=-19)
        else:
            raise ValueError(tag)


def print_edition(article, diagrams, claims, commit):
    c = Canvas(str(OUT / "doors.pdf"), pagesize=(WIDTH+2*X, H), invariant=True)
    c.setTitle(TITLE)
    c.setAuthor("")
    for number, section in enumerate(article, 1):
        key = section.get("id")
        label = section.get("label")
        c.bookmarkPage(key)
        c.addOutlineEntry(label, key)
        c.setFont("Helvetica-Bold", 9)
        c.setFillColor(TEAL)
        c.drawString(X, H-37, "DOORS")
        c.drawRightString(X+WIDTH, H-37, label.upper())
        c.setStrokeColor(RULE)
        c.setLineWidth(.55)
        c.line(X, H-45, X+WIDTH, H-45)
        c.setFont("Helvetica", 8.5)
        c.drawString(X, 32, "Lean statements    /    " + commit[:10])
        c.linkURL(SITE + "proofs.html", (X, 28, X+130, 42))
        c.drawRightString(X+WIDTH, 32, str(number))

        blocks = list(print_blocks(section, diagrams, claims))
        heights = [block.wrap(WIDTH, H)[1] for _, block in blocks]
        available = H - 63 - 60 - sum(heights)
        gap_scale = min(1.65, available / sum(g for g, _ in blocks))
        print(f"p{number}  {key:<13}  spacing {gap_scale:.2f}  free {available:.0f}")
        if gap_scale < .48:
            raise ValueError(f"Section {key} needs more space")
        y = H - 63
        for (gap, block), height in zip(blocks, heights):
            y -= gap * gap_scale + height
            if isinstance(block, Drawing):
                renderPDF.draw(block, c, X, y)
            else:
                if isinstance(block, Paragraph) and block.style.leftIndent == 14:
                    c.setStrokeColor(TEAL)
                    c.setLineWidth(1.5)
                    c.line(X, y-1, X, y+height+gap*gap_scale*(block.style.fontSize < 10))
                block.drawOn(c, X, y)
        c.showPage()
    c.save()


def main():
    article = ET.parse(HERE / "doors.xml").getroot()
    commit, claims = registry(article)
    diagrams = figures()
    print(f"{len(claims)} checked links at {commit}")
    (OUT / "index.html").write_text(browser(article, diagrams, claims, commit), encoding="utf-8")
    (OUT / "proofs.html").write_text(companion(claims, commit), encoding="utf-8")
    print_edition(article, diagrams, claims, commit)


if __name__ == "__main__":
    main()
