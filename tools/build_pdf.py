"""Typeset the four-page Markdown technical note. Optional dependency: ReportLab."""
from datetime import datetime, timezone
from html import escape
import os
from pathlib import Path
import re

import reportlab
from reportlab.lib import colors
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph, Table, TableStyle

ROOT = Path(__file__).resolve().parents[1]
FONTDIR = Path(reportlab.__file__).parent / "fonts"
for name, filename in (("Vera", "Vera.ttf"), ("Vera-Bold", "VeraBd.ttf")):
    pdfmetrics.registerFont(TTFont(name, str(FONTDIR / filename)))
pdfmetrics.registerFontFamily("Vera", normal="Vera", bold="Vera-Bold")
W, H = A4
MARGIN = 56
AREA = W - 2 * MARGIN
INK = colors.HexColor("#1b2835")
ACCENT = colors.HexColor("#126555")


def style(name, size, leading, color=INK, bold=False):
    return ParagraphStyle(name, fontName="Vera-Bold" if bold else "Vera",
                          fontSize=size, leading=leading, textColor=color)


def inline(text):
    text = escape(text)
    text = re.sub(r'\[([^\]]+)\]\((https?://[^)]+)\)',
                  r'<link href="\2" color="#126555"><u>\1</u></link>', text)
    text = re.sub(r'\*\*(.+?)\*\*', r'<b>\1</b>', text)
    text = re.sub(r"x\^\(([^()]*)\)", r"x<super>\1</super>", text)
    text = re.sub(r"\^([0-9]+|[a-z])", r"<super>\1</super>", text)
    return text


def generate():
    pages = (ROOT / "NOTE.md").read_text().split("<!-- page -->")
    path = ROOT / "output/pdf/fixed-crc-word-swaps.pdf"
    path.parent.mkdir(parents=True, exist_ok=True)
    edition = datetime(2026, 12, 4, tzinfo=timezone.utc)
    os.environ.setdefault("SOURCE_DATE_EPOCH", str(int(edition.timestamp())))
    pdf = Canvas(str(path), pagesize=A4, invariant=1)
    pdf.setTitle("Correcting one word swap with a fixed CRC-16")
    pdf.setAuthor("CRC word-order contributors")
    pdf.setSubject("Exact supplementary binary-linear width for four 24-bit words")
    pdf.setCreator("Technical note build script")
    body = style("body", 10.4, 16.2)
    reference = style("reference", 9, 13.4)
    for index, page in enumerate(pages, 1):
        y = H - 68
        for block in page.strip().split("\n\n"):
            gap = 10
            if block.startswith("# "):
                obj = Paragraph(inline(block[2:]), style("title", 23, 29, bold=True))
                gap = 5
            elif block.startswith("## "):
                obj = Paragraph(inline(block[3:]), style("section", 17, 23, ACCENT, True))
                gap = 14
            elif block.startswith("|"):
                rows = [line.strip("|").strip().split("|") for line in block.splitlines()]
                rows = [rows[0], *rows[2:]]
                cells = [[Paragraph(inline(cell.strip()), style("table", 9, 13, bold=i == 0))
                          for cell in row] for i, row in enumerate(rows)]
                obj = Table(cells, colWidths=[AREA * v for v in (.34, .24, .42)])
                obj.setStyle(TableStyle([
                    ("BACKGROUND", (0, 0), (-1, 0), colors.HexColor("#e3efeb")),
                    ("LINEBELOW", (0, 0), (-1, -1), .4, colors.HexColor("#c2ceca")),
                    ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
                    ("TOPPADDING", (0, 0), (-1, -1), 5),
                    ("BOTTOMPADDING", (0, 0), (-1, -1), 5)]))
            elif block.startswith("[") and block[1].isdigit():
                obj = Paragraph(inline(block), reference)
                gap = 5
            else:
                obj = Paragraph(inline(block), body)
            _, height = obj.wrap(AREA, H)
            y -= height
            if y < 53:
                raise ValueError(f"page {index} overflows at {block[:45]!r}")
            obj.drawOn(pdf, MARGIN, y)
            y -= gap
        pdf.setStrokeColor(colors.HexColor("#becbc7"))
        pdf.line(MARGIN, 40, W-MARGIN, 40)
        pdf.setFont("Vera", 8)
        pdf.setFillColor(ACCENT)
        pdf.drawString(MARGIN, 25, "Fixed CRC-16 and word swaps")
        pdf.drawRightString(W-MARGIN, 25, f"{index} / {len(pages)}")
        pdf.showPage()
    pdf.save()
    print(path.relative_to(ROOT))


if __name__ == "__main__":
    generate()
