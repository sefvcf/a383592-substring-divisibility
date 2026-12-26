"""Produce the vector block diagram used in the paper (ReportLab 5.2.0)."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import reportlab
fontdir = Path(reportlab.__file__).resolve().parent / "fonts"
for key, name in (("Regular", "Vera"), ("Bold", "VeraBd"), ("Italic", "VeraBI")):
    pdfmetrics.registerFont(TTFont(key, str(fontdir / (name + ".ttf"))))
file = Path(__file__).with_name("blocks.pdf")
w, h = 446, 93
p = Canvas(str(file), pagesize=(w, h), initialFontName="Regular", invariant=1, pageCompression=1)
p.setAuthor("Duowen Pan")
p.setTitle("Overlapping prefix and suffix in the base-B expansion")
ink, teal, pale, rust = map(HexColor, ("#152a3b", "#106261", "#e7f2f0", "#903f29"))
def label(x, y, s, font="Regular", size=9, color=ink):
    p.setFont(font, size)
    p.setFillColor(color)
    p.drawCentredString(x, y, s)
p.setLineWidth(.8)
# Schematic widths are independent of the actual block lengths.
xs = (3, 43, 135, 175, 327, 443)
for i, word in enumerate(("a", "d - 1 zeros", "b", "k digits of y", "t trailing zeros")):
    p.setFillColor((pale, pale, HexColor("#fae7d3"), HexColor("#eff2f6"), HexColor("#eff2f6"))[i])
    p.rect(xs[i], 32, xs[i+1] - xs[i], 27, fill=1, stroke=0)
    label((xs[i]+xs[i+1])/2, 41.5, word, "Italic" if i in (0,2) else "Regular", 14 if i in (0,2) else 9.5)
p.setStrokeColor(HexColor("#9fafb9"))
p.setLineWidth(.5)
p.rect(3,32,440,27,fill=0,stroke=1)
for x in xs[1:-1]:
    p.line(x,32,x,59)
def bracket(left, right, y, sign, stroke):
    p.setLineWidth(.95)
    p.setStrokeColor(stroke)
    p.lines([(left,y,left,y+5*sign),(left,y+5*sign,right,y+5*sign),(right,y,right,y+5*sign)])
bracket(xs[0], xs[3], 63, 1, teal)
label(89,74,"Prefix P through the second nonzero digit","Bold",7.4,teal)
bracket(xs[2],xs[5],28,-1,rust)
label(289,10,"Suffix from the second nonzero digit to the end","Bold",8.0,rust)
p.showPage()
p.save()
