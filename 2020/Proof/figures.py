"""Draw the vector figures in Ritangle-2020.tex. Requires ReportLab."""
from math import pi, sin, sqrt
from pathlib import Path
from subprocess import check_output
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfgen.canvas import Canvas
from hatching import hatch

out = Path(__file__).resolve().parent / "figures"
out.mkdir(parents=True, exist_ok=True)
diagonal = (45, 5)
horizontal = (0, 6)
reverse = (-45, 5)


def register_font(name, base):
    """Embed the TeX Gyre equivalents of the original figure fonts."""
    afm = check_output(["kpsewhich", base + ".afm"], text=True).strip()
    pfb = check_output(["kpsewhich", base + ".pfb"], text=True).strip()
    face = pdfmetrics.EmbeddedType1Face(afm, pfb)
    pdfmetrics.registerTypeFace(face)
    pdfmetrics.registerFont(pdfmetrics.Font(name, face.name, "WinAnsiEncoding"))


register_font("Heros", "qhvr")
register_font("Heros-Bold", "qhvb")
register_font("Termes-Italic", "qtmri")


def start(name, height):
    global page
    page = Canvas(str(out / (name + ".pdf")), pagesize=(455, height),
                  initialFontName="Heros", invariant=True)
    page.setTitle(name.title())
    page.setAuthor("GPT-6.3 ASTRA")
    page.setFillGray(0)
    page.setStrokeGray(0)
    page.setLineJoin(1)
    page.setLineCap(1)


def outline(points):
    p = page.beginPath()
    p.moveTo(*points[0])
    for v in points[1:]:
        p.lineTo(*v)
    return p


def draw(points, width=1.55):
    page.setLineWidth(width)
    page.drawPath(outline(points), stroke=1, fill=0)


def shade(points, pattern):
    p = outline(points)
    p.close()
    hatch(page, p, *pattern)


def box(x, y, w, h):
    draw([(x,y), (x+w,y), (x+w,y+h), (x,y+h), (x,y)], 1.1)


def label(x, y, text, size=11, font="Termes-Italic"):
    page.setFont(font, size)
    if font == "Termes-Italic":
        page.setFillGray(1)
        page.circle(x, y, .58*size, stroke=0, fill=1)
        page.setFillGray(0)
    page.drawCentredString(x, y - .32 * size, text)


def dot(x, y):
    page.circle(x, y, 2, stroke=0, fill=1)


def final():
    page.showPage()
    page.save()


start("minimizers", 160)
s = 133
k = sqrt(1 + pi/3 - sqrt(3))
t = sin(pi/12)
f = [(s*(sqrt(1 - (t*i/100)**2) - 1/sqrt(2))/k, s*t*i/100/k)
     for i in range(101)]
corner = f + [(y,x) for x,y in f[-2::-1]]
page.translate(6, 22)
shade(f + [(s-y,s-x) for x,y in reversed(f)] + [(s,0)], horizontal)
for _ in range(2):
    shade([(0,0)] + corner, diagonal)
    draw(corner)
    page.translate(s, s)
    page.rotate(180)
a = f[-1][0]
draw([(a,a), (s-a,s-a)], width=2)
box(0,0,s,s)
label(s/2, -13, "Square     1.9756", 10, "Heros-Bold")
page.translate(176, 0)
q = pi/6 + sqrt(3)/4
side = [(s*(.5+q-sqrt(1-(min(i,200-i)/200)**2)), s*i/200)
        for i in range(201)]
shade(side[:101] + [(2*s-x,s-y) for x,y in side[100:]], horizontal)
for _ in range(2):
    shade([(0,0)] + side + [(0,s)], diagonal)
    draw(side)
    page.translate(2*s, s)
    page.rotate(180)
x = side[100][0]
draw([(x,s/2), (2*s-x,s/2)], width=2)
box(0,0,2*s,s)
label(s, -13, "Two by one     2.9132", 10, "Heros-Bold")
final()


start("trees", 90)
for i, title in enumerate(["Three paths", "A path and a Y", "Two junctions", "One junction"]):
    x = 6 + 115*i
    box(x, 22, 98, 63)
    label(x+49, 9, title, 9.5, "Heros")
    if i == 0:
        for t in (24, 49, 74):
            draw([(x+t,22), (x+t,85)])
    elif i == 1:
        draw([(x+74,22), (x+74,85)])
        draw([(x+50,22), (x+38,53), (x+50,85)])
        draw([(x,53), (x+38,53)])
        dot(x+38,53)
    else:
        for j in (0,1):
            t = x+49+(2*j-1)*(15 if i==2 else 0)
            draw([(x+22+j*54,22), (t,53), (x+22+j*54,85)])
        if i == 2:
            draw([(x+34,53), (x+64,53)], 1.8)
            dot(x+34,53)
            dot(x+64,53)
        else:
            dot(x+49,53)
final()


start("cases", 88)
for i, title in enumerate(["Three leaves above", "Split right wall", "Two leaves above and below"]):
    x = 3 + i*154
    box(x, 21, 140, 64)
    label(x+70, 9, title, 9.1, "Heros")
    if i==0:
        p, q = (x+41,52), (x+94,42)
        draw([(x+18,85), p, (x+62,85)])
        draw([(x+106,85), q, (x+91,21)])
    elif i==1:
        p, q = (x+44,42), (x+88,59)
        draw([(x+37,21), p, (x+29,85)])
        draw([(x+85,85), q, (x+140,49)])
    else:
        p, q = (x+39,49), (x+100,59)
        draw([(x+31,21), p, (x+22,85)])
        draw([(x+115,85), q, (x+107,21)])
    draw([p,q], 1.8)
    dot(*p)
    dot(*q)
final()


for asym in (False,True):
    start("asymmetric" if asym else "opposite", 120)
    if asym:
        p, q = (76,42), (137,67)
        a,b,c,d = (69,5), (41,114), (133,114), (221,46)
        shade([(3,5), a,p,b,(3,114)], diagonal)
        shade([b,p,q,c], horizontal)
        shade([q,d,(221,114),c], reverse)
        names = [(26,53,'A'),(91,88,'B'),(181,86,'C'),(153,27,'D')]
        head = "The two junctions"
        lines = ["P lies u below the top wall.", "Q lies v below it and w left of the right wall.",
                 "The connector runs from P to Q.", "Each arm runs from its wall to a junction."]
    else:
        p,q = (69,48),(161,72)
        a,b,c,d = (55,5),(42,114),(172,114),(186,5)
        shade([(3,5), a,p,b,(3,114)], diagonal)
        middle = page.beginPath()
        middle.moveTo(*b)
        middle.lineTo(*p)
        middle.curveTo(96,67,124,71,*q)
        middle.lineTo(*c)
        middle.close()
        hatch(page, middle, *horizontal)
        shade([q,d,(221,5),(221,114),c], diagonal)
        names = [(24,53,"L"),(105,91,"T"),(197,62,"R"),(115,25,"B")]
        head = "Measuring the connector"
        lines = ["The junctions can be at different heights.", "The signed horizontal displacement is d.",
                 "The chord has length r.", "The curved connector has length c."]
    for x,y,t0 in names:
        label(x,y,t0,13)
    box(3,5,218,109)
    draw([a,p,b])
    draw([c,q,d])
    if asym:
        draw([p,q],width=1.8)
    else:
        page.setDash(3,2)
        draw([p,q],width=.8)
        page.setDash()
        page.setLineWidth(1.8)
        page.bezier(*p,96,67,124,71,*q)
    for (x,y),t0 in [(p,"P"), (q,"Q")]:
        dot(x,y)
        label(x+(8 if t0=="P" else -11), y+(-9 if t0=="P" else 10), t0,11)
    label(341,96,head,11,"Heros-Bold")
    for j,line in enumerate(lines):
        label(341,73-16*j,line,9.7,"Heros")
    final()
