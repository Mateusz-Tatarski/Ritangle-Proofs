"""Draw the two plane sections of the submitted packing as black vector lines."""
from pathlib import Path
from math import sqrt
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

here = Path(__file__).resolve().parent
lines = (here.parent / "Computational Proof" / "Submission.txt").read_text(encoding="ascii").splitlines()
balls = [tuple(map(int, line.split(","))) for line in lines[2:]]
u,v,w = map(int,lines[0].split(","))
step = 11
pad = 1.5
gap = 25
width = 2*pad + 2*u*step + gap
height = 2*pad + v*step
# The diagram contains no text. An on-demand font avoids a default
# Helvetica resource in the PDF, including when imported into TeX.
pdfmetrics.registerFont(TTFont("Vera", "Vera.ttf"))
c = Canvas(str(here / "sections.pdf"), pagesize=(width,height),
           invariant=True, initialFontName="Vera")
c.setTitle("Plane sections of the extremal family at z = 8 and z = 17")
c.setAuthor("GPT-6.3 ASTRA")
c.setFillGray(0)
c.setStrokeGray(0)
c.setLineJoin(1)
c.setLineCap(1)
for panel,level in enumerate((8,17)):
    c.saveState()
    c.translate(pad + panel*(u*step+gap), pad)
    c.setLineWidth(.62)
    c.rect(0,0,u*step,v*step,fill=0,stroke=1)
    for x,y,z,r in balls:
        rho2 = r*r - (z-level)**2
        if rho2<=0:                 # Omit isolated points of tangency.
            continue
        c.setLineWidth(.80 if r>1 else .59)
        c.circle(x*step,y*step,step*sqrt(rho2),stroke=1,fill=0)
        if level==8 and r>1:
            c.circle(x*step,y*step,1.32,stroke=0,fill=1)
    if level==8:
        c.setDash([1.3,1.7])
        c.setLineWidth(.48)
        for a,b in zip(balls[:6],balls[1:7]):
            c.line(a[0]*step,a[1]*step,b[0]*step,b[1]*step)
    c.restoreState()
c.showPage()
c.save()
