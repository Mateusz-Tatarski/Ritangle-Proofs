"""Draw the line illustration from the verified coordinate list."""
import sys
from math import hypot
from pathlib import Path
from subprocess import check_output
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfgen.canvas import Canvas
from reportlab import rl_config
rl_config.warnOnMissingFontGlyphs = 1
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "Computational Proof"))
from verify import verify

d = verify()


def texfile(name):
    return check_output(["kpsewhich", name], text=True).strip()


face = pdfmetrics.EmbeddedType1Face(texfile("qplr.afm"), texfile("qplr.pfb"))
pdfmetrics.registerTypeFace(face)
pdfmetrics.registerFont(pdfmetrics.Font('Roman', face.name, 'StandardEncoding'))

# The drawing uses only black ink and the white of the page.
c = Canvas(str(HERE / 'route.pdf'), pagesize=(375,365),
           invariant=1, pageCompression=1, initialFontName="Roman")
c.setTitle('An optimal summit tour of Volcania, Figure 1')
c.setAuthor('GPT-6.3 ASTRA')
c.setStrokeGray(0)
c.setFillGray(0)
c.setLineCap(1)
c.setLineJoin(1)
x0, y0, s = 19, 17, 11.95


def xy(a):
    return x0+a[0]*s, y0+a[1]*s


def label(x,y,t,size=9):
    c.setFont("Roman",size)
    c.drawCentredString(x,y,str(t))


def triangle(x,y,dx,dy):
    l = hypot(dx,dy)
    dx,dy = dx/l,dy/l
    p = c.beginPath()
    p.moveTo(x+2.9*dx,y+2.9*dy)
    p.lineTo(x-2.4*dx-1.75*dy,y-2.4*dy+1.75*dx)
    p.lineTo(x-2.4*dx+1.75*dy,y-2.4*dy-1.75*dx)
    p.close()
    c.drawPath(p,fill=1,stroke=0)


c.setLineWidth(.5)
c.line(x0,y0,x0+28.65*s,y0)
c.line(x0,y0,x0,y0+28.65*s)
for i in range(29):
    x,y=xy((i,i))
    tick = 3.2 if i%4==0 else 1.45
    c.line(x,y0,x,y0-tick)
    c.line(x0,y,x0-tick,y)
    if i%4==0:
        label(x,y0-12.3,i,8.6)
        if i:
            label(x0-10,y-2.9,i,8.6)
c.setLineWidth(.55)
c.setDash(2.7,2.1)
c.arc(x0-28*s,y0-28*s,x0+28*s,y0+28*s,0,90)
c.setDash()
for a in d['shore']:
    if a in [d['stops'][0],d['stops'][-1]]:
        continue
    c.setFillGray(1)
    c.circle(*xy(a),1.42,fill=1,stroke=1)
c.setFillGray(0)
p = [xy(a) for a in d['stops']]
c.setLineWidth(1.18)
for i,((x,y),(u,v)) in enumerate(zip(p,p[1:])):
    c.line(x,y,u,v)
    if i in (14,16,25,29,34,36,40,45,49,54):
        triangle(.5*(x+u),.5*(y+v),u-x,v-y)
for i,(x,y) in enumerate(p):
    if i in (0,61):
        c.rect(x-3.3,y-3.3,6.6,6.6,fill=1,stroke=0)
        label(x+10.4,y-3.2,'S' if i==0 else 'F',10)
    else:
        c.circle(x,y,2.26,fill=1,stroke=0)
offsets={5:(-9,-7),10:(-11,-7),15:(-4,-11),20:(10,-3),25:(8,4),
         30:(9,-6),35:(10,-3),40:(0,-11),45:(-9,3),50:(-4,6),
         55:(0,-12),60:(2,5.1)}
for i,(u,v) in offsets.items():
    x,y=p[i]
    label(x+u,y+v,i,8.8)
c.showPage()
c.save()
