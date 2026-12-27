"""Build the paper's vector figure from the exact final comparison table."""
from pathlib import Path
import sys, csv
from fractions import Fraction
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import black
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
src=Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).resolve().parents[1] / 'Computational Proof/Global-Optimality/evidence/comparisons.csv')
data={}
with src.open(newline='',encoding='ascii') as f:
    for row in csv.DictReader(f):
        v=Fraction(row['slack'])*10**6
        k=int(row['L'])
        data[k]=min(data.get(k,v),v)
assert list(sorted(data))==list(range(200,345,5)) and min(data.values())>Fraction(765208,10**6)
# The chart is a display only. Computations in the proof use the fractions.
pdfmetrics.registerFont(TTFont('Serif',str(Path(__import__('reportlab').__file__).parent/'fonts'/'Vera.ttf')))
pdfmetrics.registerFont(TTFont('Heavy',str(Path(__import__('reportlab').__file__).parent/'fonts'/'VeraBd.ttf')))
c=Canvas(str(Path(__file__).resolve().parent / 'paper/margins.pdf'),pagesize=(420,151),invariant=1, initialFontName='Serif')
c.setTitle('Minimum density slack by band of the largest radius')
c.setAuthor('GPT-6.3 ASTRA')
ink = accent = rust = grid = black
def label(x,y,s,align=0,size=8,weight='Serif',color=ink):
    c.setFont(weight,size); c.setFillColor(color)
    [c.drawCentredString,c.drawString,c.drawRightString][align](x,y,s)
def line(x,y,a,b,col=grid,w=.45):
    c.setStrokeColor(col); c.setLineWidth(w); c.line(x,y,a,b)
def plot(l,r,a,b,ystep,xticks,subtitle):
    low=25; top=125
    xx=lambda j: l+(j-a)*(r-l)/(b-a)
    yy=lambda j:low+float(j)*(top-low)/(4*ystep)
    label(l,138,subtitle,1,8.2,'Heavy')
    for i in range(5):
        y=yy(i*ystep)
        label(l-5,y-2.4,str(i*ystep),2,7.5)
        if i:
            c.setDash(1, 2)
            line(l,y,r if a != 320 or i != 1 else r-28,y,black,.32)
            c.setDash()
        else:
            line(l,y,r,y,black,.55)
    for v in xticks:
        x=xx(v)
        label(x,11,str(v),0,7.5)
        line(x,low,x,low-2.5,ink)
    for k in range(a,b,5):
        x,y=xx(k+2.5),yy(data[k])
        col=black
        line(x,low,x,y,col,1.2 if k==340 else .86)
        c.setFillColor(black)
        if k==340: c.rect(x-2.2,y-2.2,4.4,4.4,stroke=0,fill=1)
        else: c.circle(x,y,1.8,stroke=0,fill=1)
    if a==320:
        line(xx(342.5),yy(data[340])+4,xx(342.5),yy(data[340])+15,rust,.55)
        label(xx(342.5),yy(data[340])+18,'0.7652',0,7.3,'Heavy',rust)
plot(28,241,200,345,450,[200,225,250,275,300,325,345],'All 29 radius bands')
plot(287,410,320,345,45,[320,325,330,335,340,345],'Last five bands')
c.showPage();c.save()
