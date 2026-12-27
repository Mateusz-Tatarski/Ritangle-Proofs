"""Vector illustrations with labels supplied to the article's TeX engine."""
from math import pi, cos, sin, sqrt
from pathlib import Path
import reportlab
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from hatching import hatch

# The figures contain only paths. All labels are typeset in the parent document.
pdfmetrics.registerFont(TTFont("Vera", str(Path(reportlab.__file__).parent/"fonts"/"Vera.ttf")))
out = Path(__file__).resolve().parent/'figures'/'article'
out.mkdir(parents=True, exist_ok=True)
diagonal = (45, 5)
sparse = (45, 10)
reverse = (-45, 4)
W = 430

def begin(name, height, width=W):
    global c, tex, fig
    fig = name
    c=Canvas(str(out/f'{name}.pdf'),pagesize=(width,height),invariant=1,
             initialFontName='Vera',initialFontSize=10)
    c.setStrokeGray(0)
    c.setFillGray(0)
    c.setLineCap(1)
    c.setLineJoin(1)
    c.setAuthor('GPT-6.3 ASTRA')
    c.setTitle('Geometric diagram')
    tex = [r"\begingroup\setlength{\unitlength}{1bp}%",
           r"\begin{picture}("+f"{width},{height}"+r")%",
           r"\put(0,0){\includegraphics{"+name+r".pdf}}%"]

def end():
    c.showPage()
    c.save()
    more=[r"\end{picture}\endgroup%"]
    (out/f'{fig}.tex').write_text('\n'.join(tex+more)+'\n',encoding='ascii')

def tag(x,y,text,size='small',clear=0):
    if clear:
        c.saveState()
        c.setFillGray(1)
        c.circle(x,y,clear,stroke=0,fill=1)
        c.restoreState()
    tex.append(r"\put("+f"{x:.4f},{y:.4f}"+r"){\makebox(0,0){"+'\\'+size+' '+text+r"}}%")

def path(pts,stroke=True,width=1.15,fill=False,pattern=None,dash=()):
    c.saveState()
    if stroke:
        c.setLineWidth(width)
    if dash:
        c.setDash(dash)
    p=c.beginPath()
    p.moveTo(*pts[0])
    for q in pts[1:]:
        if len(q)==2: p.lineTo(*q)
        elif len(q)==6:p.curveTo(*q)
        else: raise ValueError(q)
    if fill or pattern:
        p.close()
    if pattern:
        hatch(c,p,*pattern)
    if stroke or fill:
        c.drawPath(p,stroke=stroke,fill=fill)
    c.restoreState()

def dot(point,r=1.7):
    c.circle(*point,r,stroke=0,fill=1)

def guide_line(a,b):
    path([a,b],width=.52,dash=(2,2))

def box(x,y,w,h):
    path([(x,y),(x+w,y),(x+w,y+h),(x,y+h),(x,y)],width=.85)

def line_arrow(a,b,double=False,scale=1):
    x,y=a
    X,Y=b
    r=((X-x)**2+(Y-y)**2)**.5
    dx,dy=(X-x)/r,(Y-y)/r
    path([a,b],width=.5)
    for pt,sgn in ([(a,-1),(b,1)] if double else [(b,1)]):
        L=3.8*scale*sgn
        t,u=pt
        path([(t,u),(t-L*dx-L*.32*dy,u-L*dy+L*.32*dx),
              (t-.72*L*dx,u-.72*L*dy),(t-L*dx+L*.32*dy,u-L*dy-L*.32*dx)],stroke=False,fill=True)

# Both constructions are shown at the same scale.
begin('solutions',127)
s=122
b=1/sqrt(2)
k=sqrt(1+pi/3-sqrt(3))
theta=pi/12
a=sin(theta)
ys=[a*i/160 for i in range(161)]
arc=[(s*(sqrt(1-y*y)-b)/k,s*y/k) for y in ys]
arc+= [(y,x) for x,y in arc[-2::-1]]
p=s*a/k
c.saveState()
c.translate(12,2.5)
for _ in (0,1):
    path([(0,0)]+arc,stroke=False,pattern=diagonal)
    path(arc,width=1.4)
    c.translate(s,s)
    c.rotate(180)
path([(p,p),(s-p,s-p)],width=1.5)
dot((p,p),1.55)
dot((s-p,s-p),1.55)
box(0,0,s,s)
c.restoreState()
c.saveState()
c.translate(W-12-2*s,2.5)
C=pi/6+sqrt(3)/4
side=[(s*(.5+C-sqrt(1-(min(i,320-i)/320)**2)),s*i/320) for i in range(321)]
p=side[160][0]
for _ in (0,1):
    path([(0,0)]+side+[(0,s)],stroke=False,pattern=diagonal)
    path(side,width=1.4)
    c.translate(2*s,s)
    c.rotate(180)
path([(p,s/2),(2*s-p,s/2)],width=1.5)
dot((p,s/2),1.55)
dot((2*s-p,s/2),1.55)
box(0,0,2*s,s)
c.restoreState()
end()

# Component types after the boundary vertices have been split.
begin('forest',61)
for i in range(4):
    ox,oy=3+i*111,2
    w,h=91,57
    c.saveState()
    c.translate(ox,oy)
    box(0,0,w,h)
    if i==0:
        for x in [w/4,w/2,3*w/4]:
            path([(x,0),(x,h)])
    elif i==1:
        p=(37,h/2)
        path([(68,0),(68,h)])
        path([(48,0),p,(48,h)])
        path([(0,h/2),p])
        dot(p)
    else:
        p,q=((32,h/2),(59,h/2)) if i==2 else ((w/2,h/2),)*2
        path([(21,0),p,(21,h)])
        path([(w-21,0),q,(w-21,h)])
        path([p,q],width=1.4)
        dot(p)
        dot(q)
    c.restoreState()
end()

# A quadrant of W, with the support directions apparent, and a general corner path.
begin('corner',131)
O=(73,65)
K=173
X=K*(1-b)
T=K*a
A=O[0]+T,O[1]+T
wq=[(K*(sqrt(1-y*y)-b),K*y) for y in ys]
wq += [(y,x) for x,y in wq[-2::-1]]
c.saveState()
c.translate(*O)
for i in range(4):
    path([(0,0)]+wq,stroke=False,pattern=reverse if i==0 else sparse)
    path(wq,width=1.4 if i==0 else .92)
    c.rotate(90)
c.restoreState()
line_arrow((O[0]-X-11,O[1]),(O[0]+X+18,O[1]))
line_arrow((O[0],3),(O[0],127))
guide_line(O,A)
dot(A,1.5)
tag(136,118,r'$(t,t)$')
tag(O[0]+X+14,O[1]-10,r'$1-b$','footnotesize')
tag(O[0]-19,44,r'$W$',clear=7)
tag(67,58,r'$0$','footnotesize',clear=4)
tag(150,65,r'$x$')
tag(82,126,r'$y$')
# Corner cut from wall to wall with a marked point.
beginpt=(352,14)
P=(305,83)
endpt=(218,100)
bound=[beginpt,(356,47,337,74,*P),(274,90,257,117,*endpt)]
path([(218,14)]+bound,stroke=False,pattern=diagonal)
path(bound,width=1.4)
line_arrow((218,14),(405,14))
line_arrow((218,14),(218,126))
guide_line((P[0],14),P)
guide_line((218,P[1]),P)
dot(P)
tag(256,50,r'$A$',clear=6)
tag(319,91,r'$P$')
tag(305,6.5,r'$x$')
tag(210,83,r'$y$')
tag(210,9,r'$0$','footnotesize')
tag(354,59,r'$\gamma_1$')
tag(256,116,r'$\gamma_2$')
end()

# The five wall counts. The first panel has one leaf per side.
begin('walls',64)
for i in range(5):
    x0=1+87.5*i
    c.saveState()
    c.translate(x0,19)
    box(0,0,78,42)
    if i==0:
        p,q=(24,16),(54,26)
        leaves=[(30,0),(0,21),(48,42),(78,21)]
    if i==1:
        p,q=(19,21),(49,21)
        leaves=[(10,0),(10,42),(78,34),(78,8)]
    if i==2:
        p,q=(24,25),(53,18)
        leaves=[(9,42),(34,42),(62,42),(50,0)]
    if i==3:
        p,q=(22,14),(47,25)
        leaves=[(20,0),(13,42),(46,42),(78,17)]
    if i==4:
        p,q=(21,18),(57,24)
        leaves=[(14,0),(13,42),(62,42),(65,0)]
    path([leaves[0],p,leaves[1]])
    path([leaves[2],q,leaves[3]])
    path([p,q],width=1.4)
    dot(p,1.3)
    dot(q,1.3)
    c.restoreState()
    tag(x0+39,8,["$(1,1,1,1)$","$(1,1,2,0)$","$(3,1,0,0)$",
                 "$(2,1,1,0)$","$(2,2,0,0)$"][i],'footnotesize')
end()

# One wall of length one is split. The dotted lines mark u, v, w.
begin('mixed',133,292)
P=(97,47)
Q=(172,78)
a0,b0,c0,d0=(83,5),(59,128),(169,128),(269,53)
path([(23,5),a0,P,b0,(23,128)],stroke=False,pattern=diagonal)
path([(269,128),c0,Q,d0],stroke=False,pattern=diagonal)
box(23,5,246,123)
path([a0,P,b0])
path([c0,Q,d0])
path([P,Q],width=1.4)
guide_line((P[0],128),P)
guide_line((192,78),Q)
guide_line((192,128),(192,78))
guide_line((192,78),(269,78))
for p0,p1 in [((97,125),(97,50)),((192,125),(192,81)),((175,78),(267,78))]:
    line_arrow(p0,p1,True)
dot(P)
dot(Q)
for x,y,txt in [(53,60,"A"),(134,98,"B"),(232,105,"C"),(157,31,"D"),
                (105,39,"P"),(163,85,"Q"),(105,88,"u"),(200,103,"v"),(221,86,"w")]:
    tag(x,y,'$'+txt+'$',clear=6 if txt in ('A','C','v','w') else 0)
end()

# The last case, showing chord, displacement and signed area.
begin('ends',145,292)
P=(88,60)
Q=(208,91)
a0,b0,c0,d0=(78,18),(56,141),(226,141),(238,18)
path([(23,18),a0,P,b0,(23,141)],stroke=False,pattern=diagonal)
path([(269,18),d0,Q,c0,(269,141)],stroke=False,pattern=diagonal)
box(23,18,246,123)
path([a0,P,b0])
path([c0,Q,d0])
conn=[P,(111,90,164,100,*Q)]
path(conn,stroke=False,pattern=reverse)
path(conn,width=1.5)
path([P,Q],width=.65,dash=(3,2))
for X,Y in [P,Q]:
    guide_line((X,6),(X,18))
    line_arrow((X,20),(X,Y-2.5),True)
    dot((X,Y))
line_arrow((88,7),(208,7),True)
tag(148,9,r'$d$')
# Leave the label in a gap in the dimension line.
c.saveState()
c.setStrokeGray(1)
path([(141,7),(155,7)],width=5)
c.restoreState()
for x,y,txt in [(44,76,"E_1"),(143,120,"T"),(248,76,"E_2"),(146,41,"B"),
                 (77,66,"P"),(198,102,"Q"),(100,38,"h_1"),(196,53,"h_2"),
                 (139,82,"S"),(157,71,"r")]:
    tag(x,y,'$'+txt+'$',clear=7 if txt in ('E_1','E_2','P','Q','S') else 0)
end()
