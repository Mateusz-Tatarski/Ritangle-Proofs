"""Independent rational checks of the bounds in the article, Python >=3.9."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError('Assertions required')

def root(x, up=0):
    x = Q(x)
    M = 10**12
    return Q(isqrt((x.numerator*M*M)//x.denominator)+up,M)

def atan(b, n):
    return sum(Q((-1)**j, (2*j+1)*b**(2*j+1)) for j in range(n))

lo,hi=Q('3.14159265'),Q('3.14159266')
assert lo < 16*atan(5,8)-4*atan(239,9) < 16*atan(5,9)-4*atan(239,8) < hi
kmin, kmax = root(1+lo/3-root(3,1)),root(1+hi/3-root(3))
sqmin, sqmax=root(2)+kmin, root(2,1)+kmax
wmin,wmax=1+lo/3+root(3)/2,1+hi/3+root(3,1)/2
assert Q('1.97559')<sqmin<sqmax<Q('1.97560')
assert Q('2.91322')<wmin<wmax<Q('2.91323')
assert 3/root(2,1)+root(2)*kmin>Q('2.9152')>wmax
def T(x):
    c=Q(1,6)
    v=Q(x)
    for j in range(1,8):
        v-=c*x**(2*j+1)
        c*=Q((2*j-1)*(2*j+1),(2*j+2)*(2*j+3))
    assert c*root(2,1)/256<Q(1,200000)
    return v

def interval(x):
    if x*x<=Q(1,2):
        return T(x)-Q(1,200000),T(x)
    zl,zh=root(1-x*x),root(1-x*x,1)
    return lo/4+x*zl-T(zh),hi/4+x*zh-T(zl)+Q(1,200000)

data={Q(1,30):'0.03333',Q(3,40):'0.07493',Q(6,25):'0.23768',Q(5,16):'0.30734',
      Q(4,7):'0.53859',Q(3,5):'0.56175',Q(11,15):'0.66089',Q(21,25):'0.72653',Q(9,10):'0.75604'}
err=Q('0.00001')
for z,val in data.items():
    lower,upper=interval(z)
    print(z,val,float(lower),float(upper))
    assert Q(val)-err<lower<=upper<Q(val)+err

def low(x):return Q(data[x])-err
def high(x):return Q(data[x])+err
a,b = Q(3,5),Q(2,5)
assert low(Q(6,25))/a+low(a)+(low(Q(21,25))-high(a))/b > Q('1.369')
assert lo/4+(lo/4-high(a))/b > Q('1.344')
for w,v in [(Q(5,8),Q(1,3)), (Q(8,7),Q(3,4))]:
    B=Q(27,20)-a*w+2*low(w/2)+10*low(v/10)-w*v/2-(high(a+b*v)-low(a))/b
    xx,yy=1-(v/10)**2,1-(a+b*v)**2
    Dl,Dh=root(xx)-w/2-root(yy,1),root(xx,1)-w/2-root(yy)
    print(w,v,'bound',float(B),'derivative',float(Dl),float(Dh))
    assert B>Q('1.5705')
    assert -Q('.015')<Dl<Dh<Q('.015')
assert Q('1.5705')-2*Q('.015')**2>Q('1.57')
g,u,full=root(lo/2),root(lo),root(2*lo)
assert 1+g+u>2*sqmax and 5*u/4>sqmax
assert full+min(1+2*g,2+u)>2*wmax
assert 2+u+2*g>2*wmax
assert wmax-1 < Q(23,12) and Q(23,12)-g < Q(2,3)
assert min(u+Q(1,5), Q(3,2)+(lo/2-1)*Q(4,5),g+u/2, Q('1.93'))>Q(23,12)
assert wmax+Q(1,7)<full+1
assert wmax-min(2*g,1+u)<Q(5,12) and Q(7,4)<u
assert wmax-Q(3,2)-lo/4<Q(2,3) and wmax<g+u
assert Q(3,2)+lo/4+g-wmax>Q(5,8)
assert Q(3,2)+Q('.94')+g-wmax>Q(3,4)
L=Q(11,16)
assert (root(3,1)-lo/3)<L
C=lo/6+root(3)/4
assert C-L/36>Q('.93') and C-L/100>Q('.94')
assert wmax-u<Q(8,7) and 2*u-wmax>Q(5,8) and wmax-2 < Q(11,12)
assert 2*L/(Q(6,11)-L/2)<Q(64,9)
assert 2*L+L/2*Q(64,9) < 4 and Q(4,196)<Q(1,40)
assert (Q(8,7)+Q(4,21))/2==Q(2,3)
assert (Q(8,81))**2 < Q(3,10)**2*(1-Q(25,49))**3
assert Q(6,5)+2/root(3,1)-Q(3,5)-Q(1,6)-2*L>0
print('All rational checks passed.')
