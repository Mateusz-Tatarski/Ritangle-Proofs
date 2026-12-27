"""Certified interval replay of the straight line and direction tests.

Run at the root of the verification package or in its Boundary_Chains
directory. A second option is to pass the path to that directory.
The fixed point intervals replace decimal arithmetic throughout these tests.
Only comparisons certified for the entire interval are accepted.
"""
from math import isqrt
from fractions import Fraction
from pathlib import Path
import sys
import os

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")
SCALE = 10**60

def interval(a,b):
    assert isinstance(a,int) and isinstance(b,int) and a<=b
    r=object.__new__(I)
    r.lo=a
    r.hi=b
    return r

def enclose(x):
    return x if isinstance(x,I) else I(x)

class I:
    __slots__=("lo","hi")
    def __new__(cls,x):
        if isinstance(x, I):
            return x
        if isinstance(x, int):
            return interval(x*SCALE,x*SCALE)
        assert isinstance(x, str), repr(x)
        a=Fraction(x)*SCALE
        assert a.denominator==1
        return interval(a.numerator,a.numerator)
    def __repr__(x):
        return f"[{x.lo}/{SCALE},{x.hi}/{SCALE}]"
    def __add__(x,y):
        y=enclose(y)
        return interval(x.lo+y.lo,x.hi+y.hi)
    __radd__=__add__
    def __neg__(x):
        return interval(-x.hi,-x.lo)
    def __sub__(x,y):
        y=enclose(y)
        return interval(x.lo-y.hi,x.hi-y.lo)
    def __rsub__(x,y):
        return enclose(y)-x
    def __mul__(x,y):
        if isinstance(y,int):
            return interval(x.lo*y,x.hi*y) if y>=0 else interval(x.hi*y,x.lo*y)
        y=enclose(y)
        p=(x.lo*y.lo,x.lo*y.hi,x.hi*y.lo,x.hi*y.hi)
        return interval(min(p)//SCALE,-(-max(p)//SCALE))
    __rmul__=__mul__
    def __truediv__(x,y):
        if isinstance(y,int) and y>0:
            return interval(x.lo//y,-(-x.hi//y))
        y=enclose(y)
        assert y.lo>0
        return interval((x.lo*SCALE)//(y.lo if x.lo<0 else y.hi),
                        -((-x.hi*SCALE)//(y.hi if x.hi<0 else y.lo)))
    def __rtruediv__(x,y):
        return enclose(y)/x
    def __pow__(x,n):
        assert n==2
        if x.lo<=0<=x.hi:
            return interval(0,-(-max(x.lo*x.lo,x.hi*x.hi)//SCALE))
        return x*x
    def __abs__(x):
        if x.lo>=0:
            return x
        if x.hi<=0:
            return -x
        return interval(0,max(-x.lo,x.hi))
    def sqrt(x):
        assert x.lo>=0
        a,b=isqrt(x.lo*SCALE),isqrt(x.hi*SCALE)
        return interval(a,b+(b*b<x.hi*SCALE))
    def __mod__(x,y):
        assert x.lo==x.hi and y==1
        v=x.lo%SCALE
        return interval(v,v)
    def __floor__(x):
        v=x.lo//SCALE
        assert x.hi//SCALE==v
        return v
    def __lt__(x,y):
        y=enclose(y)
        if x.hi<y.lo:
            return True
        assert x.lo>=y.hi,(x,y)
        return False
    def __le__(x,y):
        return not (enclose(y)<x)
    def __gt__(x,y):
        return enclose(y)<x
    def __ge__(x,y):
        return not (x<y)
    def __eq__(x,y):
        if not isinstance(y,(int,I)):
            return False
        y=enclose(y)
        if x.hi<y.lo or y.hi<x.lo:
            return False
        assert x.lo==x.hi==y.lo==y.hi,(x,y)
        return True
    def __hash__(x):
        assert x.lo==x.hi
        return hash(Fraction(x.lo,SCALE))
    def __bool__(x):
        return x!=0

# Each extremum is monotone in all entries. Overlapping enclosures
# are handled by taking the extremum of each set of endpoints.
def extreme(f,*args):
    if len(args)==1:
        args=tuple(args[0])
    if any(isinstance(x,I) for x in args):
        all_bounds=[enclose(x) for x in args]
        return interval(f(x.lo for x in all_bounds), f(x.hi for x in all_bounds))
    return f(args)

def run():
    if len(sys.argv)>2:
        raise SystemExit("usage: python exact_chords.py [path_to_Boundary_Chains]")
    target=Path(sys.argv[1] if len(sys.argv)==2 else '.').resolve()
    if not (target/'rows.py').is_file():
        target=target/'05_Mathematical_Optimisation'/'Boundary_Chains'
    for filename in ['rows.py','directions.py','inequalities.txt']:
        if not (target/filename).is_file():
            raise FileNotFoundError(target/filename)
    os.chdir(target)
    sys.path.insert(0,str(target))
    import rows, directions
    # Replace all decimal constructors and the constants initialized
    # at import time. The original witness data and logic are unchanged.
    rows.D=directions.D=I
    rows.eps=directions.eps=I("1e-14")
    rows.half=directions.half=I(".5")
    rows.a0=I("3.535")
    rows.w2=directions.w2=I(2).sqrt()
    rows.min=directions.min=lambda *a: extreme(min,*a)
    rows.max=directions.max=lambda *a: extreme(max,*a)
    print("Replaying the four-chord tests with integer intervals at scale 10^60",flush=True)
    directions.check()
    print("PASS all interval comparisons and floors are unambiguous")

if __name__=='__main__':
    run()

