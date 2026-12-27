"""Replay the finite lower bounds, the 40-site mean and the restricted search."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
import json
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess

from clearance_capacity import threshold_numerators

DENSITY=F(3464101,10**6)
BASE=Path(__file__).resolve().parent


def atan_bounds(inverse,terms=60):
    partial=sum(F((-1)**k,(2*k+1)*inverse**(2*k+1)) for k in range(terms))
    other=partial+F((-1)**terms,(2*terms+1)*inverse**(2*terms+1))
    return min(partial,other),max(partial,other)


def finite_bounds():
    pi_low=16*atan_bounds(5)[0]-4*atan_bounds(239)[1]
    precision=10**35
    s=F(isqrt(34*precision**2)+1,2*precision)
    h=F(isqrt(2*precision**2)+1,2*precision)
    samples=[(10**15,'322.23305658023924','322.2330565802643'),
             (10**20,'322.23305658028329088','322.23305658028329113')]
    for m,fixed_target,average_target in samples:
        n=isqrt(3*m*m)+1
        assert (n-1)**2<3*m*m<n*n
        r,area=30*m,1800*m*n
        fixed_coef=F(29,30)*(r+s+F(17,5))**2-(r-h)**2
        avg_coef=F(-r*r,30)+F(29,30)*(2*r*s+s*s)
        assert fixed_coef<0 and avg_coef<0
        fixed=2+F(area,30)+pi_low*fixed_coef
        avg=1+F(area,30)+pi_low*avg_coef
        assert 0<fixed and 0<avg
        assert area/fixed>F(fixed_target) and area/avg>F(average_target)
        print(f'm = {m}, n = {n}: fixed P > {fixed_target}; some phase P > {average_target}')


def binary_cover():
    def footprint(cx,cy,q):
        return {((x-10*(y//6))%20,y%6)
                for x in range(-15,17) for y in range(-8,10)
                if (2*x-cx)**2+(2*y-cy)**2<=q}
    principal=footprint(1,1,136)
    left,right=footprint(-13,1,2),footprint(15,1,2)
    assert list(map(len,(principal,left,right)))==[112,4,4]
    assert left|right=={(x,y) for x in [7,8,13,14] for y in [0,1]}
    assert len(principal|left|right)==120
    assert F(21,2)**2>68  # sqrt(45) > sqrt(34) + 1/sqrt(2)
    print('The two-radius cell covers all 120 classes with 3 discs. P = 40.')


def half_radius_witness(path):
    witness=json.loads(Path(path).read_text(encoding='utf-8'))
    assert witness['periods']==[[60,0],[30,60]] and witness['radius']==26
    scale=witness['scale']
    assert scale==2000
    principal=witness['principal']
    repairs=witness['repairs']
    assert len(principal)==29 and len(repairs)==310
    discs=[((0,0),(26*scale)**2)]
    discs.extend((p,34*scale**2//4) for p in principal)
    cutoff=len(discs)
    discs.extend((p,scale**2//4) for p in repairs)
    assert all(0<=v<60*scale for p,_ in discs for v in p)
    # A closest image has vertical shift -1, 0 or 1 in this reduced rectangle.
    def distance(p,q):
        dx,dy=p[0]-q[0],p[1]-q[1]
        return min(((dx-layer*30*scale+30*scale)%(60*scale)-30*scale)**2+
                   (dy-layer*60*scale)**2 for layer in (-1,0,1))
    assert 2*26<60  # A disc misses its own non-trivial translates.
    for i,(p,a) in enumerate(discs):
        for q,b in discs[:i]:
            gap=distance(p,q)-a-b
            assert gap>=0 and gap*gap>=4*a*b
    remaining=0
    for x,y in product(range(60),repeat=2):
        z=(scale*x,scale*y)
        if any(distance(z,p)<=r2 for p,r2 in discs[:cutoff]):continue
        remaining+=1
        assert any(distance(z,p)<=r2 for p,r2 in discs[cutoff:])
    assert remaining==589 and F(3600,len(discs))==F(180,17)
    print('Half-radius witness: 310 repairs cover 589 residual sites; all 340 discs fit, P = 180/17.')


def literal_cell(m,phase_x=0,phase_y=0):
    n=isqrt(3*m*m)+1
    r,h=30*m,30*n
    def wrap(x,y):
        return (x-(y//h)*r)%(2*r),y%h
    large=set()
    for y in range(-r,r+1):
        span=isqrt(r*r-y*y)
        large.update(wrap(x+phase_x,y+phase_y) for x in range(-span,span+1))
    covered=set(large)
    kept=0
    cut=4*r*r+34+isqrt(544*r*r)
    for j in range(h//5):
        for i in range(r//3):
            x,y=(3*j+6*i)%(2*r),5*j
            for layer in (0,1):
                dx=(2*x+1-2*layer*r-2*phase_x+2*r)%(4*r)-2*r
                if dx*dx+(2*y+1-2*layer*h-2*phase_y)**2<=cut:break
            else:
                kept+=1
                covered.update(wrap(x+a,y+b) for a,b in product(range(-2,4),repeat=2)
                               if (2*a-1)**2+(2*b-1)**2<=34)
    return kept,2*r*h-len(covered),len(large)


def check_counts(executable):
    expected={(72566,0,0):F(608045027200,1888335827),
              (10**6,0,0):F(129903825000000,403157845561),
              (10**6,3,0):F(1039230600000000,3225262715989),
              (4*10**6,0,0):F(12470767200000000,38701629457027)}
    small=[(m,0,0) for m in (1,2,3,5,7,10)]+[(1,3,0),(2,0,4),(5,2,3)]
    for case in [*small,*expected]:
        m,x,y=case
        output=subprocess.check_output([str(executable),str(m),str(x),str(y)],text=True)
        area,discs,kept,repairs,large,removed,edges=map(int,output.split())
        if case in expected:
            exact=F(area,discs)
            assert exact==expected[case]
            with localcontext() as ctx:
                ctx.prec=32
                print(f'm = {m}, shift {(x,y)}: A = {area}, D = {discs}, P = {exact} = {Decimal(area)/Decimal(discs)}...')
            print(f'  kept {kept}, repairs {repairs}, large-disc sites {large}, removed {removed}, cut edges {edges}')
        else:
            assert (kept,repairs,large)==literal_cell(m,x,y)
    print('Nine direct small-cell checks agree with the interval calculation.')


def reduced_bases(area):
    for a in range(1,isqrt(2*area)+1):
        for b in range(a+1):
            u=a*a+b*b
            if 3*u*u>4*area*area:continue
            for c in range(-area//a-a,area//a+a+1):
                if (area+b*c)%a:continue
                d=(area+b*c)//a
                if c*c+d*d>=u and 2*abs(a*c+b*d)<=u:yield a,b,c,d


def radius_cases(k,thresholds):
    assert DENSITY**2<12 and 15*F(22,7)*(1+F(708,50000))**2<14*DENSITY
    upper=max(F(15*(n-2),14) for n,q in enumerate(thresholds)
              if n>30 and DENSITY*q<F(15*(n-2),14))
    cases=[]
    for area in range(30*k+1,int(k*upper)+1):
        needed=(14*area+30*k)//15+1
        lo=thresholds[(needed+k-1)//k]
        if k*DENSITY*lo>area:continue
        for a,b,c,d in reduced_bases(area):
            u,v=a*a+b*b,c*c+d*d
            w=u+v-2*abs(a*c+b*d)
            hi=min(F(u,4),F(u*v*w,16*area*area),area/(k*DENSITY))
            if lo<=hi:
                cases.append((area,a,b,c,d,int(4096*lo),-(int((-4096*hi).__floor__())),needed))
    return cases


def check_motifs(executable):
    thresholds=[F(0)]+[F(x,4096) for x in threshold_numerators(50,64)]
    expected={2:[20,4,1,0],3:[16173,13311,3799,1318,501,125,8,1,0]}
    for k in (2,3):
        cases=radius_cases(k,thresholds)
        counts=[len(cases)]
        stages=[('packing',g) for g in (8,16,32,64)] if k==3 else []
        stages.extend(('coverage',g) for g in ((4,8,16) if k==2 else (4,8,16,32)))
        for mode,grid in stages:
            data=''.join(' '.join(map(str,c))+'\n' for c in cases)
            run=subprocess.run([str(executable),mode,str(grid),str(k)],input=data,
                               capture_output=True,text=True,check=True)
            cases=[tuple(map(int,line.split())) for line in run.stdout.splitlines()]
            counts.append(len(cases))
        print(f'{k} principal orbits, surviving cases: {counts}',flush=True)
        assert counts==expected[k] and not cases


def main(source_dir=BASE):
    finite_bounds()
    binary_cover()
    half_radius_witness(Path(source_dir)/'lower_half_radius_witness.json')
    compiler=shutil.which('g++') or shutil.which('c++') or shutil.which('clang++')
    if not compiler:raise RuntimeError('A C++20 compiler is required for the geometric enumeration.')
    with TemporaryDirectory() as folder:
        for stem,check in [('count_lower_cell',check_counts),('lower_motif_boxes',check_motifs)]:
            exe=Path(folder)/(stem+('.exe' if os.name=='nt' else ''))
            subprocess.run([compiler,'-std=c++20','-O3',str(Path(source_dir)/(stem+'.cpp')),
                            '-o',str(exe)],check=True)
            check(exe)


if __name__=='__main__':
    main()
