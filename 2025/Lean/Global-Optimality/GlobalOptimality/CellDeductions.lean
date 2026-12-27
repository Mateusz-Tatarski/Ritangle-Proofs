import GlobalOptimality.CellTrapTests

/-! # Certificates for the remaining interior estimates

An entry can exhibit an impossible missed site or the unused capacity
at one or two different compulsory owners. For each owner the four
possible unit squares containing its assigned site are checked.
-/
namespace GlobalOptimality.Cells
noncomputable section

def offset (x : ℤ) (u : Bool) : ℤ := x+(if u then 1 else -1)
def along (z : Lattice) (u : Bool) : Lattice := (offset z.1 u,z.2)
def above (z : Lattice) (v : Bool) : Lattice := (z.1,offset z.2 v)
def diagonal (z : Lattice) (u v : Bool) : Lattice := (offset z.1 u,offset z.2 v)
def middle (m : ℕ) (z : Lattice) (u v : Bool) :=
  (midIndex m z.1 u,midIndex m z.2 v)

def cornerCheck (N D M : ℤ) (m L R : ℕ) : Bool :=
  let V := 40960000000*D-N*(10000000*L+20480000000*m*m)
  let H := 4096*N*R*m*m
  decide (V < 1414*H ∧ V+16998400000*m*max 0 (2*M-N*m) < 2000*H)

def squares (a b c : Rect) (x y z m L R : ℕ) : Bool :=
  let D : ℤ := x*a.squared+y*b.squared+z*c.squared
  let G := ((a.times x).plus (b.times y)).plus (c.times z)
  cornerCheck (x+y+z:ℤ) D G.top m L R

def Frame.corners (s : Frame) (m L R : ℕ) (z : Lattice) (u v : Bool) (w : ℕ) : Bool :=
  let o := middle m z u v
  squares (s.a.relativeTo o) (s.b.relativeTo o) (s.c.relativeTo o)
    (w%16) ((w >>> 4)%16) ((w >>> 8)%16) m L R

def count3 (a b c : Bool) := a.toNat + b.toNat + c.toNat

def Frame.neighbors (s : Frame) (r : MeshWords.Raster) (z : Lattice) (u v : Bool) : ℕ :=
  count3 (s.granted r (along z u)) (s.granted r (above z v)) (s.granted r (diagonal z u v))

def quadrant (u v : Bool) := (if u then 0 else 24)+(if v then 0 else 12)

def vacant (j : Job) (s : Frame) (R : ℕ) (z : Lattice) (d w : ℕ) : Bool :=
  four fun u v =>
    decide (d ≤ s.neighbors j.mesh z u v) ||
    (d == 1 && s.corners j.mesh.m j.L R z u v (w >>> quadrant u v))

def ticket (j : Job) (s : Frame) (p : Bool) (R w : ℕ) :=
  let d := (w >>> 16)%4
  if s.missed j.mesh p w && vacant j s R (decode w) d (w >>> 18) then d else 0

def separate (a b : Lattice) :=
  decide (2 ≤ (a.1-b.1).natAbs ∨ 2 ≤ (a.2-b.2).natAbs)

def waste (j : Job) (s : Frame) (p : Bool) (R w : ℕ) : ℕ :=
  let u := w >>> 66
  ticket j s p R w + (if separate (decode w) (decode u) then ticket j s p R u else 0)

def forced (j : Job) (t : State) (p : Bool) (R S w : ℕ) : Bool :=
  let tag := w%8
  let k := w >>> 3
  t.s.missed j.mesh p k && (if tag == 4 then
    shortTest j.mesh.m t.M R S && t.s.enclosed j.mesh.m R S (centre (k >>> 16))
    else obstruct j t.s R S tag (decode k))

def rebate (j : Job) (p : Bool) (R S : ℕ) (t : State) (v : ℕ) : ℕ :=
  if v == 0 then 0 else
  if v%8 == 5 then
    if j.k == 12000000 && shortTest j.mesh.m t.M R S then 6000000*waste j t.s p R (v >>> 3) else 0
  else if forced j t p R S v then 3000000000 else 0

def priced (j : Job) (p : Bool) (R S : ℕ) : Reward :=
  fun t w => j.g * shared j.mesh t.s w + rebate j p R S t (tail w)

def Line.qualified (w : Line) (S : ℕ) : Prop :=
  w.ready = true ∧ w.j.g = 3000000 ∧ w.Tested (fun p => priced w.j p w.R S)

end
end GlobalOptimality.Cells
