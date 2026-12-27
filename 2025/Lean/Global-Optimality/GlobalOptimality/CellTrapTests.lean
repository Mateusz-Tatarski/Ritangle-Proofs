import GlobalOptimality.CellRectangle
import GlobalOptimality.CellLine

/-! # Arithmetic tests for compulsory sites -/
namespace GlobalOptimality.Cells
noncomputable section

def Line.proxy (w : Line) : Line :=
  {w with j := {w.j with p := 2709982, g := 2910000, k := 6000000}}

def Line.ready (w : Line) : Bool :=
  w.sites || (decide (w.j.N ≤ 37 ∧ w.j.g = 3000000 ∧ w.j.k = 12000000 ∧
    2645000 ≤ w.j.p) && w.proxy.sites)

def shortTest (m M R S : ℕ) := decide (10000000*M < 8192*R*S*m*m)

def Rect.close (u : Rect) (m R S : ℕ) : Bool :=
  decide (100000000*u.squared < (m:ℤ)^2*(R+10*(S:ℤ))^2)

def Frame.enclosed (t : Frame) (m R S : ℕ) (o : Lattice) :=
  (t.a.relativeTo o).close m R S && (t.b.relativeTo o).close m R S &&
  (t.c.relativeTo o).close m R S

def separatedTest (a b : Box) (m L R S : ℕ) (z : Lattice) : Bool :=
  let x := a.relativeTo (pin m z)
  let y := b.relativeTo (pin m z)
  let u : ℤ := 20000000*L+16384*R*S*m*m-40960000000*(x.squared+y.squared)
  decide (0 < u ∧ (81920000*(S:ℤ)*m)^2*(x.plus y).squared < u^2)

def obstruct (j : Job) (s : Frame) (R S tag : ℕ) (z : Lattice) :=
  let test := fun a b => separatedTest a b j.mesh.m j.L R S z
  if tag == 1 then test s.a s.b else if tag == 2 then test s.b s.c else test s.c s.a

def centre (w : ℕ) : Lattice := ((w%131072:ℕ),((w >>> 17)%131072:ℕ))

end
end GlobalOptimality.Cells
