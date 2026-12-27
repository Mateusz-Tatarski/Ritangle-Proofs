import GlobalOptimality.CellWeighted
import GlobalOptimality.PeakTax

/-! # Data for a complete interval of squared radii

Endpoints use a common denominator 4096. A line combines the mesh,
tariff, lower radius witness and the location of the fundamental box.
Search trees enter only through the two existence proofs. -/
namespace GlobalOptimality.Cells
open MeshWords
noncomputable section

def capacity (r : Raster) (n : ℕ) : Bool :=
  upper r.m r.table 0 (r.m-1) 0 (r.m-1) n

def meshOK (r : Raster) (n : ℕ) : Bool :=
  decide (0 < r.m ∧ r.b ≤ 16 ∧ r.q < r.m*r.b*(r.m*r.b)) && capacity r n

structure Line where
  lo : ℕ
  hi : ℕ
  start : ℕ
  R : ℕ
  j : Job

namespace Line

variable (w : Line)

def sites : Bool :=
  let r := w.j.mesh
  let m := r.m
  let a := 10404*m*m*w.lo
  let b := 40960000
  decide (0 < w.lo ∧ w.lo < w.hi ∧ w.hi ≤ 4096*225 ∧ m ≤ 512 ∧ m%2 = 0 ∧
    60*m ≤ w.start ∧ w.start ≤ 66*m ∧ 4096*w.R*w.R ≤ 100000000*w.lo ∧
    w.j.L = w.lo*m*m ∧ w.hi*m*m ≤ 4096*(r.q+1) ∧
    b*(r.q+2) ≤ a ∧ 8*r.q*b*b ≤ (a-b*(r.q+2))^2 ∧ 0 < w.j.p) &&
    w.j.T.rates.valid && (w.j.far || w.j.peak) && meshOK r w.j.N

def clears (W : ℕ) : Bool :=
  let j := w.j
  let E := j.T.global (j.g/6) j.N
  decide (409600*(j.g*j.N+3*E) ≤ j.p*W*w.lo+409600*(j.k+6000000))

def rate : ℕ := if w.hi ≤ 4096*11 then 380 else if w.hi ≤ 4096*35 then 373 else 360

def two : Bool :=
  decide (w.j.k = 6000000 ∧ 1600000 ≤ w.j.g ∧ w.j.g ≤ 3000000 ∧ w.j.p+200018 = w.j.g) &&
  w.clears w.rate && w.sites

def Tested (R : Bool → Reward) :=
  ∀ p : Bool, ∃ tr : Tree, tr.check w.j p (R p) (root w.j w.start) = true

def Verified := w.two = true ∧ w.Tested (fun p => weighted w.j p w.R)

def applies (x : ℝ) : Prop := w.lo ≤ 4096*x ∧ 4096*x < w.hi

end Line
end
end GlobalOptimality.Cells
