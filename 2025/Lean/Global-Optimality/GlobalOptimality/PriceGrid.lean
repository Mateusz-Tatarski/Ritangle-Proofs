import GlobalOptimality.CellDeductions
import GlobalOptimality.CellCover
import GlobalOptimality.MixedFee

/-! # Exact tests for a price on a rectangle of radii

A row covers an interval of squared middle radii in units of 1/262144.
The columns within it cover the large radius from 75 up to the stated
upper endpoint. Their constants are rational, including the outward
rounding of the ratio and density bounds.
-/

namespace GlobalOptimality.Prices
open Cells Mixed
noncomputable section

structure Band where
  k : ℕ
  S : ℕ
  upper : ℕ

structure Terms where
  lo : ℕ
  hi : ℕ
  p : ℕ
  W : ℚ

def Terms.low (q : Terms) : ℚ := q.lo/262144
def Terms.high (q : Terms) : ℚ := q.hi/262144
def Terms.mu (q : Terms) : ℚ := q.p/3000000

structure Column where
  L : ℕ
  U : ℕ
  γ : ℚ
  g : ℚ
  a : ℚ
  d : Fee

namespace Column
variable (v : Column)

def gammaOK : Bool :=
  decide (0.54 ≤ v.γ ∨ v.U ≤ 345 ∧
    (200 ≤ v.L ∧ 0.372 ≤ v.γ ∨ 300 ≤ v.L ∧ 0.285 ≤ v.γ ∨
     330 ≤ v.L ∧ 0.272 ≤ v.γ ∨ 340 ≤ v.L ∧ 0.253 ≤ v.γ))

def clear (b : Band) : Bool :=
  let s := (b.S:ℚ)/1000
  decide (0 ≤ v.g ∧ v.g ≤ s ∧ (v.L+v.g)^2+(s+0.708)^2 ≤ (v.L+s)^2)

def geometry (q : Terms) : Bool :=
  let i := v.d.domain.i
  let j := v.d.domain.j
  let m := v.d.scale.base
  decide (0 < v.L ∧ v.L < v.U ∧ 0 < v.a ∧ v.a^2 ≤ q.low ∧
    (i ≤ 8 ∨ i^2*q.high ≤ (v.L:ℚ)^2) ∧
    0 < j ∧ (v.U:ℚ) ≤ j*v.a ∧ v.d.t^2*q.high ≤ v.g^2 ∧
    3*m^2+v.d.u^2 ≤ 2*i*(m-v.d.u) ∧ q.W = v.d.W)

def alpha : ℚ := v.d.cost*1.73205/(1+v.d.u/v.d.domain.i)^2
def coeff (q : Terms) : ℚ := v.γ/3.141592-2*v.d.c*q.mu*v.a
def slope (q : Terms) : ℚ :=
  1-q.mu+v.coeff q/v.U-4/(3.141593*(v.U:ℚ)^2)
def base : ℚ := 0.9069*((v.U:ℚ)/(v.U+v.g))^2
def reduced : ℚ := 0.9069*((v.U:ℚ)/(v.U+v.d.u*v.a))^2

def endpoints (b : Band) (q : Terms) : Bool :=
  let h := (b.k:ℚ)/322.23+q.mu
  decide (0 ≤ v.γ ∧ v.coeff q ≤ 0 ∧ 0 < v.reduced ∧ h < 1 ∧
    h+v.slope q*v.reduced < 1 ∧
    h+v.slope q*v.base-q.mu*v.alpha*(v.base/v.reduced-1) < 1)

def check (b : Band) (q : Terms) : Bool :=
  v.gammaOK && v.clear b && v.geometry q && v.endpoints b q && v.d.certified

end Column

inductive Basis
  | disc (r : MeshWords.Raster) (n : ℕ)
  | refined (w : Line)
  | ratio (t : ℕ)

namespace Basis

def check (b : Band) (q : Terms) : Basis → Bool
  | .disc r n =>
    decide (q.hi*r.m*r.m ≤ 262144*(r.q+1) ∧ (n:ℚ) ≤ b.k+q.mu*3.464101*q.low) &&
      meshOK r n
  | .refined w =>
    let j := w.j
    let E := j.T.global (j.g/6) j.N
    decide (w.lo*64 ≤ q.lo ∧ q.hi ≤ w.hi*64 ∧ j.k = b.k*3000000 ∧ j.p = q.p ∧
      (j.g:ℚ)*j.N+3*E ≤ 3000000*q.mu*q.low*q.W+j.k+6000000)
  | .ratio t =>
    decide ((b.k,t) ∈ [(4,321384),(5,320128),(6,319499),(7,318871),(9,317929)] ∧
      9.375^2 ≤ q.low ∧ 3.179 ≤ (t:ℚ)/100000 ∧ (t:ℚ)/100000 ≤ q.mu*3.464101)

def suitable : Basis → Column → Bool
  | .refined _, v => match v.d.scale with | .weighted => true | .wide => false
  | _, _ => true

def evidence (b : Band) : Basis → Prop
  | .refined w => w.qualified b.S
  | _ => True

end Basis

structure Row where
  q : Terms
  source : Basis
  columns : List Column

def Row.check (b : Band) (r : Row) : Bool :=
  decide (0 < r.q.p ∧ 3.464102 ≤ r.q.W) &&
    r.source.check b r.q &&
    spans (r.columns.map fun v => (v.L,v.U)) 75 b.upper &&
    r.columns.all (fun v => r.source.suitable v && v.check b r.q)

def Row.verified (b : Band) (r : Row) : Prop :=
  r.source.evidence b ∧ r.check b = true

def Complete (b : Band) (lo hi : ℕ) : Prop :=
  ∃ rows : List Row, spans (rows.map fun r => (r.q.lo,r.q.hi)) lo hi = true ∧
    ∀ r ∈ rows, r.verified b

end
end GlobalOptimality.Prices
