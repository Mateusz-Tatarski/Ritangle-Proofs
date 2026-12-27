import GlobalOptimality.CellInside

/-! # Necessary conditions for a two-site repair

Use the midpoint as origin and put the horizontal axis along the pair.
The possible displacement parallel to the pair shrinks as the square of
the perpendicular displacement. Combining this with separation gives a
quadratic condition at each vertex.
-/
namespace GlobalOptimality.Cells
noncomputable section
set_option maxHeartbeats 800000

def hop (z : Lattice) (v h : Bool) : Lattice :=
  let d : ℤ := if h then 1 else -1
  if v then (z.1,z.2+d) else (z.1+d,z.2)

def Adj (z u : Lattice) := ∃ v h, hop z v h = u

def sqdist (A B : Pt) := (A.1-B.1)^2+(A.2-B.2)^2
def point (z : Lattice) : Pt := (z.1,z.2)

def directed (A : Pt) (v : Bool) := if v then A.swap else A

def relative (z : Lattice) (v h : Bool) (A : Pt) : Pt :=
  let u := directed A v
  let p := directed (point z) v
  (u.1-p.1-sign h/2,u.2-p.2)

theorem relative.dist (z : Lattice) (v h : Bool) (A B : Pt) :
    sqdist (relative z v h A) (relative z v h B) = sqdist A B := by
  cases v <;> simp [relative,directed,sqdist]; ring

structure Pair (s : ℝ) (U : Pt) : Prop where
  pos : 0 ≤ s
  small : s^2 < 1/2
  left : (U.1+1/2)^2+U.2^2 ≤ s^2
  right : (U.1-1/2)^2+U.2^2 ≤ s^2

theorem relative.pair {z : Lattice} {v h : Bool} {s : ℝ} {U : Pt}
    (hs : 0 ≤ s) (ht : s^2 < 1/2) (hl : sqdist U (point z) ≤ s^2)
    (hr : sqdist U (point (hop z v h)) ≤ s^2) : Pair s (relative z v h U) := by
  refine ⟨hs,ht,?_,?_⟩ <;>
    cases v <;> cases h <;>
    simp [sqdist,relative,hop,directed,point,sign] at * <;> linarith only [hl,hr]

namespace Pair
variable {s : ℝ} {U : Pt} (h : Pair s U)
include h

theorem lens : (|U.1|+1/2)^2+U.2^2 ≤ s^2 := by
  rcases le_total 0 U.1 with hu | hu
  · rw [abs_of_nonneg hu]; exact h.left
  rw [abs_of_nonpos hu]
  linarith only [h.right]

theorem transverse : |U.2| ≤ 1/2 := by
  have hh : U.2^2 ≤ 1/4 := by
    nlinarith only [h.lens,h.small,abs_nonneg U.1,sq_nonneg |U.1|]
  nlinarith only [hh,sq_abs U.2,abs_nonneg U.2]

theorem longitudinal : |U.1| ≤ 1/4 - U.2^2 := by
  linarith only [h.lens,h.small,sq_nonneg |U.1|]

theorem slope : 1/2 + |U.1| + 7/10*U.2^2 ≤ s := by
  have ha : |U.1|+1/2 ≤ s := by
    nlinarith only [h.lens,h.pos,sq_nonneg U.2,abs_nonneg U.1]
  have hb : s ≤ 5/7 := by nlinarith only [h.small]
  have hc := mul_le_mul_of_nonneg_right (show s+(|U.1|+1/2) ≤ 10/7 by linarith only [ha,hb])
    (sub_nonneg.mpr ha)
  linarith only [hc,h.lens]

theorem necessary {r R a b X Y V : ℝ} (hr : 0 ≤ R) (hR : R ≤ r) (hx : |a| ≤ X)
    (hy : |b| ≤ Y) (hv : -(b*U.2) ≤ V*|U.2|) (hd : (r+s)^2 ≤ (a-U.1)^2+(b-U.2)^2) :
    let D := max 0 (2*X-1-2*R)
    (14/10*R+D)*|U.2|^2-2*V*|U.2| + (R+r^2+1/4-X^2-Y^2-D/4) ≤ 0 := by
  let D := max 0 (2*X-1-2*R)
  have h₁ : a^2 ≤ X^2 := by nlinarith only [sq_abs a,mul_self_le_mul_self (abs_nonneg a) hx]
  have h₂ : b^2 ≤ Y^2 := by nlinarith only [sq_abs b,mul_self_le_mul_self (abs_nonneg b) hy]
  have h₃ : -(a*U.1) ≤ X*|U.1| := by
    apply le_trans (neg_le_abs _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h₄ := mul_le_mul_of_nonneg_left h.slope hr
  have h₅ := mul_le_mul_of_nonneg_right hR h.pos
  have h₆ := mul_le_mul_of_nonneg_right (show 2*X-1-2*R ≤ D from le_max_right _ _) (abs_nonneg U.1)
  have h₇ := mul_le_mul_of_nonneg_left h.longitudinal (show 0 ≤ D from le_max_left _ _)
  have h₈ := h.lens
  rw [add_sq,sq_abs] at h₈
  change (14/10*R+D)*|U.2|^2-2*V*|U.2| + (R+r^2+1/4-X^2-Y^2-D/4) ≤ 0
  rw [sq_abs]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,hv,hd]

end Pair

/-- Integer quadratic with the middle coefficient recorded as -2V. -/
structure Quad where
  A : ℤ
  V : ℤ
  B : ℤ

def Quad.atIndex (q : Quad) (d : ℕ) := q.A*d*d - 2*q.V*d + q.B

def Quad.test (q : Quad) (l u : ℕ) : Bool :=
  decide (0 < q.A) &&
  (decide (q.V ≤ q.A*l) && decide (0 < q.atIndex l) ||
   decide (q.A*u ≤ q.V) && decide (0 < q.atIndex u) ||
   decide (q.V*q.V < q.A*q.B))

def Quad.value (q : Quad) (d : ℝ) : ℝ := q.A*d^2 - 2*q.V*d + q.B

theorem Quad.test_sound {q : Quad} {l u : ℕ} {d : ℝ}
    (ht : q.test l u = true) (hl : l ≤ d) (hu : d ≤ u) : 0 < q.value d := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,atIndex] at ht
  have ha : (0:ℝ) < q.A := by exact_mod_cast ht.1
  unfold value
  rcases ht.2 with (⟨h,e⟩ | ⟨h,e⟩) | h
  · have hb : (q.V:ℝ) ≤ q.A*l := by exact_mod_cast h
    have hc : (0:ℝ) < q.A*l*l-2*q.V*l+q.B := by exact_mod_cast of_decide_eq_true e
    linarith only [hc,mul_nonneg ha.le (sq_nonneg (d-l)),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hl)]
  · have hb : (q.A:ℝ)*u ≤ q.V := by exact_mod_cast h
    have hc : (0:ℝ) < q.A*u*u-2*q.V*u+q.B := by exact_mod_cast of_decide_eq_true e
    linarith only [hc,mul_nonneg ha.le (sq_nonneg (d-u)),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu)]
  · have hb : (q.V:ℝ)*q.V < q.A*q.B := by exact_mod_cast h
    apply pos_of_mul_pos_right _ ha.le
    linarith only [hb,sq_nonneg ((q.A:ℝ)*d-q.V)]

end
end GlobalOptimality.Cells
