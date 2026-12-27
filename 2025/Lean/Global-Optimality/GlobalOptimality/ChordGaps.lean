import GlobalOptimality.ChordFrame

/-! # Projected distances on an arc

Bound an angular distance by the chord of the radial projections and
its cubic correction. The difference between the two site heights
enters quadratically in the formula for the chord.
-/

namespace GlobalOptimality.FourIndices.Arc
open FourDirections
noncomputable section
set_option maxHeartbeats 800000

structure Gap where
  lo : ℚ
  up : ℚ

def Gap.hi (g : Gap) (f : Frame) : ℚ :=
  g.up * (1+g.up^2/(22*f.L^2))

def minDiff (p q : Site) : ℚ := max 0 (max (p.lo-q.hi) (q.lo-p.hi))
def maxDiff (p q : Site) : ℚ := max (p.hi-q.lo) (q.hi-p.lo)
def denLow (p q : Site) (f : Frame) : ℚ := (1+p.lo/f.U)*(1+q.lo/f.U)
def denHigh (p q : Site) (f : Frame) : ℚ := (1+p.hi/f.L)*(1+q.hi/f.L)

def Gap.valid (g : Gap) (f : Frame) (p q : Site) : Bool := decide (
    0 ≤ detFloor p q f ∧ 0 ≤ g.up ∧ g.up ≤ 25 ∧
    g.lo^2 * denHigh p q f ≤ distanceSq p q f - maxDiff p q ^ 2 ∧
    distanceSq p q f - minDiff p q ^ 2 ≤ g.up^2 * denLow p q f)

variable {R s : ℝ} {I : Indices R s} {f : Frame} {p q : Site} {neg : Bool}
variable {u v : ℂ} {g : Gap}

theorem Enclosure.diff (hu : Enclosure p R u) (hv : Enclosure q R v) :
    (minDiff p q:ℝ)^2 ≤ (‖u‖-‖v‖)^2 ∧ (‖u‖-‖v‖)^2 ≤ (maxDiff p q:ℝ)^2 := by
  rw [← sq_abs (‖u‖-‖v‖)]
  unfold minDiff maxDiff
  push_cast
  constructor
  · apply pow_le_pow_left₀ (le_max_left _ _) _ 2
    exact max_le (abs_nonneg _) (max_le
      ((show (p.lo:ℝ)-q.hi ≤ ‖u‖-‖v‖ by linarith [hu.lower,hv.upper]).trans (le_abs_self _))
      ((show (q.lo:ℝ)-p.hi ≤ -(‖u‖-‖v‖) by linarith [hu.upper,hv.lower]).trans (neg_le_abs _)))
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  rw [abs_eq_max_neg]
  exact max_le_max (by linarith [hu.upper,hv.lower]) (by linarith [hu.lower,hv.upper])

theorem Enclosure.ratios (h : Fits f I) (hf : f.valid = true) (hp : p.valid f neg = true)
    (hu : Enclosure p R u) :
    1+(p.lo:ℝ)/f.U ≤ ‖u‖/R ∧ ‖u‖/R ≤ 1+(p.hi:ℝ)/f.L := by
  obtain ⟨_,hL⟩ := of_decide_eq_true hf
  obtain ⟨hl,hh,_⟩ := of_decide_eq_true hp
  have hL' : (0:ℝ) < f.L := by exact_mod_cast hL
  have hR := hL'.trans_le h.radius.1
  have hl' : (0:ℝ) ≤ p.lo := by exact_mod_cast hl
  have hh' : (0:ℝ) ≤ p.hi := by exact_mod_cast hh
  constructor
  · have ha := div_le_div_of_nonneg_left hl' hR h.radius.2
    refine (add_le_add_right ha 1).trans ?_
    rw [le_div_iff₀ hR,add_mul,one_mul,div_mul_cancel₀ _ hR.ne']
    exact hu.lower
  have ha := div_le_div_of_nonneg_left hh' hL' h.radius.1
  refine le_trans ?_ (add_le_add_right ha 1)
  rw [div_le_iff₀ hR,add_mul,one_mul,div_mul_cancel₀ _ hR.ne']
  exact hu.upper

theorem Gap.sound (h : Fits f I) (hf : f.valid = true) (hp : p.valid f neg = true)
    (hq : q.valid f neg = true) (hg : g.valid f p q = true)
    (hu : Enclosure p R u) (hv : Enclosure q R v)
    (hd : dist u v ^ 2 = (distanceSq p q f:ℝ)) :
    let d := dist (radialProjection R u) (radialProjection R v)
    d ≤ 25 ∧ (g.lo:ℝ) ≤ d ∧ d*(1+d^2/(22*R^2)) ≤ (g.hi f:ℝ) := by
  intro d
  obtain ⟨_,hl,hupp,gl,gh⟩ := of_decide_eq_true hg
  have hL : (0:ℝ) < f.L := by exact_mod_cast (of_decide_eq_true hf).2
  have hR := hL.trans_le h.radius.1
  have hp' : (0:ℝ) ≤ p.lo := by exact_mod_cast (of_decide_eq_true hp).1
  have hq' : (0:ℝ) ≤ q.lo := by exact_mod_cast (of_decide_eq_true hq).1
  have hu₀ := hR.trans hu.exterior
  have hv₀ := hR.trans hv.exterior
  have hn : 0 ≤ d := dist_nonneg
  have he : d^2*(‖u‖/R*(‖v‖/R)) = (distanceSq p q f:ℝ) - (‖u‖-‖v‖)^2 := by
    have h₁ := radial_projection_pair_identity R u v hu₀ hv₀
    rw [hd] at h₁
    field_simp
    unfold d
    linarith only [h₁]
  have hgl : (g.lo:ℝ)^2 * (denHigh p q f:ℝ) ≤ (distanceSq p q f:ℝ) - (maxDiff p q:ℝ)^2 :=
    by exact_mod_cast gl
  have hgh : (distanceSq p q f:ℝ) - (minDiff p q:ℝ)^2 ≤ (g.up:ℝ)^2 * (denLow p q f:ℝ) :=
    by exact_mod_cast gh
  have hdiv : 0 < ‖u‖/R*(‖v‖/R) := by positivity
  have hU := hR.trans_le h.radius.2
  obtain ⟨hu₁,hu₂⟩ := hu.ratios h hf hp
  obtain ⟨hv₁,hv₂⟩ := hv.ratios h hf hq
  obtain ⟨h₁,h₂⟩ := hu.diff hv
  unfold denHigh at hgl
  unfold denLow at hgh
  push_cast at hgl hgh
  have hgu : (0:ℝ) ≤ g.up := by exact_mod_cast hl
  have he₁ : d ≤ (g.up:ℝ) := by
    apply le_of_sq_le_sq _ hgu
    apply (mul_le_mul_iff_left₀ hdiv).mp
    rw [he]
    exact (sub_le_sub_left h₁ _).trans (hgh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hu₁ hv₁ (by positivity) (by positivity)) (sq_nonneg _)))
  have he₂ : (g.lo:ℝ) ≤ d := by
    apply le_of_sq_le_sq _ hn
    apply (mul_le_mul_iff_left₀ hdiv).mp
    rw [he]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hu₂ hv₂ (by positivity)
      ((by positivity : 0 ≤ ‖u‖/R).trans hu₂)) (sq_nonneg _)).trans
      (hgl.trans (sub_le_sub_left h₂ _))
  refine ⟨he₁.trans (by exact_mod_cast hupp),he₂,?_⟩
  unfold hi
  push_cast
  gcongr
  exact h.radius.1

end
end GlobalOptimality.FourIndices.Arc
