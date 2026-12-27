import GlobalOptimality.ArctanEnclosures
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Contact triangle estimates

The comparison of the two contact densities becomes very close near
equal radii. The approximations below interpolate the exact values at
both ends of the interval, so they can be used up to equality.
-/

namespace GlobalOptimality.Florian
open Real Set
noncomputable section
set_option maxHeartbeats 1200000

theorem root3 : 1.7320508 ≤ √(3:ℝ) ∧ √(3:ℝ) ≤ 1.7320509 := by
  constructor
  · rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [sqrt_le_iff]
    norm_num

theorem pi_root3 : 5.44139 ≤ π * √3 ∧ π * √3 ≤ 5.44141 := by
  constructor
  · linarith only [mul_le_mul pi_gt_d6.le root3.1 (by norm_num) pi_pos.le]
  · linarith only [mul_le_mul pi_lt_d6.le root3.2 (by positivity) (by norm_num)]

theorem asin_half : arcsin (1/2) = π/6 := by
  rw [← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]

private def poly (a b c d e u : ℝ) := a + b*u + c*u^2 + d*u^3 + e*u^4

private theorem poly_sign {a b c d e : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hp : poly a b c d e (1/4) ≤ 0) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1/4) (h : poly a b c d e u ≤ 0) :
    poly a b c d e v ≤ 0 := by
  let m (z : ℝ) := b + c*(z+1/4) + d*(z^2+z/4+1/16) +
    e*(z^3+z^2/4+z/16+1/64)
  have eq (x : ℝ) : poly a b c d e x = poly a b c d e (1/4) - (1/4-x)*m x := by
    unfold poly m
    ring
  have hm : m u ≤ m v := by unfold m; gcongr
  rw [eq] at h ⊢
  by_cases h₀ : 0 ≤ m v
  · exact sub_nonpos.mpr (hp.trans (mul_nonneg (sub_nonneg.mpr hv) h₀))
  linarith only [h, mul_le_mul_of_nonneg_left hm (show 0 ≤ 1/4-u by linarith),
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv) (le_of_not_ge h₀)]

private theorem arch {f D : ℝ → ℝ} {a b c d e : ℝ}
    (h₀ : f 0 = 0) (h₁ : f (1/2) = 0)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hp : poly a b c d e (1/4) ≤ 0)
    (hf : ∀ x ∈ Icc (0:ℝ) (1/2), HasDerivAt f (D x) x ∧
      ∃ w : ℝ, 0 < w ∧ D x * w = x^2 * poly a b c d e (x^2))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) : 0 ≤ f t := by
  have H : ContinuousOn f (Icc 0 (1/2)) :=
    fun x hx => (hf x hx).1.continuousAt.continuousWithinAt
  have H' : DifferentiableOn ℝ f (Icc 0 (1/2)) :=
    fun x hx => (hf x hx).1.differentiableAt.differentiableWithinAt
  have sq {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) : x^2 ≤ 1/4 := by nlinarith [hx.1,hx.2]
  by_cases h : 0 < poly a b c d e (t^2)
  · have hs : Icc 0 t ⊆ Icc 0 (1/2) := Icc_subset_Icc le_rfl ht.2
    have hm : MonotoneOn f (Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (H.mono hs)
        (H'.mono (interior_subset.trans hs))
      intro x hx
      have hx' := interior_subset hx
      obtain ⟨hf',w,hw,heq⟩ := hf x (hs hx')
      rw [hf'.deriv]
      apply nonneg_of_mul_nonneg_left _ hw
      rw [heq]
      apply mul_nonneg (sq_nonneg x)
      by_contra! hn
      exact h.not_ge (poly_sign hc hd he hp (sq_nonneg x)
        (pow_le_pow_left₀ hx'.1 hx'.2 2) (sq ht) hn.le)
    simpa only [h₀] using hm (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  · have hs : Icc t (1/2) ⊆ Icc 0 (1/2) := Icc_subset_Icc ht.1 le_rfl
    have hm : AntitoneOn f (Icc t (1/2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (H.mono hs)
        (H'.mono (interior_subset.trans hs))
      intro x hx
      have hx' := interior_subset hx
      obtain ⟨hf',w,hw,heq⟩ := hf x (hs hx')
      rw [hf'.deriv]
      apply nonpos_of_mul_nonpos_left _ hw
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x)
        (poly_sign hc hd he hp (sq_nonneg t) (pow_le_pow_left₀ ht.1 hx'.1 2)
          (sq (hs hx')) (le_of_not_gt h))
    simpa only [h₁] using hm (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2) ht.2

def lowerCoeff := 16*(π/3-1) - 4*0.162
def upperCoeff := 16*(1-π*√3/6) - 4*0.326

theorem lowerCoeff_bounds : 0.10715 ≤ lowerCoeff ∧ lowerCoeff ≤ 0.10717 := by
  unfold lowerCoeff
  constructor <;> linarith [pi_gt_d6,pi_lt_d6]

theorem upperCoeff_bounds : 0.18556 ≤ upperCoeff ∧ upperCoeff ≤ 0.18564 := by
  unfold upperCoeff
  constructor <;> linarith [pi_root3.1, pi_root3.2]

theorem asin_lower {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    t*(1+0.162*t^2+lowerCoeff*t^4) ≤ arcsin t := by
  let B := lowerCoeff
  let f := fun x : ℝ => arcsin x - (x+0.162*x^3+B*x^5)
  let D := fun x : ℝ => 1/√(1-x^2) - (1+0.486*x^2+5*B*x^4)
  have hlo : 0.10715 ≤ B := lowerCoeff_bounds.1
  have hhi : B ≤ 0.10717 := lowerCoeff_bounds.2
  have hbb : B^2 ≤ 0.01149 := by nlinarith
  have h : 0 ≤ f t := by
    apply arch (D := D) (a := 0.028) (b := 0.735804-10*B)
      (c := 0.236196+10*B-4.86*B) (d := 4.86*B-25*B^2) (e := 25*B^2)
    · simp [f]
    · unfold f B lowerCoeff
      rw [asin_half]
      ring
    · linarith
    · linarith
    · positivity
    · unfold poly
      nlinarith [sq_nonneg (B-0.10715)]
    · intro x hx
      have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
      have hr := Real.sqrt_pos.mpr hp
      constructor
      · have h := hasDerivAt_id' x
        unfold f D
        convert (hasDerivAt_arcsin (by linarith [hx.1] : x ≠ -1) (by linarith [hx.2])).sub
          ((h.add ((h.pow 3).const_mul 0.162)).add ((h.pow 5).const_mul B)) using 1
        simp only [one_div]
        ring
      · have hB : 0 < B := by linarith
        refine ⟨√(1-x^2)*(1+(1+0.486*x^2+5*B*x^4)*√(1-x^2)),by positivity,?_⟩
        unfold D poly
        rw [← mul_assoc, sub_mul,div_mul_cancel₀ _ hr.ne']
        linear_combination -(1+0.486*x^2+5*B*x^4)^2 * Real.sq_sqrt hp.le
    · exact ht
  unfold f B at h
  linarith

theorem asin_upper {v : ℝ} (hv : v ∈ Icc (0:ℝ) (1/2)) :
    arcsin v * √(1-v^2) ≤ v*(1-0.326*v^2-upperCoeff*v^4) := by
  let B := upperCoeff
  let f := fun x : ℝ => (x-0.326*x^3-B*x^5)/√(1-x^2) - arcsin x
  let D := fun x : ℝ => ((1-0.978*x^2-5*B*x^4)*√(1-x^2) -
    (x-0.326*x^3-B*x^5)*(-2*x/(2*√(1-x^2))))/√(1-x^2)^2 - 1/√(1-x^2)
  have hlo : 0.18556 ≤ B := upperCoeff_bounds.1
  have hhi : B ≤ 0.18564 := upperCoeff_bounds.2
  have h : 0 ≤ f v := by
    apply arch (D := D) (a := 0.022) (b := 0.652-5*B)
      (c := 4*B) (d := 0) (e := 0)
    · simp [f]
    · unfold f B upperCoeff
      rw [asin_half,show (1:ℝ)-(1/2)^2 = 3/4 by norm_num, sqrt_div (by norm_num),
        show √(4:ℝ) = 2 by norm_num]
      field_simp
      ring
    · linarith
    · exact le_rfl
    · exact le_rfl
    · unfold poly
      linarith
    · intro x hx
      have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
      have hr := Real.sqrt_pos.mpr hp
      constructor
      · have h := hasDerivAt_id' x
        unfold f D
        convert (((h.sub ((h.pow 3).const_mul 0.326)).sub ((h.pow 5).const_mul B)).fun_div
          (((h.pow 2).const_sub 1).sqrt hp.ne') hr.ne').sub
          (hasDerivAt_arcsin (by linarith [hx.1] : x ≠ -1) (by linarith [hx.2])) using 1
        simp only [Pi.sub_apply, Pi.pow_apply, one_div]
        ring
      · refine ⟨√(1-x^2)^3,by positivity,?_⟩
        unfold D poly
        field_simp
        ring_nf
        rw [Real.sq_sqrt hp.le]
        ring
    · exact hv
  have hp : 0 < 1-v^2 := by nlinarith [hv.1,hv.2]
  have hh := (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mp (sub_nonneg.mp h)
  unfold B at hh
  linarith

end
end GlobalOptimality.Florian
