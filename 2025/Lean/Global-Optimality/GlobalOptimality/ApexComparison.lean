import GlobalOptimality.ContactRatio
import GlobalOptimality.BaseComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! # The interval at the singleton radius

The contact angle is 2 arcsin t. The other endpoint is attained when
the supporting disc has the smaller of the two radii. In between,
use concavity of sine.
-/

namespace GlobalOptimality.Florian
open Real Set
noncomputable section
set_option maxHeartbeats 1200000

structure Comparison (t F : ℝ) : Prop where
  range : t ∈ Ioo (0:ℝ) 1
  equal : π ≤ 2*√3*F
  contact : contactRatio t ≤ F
  reverse : contactRatio (1-t) ≤ F

private theorem contact_minor {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (1/2)) :
    1-2*t ≤ contactRatio t := by
  have h0 := ht.1
  have h1 := ht.2
  have hs := sin_le (arcsin_nonneg.mpr h0.le)
  rw [sin_arcsin (by linarith) (by linarith)] at hs
  have hr : √(1-t^2) ≤ 1 := by rw [sqrt_le_iff]; constructor <;> nlinarith
  have hn : 0 < 1-t^2 := by nlinarith
  apply (mul_le_mul_iff_left₀ (show 0 < t*√(1-t^2) by positivity)).mp
  rw [contact_eq ⟨h0,by linarith⟩]
  have hh : t*√(1-t^2) ≤ arcsin t := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 1-2*t),
    mul_nonneg pi_pos.le (sq_nonneg t)]

private theorem contact_eval {t F : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h : contactRatio t ≤ F) :
    π*t^2+(1-2*t)*(2*arcsin t) ≤ F*(2*t*√(1-t^2)) := by
  have h₁ := mul_le_mul_of_nonneg_right h (mul_nonneg ht.1.le (sqrt_nonneg (1-t^2)))
  rw [contact_eq ht] at h₁
  linarith only [h₁]

private theorem sector_small {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (1/2)) :
    π*t^2+(1-2*t)*(2*arcsin t) ≤ π/4 := by
  have hp := ht.1
  have hq := ht.2
  have hs : 0 < 1-t^2 := by nlinarith
  have hc : 0.8 ≤ √(1-t^2) := by rw [le_sqrt (by norm_num) hs.le]; nlinarith
  have ha : arcsin t ≤ t/√(1-t^2) := by
    rw [arcsin_eq_arctan ⟨by linarith,by linarith⟩]
    exact arctan_le_self (by positivity)
  have he : arcsin t ≤ 1.25*t := by
    refine ha.trans ((div_le_iff₀ (sqrt_pos.mpr hs)).mpr ?_)
    nlinarith
  have hu : 2*arcsin t ≤ π*(1+2*t)/4 := by
    linarith [pi_gt_three,mul_le_mul_of_nonneg_right pi_gt_three.le hp.le]
  linarith only [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 1-2*t)]

private theorem between {a b z l s F : ℝ} (hF : 0 ≤ F)
    (ha : 0 ≤ a) (hb : b ≤ π) (hz : z ∈ Icc a b)
    (h₁ : l+s*a ≤ F*sin a) (h₂ : l+s*b ≤ F*sin b) :
    l+s*z ≤ F*sin z := by
  rcases (hz.1.trans hz.2).eq_or_lt with h|h
  · rwa [show z = a by linarith [hz.1,hz.2]]
  let x := (b-z)/(b-a)
  let y := (z-a)/(b-a)
  have hd := sub_pos.mpr h
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hz.2) hd.le
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hz.1) hd.le
  have hs : x+y=1 := by unfold x y; field_simp; ring
  have he : x*a+y*b=z := by unfold x y; field_simp; ring
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (show a ∈ Icc (0:ℝ) π from ⟨ha,h.le.trans hb⟩)
    (show b ∈ Icc (0:ℝ) π from ⟨ha.trans h.le,hb⟩) hx hy hs
  simp only [smul_eq_mul,he] at hc
  linarith only [mul_le_mul_of_nonneg_left hc hF,
    mul_le_mul_of_nonneg_left h₁ hx,mul_le_mul_of_nonneg_left h₂ hy,
    congrArg (fun q => q*l) hs,congrArg (fun q => q*s) he]

def topAngle (t : ℝ) := if t ≤ 1/2 then 2*arcsin t else arccos (1-t)

namespace Comparison
variable {t F : ℝ} (C : Comparison t F)

include C

theorem excess : |1-2*t| ≤ F := by
  have ht := C.range
  by_cases h : t ≤ 1/2
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1-2*t)]
    exact (contact_minor ⟨ht.1,h⟩).trans C.contact
  rw [abs_of_nonpos (by linarith : 1-2*t ≤ 0),show -(1-2*t) = 1-2*(1-t) by ring]
  exact (contact_minor ⟨by linarith [ht.2],by linarith⟩).trans C.reverse

theorem base {a b c : ℝ} (hb : 2*t ≤ b) (hc : 1 ≤ c)
    (h₁ : arccos t ≤ a) (h₂ : a ≤ arccos t + π/3) (h₃ : 2*cos a ≤ b/c) :
    π*t^2+(1-2*t)*argA a (b/c) ≤ F*(b*c*sin a) :=
  base_bound C.range C.excess C.equal (contact_eval C.range C.contact) hb hc h₁ h₂ h₃

theorem apex {θ : ℝ} (hθ : 2*arcsin t ≤ θ) (hθ' : θ ≤ 2*topAngle t) :
    π*t^2+(1-2*t)*θ ≤ F*sin θ := by
  have ht := C.range.1
  have ht' := C.range.2
  have hs := sin_arcsin (by linarith : -1 ≤ t) ht'.le
  have he := contact_eval C.range C.contact
  refine between ((abs_nonneg _).trans C.excess) (mul_nonneg (by norm_num)
    (arcsin_nonneg.mpr ht.le)) ?_ (show θ ∈ Icc (2*arcsin t) (2*topAngle t) from ⟨hθ,hθ'⟩) ?_ ?_
  · unfold topAngle
    split
    · next h =>
      have ha := arcsin_le_arcsin h
      rw [asin_half] at ha
      linarith [pi_pos]
    · linarith [arccos_le_pi_div_two.mpr (show 0 ≤ 1-t by linarith)]
  · rw [sin_two_mul,hs,cos_arcsin]
    exact he
  · unfold topAngle
    split
    · next h =>
      rw [sin_two_mul,sin_two_mul,cos_two_mul_eq_one_sub,hs,cos_arcsin]
      have hc : 0 ≤ 1-2*t^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right he hc,
        mul_le_mul_of_nonneg_right (sector_small ⟨ht,h⟩) (sq_nonneg t)]
    · have hr := contact_eval (show 1-t ∈ Ioo (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
        C.reverse
      rw [sin_two_mul,sin_arccos,cos_arccos (by linarith) (by linarith),
        arccos_eq_pi_div_two_sub_arcsin]
      linarith only [hr]

end Comparison

end
end GlobalOptimality.Florian
