import GlobalOptimality.ApexComparison
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! # Angular bounds from a supporting disc

The ray from one of the centres to the support centre makes a
controlled angle with the line joining the two disc centres. Applying
the estimate twice bounds each angle of a supported triangle.
-/

namespace GlobalOptimality.Florian
open Real EuclideanGeometry
noncomputable section
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b s : ℝ} {x y z o : E}

theorem support_cos (ha : 0 < a) (_hb : 0 < b) (hs : 0 ≤ s) (hsb : s ≤ b)
    (hx : dist o x = a+s) (hy : dist o y = b+s) (hd : a+b ≤ dist x y) :
    (1-cos (∠ y x o)) * (a+b) * (a+s) ≤ 2*b*s := by
  have hl := law_cos y x o
  rw [dist_comm y o,dist_comm y x,hx,hy] at hl
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr (cos_le_one (∠ y x o))))
    (show 0 ≤ a+s by positivity)
  have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr hsb)
    (show b-s ≤ dist x y - (a+s) by linarith) 2
  linarith only [hl,h₁,h₂]

theorem support_angle (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (hsa : s ≤ a)
    (hsb : s ≤ b) (hx : dist o x = a+s) (hy : dist o y = b+s) (hd : a+b ≤ dist x y) :
    ∠ y x o ≤ arccos (a/(a+b)) := by
  have hh := support_cos ha hb hs hsb hx hy hd
  rw [← arccos_cos (angle_nonneg y x o) (angle_le_pi y x o)]
  apply arccos_le_arccos
  apply (div_le_iff₀ (by positivity : 0 < a+b)).mpr
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < a+s)).mp
  linarith only [hh,mul_le_mul_of_nonneg_left hsa hb.le]

theorem support_top (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (hsa : s ≤ a)
    (hsb : s ≤ b) (hx : dist o x = a+s) (hy : dist o y = b+s) (hd : a+b ≤ dist x y) :
    ∠ y x o ≤ topAngle (b/(a+b)) := by
  unfold topAngle
  split
  · have hh := support_cos ha hb hs hsb hx hy hd
    have ht : 0 < b/(a+b) := by positivity
    have ht' : b/(a+b) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hq : 2*arcsin (b/(a+b)) = arccos (1-2*(b/(a+b))^2) := by
      symm
      apply arccos_eq_of_eq_cos (by linarith [arcsin_nonneg.mpr ht.le])
        (by linarith [arcsin_le_pi_div_two (b/(a+b))])
      rw [cos_two_mul_eq_one_sub,sin_arcsin (by linarith) ht']
    rw [hq,← arccos_cos (angle_nonneg y x o) (angle_le_pi y x o)]
    apply arccos_le_arccos
    field_simp
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < a+s)).mp
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ a+b),
      mul_le_mul_of_nonneg_left hsb (by positivity : 0 ≤ a*b)]
  · rw [show 1-b/(a+b) = a/(a+b) by field_simp; ring]
    exact support_angle ha hb hs hsa hsb hx hy hd

theorem support_apex (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (hsa : s ≤ a)
    (hsb : s ≤ b) (hz : dist o z = a+s) (hx : dist o x = b+s) (hy : dist o y = b+s)
    (hd : a+b ≤ dist z x) (he : a+b ≤ dist z y) :
    ∠ x z y ≤ 2 * topAngle (b/(a+b)) := by
  have h := angle_le_angle_add_angle z x o y
  rw [angle_comm o z y] at h
  rw [two_mul]
  exact h.trans (add_le_add (support_top ha hb hs hsa hsb hz hx hd)
    (support_top ha hb hs hsa hsb hz hy he))

theorem support_base (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (hsa : s ≤ a)
    (hsb : s ≤ b) (hz : dist o z = a+s) (hx : dist o x = b+s) (hy : dist o y = b+s)
    (hd : a+b ≤ dist z x) (he : 2*b ≤ dist x y) :
    ∠ y x z ≤ arccos (b/(a+b)) + π/3 := by
  have h := angle_le_angle_add_angle x z o y
  rw [angle_comm o x y,angle_comm z x y] at h
  have h₁ := support_angle hb ha hs hsb hsa hx hz
    (by rw [dist_comm,add_comm]; exact hd)
  rw [add_comm b a] at h₁
  have h₂ := support_angle hb hb hs hsb hsb hx hy (by rwa [← two_mul])
  rw [show b/(b+b) = 1/2 by field_simp; ring,arccos_eq_pi_div_two_sub_arcsin,asin_half,
    show π/2-π/6 = π/3 by ring] at h₂
  exact h.trans (add_le_add h₁ h₂)

end
end GlobalOptimality.Florian
