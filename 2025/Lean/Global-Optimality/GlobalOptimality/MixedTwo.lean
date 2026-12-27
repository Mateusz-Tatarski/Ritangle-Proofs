import GlobalOptimality.MixedPair

/-! # The short-edge charge in the original length units -/

namespace GlobalOptimality.Mixed.Fee
open Real
open scoped EuclideanGeometry
noncomputable section
set_option maxHeartbeats 1500000

def extra (d : Fee) (R r D : ℝ) : ℝ :=
  2*(d.cost:ℝ)*max 0 ((R+d.u*r)^2-(D/2)^2)

theorem pair {d : Fee} {a b c o : ℂ} {r R s D : ℝ} {f Z : ℚ}
    (hr : 0 < r) (ht : d.Applies (R/r)) (hj : d.Third f Z)
    (hs : 0 ≤ s) (hs' : s < d.scale.base*r)
    (ha : dist o a = R+s) (hb : dist o b = R+s) (hc : dist o c = d.scale.base*r+s)
    (hab : 2*(R+d.t*r) ≤ dist a b) (hac : R+f*r ≤ dist a c) (hbc : R+f*r ≤ dist b c)
    (hD : D = dist a b * dist a c * sin (∠ b a c)) :
    r^2*Z+d.extra R r (dist a b)+(R^2+2*d.c*R*r-r^2*Z/π) *
      (∠ b a c + ∠ a b c) ≤ D := by
  have hA : 7.5*r ≤ R := (le_div_iff₀ hr).mp ht.large
  have ht' := ht.main
  have htr := mul_nonneg ht'.2.2.2.2.2.2.1 hr.le
  have hsr := mul_le_mul_of_nonneg_right d.scale.bounds.2.1 hr.le
  have hf : d.scale.base*r ≤ f*r := by
    apply mul_le_mul_of_nonneg_right _ hr.le
    rcases hj with ⟨rfl,_⟩|⟨rfl,_⟩
    · rw [Rat.cast_one]; linarith [d.scale.bounds.2.1]
    exact le_rfl
  have hfr : 0 < (f:ℝ)*r := by linarith
  have hR : 0 < R := by linarith
  have hp : 0 < dist a b := by linarith
  have hne := dist_pos.mp hp
  let fr := normalFrame a b
  let H := dist a b / 2
  let X := (fr c).re
  let Y := |(fr c).im|
  let U := X-H
  have hfa : fr a = 0 := normalFrame_center _ _
  have hfb : fr b = point (dist a b) 0 := normalFrame_other hne
  have hfo : (fr o).re = H := by
    have h₁ := dist_sq_coordinates (fr o) (fr a)
    have h₂ := dist_sq_coordinates (fr o) (fr b)
    have h₃ : dist (fr o) (fr a) = dist o a := normalFrame_dist hne _ _
    have h₄ : dist (fr o) (fr b) = dist o b := normalFrame_dist hne _ _
    rw [h₃,ha,hfa] at h₁
    rw [h₄,hb,hfb] at h₂
    simp only [point,Complex.zero_re,Complex.zero_im,sub_zero] at h₁ h₂
    apply (mul_left_cancel₀ hp.ne')
    unfold H
    linarith
  have hU : |U| ≤ 2*r := by
    have h := dist_sq_coordinates (fr c) (fr o)
    rw [show dist (fr c) (fr o) = dist c o from normalFrame_dist hne _ _,dist_comm c o,hc,hfo] at h
    rw [abs_le]
    unfold U X
    constructor <;> nlinarith [sq_nonneg ((fr c).im-(fr o).im)]
  have hH : R ≤ H := by unfold H;linarith
  have hH' : H < R+d.scale.base*r := by unfold H;linarith [dist_triangle a o b,dist_comm a o]
  have hX : 0 < X := by linarith [(abs_le.mp hU).1,show U = X-H from rfl]
  have hXX : 0 < dist a b - X := by
    have h := (abs_le.mp hU).2
    unfold U H at h
    linarith
  have h₁ : dist a c ^ 2 = X^2 + Y^2 := by
    have h := dist_sq_coordinates (fr a) (fr c)
    rw [show dist (fr a) (fr c) = dist a c from normalFrame_dist hne _ _,hfa] at h
    simpa [X,Y,sq_abs] using h
  have h₂ : dist b c ^ 2 = (dist a b-X)^2 + Y^2 := by
    have h := dist_sq_coordinates (fr b) (fr c)
    rw [show dist (fr b) (fr c) = dist b c from normalFrame_dist hne _ _,hfb] at h
    simpa [point,X,Y,sq_abs] using h
  have hY : 0 < Y := by
    by_contra! h
    have hzero : Y = 0 := le_antisymm h (abs_nonneg _)
    rw [hzero] at h₁ h₂
    have hca : dist a c ≤ X := le_of_sq_le_sq (by linarith) hX.le
    have hcb : dist b c ≤ dist a b-X := le_of_sq_le_sq (by linarith) hXX.le
    unfold H at hH'
    linarith
  obtain ⟨hθ,hθ'⟩ := Collar.angle_at_base hX hY hp h₁ h₂
  have hφ := (Collar.angle_at_base hXX hY (by rwa [dist_comm b a]) h₂
    (by rw [dist_comm b a,sub_sub_cancel];exact h₁)).1
  let A := R/r
  let g := (H-R)/r
  let x := |U|/r
  let y := Y/r
  have hgap : A+d.t ≤ A+g := by
    apply add_le_add_right
    unfold g H
    rw [le_div_iff₀ hr]
    linarith
  have hgap' : A+g < A+d.scale.base := by
    apply add_lt_add_right
    unfold g
    rw [div_lt_iff₀ hr]
    linarith
  have hx : 0 ≤ x := div_nonneg (abs_nonneg _) hr.le
  have hx' : x ≤ 2 := (div_le_iff₀ hr).mpr hU
  have hy : 0 < y := div_pos hY hr
  have hH₁ : (A+g)*r = H := by unfold A g;field_simp; ring
  have hU₁ : x*r = |U| := div_mul_cancel₀ _ hr.ne'
  have hY₁ : y*r = Y := div_mul_cancel₀ _ hr.ne'
  have hA₁ : (A+f)*r = R+f*r := by unfold A;rw [add_mul,div_mul_cancel₀ _ hr.ne']
  have hmin : (A+f)^2 ≤ (A+g-x)^2 + y^2 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp
    rw [add_mul,← mul_pow,← mul_pow,← mul_pow,hA₁,sub_mul,hH₁,hU₁,hY₁]
    unfold U H
    rcases le_total X (dist a b/2) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith only [h₁,h₂,pow_le_pow_left₀ (show 0 ≤ R+f*r by linarith) hac 2]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith only [h₁,h₂,pow_le_pow_left₀ (show 0 ≤ R+f*r by linarith) hbc 2]
  have hangle : arctan (y/(A+g-x)) + arctan (y/(A+g+x)) = ∠ b a c + ∠ a b c := by
    have h₁' : y/(A+g-x) = Y/(H-|U|) := by
      rw [← mul_div_mul_right y (A+g-x) hr.ne',hY₁,sub_mul,hH₁,hU₁]
    have h₂' : y/(A+g+x) = Y/(H+|U|) := by
      rw [← mul_div_mul_right y (A+g+x) hr.ne',hY₁,add_mul,hH₁,hU₁]
    rw [hθ,hφ,h₁',h₂']
    unfold U H
    rcases le_total X (dist a b/2) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),show dist a b/2 - -(X-dist a b/2) = X by ring,
        show dist a b/2 + -(X-dist a b/2) = dist a b-X by ring]
    · rw [abs_of_nonneg (sub_nonneg.mpr h),show dist a b/2 - (X-dist a b/2) = dist a b-X by ring,
        show dist a b/2 + (X-dist a b/2) = X by ring,add_comm]
  have hmain := scalar_pair ht hj hgap hgap' hx hx' hy hmin
  rw [hangle] at hmain
  have hmul := mul_le_mul_of_nonneg_right hmain (sq_nonneg r)
  have h₃ : (A+(d.u:ℝ))*r = R+d.u*r := by unfold A; rw [add_mul,div_mul_cancel₀ _ hr.ne']
  have h₄ : max 0 ((A+d.u)^2-(A+g)^2)*r^2 = max 0 ((R+d.u*r)^2-(dist a b/2)^2) := by
    rw [max_mul_of_nonneg _ _ (sq_nonneg r),zero_mul,sub_mul,← mul_pow,← mul_pow,h₃,hH₁]
  rw [show 2*(A+g)*y*r^2 = dist a b * Y by
    rw [show dist a b = 2*H by unfold H;ring]
    linear_combination 2*y*r*hH₁ + 2*H*hY₁] at hmul
  rw [hD,mul_assoc (dist a b),hθ']
  unfold extra
  rw [← h₄]
  rw [add_mul,add_mul] at hmul
  have h₅ : (A^2+2*d.c*A-Z/π)*r^2 = R^2+2*d.c*R*r-r^2*Z/π := by
    unfold A; field_simp
  rw [← h₅]
  linarith only [hmul]

end
end GlobalOptimality.Mixed.Fee
