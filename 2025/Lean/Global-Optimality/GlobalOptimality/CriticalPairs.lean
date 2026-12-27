import GlobalOptimality.CriticalQuadratic

/-! # Exclusion of distinct middle owners on the four-site line
and at the three-site corner -/

namespace GlobalOptimality.Critical
open Real

noncomputable section

theorem angle_short {P Q : ℂ} {r : ℝ} (hr : 17/2 ≤ r^2) (hr' : 0 < r)
    (hP : r < ‖P‖) (hQ : r < ‖Q‖) (hd : dist P Q ^ 2 ≤ 2) :
    arccos (cos (P.arg-Q.arg)) ≤ π/3 := by
  rw [MovingArc.polar_sq, MovingArc.polarSq] at hd
  have h0 : r^2 ≤ ‖P‖*‖Q‖ := by nlinarith [mul_le_mul hP.le hQ.le hr'.le (norm_nonneg _)]
  have hc : 1/2 ≤ cos (P.arg-Q.arg) := by
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_left h (show 0 < ‖P‖*‖Q‖ by
      exact mul_pos (hr'.trans hP) (hr'.trans hQ)), sq_nonneg (‖P‖-‖Q‖)]
  exact (arccos_le_arccos hc).trans_eq (by rw [← cos_pi_div_three,
    arccos_cos (by positivity) (by linarith [pi_pos])])

def lineTest (h y q s : ℝ) : ℝ :=
  quadratic (h^2+(y+1/2)^2) (h^2+(y-1/2)^2) (h^2+y^2-1/4+s*h) q (5/12)

theorem line_negative {h y q : ℝ} (hh : 3 ≤ h) (hy : 0 ≤ y)
    (hc : (h ≤ 3.25 ∧ y ≤ 4.5-h ∧ 8.5 ≤ q) ∨
      (h ≤ 3.28 ∧ y ≤ 1.5 ∧ 9 ≤ q)) :
    lineTest h y q (√3) < 0 := by
  have hs : √3 ≤ 1.733 := Real.sqrt_le_iff.mpr (by norm_num)
  have h1 : lineTest h y q (√3) ≤ lineTest h y q 1.733 := by
    unfold lineTest quadratic
    norm_num
    linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ h by linarith)]
  apply h1.trans_lt
  unfold lineTest quadratic
  norm_num
  rcases hc with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 4.5-h+y-0.28 by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 1.5+y-0.28 by linarith)]

theorem line_pair {h y r : ℝ} (hr' : 0 < r) (hr : 17/2 ≤ r^2)
    (hh : 3 ≤ h) (hc : (h ≤ 3.25 ∧ |y| ≤ 4.5-h) ∨
      (h ≤ 3.28 ∧ |y| ≤ 1.5 ∧ 9 ≤ r^2))
    {P Q x z : ℂ}
    (hP₁ : ‖P‖^2 = h^2+(y+1/2)^2) (hQ₁ : ‖Q‖^2 = h^2+(y-1/2)^2)
    (hc₁ : crossTerm P Q = h^2+y^2-1/4+√3*h)
    (hd : dist P Q ^ 2 ≤ 2)
    (hP : r < ‖P‖) (hQ : r < ‖Q‖)
    (hP' : ‖P‖^2 ≤ 2*r^2) (hQ' : ‖Q‖^2 ≤ 2*r^2)
    (hx : 2*r ≤ ‖x‖) (hz : 2*r ≤ ‖z‖)
    (hxp : dist x P ≤ r) (hzq : dist z Q ≤ r)
    (hsep : 2*r ≤ dist x z) : False := by
  have hγ := angle_short hr hr' hP hQ hd
  have h1 := line_negative hh (abs_nonneg y) (q := r^2)
    (hc.imp (fun k => ⟨k.1,k.2,by linarith⟩) id)
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy] at h1
    have h := quadratic_necessary hr' hP hQ hP' hQ' hx hz hxp hzq hsep hγ
      (l := 5/12) (by norm_num) (by norm_num)
    rw [hP₁,hQ₁,hc₁] at h
    exact h1.not_ge h
  · rw [abs_of_nonpos hy] at h1
    have h := quadratic_necessary hr' hP hQ hP' hQ' hx hz hxp hzq hsep hγ
      (l := 7/12) (by norm_num) (by norm_num)
    rw [hP₁,hQ₁,hc₁] at h
    unfold lineTest quadratic at h1
    unfold quadratic at h
    norm_num at h h1
    linarith

theorem corner_negative {a b c q : ℝ}
    (ha : a ≤ 16.113) (hb : b ≤ 10.113) (hc : c ≤ 19.094)
    (hab : 25.97 ≤ a+b) (hq : 9 ≤ q) :
    quadratic a b c q (1/3) < 0 := by
  unfold quadratic
  norm_num
  linarith

theorem corner_pair {r : ℝ} (hr' : 0 < r) (hr : 9 ≤ r^2)
    {P Q x z : ℂ}
    (hP₁ : ‖P‖^2 ≤ 16.113) (hQ₁ : ‖Q‖^2 ≤ 10.113)
    (hc₁ : crossTerm P Q ≤ 19.094) (hs : 25.97 ≤ ‖P‖^2+‖Q‖^2)
    (hd : dist P Q ^ 2 ≤ 2)
    (hP : r < ‖P‖) (hQ : r < ‖Q‖)
    (hx : 2*r ≤ ‖x‖) (hz : 2*r ≤ ‖z‖)
    (hxp : dist x P ≤ r) (hzq : dist z Q ≤ r)
    (hsep : 2*r ≤ dist x z) : False := by
  have hγ := angle_short (by linarith) hr' hP hQ hd
  have h := quadratic_necessary hr' hP hQ (by linarith) (by linarith)
    hx hz hxp hzq hsep hγ (l := 1/3) (by norm_num) (by norm_num)
  exact (corner_negative hP₁ hQ₁ hc₁ hs hr).not_ge h

end
end GlobalOptimality.Critical
