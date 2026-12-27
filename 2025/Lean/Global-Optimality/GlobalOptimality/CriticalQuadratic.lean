import GlobalOptimality.CriticalAngles
import GlobalOptimality.RowExclusion

/-! # Quadratic constraint on two possible middle owners -/

namespace GlobalOptimality.Critical

open Real MovingArc

noncomputable section

def det (P Q : ℂ) := P.re*Q.im-P.im*Q.re
def dot (P Q : ℂ) := P.re*Q.re+P.im*Q.im

def crossTerm (P Q : ℂ) : ℝ := dot P Q + √3*|det P Q|

def quadratic (a b c q l : ℝ) : ℝ :=
  (l^2*a+(1-l)^2*b+l*(1-l)*c)/0.55 +
    (q-l*(1-l)*(a+b-c))/0.45 - 4*q

theorem relative_direction {P Q : ℂ} (hP : 0 < ‖P‖) (hQ : 0 < ‖Q‖) :
    2*‖P‖*‖Q‖*cos (π/3-arccos (cos (P.arg-Q.arg))) = crossTerm P Q := by
  have hc := cos_arccos (neg_one_le_cos (P.arg-Q.arg)) (cos_le_one (P.arg-Q.arg))
  have hs : sin (arccos (cos (P.arg-Q.arg))) = |sin (P.arg-Q.arg)| := by
    rw [sin_arccos, ← sin_sq, Real.sqrt_sq_eq_abs]
  have hdet : ‖P‖*‖Q‖*|sin (P.arg-Q.arg)| = |det P Q| := by
    unfold det
    rw [sin_sub, ← Complex.norm_mul_cos_arg P, ← Complex.norm_mul_sin_arg P,
      ← Complex.norm_mul_cos_arg Q, ← Complex.norm_mul_sin_arg Q]
    rw [← abs_of_pos (mul_pos hP hQ), ← abs_mul, ← abs_neg (‖P‖*‖Q‖*_)]
    congr 1
    ring
  rw [cos_sub, cos_pi_div_three, sin_pi_div_three, hc, hs]
  unfold crossTerm dot
  rw [cos_sub, ← Complex.norm_mul_cos_arg P, ← Complex.norm_mul_sin_arg P,
    ← Complex.norm_mul_cos_arg Q, ← Complex.norm_mul_sin_arg Q]
  linear_combination √3*hdet

theorem φ_bound {r d : ℝ} (hr : 0 < r) (hd : r < d) (hd' : d^2 ≤ 2*r^2)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ φ 2 (d/r)) :
    (2*r)^2+d^2-2*(2*r)*d*cos t ≤ r^2 := by
  have hd0 := hr.trans hd
  have h1 : 1 < d/r := (lt_div_iff₀ hr).mpr (by linarith)
  have h2 : (d/r)^2 ≤ 2 := by rw [div_pow,div_le_iff₀ (by positivity)]; exact hd'
  have h3 : |2-d/r| ≤ 1 := by
    have h4 : d/r ≤ 1.415 := by nlinarith
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨hl,hu⟩ := cosine_bounds (by norm_num) (show 0 < d/r by positivity)
    h3 (by linarith)
  have h4 : cosine 2 (d/r) 1 ≤ cos t := by
    have h := cos_le_cos_of_nonneg_of_le_pi ht (arccos_le_pi _) ht'
    rw [cos_arccos hl.le hu] at h
    exact h
  unfold cosine at h4
  rw [div_le_iff₀ (by positivity)] at h4
  have hx := mul_le_mul_of_nonneg_right h4 (sq_nonneg r)
  field_simp at hx
  nlinarith

theorem quadratic_bound {A B Z : ℂ} {q l : ℝ}
    (hA : dist Z A ^ 2 ≤ q) (hB : dist Z B ^ 2 ≤ q)
    (hZ : ‖Z‖^2 = 4*q) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    0 ≤ quadratic (‖A‖^2) (‖B‖^2) (2*dot A B) q l := by
  have hm : dist Z A ^ 2 = (Z.re-A.re)^2+(Z.im-A.im)^2 := dist_sq_coordinates _ _
  have hn : dist Z B ^ 2 = (Z.re-B.re)^2+(Z.im-B.im)^2 := dist_sq_coordinates _ _
  have h1 := mul_le_mul_of_nonneg_left hA hl
  have h2 := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hl')
  rw [hm] at h1
  rw [hn] at h2
  have h3 (V : ℂ) : ‖V‖^2 = V.re^2+V.im^2 := by simpa using dist_sq_coordinates V 0
  rw [h3] at hZ
  unfold quadratic dot
  rw [h3,h3]
  linear_combination (1/0.45)*h1 + (1/0.45)*h2 - hZ +
    (1/(0.55*0.45))*sq_nonneg (l*A.re+(1-l)*B.re-0.55*Z.re) +
    (1/(0.55*0.45))*sq_nonneg (l*A.im+(1-l)*B.im-0.55*Z.im)

theorem ray_point_norm (d t : ℝ) (hd : 0 ≤ d) :
    ‖(d:ℂ)*ray t‖ = d := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd,ray_norm,mul_one]

theorem ray_dist (a b x y : ℝ) :
    dist ((a:ℂ)*ray x) ((b:ℂ)*ray y)^2 =
      a^2+b^2-2*a*b*cos (x-y) := by
  rw [dist_sq_coordinates]
  simp [ray, point, Complex.mul_re, Complex.mul_im, cos_sub]
  linear_combination a^2 * (cos_sq_add_sin_sq x) + b^2 * (cos_sq_add_sin_sq y)

/-- The quadratic test depends only on the two site vectors. It rules
out any pair of distinct middle owners at separation 2r. -/
theorem quadratic_necessary {r : ℝ} (hr : 0 < r) {P Q x y : ℂ}
    (hP : r < ‖P‖) (hQ : r < ‖Q‖)
    (hP' : ‖P‖^2 ≤ 2*r^2) (hQ' : ‖Q‖^2 ≤ 2*r^2)
    (hx : 2*r ≤ ‖x‖) (hy : 2*r ≤ ‖y‖)
    (hxp : dist x P ≤ r) (hyq : dist y Q ≤ r) (hxy : 2*r ≤ dist x y)
    (hγ : arccos (cos (P.arg-Q.arg)) ≤ π/3)
    {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    0 ≤ quadratic (‖P‖^2) (‖Q‖^2) (crossTerm P Q) (r^2) l := by
  have h₁ := pair_necessary hr hP hQ hP' hQ' hx hy hxp hyq hxy
  let γ := arccos (cos (P.arg-Q.arg))
  let θ := π/3-γ
  let t := min θ (φ 2 (‖P‖/r))
  have h0 : 0 ≤ θ := sub_nonneg.mpr hγ
  have ht : 0 ≤ t := le_min h0 (arccos_nonneg _)
  have ht' : t ≤ θ := min_le_left _ _
  have htp : t ≤ φ 2 (‖P‖/r) := min_le_right _ _
  have htq : θ-t ≤ φ 2 (‖Q‖/r) := by
    unfold θ t γ
    rcases le_total (π/3 - arccos (cos (P.arg-Q.arg))) (φ 2 (‖P‖/r)) with h|h
    · rw [min_eq_left h,sub_self]
      exact arccos_nonneg _
    · rw [min_eq_right h]
      linarith
  let A := (‖P‖:ℂ)*ray 0
  let B := (‖Q‖:ℂ)*ray θ
  let Z := (↑(2*r):ℂ)*ray t
  have hA : dist Z A ^ 2 ≤ r^2 := by
    unfold Z A
    rw [ray_dist,sub_zero]
    exact φ_bound hr hP hP' ht htp
  have hB : dist Z B ^ 2 ≤ r^2 := by
    unfold Z B
    rw [ray_dist, show t-θ = -(θ-t) by ring,cos_neg]
    exact φ_bound hr hQ hQ' (by linarith) htq
  have hZ : ‖Z‖^2 = 4*r^2 := by
    unfold Z
    rw [ray_point_norm _ _ (by positivity)]
    ring
  have h := quadratic_bound hA hB hZ hl hl'
  have he : 2*dot A B = crossTerm P Q := by
    rw [← relative_direction (hr.trans hP) (hr.trans hQ)]
    unfold dot A B θ γ
    simp [ray,point, Complex.mul_re,Complex.mul_im]
    ring
  rw [he] at h
  unfold A B at h
  rw [ray_point_norm _ _ (norm_nonneg _),ray_point_norm _ _ (norm_nonneg _)] at h
  exact h

end
end GlobalOptimality.Critical
