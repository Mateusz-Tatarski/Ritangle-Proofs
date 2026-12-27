module

public import GlobalOptimality.CommonBoundary

@[expose] public section

namespace GlobalOptimality

/-- Two circles whose centre distance satisfies the triangle inequalities
have a common boundary point. -/
theorem circles_common_boundary {c d : ℂ} {R S : ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hD : 0 < dist c d)
    (h₁ : dist c d ≤ R+S) (h₂ : R ≤ dist c d+S) (h₃ : S ≤ dist c d+R) :
    ∃ z, dist z c = R ∧ dist z d = S := by
  let D := dist c d
  let x := (R^2+D^2-S^2)/(2*D)
  have hx : 2*D*x = R^2+D^2-S^2 := by
    unfold x
    field_simp [show D ≠ 0 from hD.ne']
  have hdR : (D-R)^2 ≤ S^2 := by
    have ha : |D-R| ≤ S := abs_le.mpr ⟨by linarith,by linarith⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hDR : S^2 ≤ (D+R)^2 := pow_le_pow_left₀ hS h₃ 2
  have hxR : x ≤ R := by
    by_contra! hh
    have hm := mul_pos (show 0 < 2*D by positivity) (sub_pos.mpr hh)
    nlinarith
  have hRx : -R ≤ x := by
    by_contra! hh
    have hm := mul_pos (show 0 < 2*D by positivity) (show 0 < -R-x by linarith)
    nlinarith
  have hsq : x^2 ≤ R^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨hRx,hxR⟩) 2
  let y := Real.sqrt (R^2-x^2)
  have hy : y^2 = R^2-x^2 := Real.sq_sqrt (sub_nonneg.mpr hsq)
  let u := ((D⁻¹:ℝ):ℂ)*(d-c)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      ← dist_eq_norm,dist_comm d c]
    exact inv_mul_cancel₀ hD.ne'
  have hdu : (D:ℂ)*u = d-c := by
    unfold u
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hD.ne', Complex.ofReal_one, one_mul]
  let z := c+u*point x y
  have hnc : dist z c = ‖point x y‖ := by
    rw [dist_eq_norm,show z-c = u*point x y by dsimp [z]; abel,norm_mul,hu,one_mul]
  have hnd : dist z d = ‖point (x-D) y‖ := by
    rw [dist_eq_norm,show z-d = u*point (x-D) y by
      have hp : point (x-D) y = point x y-(D:ℂ) := by apply Complex.ext <;> simp [point]
      rw [hp,mul_sub,mul_comm u (D:ℂ),hdu]
      dsimp [z]
      abel,
      norm_mul,hu,one_mul]
  have hs (a b : ℝ) : ‖point a b‖^2 = a^2+b^2 := by
    rw [← dist_zero_right,dist_sq_coordinates]
    simp [point]
  refine ⟨z,?_,?_⟩
  · rw [hnc]
    nlinarith [hs x y,norm_nonneg (point x y)]
  · rw [hnd]
    nlinarith [hs (x-D) y,norm_nonneg (point (x-D) y)]

/-- If every third disc is forbidden from sharing a point with the two
specified enlarged discs, those two discs have disjoint closed enlargements. -/
theorem Arrangement.enlarged_separation_of_forbidden_third (A : Arrangement)
    {d e : DiscAddress A} (hne : d ≠ e)
    (hforbid : ∀ f : DiscAddress A, f ≠ d → f ≠ e →
      ¬ ∃ z : ℂ, dist d.position z ≤ d.size+(707107:ℝ)/1000000 ∧
        dist e.position z ≤ e.size+(707107:ℝ)/1000000 ∧
        dist f.position z ≤ f.size+(707107:ℝ)/1000000) :
    d.size+e.size+2*((707107:ℝ)/1000000) < dist d.position e.position := by
  let h := (707107:ℝ)/1000000
  have hh : 0 < h := by norm_num [h]
  have hd : 0 < d.size := A.radius_pos d.index
  have he : 0 < e.size := A.radius_pos e.index
  have hsep := DiscAddress.separation hne
  by_contra! hbad
  change dist d.position e.position ≤ d.size+e.size+2*h at hbad
  obtain ⟨z,hz₁,hz₂⟩ := circles_common_boundary
    (c := d.position) (d := e.position) (R := d.size+h) (S := e.size+h)
    (by positivity) (by positivity) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨f,hfd,hfe,hfz⟩ := A.third_at_common_boundary hz₁ hz₂
  exact hforbid f hfd hfe ⟨z,by simpa only [dist_comm, h] using hz₁.le,
    by simpa only [dist_comm,h] using hz₂.le,by simpa only [dist_comm] using hfz⟩

end GlobalOptimality

end
