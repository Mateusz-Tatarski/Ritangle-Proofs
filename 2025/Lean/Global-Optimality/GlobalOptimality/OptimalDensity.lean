import GlobalOptimality.Main
import GlobalOptimality.DiscFamilies

/-! # The score and the number of discs per unit area

The score statement is Theorem 1.1. Taking reciprocals yields the
infimum of the number density stated in the abstract. Both conclusions
also hold with an unindexed family of closed discs as the input.
-/

namespace GlobalOptimality
noncomputable section

/-- Check all the digits of the approximation printed in Theorem 1.1. -/
theorem bound_decimal : 322.233056580283 < bound ∧ bound < 322.233056580284 := by
  have h : 0 < 2 * Real.sqrt 3 := by positivity
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hl : 1.73205080756887729352 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hu : Real.sqrt 3 < 1.73205080756887729353 := by nlinarith
  have h₁ : 0.9068996821171089252 < Real.pi / (2 * Real.sqrt 3) :=
    (lt_div_iff₀ h).mpr (by linarith only [hu, Real.pi_gt_d20])
  have h₂ : Real.pi / (2 * Real.sqrt 3) < 0.9068996821171089254 :=
    (div_lt_iff₀ h).mpr (by linarith only [hl, Real.pi_lt_d20])
  have hp : 0 < 1 - Real.pi / (2 * Real.sqrt 3) := by linarith only [h₂]
  unfold bound
  exact ⟨(lt_div_iff₀ hp).mpr (by linarith only [h₁]),
    (div_lt_iff₀ hp).mpr (by linarith only [h₂])⟩

def densityBound : ℝ := (1 - Real.pi / (2 * Real.sqrt 3)) / 30

theorem densityBound_eq : densityBound = 1 / bound := by
  rw [bound, one_div, inv_div, densityBound]

theorem densityBound_pos : 0 < densityBound := by
  rw [densityBound_eq]
  exact one_div_pos.mpr (by linarith [bound_gt])

private theorem density_score (A : Arrangement) : A.discDensity = 1 / A.score := by
  rw [one_div,A.discDensity_eq]

theorem exists_density_lt {d : ℝ} (hd : densityBound < d) :
    ∃ A : Arrangement, A.discDensity < d := by
  have h := one_div_lt_one_div_of_lt densityBound_pos hd
  rw [densityBound_eq, one_div_one_div] at h
  obtain ⟨A,hA⟩ := exists_score_gt h
  refine ⟨A, ?_⟩
  rw [density_score]
  simpa only [one_div_one_div] using
    one_div_lt_one_div_of_lt (one_div_pos.mpr (densityBound_pos.trans hd)) hA

theorem family_densities :
    Set.range AdmissibleFamily.density = Set.range Arrangement.discDensity := by
  ext d
  constructor
  · rintro ⟨F,rfl⟩
    exact ⟨F.arrangement,rfl⟩
  rintro ⟨A,rfl⟩
  exact ⟨A.family,by rw [AdmissibleFamily.density,A.family_orbit_count]; rfl⟩

theorem Arrangement.density_gt (A : Arrangement) : densityBound < A.discDensity := by
  rw [densityBound_eq,density_score]
  exact one_div_lt_one_div_of_lt A.score_pos A.score_lt_bound

/-- Strict inequality, the greatest lower bound, its value and nonattainment. -/
theorem density_optimality :
    (∀ A : Arrangement, densityBound < A.discDensity) ∧
    IsGLB (Set.range Arrangement.discDensity) densityBound ∧
    sInf (Set.range Arrangement.discDensity) = densityBound ∧
    densityBound ∉ Set.range Arrangement.discDensity := by
  have h : IsGLB (Set.range Arrangement.discDensity) densityBound := by
    constructor
    · rintro _ ⟨A,rfl⟩
      exact A.density_gt.le
    intro d hd
    by_contra! h
    obtain ⟨A,hA⟩ := exists_density_lt h
    exact hA.not_ge (hd ⟨A,rfl⟩)
  refine ⟨Arrangement.density_gt,h,h.sInf_eq,?_⟩
  rintro ⟨A,hA⟩
  exact A.density_gt.ne hA.symm

/-- Theorem 1.1 for periodic sets of discs with finitely many orbits. -/
theorem family_optimality :
    (∀ F : AdmissibleFamily, F.score < bound) ∧
    (∀ p : ℝ, p < bound → ∃ F : AdmissibleFamily, p < F.score) ∧
    IsLUB (Set.range AdmissibleFamily.score) bound ∧
    sSup (Set.range AdmissibleFamily.score) = bound ∧
    bound ∉ Set.range AdmissibleFamily.score := by
  rw [family_scores]
  refine ⟨fun F => F.arrangement_score ▸ F.arrangement.score_lt_bound,?_, global_optimality.2⟩
  intro p hp
  obtain ⟨A,hA⟩ := exists_score_gt hp
  exact ⟨A.family,by rwa [A.family_score]⟩

/-- Number density in the set formulation, using the actual orbit count. -/
theorem family_density_optimality :
    (∀ F : AdmissibleFamily, densityBound < F.density) ∧
    (∀ d : ℝ, densityBound < d → ∃ F : AdmissibleFamily, F.density < d) ∧
    IsGLB (Set.range AdmissibleFamily.density) densityBound ∧
    sInf (Set.range AdmissibleFamily.density) = densityBound ∧
    densityBound ∉ Set.range AdmissibleFamily.density := by
  rw [family_densities]
  refine ⟨fun F => F.arrangement.density_gt,?_,density_optimality.2⟩
  intro d hd
  obtain ⟨A,hA⟩ := exists_density_lt hd
  have h : A.discDensity ∈ Set.range AdmissibleFamily.density := by
    rw [family_densities]
    exact ⟨A,rfl⟩
  obtain ⟨F,hF⟩ := h
  exact ⟨F,by rwa [hF]⟩

end
end GlobalOptimality
