module

public import GlobalOptimality.CoverageDensity

@[expose] public section

open scoped BigOperators

namespace GlobalOptimality

noncomputable section

def Arrangement.discDensity (A : Arrangement) : ℝ :=
  (A.orbitCount:ℝ)/A.cellArea

def Arrangement.areaFraction (A : Arrangement) (I : Finset (Fin A.orbitCount)) : ℝ :=
  (∑ i ∈ I, Real.pi*(A.radius i)^2)/A.cellArea

theorem Arrangement.cellArea_pos (A : Arrangement) : 0 < A.cellArea :=
  abs_pos.mpr A.det_ne

theorem Arrangement.discDensity_eq (A : Arrangement) : A.discDensity = A.score⁻¹ := by
  simp [Arrangement.discDensity,Arrangement.score,inv_div]

theorem Arrangement.areaFraction_bounds (A : Arrangement) (I : Finset (Fin A.orbitCount)) :
    0 ≤ A.areaFraction I ∧ A.areaFraction I ≤ 1 := by
  unfold Arrangement.areaFraction
  exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) A.cellArea_pos.le,
    (div_le_one A.cellArea_pos).mpr (A.periodic_original_area I)⟩

/-- Convert the exact per-orbit capacity sum to density form. The weight
may vary by orbit, so it can encode any of the capacity plateaus. -/
theorem Arrangement.coverage_density_weighted (A : Arrangement)
    (K : Fin A.orbitCount → ℕ) (k : ℝ) (weight : Fin A.orbitCount → ℝ)
    (hcap : ∀ i g, (discSiteFinset (A.orbitPosition i g) (A.radius i)).card ≤ K i)
    (hweight : ∀ i, (K i:ℝ) ≤ k+weight i*(Real.pi*(A.radius i)^2)) :
    1 ≤ k*A.discDensity+∑ i, weight i*(Real.pi*(A.radius i)^2/A.cellArea) := by
  have hsum := (A.cellArea_le_capacity_sum K hcap).trans
    (Finset.sum_le_sum fun i _ => hweight i)
  have hnorm : 1 ≤ (∑ i, (k+weight i*(Real.pi*(A.radius i)^2)))/A.cellArea :=
    (le_div_iff₀ A.cellArea_pos).2 (by simpa using hsum)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    add_div,Finset.sum_div] at hnorm
  simp only [nsmul_eq_mul] at hnorm
  convert hnorm using 1
  unfold Arrangement.discDensity
  simp only [mul_div_assoc]
  ring

/-- The two-coarse-class coverage inequality, with explicitly disjoint
sets of medium and large orbits. The complement uses the base capacity k. -/
theorem Arrangement.coverage_three_classes (A : Arrangement)
    (I J : Finset (Fin A.orbitCount)) (hd : Disjoint I J)
    (K : Fin A.orbitCount → ℕ) (k BM BR : ℝ)
    (hcap : ∀ i g, (discSiteFinset (A.orbitPosition i g) (A.radius i)).card ≤ K i)
    (hmedium : ∀ i ∈ I, (K i:ℝ) ≤ k+BM*(Real.pi*(A.radius i)^2))
    (hlarge : ∀ i ∈ J, (K i:ℝ) ≤ k+BR*(Real.pi*(A.radius i)^2))
    (hsmall : ∀ i, i ∉ I → i ∉ J → (K i:ℝ) ≤ k) :
    1 ≤ k*A.discDensity+BM*A.areaFraction I+BR*A.areaFraction J := by
  classical
  let w := fun i => (if i ∈ I then BM else 0)+(if i ∈ J then BR else 0)
  have hweight : ∀ i, (K i:ℝ) ≤ k+w i*(Real.pi*(A.radius i)^2) := by
    intro i
    by_cases hI : i ∈ I
    · have hJ : i ∉ J := fun h => Finset.disjoint_left.mp hd hI h
      simpa [w,hI,hJ] using hmedium i hI
    · by_cases hJ : i ∈ J
      · simpa [w,hI,hJ] using hlarge i hJ
      · simpa [w,hI,hJ] using hsmall i hI hJ
  have h := A.coverage_density_weighted K k w hcap hweight
  have hsum : (∑ i, w i*(Real.pi*(A.radius i)^2/A.cellArea)) =
      BM*A.areaFraction I+BR*A.areaFraction J := by
    unfold w Arrangement.areaFraction
    simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,mul_div_assoc,
      Finset.mul_sum,Finset.sum_div]
    rw [← Finset.sum_filter,← Finset.sum_filter]
    simp
  rw [hsum] at h
  linarith


end
end GlobalOptimality

end
