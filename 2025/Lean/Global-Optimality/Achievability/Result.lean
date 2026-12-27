module

public import Achievability.Counting

/-! # The achievability theorem
A periodic covering is given by a finite indexed list of disc representatives and
the two independent period vectors (2R,0) and (R,H). All translates are included.
The final theorem packages the score limit with the geometric admissibility proof.
-/

open Filter
open scoped Topology

@[expose] public section

namespace Achievability

noncomputable section

/-- An admissible periodic covering with integer triangular-form periods. Positive
R and H ensure that the two generators are independent. Separation of distinct
translated indices ensures packing and that every index counts one disc orbit. -/
structure PeriodicCover where
  R : ℤ
  H : ℤ
  radius_pos : 0 < R
  height_pos : 0 < H
  Index : Type
  indexFintype : Fintype Index
  reference : Index → ℂ × ℝ
  r₁ : ℝ
  r₂ : ℝ
  r₃ : ℝ
  positive : ∀ k, 0 < (reference k).2
  three_radii : ∀ k, (reference k).2 = r₁ ∨ (reference k).2 = r₂ ∨ (reference k).2 = r₃
  separated : ∀ (k l : Index) (i j u v : ℤ), k ≠ l ∨ i ≠ u ∨ j ≠ v →
    (reference k).2 + (reference l).2 ≤
      dist ((reference k).1 + large R H i j) ((reference l).1 + large R H u v)
  covers : ∀ x y : ℤ, ∃ (k : Index) (i j : ℤ),
    dist (grid x y) ((reference k).1 + large R H i j) ≤ (reference k).2

/-- Distinct translated disc indices have disjoint open interiors. -/
theorem PeriodicCover.interiors_disjoint (C : PeriodicCover)
    (k l : C.Index) (i j u v : ℤ) (h : k ≠ l ∨ i ≠ u ∨ j ≠ v) :
    Disjoint
      (Metric.ball ((C.reference k).1 + large C.R C.H i j) (C.reference k).2)
      (Metric.ball ((C.reference l).1 + large C.R C.H u v) (C.reference l).2) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have h₁ := Metric.mem_ball.mp hz
  have h₂ := Metric.mem_ball.mp hz'
  rw [dist_comm] at h₁
  linarith [C.separated k l i j u v h,
    dist_triangle ((C.reference k).1 + large C.R C.H i j) z
      ((C.reference l).1 + large C.R C.H u v)]


/-- The area is the determinant of the period generators, and also the number
of grid classes. The denominator counts the disc orbits. -/
def PeriodicCover.P (C : PeriodicCover) : ℝ :=
  (2 * (C.R : ℝ) * (C.H : ℝ)) / (@Fintype.card C.Index C.indexFintype : ℝ)

/-- The coverings from the paper, with an explicit common positive repair radius. -/
def construction (m : ℕ) : PeriodicCover where
  R := coarseRadius m
  H := coarseHeight m
  radius_pos := by linarith [coarseRadius_ge m]
  height_pos := coarseHeight_pos m
  Index := DiscIndex m
  indexFintype := inferInstance
  reference := referenceDisc m
  r₁ := coarseRadius m
  r₂ := smallRadius
  r₃ := repairRadius (coarseRadius m)
  positive := fun k => family_radius_pos m (referenceDisc_mem m k)
  three_radii := fun k => disc_radius_options (referenceDisc_mem m k)
  separated := by
    intro k l i j u v h
    have hk := family_periodic m i j (referenceDisc_mem m k)
    have hl := family_periodic m u v (referenceDisc_mem m l)
    apply family_separated m hk hl
    intro he
    have hc := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    have hkl := referenceDisc_unique m k l i j u v hc hr
    subst l
    have hp : period m i j = period m u v := add_left_cancel hc
    obtain ⟨hi,hj⟩ := period_injective m hp
    exact h.elim (fun hh => hh rfl) (fun hh => hh.elim (fun h' => h' hi) (fun h' => h' hj))
  covers := by
    intro x y
    obtain ⟨c,r,hd,hc⟩ := family_covers m x y
    obtain ⟨k,i,j,hk,hr⟩ := referenceDisc_complete m hd
    refine ⟨k, i, j, ?_⟩
    change dist (grid x y) ((referenceDisc m k).1 + period m i j) ≤ (referenceDisc m k).2
    rwa [← hk, ← hr]

theorem construction_score (m : ℕ) : (construction m).P = familyScore m := by
  rw [familyScore_orbit_ratio, gridBox_area]
  change 2 * (coarseRadius m : ℝ) * (coarseHeight m : ℝ) /
    (Fintype.card (DiscIndex m) : ℝ) = area m / (Fintype.card (DiscIndex m) : ℝ)
  rw [cast_coarseRadius, cast_coarseHeight]
  rfl

/-- The full rate in Theorem 1.1, with the paper's index equal to m + 1. -/
theorem achievability_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      |(construction m).P - target| ≤ C / ((m : ℝ) + 1) := by
  obtain ⟨C, hC, h⟩ := score_error familyCountingEstimates
  refine ⟨C / 30, by positivity, ?_⟩
  filter_upwards [h] with m hm
  rw [construction_score]
  rwa [div_div, ← radius]


/-- Theorem 1.1 of the paper, for a sequence of genuine admissible coverings. -/
theorem achievability_limit :
    Tendsto (fun m => (construction m).P) atTop (𝓝 target) := by
  simp only [construction_score]
  exact score_tendsto familyCountingEstimates

/-- Every score below 30/(1 - π/(2√3)) is exceeded by an admissible covering. -/
theorem exists_periodic_cover_above {p : ℝ}
    (hp : p < 30 / (1 - Real.pi / (2 * Real.sqrt 3))) :
    ∃ C : PeriodicCover, p < C.P := by
  obtain ⟨m, hm⟩ := (achievability_limit.eventually (Ioi_mem_nhds hp)).exists
  exact ⟨construction m, hm⟩

end

end Achievability

end
