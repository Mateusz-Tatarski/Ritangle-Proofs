import GlobalOptimality.Main
import GlobalOptimality.DiscFamilies

/-! # Radius statements in terms of the original family

These results use the initial, six-site and three-radius arguments.
Each is proved directly from its corresponding estimate.
-/

namespace GlobalOptimality
noncomputable section

theorem AdmissibleFamily.radii_eq (F : AdmissibleFamily) :
    Prod.snd '' F.discs = Set.range F.arrangement.radius := by
  have h : F.arrangement.discSet = F.discs := F.discs_recovered
  rw [← h]
  ext r
  constructor
  · rintro ⟨_,⟨i,a,b,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,⟨i,0,0,rfl⟩,rfl⟩

/-- Proposition 4.1 at the threshold 322 from the paper. -/
theorem proposition_4_1 (F : AdmissibleFamily) (hs : 322 ≤ F.score) :
    ∃ R : ℝ, IsGreatest (Prod.snd '' F.discs) R ∧ 75 < R := by
  rw [F.radii_eq]
  rw [← F.arrangement_score] at hs
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ F.arrangement.radius
    ⟨⟨0,F.arrangement.orbitCount_pos⟩,Finset.mem_univ _⟩
  have hm := fun j => hi j (Finset.mem_univ _)
  refine ⟨_,⟨⟨i,rfl⟩,?_⟩,Initial.largest_gt_75 hs i hm⟩
  rintro _ ⟨j,rfl⟩
  exact hm j

/-- Proposition 5.1, independent of any score assumption. -/
theorem proposition_5_1 (F : AdmissibleFamily) {d : ℂ × ℝ}
    (hd : d ∈ F.discs) (hR : 75 ≤ d.2) : ∃ e ∈ F.discs, e.2 < 1.7 := by
  have hh : d.2 ∈ Prod.snd '' F.discs := ⟨d,hd,rfl⟩
  rw [F.radii_eq] at hh
  obtain ⟨i,hi⟩ := hh
  obtain ⟨j,hj⟩ := F.arrangement.small_radius ⟨i,0,0⟩ (hR.trans_eq hi.symm)
  have he : F.arrangement.radius j ∈ Prod.snd '' F.discs := F.radii_eq.symm ▸ ⟨j,rfl⟩
  obtain ⟨e,he,he'⟩ := he
  exact ⟨e,he,he'.trans_lt hj⟩

theorem Candidate.family_radii {F : AdmissibleFamily} (C : Candidate F.arrangement) :
    Prod.snd '' F.discs = {C.classes.s,C.classes.r,C.classes.R} := by
  rw [F.radii_eq]
  ext r
  simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨j,rfl⟩
    exact C.sizes j
  rintro (rfl|rfl|rfl)
  · exact ⟨C.smallest,rfl⟩
  · exact ⟨C.middle,rfl⟩
  exact ⟨C.largest,rfl⟩

/-- Proposition 6.2 before imposing the small-radius cutoff. -/
theorem proposition_6_2 (F : AdmissibleFamily) (hs : bound ≤ F.score) :
    ∃ s r R : ℝ, Prod.snd '' F.discs = {s,r,R} ∧ s < r ∧ r < R ∧
      75 < R ∧ s < 1.7 ∧ 17/2 ≤ r^2 := by
  rw [← F.arrangement_score] at hs
  obtain ⟨C,hR,hr⟩ := F.arrangement.three_radii hs
  exact ⟨C.classes.s,C.classes.r,C.classes.R,C.family_radii,C.first,C.second,hR,C.small,hr⟩

/-- The three sizes of Proposition 6.2 and the bounds of Corollary 7.1. -/
theorem radius_reduction (F : AdmissibleFamily) (hs : bound ≤ F.score) :
    ∃ s r R : ℝ, Prod.snd '' F.discs = {s,r,R} ∧ s < r ∧ r < R ∧
      75 < R ∧ R < 900 ∧ 1/Real.sqrt 2 ≤ s ∧ s < 1.7 ∧ Real.sqrt (17/2) ≤ r := by
  rw [← F.arrangement_score] at hs
  obtain ⟨C,hR,h⟩ := F.arrangement.radius_reduction hs
  exact ⟨C.classes.s,C.classes.r,C.classes.R,C.family_radii,C.first,C.second,hR,h.upper,
    h.minimum,C.small,Real.sqrt_le_iff.mpr ⟨C.classes.hs'.le,h.middle⟩⟩

variable {A : Arrangement}

/-- The area stage uses only the verified tables and packing arguments.
It also gives the lower endpoint needed in the four-chord stage. -/
theorem Candidate.area_range (C : Candidate A) (hs : bound ≤ A.score) :
    Prices.AreaRange C := by
  have hrow := C.reduced hs
  have h8 := C.ratio packedBoundedCounts Florian.verified_eighth MeshCount.ratioMesh hs hrow
  exact Prices.verified.areas packedBoundedCounts Collar.two_large hs hrow h8.le

/-- Proposition 10.1, before the four-chord argument. -/
theorem proposition_10_1 (C : Candidate A) (hs : bound ≤ A.score) :
    110 < C.classes.R ∧ C.classes.R < 460 ∧ 1/Real.sqrt 2 ≤ C.classes.s ∧
    C.classes.s < 1 ∧ Real.sqrt (25/2) ≤ C.classes.r ∧ C.classes.r < 14 := by
  have h := C.area_range hs
  exact ⟨lt_trans (by norm_num) h.lower,h.upper,(C.reduced hs).minimum,h.small,
    Real.sqrt_le_iff.mpr ⟨C.classes.hs'.le,h.near⟩,h.far⟩

/-- Proposition 12.1, before the final area comparison. -/
theorem proposition_12_1 (C : Candidate A) (hs : bound ≤ A.score) :
    200 < C.classes.R ∧ C.classes.R < 345 := by
  have hrow := C.reduced hs
  have h8 := C.ratio packedBoundedCounts Florian.verified_eighth MeshCount.ratioMesh hs hrow
  have h := C.area_range hs
  exact ⟨h.lower, Prices.verified.chord packedBoundedCounts FourIndices.Arc.verified hs hrow h8.le h⟩


end
end GlobalOptimality
