module

public import GlobalOptimality.PowerCellMeasure

@[expose] public section

open Set MeasureTheory
open scoped Pointwise ENNReal BigOperators

open Achievability

namespace GlobalOptimality

noncomputable section

def DiscAddress.translate {A : Arrangement} (d : DiscAddress A) (g : ℤ × ℤ) : DiscAddress A :=
  ⟨d.index,d.i+g.1,d.j+g.2⟩

@[simp] theorem DiscAddress.translate_index {A : Arrangement} (d : DiscAddress A) (g : ℤ × ℤ) :
    (d.translate g).index = d.index := rfl

theorem DiscAddress.translate_position {A : Arrangement} (d : DiscAddress A) (g : ℤ × ℤ) :
    (d.translate g).position = A.periodTranslation g+d.position := by
  change A.centre d.index+((d.i+g.1:ℤ):ℂ)*A.u+((d.j+g.2:ℤ):ℂ)*A.v =
    A.periodPoint g.1 g.2+d.position
  rw [A.periodPoint_eq]
  unfold DiscAddress.position
  push_cast
  ring

@[simp] theorem DiscAddress.translate_cancel {A : Arrangement} (d : DiscAddress A) (g : ℤ × ℤ) :
    (d.translate (-g)).translate g = d := by
  rcases d with ⟨i,a,b⟩
  simp [DiscAddress.translate]

theorem Arrangement.powerCell_translate_iff (A : Arrangement) (I : Finset (Fin A.orbitCount))
    (ρ : Fin A.orbitCount → ℝ) (d : DiscAddress A) (g : ℤ × ℤ) (x : ℂ) :
    x ∈ A.powerCell I ρ d ↔ A.periodTranslation g+x ∈ A.powerCell I ρ (d.translate g) := by
  constructor
  · intro hx e he
    obtain ⟨f,rfl⟩ : ∃ f : DiscAddress A, f.translate g = e :=
      ⟨e.translate (-g),e.translate_cancel g⟩
    simp only [DiscAddress.translate_index,DiscAddress.translate_position,discPower,dist_add_left]
    exact hx f he
  · intro hx e he
    have h := hx (e.translate g) he
    simpa only [DiscAddress.translate_index,DiscAddress.translate_position,discPower,dist_add_left] using h

/-- Over one representative per selected orbit, the full power-cell areas
sum to the physical area of a period cell. Boundaries have measure zero. -/
theorem Arrangement.powerCell_volume_sum (A : Arrangement) (I : Finset (Fin A.orbitCount))
    (hI : I.Nonempty) (ρ : Fin A.orbitCount → ℝ) :
    (∑ i ∈ I, volume (A.powerCell I ρ (DiscAddress.mk i 0 0))) = ENNReal.ofReal A.cellArea := by
  letI := A.translationAction
  letI : MeasurableConstVAdd (ℤ × ℤ) ℂ := ⟨fun g => by
    change Measurable (fun x : ℂ => A.periodTranslation g+x)
    fun_prop⟩
  letI : VAddInvariantMeasure (ℤ × ℤ) ℂ volume := ⟨fun g _ hs => by
    change volume ((fun x : ℂ => A.periodTranslation g+x) ⁻¹' _) = _
    exact (measurePreserving_add_left volume (A.periodTranslation g)).measure_preimage
      hs.nullMeasurableSet⟩
  let C := fun i => A.powerCell I ρ (DiscAddress.mk i 0 0)
  let U := ⋃ i ∈ I, C i
  have hU : MeasurableSet U := MeasurableSet.biUnion (Finset.countable_toSet _)
    (fun _ _ => (A.powerCell_closed I ρ _).measurableSet)
  have hC : (↑I : Set (Fin A.orbitCount)).Pairwise (Function.onFun (AEDisjoint volume) C) := by
    intro i hi j hj hij
    exact A.powerCell_aedisjoint I ρ hi hj (fun h => hij (congrArg DiscAddress.index h))
  have hvolU : volume U = ∑ i ∈ I, volume (C i) :=
    measure_biUnion_finset₀ hC (fun _ _ => (A.powerCell_closed I ρ _).measurableSet.nullMeasurableSet)
  let V := fun g : ℤ × ℤ => (g +ᵥ U) ∩ A.periodCell
  have hV (g : ℤ × ℤ) : g +ᵥ U =
      ⋃ i ∈ I, A.powerCell I ρ (DiscAddress.mk i g.1 g.2) := by
    ext x
    rw [Set.mem_vadd_set]
    simp only [mem_iUnion]
    constructor
    · rintro ⟨y,hy,rfl⟩
      change y ∈ ⋃ i ∈ I, C i at hy
      simp only [mem_iUnion] at hy
      obtain ⟨i,hi,hy⟩ := hy
      have hh := (A.powerCell_translate_iff I ρ ⟨i,0,0⟩ g y).mp hy
      have haddr : (DiscAddress.mk i 0 0).translate g = DiscAddress.mk i g.1 g.2 := by
        simp [DiscAddress.translate]
      rw [haddr] at hh
      exact ⟨i,hi,hh⟩
    · rintro ⟨i,hi,hi'⟩
      let y := x-A.periodTranslation g
      have hxy : A.periodTranslation g+y=x := by dsimp [y]; abel
      have haddr : (DiscAddress.mk i 0 0).translate g = DiscAddress.mk i g.1 g.2 := by
        simp [DiscAddress.translate]
      refine ⟨y,?_,hxy⟩
      change y ∈ ⋃ i ∈ I, C i
      simp only [mem_iUnion]
      refine ⟨i,hi,(A.powerCell_translate_iff I ρ ⟨i,0,0⟩ g y).mpr ?_⟩
      rwa [hxy,haddr]
  have hmeasV (g : ℤ × ℤ) : MeasurableSet (V g) := by
    change MeasurableSet ((g +ᵥ U) ∩ A.periodCell)
    rw [hV]
    exact (MeasurableSet.biUnion (Finset.countable_toSet _)
      (fun _ _ => (A.powerCell_closed I ρ _).measurableSet)).inter A.periodCell_measurable
  have hdisV : Pairwise (Function.onFun (AEDisjoint volume) V) := by
    intro g k hgk
    change AEDisjoint volume ((g +ᵥ U) ∩ A.periodCell) ((k +ᵥ U) ∩ A.periodCell)
    apply AEDisjoint.mono _ inter_subset_left inter_subset_left
    rw [hV,hV]
    simp only [AEDisjoint.iUnion_left_iff,AEDisjoint.iUnion_right_iff]
    intro i hi j hj
    exact A.powerCell_aedisjoint I ρ hj hi (fun h =>
      hgk (Prod.ext (congrArg DiscAddress.i h) (congrArg DiscAddress.j h)))
  have hcover : (⋃ g, V g) = A.periodCell := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨g,_,hx⟩
      exact hx
    · intro hx
      obtain ⟨d,hi,hd⟩ := A.exists_powerCell I hI ρ x
      refine ⟨(d.i,d.j),?_,hx⟩
      rw [hV]
      simp only [mem_iUnion]
      exact ⟨d.index,hi,hd⟩
  have htsum := A.periodCell_fundamental.measure_eq_tsum U
  change volume U = ∑' g : ℤ × ℤ, volume (V g) at htsum
  rw [← measure_iUnion₀ hdisV (fun g => (hmeasV g).nullMeasurableSet),hcover,
    A.periodCell_volume] at htsum
  exact hvolU.symm.trans htsum

/-- Summing certified lower area contributions of individual power cells
bounds their total by the period area. -/
theorem Arrangement.powerCell_lower_bounds_sum (A : Arrangement) (I : Finset (Fin A.orbitCount))
    (hI : I.Nonempty) (ρ cost : Fin A.orbitCount → ℝ)
    (hnonneg : ∀ i ∈ I, 0 ≤ cost i)
    (hlower : ∀ i ∈ I, ENNReal.ofReal (cost i) ≤
      volume (A.powerCell I ρ (DiscAddress.mk i 0 0))) :
    ∑ i ∈ I, cost i ≤ A.cellArea := by
  apply (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp
  change ENNReal.ofReal (∑ i ∈ I, cost i) ≤ ENNReal.ofReal A.cellArea
  rw [ENNReal.ofReal_sum_of_nonneg hnonneg,← A.powerCell_volume_sum I hI ρ]
  exact Finset.sum_le_sum hlower

end

end GlobalOptimality

end
