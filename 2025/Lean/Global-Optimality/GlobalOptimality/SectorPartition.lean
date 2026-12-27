module

public import GlobalOptimality.PhysicalSector
public import GlobalOptimality.UnitSector

@[expose] public section

open Set MeasureTheory
open scoped ENNReal BigOperators

open Achievability

namespace GlobalOptimality

/-- A side's unit angular sector translated and rotated into the plane
of its physical triangle. -/
noncomputable def physicalUnitSector (c e : ℂ) (x y : ℝ) : Set ℂ :=
  normalFrame c e ⁻¹' unitAngularSector (Real.arctan x) (Real.arctan y)

theorem physicalUnitSector_volume {c e : ℂ} (hne : c ≠ e) {x y : ℝ} (hxy : x ≤ y) :
    volume (physicalUnitSector c e x y) =
      ENNReal.ofReal ((Real.arctan y-Real.arctan x)/2) := by
  rw [physicalUnitSector,(normalFrame_measurePreserving hne).measure_preimage
    (unitAngularSector_measurable _ _).nullMeasurableSet]
  apply unitAngularSector_volume
  · linarith [Real.neg_pi_div_two_lt_arctan x,Real.pi_pos]
  · linarith [Real.arctan_lt_pi_div_two y,Real.pi_pos]
  · exact Real.arctan_mono hxy

/-- A finite family of physical side triangles and their unit sectors.
The geometric inputs are the triangle partition and angular coverage up
to a null set; all numerical area and angle bounds are derived. -/
theorem cell_area_of_sector_partition {ι : Type*} (I : Finset ι)
    (cell : Set ℂ) (c : ℂ) (normal : ι → ℂ) (side : ι → SectorSide)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hs : ∀ i ∈ I, let z := side i
      c ≠ normal i ∧ r ≤ z.normal ∧ z.left ≤ z.right ∧
      r^2*(1+a^2) ≤ z.normal^2*(1+z.left^2) ∧
      r^2*(1+a^2) ≤ z.normal^2*(1+z.right^2))
    (hsub : ∀ i ∈ I, physicalSideTriangle c (normal i)
      (side i).normal (side i).left (side i).right ⊆ cell)
    (hdis : (↑I : Set ι).Pairwise (Function.onFun (AEDisjoint volume)
      (fun i => physicalSideTriangle c (normal i) (side i).normal (side i).left (side i).right)))
    (hcover : Metric.ball c 1 ≤ᵐ[volume]
      ⋃ i ∈ I, physicalUnitSector c (normal i) (side i).left (side i).right) :
    ENNReal.ofReal (Real.pi*r^2*sectorRatio a) ≤ volume cell := by
  let T := fun i => physicalSideTriangle c (normal i) (side i).normal (side i).left (side i).right
  let W := fun i => physicalUnitSector c (normal i) (side i).left (side i).right
  have hangle : ∀ i ∈ I, 0 ≤ (side i).angle :=
    fun i hi => sub_nonneg.mpr (Real.arctan_mono (hs i hi).2.2.1)
  have hangleSum :
      Real.pi ≤ ∑ i ∈ I, (side i).angle/2 := by
    have hh : volume (Metric.ball c 1) ≤ ∑ i ∈ I, volume (W i) :=
      (measure_mono_ae hcover).trans (measure_biUnion_finset_le I W)
    rw [metric_ball_area c zero_le_one,one_pow,mul_one] at hh
    have he : (∑ i ∈ I, volume (W i)) =
        ENNReal.ofReal (∑ i ∈ I, (side i).angle/2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => div_nonneg (hangle i hi) (by norm_num))]
      exact Finset.sum_congr rfl fun i hi =>
        physicalUnitSector_volume (hs i hi).1 (hs i hi).2.2.1
    rw [he] at hh
    exact (ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun i hi => div_nonneg (hangle i hi) (by norm_num))).1 hh
  have hlocal := sector_sum_area I side hr ha (fun i hi => (hs i hi).2)
    (θ := ∑ i ∈ I, (side i).angle) rfl
  have hfactor : 0 ≤ sectorRatio a*r^2 :=
    mul_nonneg (div_nonneg ha.le (Real.arctan_pos.mpr ha).le) (sq_nonneg r)
  have hcost : Real.pi*r^2*sectorRatio a ≤ ∑ i ∈ I, (side i).area := by
    rw [← Finset.sum_div] at hangleSum
    have h := mul_le_mul_of_nonneg_left hangleSum hfactor
    nlinarith only [h,hlocal]
  have hT (i : ι) (_ : i ∈ I) : NullMeasurableSet (T i) volume := by
    exact ((sideTriangle_measurable _ _ _).preimage
      (by unfold normalFrame; fun_prop : Measurable (normalFrame c (normal i)))).nullMeasurableSet
  calc
    _ ≤ ENNReal.ofReal (∑ i ∈ I, (side i).area) := ENNReal.ofReal_le_ofReal hcost
    _ = ∑ i ∈ I, volume (T i) := by
      have hn : ∀ i ∈ I, 0 ≤ (side i).area := fun i hi =>
        div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hs i hi).2.2.1)) (by norm_num)
      rw [ENNReal.ofReal_sum_of_nonneg hn]
      exact Finset.sum_congr rfl fun i hi =>
        (physicalSideTriangle_volume (hs i hi).1 (hr.le.trans (hs i hi).2.1)
          (hs i hi).2.2.1).symm
    _ = volume (⋃ i ∈ I, T i) := (measure_biUnion_finset₀ hdis hT).symm
    _ ≤ volume cell := measure_mono (by
      intro x hx
      simp only [mem_iUnion] at hx
      obtain ⟨i,hi,hxi⟩ := hx
      exact hsub i hi hxi)

end GlobalOptimality

end
