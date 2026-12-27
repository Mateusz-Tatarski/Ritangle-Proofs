module

public import GlobalOptimality.SectorSide
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

open Achievability

namespace GlobalOptimality

/-- A triangle in coordinates normal to its outer side, with the radial
edges removed. The open radial edges do not affect its area. -/
noncomputable def sideTriangle (d x y : ℝ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹'
    regionBetween (fun s => s*x) (fun s => s*y) (Ioc 0 d)

theorem sideTriangle_measurable (d x y : ℝ) : MeasurableSet (sideTriangle d x y) := by
  apply MeasurableSet.preimage _ Complex.measurableEquivRealProd.measurable
  exact measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioc

/-- Lebesgue area of the side triangle in its normal coordinates. -/
theorem sideTriangle_volume {d x y : ℝ} (hd : 0 ≤ d) (hxy : x ≤ y) :
    volume (sideTriangle d x y) = ENNReal.ofReal (d^2*(y-x)/2) := by
  let f := fun s : ℝ => s*x
  let g := fun s : ℝ => s*y
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hm : MeasurableSet (regionBetween f g (Ioc 0 d)) :=
    measurableSet_regionBetween hf.measurable hg.measurable measurableSet_Ioc
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet
  change volume (sideTriangle d x y) = (volume.prod volume) (regionBetween f g (Ioc 0 d)) at h
  rw [h, volume_regionBetween_eq_integral hf.integrableOn_Ioc hg.integrableOn_Ioc
    measurableSet_Ioc (fun s hs => mul_le_mul_of_nonneg_left hxy hs.1.le)]
  congr 1
  have he : (g-f) = fun s : ℝ => s*(y-x) := by
    ext s
    simp [f,g]
    ring
  rw [he,← intervalIntegral.integral_of_le hd,intervalIntegral.integral_mul_const,integral_id]
  ring

/-- One side in the fan of a cell. The tangential entries are divided by
the distance to the supporting line. -/
structure SectorSide where
  normal : ℝ
  left : ℝ
  right : ℝ

noncomputable def SectorSide.angle (s : SectorSide) : ℝ :=
  Real.arctan s.right - Real.arctan s.left

noncomputable def SectorSide.area (s : SectorSide) : ℝ :=
  s.normal^2*(s.right-s.left)/2

/-- Sum the supporting-line estimate over a complete side fan. This
takes the angle sum as input, so it can also be applied to a subfan with
a known total angle. -/
theorem sector_sum_area {ι : Type*} (I : Finset ι) (side : ι → SectorSide)
    {r a θ : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hs : ∀ i ∈ I, let z := side i
      r ≤ z.normal ∧ z.left ≤ z.right ∧
      r^2*(1+a^2) ≤ z.normal^2*(1+z.left^2) ∧
      r^2*(1+a^2) ≤ z.normal^2*(1+z.right^2))
    (hangle : (∑ i ∈ I, (side i).angle) = θ) :
    sectorRatio a*(r^2*θ/2) ≤ ∑ i ∈ I, (side i).area := by
  have h := Finset.sum_le_sum (s := I) (fun i hi =>
    sector_triangle_area hr ha (hs i hi).1 (hs i hi).2.1 (hs i hi).2.2.1 (hs i hi).2.2.2)
  change (∑ i ∈ I, sectorRatio a*(r^2*(side i).angle/2)) ≤ _ at h
  have he : (∑ i ∈ I, sectorRatio a*(r^2*(side i).angle/2)) =
      sectorRatio a*(r^2*θ/2) := by
    rw [← hangle]
    simp only [Finset.mul_sum,Finset.sum_div]
  rwa [he] at h

/-- The local area inequality supplied by a full fan around the centre. -/
theorem sector_full_fan_area {ι : Type*} (I : Finset ι) (side : ι → SectorSide)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hs : ∀ i ∈ I, let z := side i
      r ≤ z.normal ∧ z.left ≤ z.right ∧
      r^2*(1+a^2) ≤ z.normal^2*(1+z.left^2) ∧
      r^2*(1+a^2) ≤ z.normal^2*(1+z.right^2))
    (hangle : (∑ i ∈ I, (side i).angle) = 2*Real.pi) :
    Real.pi*r^2*sectorRatio a ≤ ∑ i ∈ I, (side i).area := by
  have h := sector_sum_area I side hr ha hs hangle
  linarith only [h,show sectorRatio a*(r^2*(2*Real.pi)/2)=Real.pi*r^2*sectorRatio a by ring]

end GlobalOptimality

end
