module

public import Ritangle2020.GreenDomain
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Green's formula for simple Lipschitz loops, by horizontal slicing. -/
namespace Ritangle2020.Green
open Set Metric MeasureTheory Filter Excursions
open scoped ENNReal
noncomputable section

variable (A : Arc)

/-- Integrate the winding count along one regular horizontal line.
The finitely many points on the curve have zero measure. -/
theorem horizontal_slice (he : A.γ A.l = A.γ A.r) {p : Plane} (hp : p ∉ A.trace)
    (hb : Bornology.IsBounded (connectedComponentIn A.traceᶜ p)) {y : ℝ}
    (hy : regular A.l A.r (yCoord A) y) :
    (∑ t ∈ (regular_finite (y_continuous A) hy).toFinset,
      xCoord A t * orientation (deriv (yCoord A) t)) =
    ∫ x, (connectedComponentIn A.traceᶜ p).indicator (fun _ => (wind A p : ℝ)) (pt x y) := by
  let S := connectedComponentIn A.traceᶜ p
  let T := (regular_finite (y_continuous A) hy).toFinset
  let b := fun t => orientation (deriv (yCoord A) t)
  have ht (t : ℝ) (ht : t ∈ T) : t ∈ Icc A.l A.r ∧ yCoord A t = y :=
    (regular_finite (y_continuous A) hy).mem_toFinset.mp ht
  obtain ⟨R,hR⟩ := (A.compact.isBounded.union hb).subset_closedBall 0
  let L := -R-1
  have hL (u : Plane) (hu : u ∈ A.trace ∪ S) : L < u 0 := by
    have h := (PiLp.dist_apply_le u 0 0).trans (mem_closedBall.mp (hR hu))
    have h' : |u 0| ≤ R := by simpa [Real.dist_eq] using h
    unfold L
    linarith [(abs_le.mp h').1]
  have hlt (t : ℝ) (ht' : t ∈ T) : L < xCoord A t :=
    hL _ (Or.inl ⟨_,(ht t ht').1,rfl⟩)
  have hsum : ∑ t ∈ T, b t = 0 := by
    have h₁ : pt L y ∉ A.trace ∪ S := fun h => (hL _ h).false
    have h₂ : pt L y ∉ A.trace := fun h => h₁ (Or.inl h)
    have h₃ := wind_count A he h₂ hy
    rw [exterior_zero A he hp hb h₂ (fun h => h₁ (Or.inr h)),Int.cast_zero] at h₃
    refine (Finset.sum_congr rfl fun t h => ?_).trans h₃.symm
    exact (ite_eq_left (hlt t h)).symm
  let w := fun t => (Ico L (xCoord A t)).indicator (fun _ => b t)
  have hw (t : ℝ) (ht' : t ∈ T) : Integrable (w t) volume :=
    (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ico
  have hw' (t : ℝ) (ht' : t ∈ T) : (∫ x, w t x) = (xCoord A t-L) * b t := by
    rw [show w t = _ from rfl,integral_indicator_const _ measurableSet_Ico,Real.volume_real_Ico,
      max_eq_left (sub_nonneg.mpr (hlt t ht').le),smul_eq_mul]
  have hsum' : (∫ x, ∑ t ∈ T, w t x) = ∑ t ∈ T, xCoord A t * b t := by
    rw [integral_finsetSum _ hw, Finset.sum_congr rfl hw']
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hsum,mul_zero,sub_zero]
  change ∑ t ∈ T, xCoord A t * b t = _
  rw [← hsum']
  apply integral_congr_ae
  apply ae_iff.mpr
  apply measure_mono_null _ ((T.finite_toSet.image (xCoord A)).measure_zero volume)
  intro x hx
  by_contra hn
  apply hx
  have hnot : pt x y ∉ A.trace := by
    rintro ⟨t,ht',he'⟩
    exact hn ⟨t,(regular_finite (y_continuous A) hy).mem_toFinset.mpr
      ⟨ht',congrArg (fun z => z 1) he'⟩,congrArg (fun z => z 0) he'⟩
  have hpoint : (wind A (pt x y) : ℝ) = S.indicator (fun _ => (wind A p : ℝ)) (pt x y) := by
    by_cases h : pt x y ∈ S
    · rw [indicator_of_mem h,wind_const A he hp h]
    · rw [indicator_of_notMem h,exterior_zero A he hp hb hnot h,Int.cast_zero]
  change ∑ t ∈ T, w t x = S.indicator (fun _ => (wind A p : ℝ)) (pt x y)
  by_cases h : L ≤ x
  · rw [← hpoint,wind_count A he hnot hy]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h' : x < xCoord A t
    · exact (indicator_of_mem (show x ∈ Ico L (xCoord A t) from ⟨h,h'⟩) _).trans
        (ite_eq_left h').symm
    · exact (indicator_of_notMem (fun h'' : x ∈ Ico L (xCoord A t) => h' h''.2) _).trans
        (ite_eq_right h').symm
  · have hn' : pt x y ∉ S := fun h' => h (hL _ (Or.inr h')).le
    rw [indicator_of_notMem hn']
    exact Finset.sum_eq_zero fun t _ =>
      indicator_of_notMem (fun h' : x ∈ Ico L (xCoord A t) => h h'.1) _

/-- Fubini in the Cartesian coordinates of the Euclidean plane. -/
private theorem plane_integral {f : Plane → ℝ} (hf : Integrable f volume) :
    ∫ y, (∫ x, f (pt x y)) = (∫ z, f z) := by
  let E : ℝ × ℝ ≃ᵐ Plane :=
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hE : MeasurePreserving E volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp
      ((volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm _)
  have h₁ : Integrable (f ∘ E) (volume.prod volume) := (hE.integrable_comp hf.aestronglyMeasurable).mpr hf
  have h₂ := (integral_prod_symm (f ∘ E) h₁).symm.trans (hE.integral_comp' f)
  exact h₂

theorem signed_area (he : A.γ A.l = A.γ A.r) {p : Plane} (hp : p ∉ A.trace)
    (hb : Bornology.IsBounded (connectedComponentIn A.traceᶜ p)) :
    (∫ t in A.l..A.r, A.γ t 0 * deriv (fun t => A.γ t 1) t) =
      (volume (connectedComponentIn A.traceᶜ p)).toReal * (wind A p : ℝ) := by
  let S := connectedComponentIn A.traceᶜ p
  have hm : MeasurableSet S := A.compact.isClosed.isOpen_compl.connectedComponentIn.measurableSet
  have hf : Integrable (S.indicator (fun _ => (wind A p : ℝ))) volume :=
    (integrableOn_const hb.measure_lt_top.ne).integrable_indicator hm
  obtain ⟨u,hu,hu'⟩ := signed_slice (coordinate_lip A 1).choose_spec A.lt (x_continuous A)
  refine hu.symm.trans ?_
  calc
    (∫ y, u y) = ∫ y, (∫ x, S.indicator (fun _ => (wind A p : ℝ)) (pt x y)) := by
      apply integral_congr_ae
      filter_upwards [ae_regular (coordinate_lip A 1).choose_spec] with y hy
      exact (hu' y hy).trans (horizontal_slice A he hp hb hy)
    _ = ∫ z, S.indicator (fun _ => (wind A p : ℝ)) z := plane_integral hf
    _ = _ := by rw [integral_indicator_const _ hm,smul_eq_mul,measureReal_def]

end
end Ritangle2020.Green

namespace Ritangle2020.Excursions
open Set MeasureTheory

/-- Green's area formula for a simple Lipschitz loop. The choice of orientation
is immaterial when taking the absolute value of the line integral. -/
theorem Arc.green (A : Arc) (he : A.γ A.l = A.γ A.r) {p : Plane}
    (hp : p ∉ A.trace) (hb : Bornology.IsBounded (connectedComponentIn A.traceᶜ p)) :
    |∫ t in A.l..A.r, A.γ t 0 * deriv (fun t => A.γ t 1) t| =
      (volume (connectedComponentIn A.traceᶜ p)).toReal := by
  rw [Green.signed_area A he hp hb, abs_mul, Green.interior_unit A he hp hb,
    abs_of_nonneg ENNReal.toReal_nonneg, mul_one]

end Ritangle2020.Excursions

