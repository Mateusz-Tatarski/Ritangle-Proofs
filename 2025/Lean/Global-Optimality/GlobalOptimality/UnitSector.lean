module

public import GlobalOptimality.SectorFan
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace GlobalOptimality

/-- A unit sector with its bounding rays removed. -/
def unitAngularSector (a b : ℝ) : Set ℂ :=
  {z | ‖z‖ ∈ Ioc 0 1 ∧ Complex.arg z ∈ Ioo a b}

theorem unitAngularSector_measurable (a b : ℝ) :
    MeasurableSet (unitAngularSector a b) :=
  (measurableSet_Ioc.preimage continuous_norm.measurable).inter
    (measurableSet_Ioo.preimage Complex.measurable_arg)

theorem unitAngularSector_volume {a b : ℝ} (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi)
    (hab : a ≤ b) : volume (unitAngularSector a b) = ENNReal.ofReal ((b-a)/2) := by
  let S := unitAngularSector a b
  let T := Ioc (0:ℝ) 1 ×ˢ Ioo a b
  let Q := polarCoord.target
  have hT : MeasurableSet T := measurableSet_Ioc.prod measurableSet_Ioo
  have hTQ : T ⊆ Q := by
    intro q hq
    exact ⟨hq.1.1,ha.trans_lt hq.2.1,hq.2.2.trans_le hb⟩
  have hp (p : ℝ × ℝ) (hp : p ∈ Q) : Complex.polarCoord.symm p ∈ S ↔ p ∈ T := by
    have hm : Complex.polarCoord (Complex.polarCoord.symm p)=p :=
      Complex.polarCoord.right_inv hp
    rw [Complex.polarCoord_apply] at hm
    have h₁ := congrArg Prod.fst hm
    have h₂ := congrArg Prod.snd hm
    change (‖Complex.polarCoord.symm p‖ ∈ Ioc 0 1 ∧
      Complex.arg (Complex.polarCoord.symm p) ∈ Ioo a b) ↔ _
    change ‖Complex.polarCoord.symm p‖ = p.1 at h₁
    change Complex.arg (Complex.polarCoord.symm p) = p.2 at h₂
    rw [h₁,h₂]
    rfl
  have h := Complex.lintegral_comp_polarCoord_symm (S.indicator (fun _ => (1:ℝ≥0∞)))
  rw [lintegral_indicator (unitAngularSector_measurable a b),lintegral_one,Measure.restrict_apply_univ] at h
  have he : (∫⁻ p in Q, ENNReal.ofReal p.1 •
      S.indicator (fun _ => (1:ℝ≥0∞)) (Complex.polarCoord.symm p)) =
      ∫⁻ p in Q, T.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) p := by
    apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hmem
    dsimp only
    by_cases ht : p ∈ T
    · have hs := (hp p hmem).mpr ht
      rw [Set.indicator_of_mem hs,Set.indicator_of_mem ht,smul_eq_mul,mul_one]
    · have hs : Complex.polarCoord.symm p ∉ S := fun hs => ht ((hp p hmem).mp hs)
      rw [Set.indicator_of_notMem hs,Set.indicator_of_notMem ht,smul_eq_mul,mul_zero]
  rw [he,setLIntegral_indicator hT,inter_eq_left.mpr hTQ] at h
  have hre : (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal t) = ENNReal.ofReal (1/2) := by
    have hf : IntegrableOn (fun t : ℝ => t) (Ioc 0 1) volume := continuous_id.integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hf]
    · rw [← intervalIntegral.integral_of_le zero_le_one,integral_id]
      norm_num
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun t ht => ht.1.le)
  have htprod : (∫⁻ p in T, ENNReal.ofReal p.1) =
      ENNReal.ofReal (1/2)*ENNReal.ofReal (b-a) := by
    change (∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.1 ∂(volume.prod volume).restrict T) = _
    unfold T
    rw [← Measure.prod_restrict]
    have hp' := lintegral_prod_mul
      (μ := (volume : Measure ℝ).restrict (Ioc 0 1))
      (ν := (volume : Measure ℝ).restrict (Ioo a b))
      (f := fun t => ENNReal.ofReal t) (g := fun _ => (1:ℝ≥0∞))
      ENNReal.measurable_ofReal.aemeasurable measurable_const.aemeasurable
    simp only [mul_one,lintegral_one,Measure.restrict_apply_univ,Real.volume_Ioo,hre] at hp'
    exact hp'
  rw [htprod,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)] at h
  convert h.symm using 2
  ring

end GlobalOptimality

end
