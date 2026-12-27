module

public import GlobalOptimality.PowerFaceSector

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace GlobalOptimality

/-- A whole line through the apex is null, so exceptional rays through
finitely many endpoints do not change a fan's angular coverage. -/
theorem through_line_null (c p : ℂ) :
    volume {z | ∃ t : ℝ, z=c+(t:ℂ)*(p-c)} = 0 := by
  let w := p-c
  let v := if w=0 then (1:ℂ) else point (-w.im) w.re
  have hv : v ≠ 0 := by
    unfold v
    split
    · exact one_ne_zero
    · rename_i hn
      intro he
      have h₁ := congrArg Complex.re he
      have h₂ := congrArg Complex.im he
      change -w.im=0 at h₁
      change w.re=0 at h₂
      exact hn (Complex.ext h₂ (neg_eq_zero.mp h₁))
  let L := powerLinear 0 v
  have hLv : L v = ‖v‖^2 := by
    have h := planeDot_norm_sq v
    rw [← h]
    simp [L,powerLinear_apply,planeDot,mul_comm]
  have hLw : L w = 0 := by
    by_cases hw : w=0
    · rw [hw,map_zero]
    · unfold L
      rw [powerLinear_apply]
      simp [v,hw,point]
      ring
  have hL : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hzero : L v=0 := by
      change v ∈ LinearMap.ker L
      rw [htop]
      exact Submodule.mem_top
    nlinarith only [hLv,hzero,sq_pos_of_pos (norm_pos_iff.mpr hv)]
  let K : Set ℂ := LinearMap.ker L
  have hK : volume K=0 := Measure.addHaar_submodule volume _ hL
  have hKmeas : MeasurableSet K := by
    have hcont : Continuous L := L.continuous_of_finiteDimensional
    exact (isClosed_eq hcont continuous_const).measurableSet
  have hm := (measurePreserving_add_right volume (-c)).measure_preimage hKmeas.nullMeasurableSet
  rw [hK] at hm
  apply measure_mono_null _ hm
  rintro z ⟨t,rfl⟩
  change L (c+(t:ℂ)*w+-c)=0
  rw [show c+(t:ℂ)*w+-c=t • w by change _=(t:ℂ)*w; abel,map_smul,hLw,smul_zero]

/-- A positive real multiple of a vector preserves the normalized
tangential coordinate used by the face fan. -/
theorem normalFrame_radial (c e z : ℂ) (k : ℝ) :
    normalFrame c e (c+(k:ℂ)*(z-c))=(k:ℂ)*normalFrame c e z := by
  unfold normalFrame
  ring

theorem arg_eq_arctan_slope {z : ℂ} (hz : 0 < z.re) :
    Complex.arg z = Real.arctan (z.im/z.re) := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  rw [← Complex.tan_arg,Real.arctan_tan hl hu]

end GlobalOptimality

end
