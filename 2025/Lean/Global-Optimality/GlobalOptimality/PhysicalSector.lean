module

public import GlobalOptimality.PowerBoundaryFan
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace GlobalOptimality

private noncomputable def rotateLinear (u : ℂ) (hu : u ≠ 0) : ℂ ≃ₗ[ℝ] ℂ where
  toFun z := u*z
  invFun z := u⁻¹*z
  left_inv z := by change u⁻¹*(u*z)=z; rw [← mul_assoc, inv_mul_cancel₀ hu,one_mul]
  right_inv z := by change u*(u⁻¹*z)=z; rw [← mul_assoc,mul_inv_cancel₀ hu,one_mul]
  map_add' x y := mul_add u x y
  map_smul' a z := by
    change u*((a:ℂ)*z)=(a:ℂ)*(u*z)
    ring

private noncomputable def rotateIsometry (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  ⟨rotateLinear u (by intro h; simp [h] at hu),fun x => by
    change ‖u*x‖=‖x‖
    rw [norm_mul,hu,one_mul]⟩

theorem normalFrame_measurePreserving {c e : ℂ} (hne : c ≠ e) :
    MeasurePreserving (normalFrame c e) volume volume := by
  have h := (rotateIsometry (normalRotation c e) (normalRotation_norm hne)).measurePreserving.comp
    (measurePreserving_add_right volume (-c))
  exact h.congr (by unfold normalFrame; fun_prop) (Filter.Eventually.of_forall fun z => by
    change normalRotation c e*(z+-c)=normalRotation c e*(z-c)
    rw [sub_eq_add_neg])

/-- In the physical plane a side triangle occupies the sector described
by its normal frame. -/
noncomputable def physicalSideTriangle (c e : ℂ) (d x y : ℝ) : Set ℂ :=
  normalFrame c e ⁻¹' sideTriangle d x y

theorem physicalSideTriangle_volume {c e : ℂ} (hne : c ≠ e)
    {d x y : ℝ} (hd : 0 ≤ d) (hxy : x ≤ y) :
    volume (physicalSideTriangle c e d x y) = ENNReal.ofReal (d^2*(y-x)/2) := by
  rw [physicalSideTriangle,(normalFrame_measurePreserving hne).measure_preimage
    (sideTriangle_measurable d x y).nullMeasurableSet,sideTriangle_volume hd hxy]

end GlobalOptimality

end
