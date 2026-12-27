import GlobalOptimality.DiscTransform
import GlobalOptimality.PhysicalSector

/-! # The planar Fourier coefficient of a translated-disc majorant

The planar disc integral is brought into the normal frame of the
frequency vector. Its vertical sections are closed intervals. The
odd imaginary term integrates to zero and the even term is precisely
the chord integral.
-/

namespace GlobalOptimality.DiscFourier
open MeasureTheory Set Metric

noncomputable section

def wave (y z : ℂ) : ℂ :=
  Complex.exp (↑(-2*Real.pi*(y.re*z.re + y.im*z.im)) * Complex.I)

theorem wave_continuous (y : ℂ) : Continuous (wave y) := by unfold wave; fun_prop
theorem norm_wave (y z : ℂ) : ‖wave y z‖ = 1 := by
  rw [wave, Complex.norm_exp, Complex.mul_re]
  simp

def diskCoefficient (t : ℝ) (y : ℂ) := ∫ z in closedBall (0:ℂ) t, wave y z

theorem diskCoefficient_rotate {y : ℂ} (hy : y ≠ 0) (t : ℝ) :
    diskCoefficient t y = diskCoefficient t (point ‖y‖ 0) := by
  let U := normalFrame 0 y
  have hU : MeasurePreserving U volume volume := normalFrame_measurePreserving hy.symm
  have hF : ∀ z, wave y z = wave (point ‖y‖ 0) (U z) := by
    intro z
    have hp : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    simp [wave, U, normalFrame, normalRotation, point, Complex.mul_re, dist_zero_left]
    field_simp
    ring
  have hB : ∀ z, U z ∈ closedBall (0:ℂ) t ↔ z ∈ closedBall (0:ℂ) t := by
    intro z
    have hd := normalFrame_dist hy.symm z 0
    rw [normalFrame_center] at hd
    simp only [U, mem_closedBall, hd]
  let f := (closedBall (0:ℂ) t).indicator (wave (point ‖y‖ 0))
  have hf : StronglyMeasurable f :=
    (wave_continuous _).stronglyMeasurable.indicator measurableSet_closedBall
  have he : (closedBall (0:ℂ) t).indicator (wave y) = f ∘ U := by
    ext z
    simp [f, Function.comp_apply, indicator, hB, hF]
  unfold diskCoefficient
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
    he]
  change (∫ z, f (U z)) = ∫ z, f z
  rw [← integral_map hU.measurable.aemeasurable hf.aestronglyMeasurable, hU.map_eq]

private theorem slice {t : ℝ} (ht : 0 < t) (x : ℝ) :
    {z : ℝ | point x z ∈ closedBall (0:ℂ) t} =
      if x ∈ Icc (-t) t then Icc (-Real.sqrt (t^2-x^2)) (Real.sqrt (t^2-x^2)) else ∅ := by
  ext z
  have hp : point x z ∈ closedBall (0:ℂ) t ↔ x^2+z^2 ≤ t^2 := by
    rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg ht.le]
    rw [show (0:ℂ) = point 0 0 by apply Complex.ext <;> rfl]
    rw [dist_point_sq]
    simp
  rw [mem_ofPred, hp]
  split
  · rename_i h
    have hq : 0 ≤ t^2-x^2 := by nlinarith [h.1, h.2]
    rw [mem_Icc, ← abs_le, Real.le_sqrt (abs_nonneg _) hq, sq_abs]
    constructor <;> intro h' <;> linarith
  · rename_i h
    simp only [mem_empty_iff_false, iff_false]
    intro hz
    apply h
    constructor <;> nlinarith

private theorem slice_integral {t : ℝ} (ht : 0 < t) (u x : ℝ) :
    (∫ z : ℝ, (closedBall (0:ℂ) t).indicator (wave (point u 0)) (point x z)) =
      (Icc (-t) t).indicator (fun x => ↑(2*Real.sqrt (t^2-x^2)) * wave (point u 0) (point x 0)) x := by
  have he : (fun z : ℝ => (closedBall (0:ℂ) t).indicator (wave (point u 0)) (point x z)) =
      {z | point x z ∈ closedBall (0:ℂ) t}.indicator (fun _ => wave (point u 0) (point x 0)) := by
    funext z
    simp [indicator, wave, point]
  rw [he, slice ht]
  by_cases hx : x ∈ Icc (-t) t
  · rw [ite_eq_left hx, indicator_of_mem hx, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc, max_eq_left (by linarith [Real.sqrt_nonneg (t^2-x^2)]), Complex.real_smul]
    congr 1
    rw [show Real.sqrt (t^2-x^2) - -Real.sqrt (t^2-x^2) = 2*Real.sqrt (t^2-x^2) by ring]
  · simp [hx]

theorem diskCoefficient_axis {t : ℝ} (ht : 0 < t) (u : ℝ) :
    diskCoefficient t (point u 0) =
      ∫ x in (-t)..t, ↑(2*Real.sqrt (t^2-x^2)) * wave (point u 0) (point x 0) := by
  let f := (closedBall (0:ℂ) t).indicator (wave (point u 0))
  have hf : Integrable f volume := by
    rw [show f = _ from rfl, integrable_indicator_iff measurableSet_closedBall]
    exact (wave_continuous _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h := Complex.volume_preserving_equiv_real_prod.symm
  have hfi : Integrable (f ∘ Complex.measurableEquivRealProd.symm) (volume.prod volume) :=
    h.integrable_comp hf.aestronglyMeasurable |>.mpr hf
  unfold diskCoefficient
  rw [← integral_indicator measurableSet_closedBall, ← h.integral_comp' f]
  change (∫ z, (f ∘ Complex.measurableEquivRealProd.symm) z ∂volume.prod volume) = _
  rw [integral_prod _ hfi]
  change (∫ x : ℝ, ∫ z : ℝ, (closedBall (0:ℂ) t).indicator (wave (point u 0)) (point x z)) = _
  simp_rw [slice_integral ht]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith : -t ≤ t)]

private theorem scaled_integral {t : ℝ} (ht : 0 < t) (u : ℝ) :
    diskCoefficient t (point u 0) =
      ∫ z in (-1:ℝ)..1, ((2*t^2*chordWeight z : ℝ):ℂ) * wave (point u 0) (point (t*z) 0) := by
  rw [diskCoefficient_axis ht]
  let f := fun x : ℝ => ↑(2*Real.sqrt (t^2-x^2)) * wave (point u 0) (point x 0)
  have he := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1) f ht.ne'
  rw [mul_neg, mul_one] at he
  have he' := congrArg (fun z : ℂ => t • z) he
  simp only [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀
    (Complex.ofReal_ne_zero.mpr ht.ne'), one_mul] at he'
  rw [← he', ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  have h : Real.sqrt (t^2-(t*z)^2) = t*chordWeight z := by
    rw [show t^2-(t*z)^2 = t^2*(1-z^2) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq ht.le, chordWeight]
  simp only [f, h, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem diskCoefficient_chord {t : ℝ} (ht : 0 < t) (u : ℝ) :
    diskCoefficient t (point u 0) =
      ((2*t^2*(∫ z in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u*z)*chordWeight z) : ℝ):ℂ) := by
  rw [scaled_integral ht]
  let f := fun z => ((2*t^2*chordWeight z : ℝ):ℂ) * wave (point u 0) (point (t*z) 0)
  have hf : IntervalIntegrable f volume (-1) 1 := by
    have hw := wave_continuous (point u 0)
    have hc := chordWeight_continuous
    apply Continuous.intervalIntegrable
    unfold f
    simp_rw [show ∀ a : ℝ, point a 0 = (a:ℂ) from fun _ => rfl]
    fun_prop
  apply Complex.ext
  · change RCLike.re (∫ z in (-1:ℝ)..1, f z) = _
    rw [Complex.ofReal_re, ← intervalIntegral.intervalIntegral_re hf,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z _
    simp [f, wave, point, Complex.exp_re, Complex.mul_re, Complex.mul_im, pow_two]
    ring_nf
  · change RCLike.im (∫ z in (-1:ℝ)..1, f z) = _
    rw [Complex.ofReal_im, ← intervalIntegral.intervalIntegral_im hf]
    let g := fun z => (f z).im
    have he : (∫ z in (-1:ℝ)..1, g (-z)) = ∫ z in (-1:ℝ)..1, g z := by
      rw [intervalIntegral.integral_comp_neg, neg_neg]
    have ho : (fun z => g (-z)) = fun z => -g z := by
      funext z
      simp [g, f, wave, point, Complex.exp_im, Complex.mul_re, Complex.mul_im,
        chordWeight, mul_neg, pow_two]
    rw [ho, intervalIntegral.integral_neg] at he
    change (∫ z in (-1:ℝ)..1, g z) = 0
    linarith

theorem disk_decay {t : ℝ} (ht : 1 ≤ t) {y : ℂ} (hy : 1 ≤ ‖y‖) :
    ‖diskCoefficient t y‖ ≤ 0.321*Real.sqrt t / (‖y‖*Real.sqrt ‖y‖) := by
  have hy' : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; linarith
  rw [diskCoefficient_rotate hy', diskCoefficient_chord (by linarith), Complex.norm_real, Real.norm_eq_abs]
  exact radial_decay ht hy

end
end GlobalOptimality.DiscFourier
