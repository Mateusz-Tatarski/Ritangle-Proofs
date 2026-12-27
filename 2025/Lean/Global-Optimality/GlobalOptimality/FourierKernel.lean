import GlobalOptimality.Smoothing

/-! # Fourier coefficients of the square and the smoothed disc -/

namespace GlobalOptimality.DiscFourier
open MeasureTheory Set Metric ContinuousLinearMap
open scoped Convolution

noncomputable section

def coefficient (f : ℂ → ℝ) (y : ℂ) := ∫ z, wave y z * (f z : ℂ)

theorem wave_add (y x z : ℂ) : wave y (x+z) = wave y x * wave y z := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  simp only [Complex.add_re, Complex.add_im]
  push_cast
  ring

theorem wave_integrable {f : ℂ → ℝ} (hf : Integrable f) (y : ℂ) :
    Integrable (fun z => wave y z * (f z : ℂ)) := by
  have h : Integrable (fun z => (f z : ℂ)) := by
    apply hf.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun z => (Complex.norm_real _).le
  exact h.bdd_mul (wave_continuous y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => (norm_wave y z).le)

theorem coefficient_convolution {f g : ℂ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (y : ℂ) : coefficient (f ⋆[mul ℝ ℝ] g) y = coefficient f y * coefficient g y := by
  let F : ℂ → ℂ := fun z => wave y z * f z
  let G : ℂ → ℂ := fun z => wave y z * g z
  have h := integral_convolution (mul ℂ ℂ) (wave_integrable hf y) (wave_integrable hg y)
  change (∫ z, (F ⋆[mul ℂ ℂ] G) z) = coefficient f y * coefficient g y at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with z
  rw [convolution_mul, convolution_mul, ← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold F G
  rw [Complex.ofReal_mul, show wave y z = wave y x * wave y (z-x) by rw [← wave_add, add_sub_cancel]]
  ring

private def lineWave (u x : ℝ) := Complex.exp (↑(-2*Real.pi*u*x) * Complex.I)
private def line (u : ℝ) : ℝ → ℂ :=
  (Icc (-halfSide) halfSide).indicator (lineWave u)

private theorem lineIntegral (u : ℝ) :
    (∫ x, line u x) = (side : ℂ) * (Real.sinc (Real.pi * side * u) : ℂ) := by
  unfold line
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [halfSide_pos])]
  by_cases hu : u = 0
  · subst u
    simp [lineWave, Real.sinc_zero, halfSide]
  have hc : -2*Real.pi*u ≠ 0 := by positivity
  unfold lineWave
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Complex.exp (x * Complex.I)) hc]
  rw [mul_neg, integral_exp_mul_I_eq_sinc, Complex.real_smul]
  have he : -2*Real.pi*u*halfSide = -(Real.pi * side * u) := by
    unfold halfSide
    ring
  rw [he, Real.sinc_neg]
  push_cast
  have hp := Real.pi_ne_zero
  field_simp

theorem box_coefficient (y : ℂ) :
    coefficient box y = (Real.sinc (Real.pi * side * y.re) : ℂ) *
      (Real.sinc (Real.pi * side * y.im) : ℂ) := by
  unfold coefficient
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp']
  have h : (fun z : ℝ × ℝ => wave y (point z.1 z.2) * (box (point z.1 z.2) : ℂ)) =
      fun z => (1/side^2 : ℂ) * (line y.re z.1 * line y.im z.2) := by
    funext z
    have hw : wave y (point z.1 z.2) = lineWave y.re z.1 * lineWave y.im z.2 := by
      unfold wave lineWave
      rw [← Complex.exp_add]
      congr 1
      change ↑(-2*Real.pi*(y.re*z.1 + y.im*z.2)) * Complex.I = _
      push_cast
      ring
    rw [hw]
    simp [line, box, square, point, indicator]
    split_ifs <;> simp_all
    ring
  change (∫ z : ℝ × ℝ, wave y (point z.1 z.2) * (box (point z.1 z.2) : ℂ)
    ∂volume.prod volume) = _
  rw [h, integral_const_mul, integral_prod_mul, lineIntegral, lineIntegral]
  have hs : (side : ℂ) ≠ 0 := by exact_mod_cast side_pos.ne'
  field_simp

theorem kernel_coefficient (y : ℂ) :
    coefficient kernel y = ((Real.sinc (Real.pi * side * y.re)^2 *
      Real.sinc (Real.pi * side * y.im)^2 : ℝ) : ℂ) := by
  rw [kernel, coefficient_convolution box_integrable box_integrable, box_coefficient]
  push_cast
  ring

theorem majorant_coefficient (t : ℝ) (y : ℂ) :
    coefficient (majorant t) y = ((Real.sinc (Real.pi * side * y.re)^2 *
      Real.sinc (Real.pi * side * y.im)^2 : ℝ) : ℂ) * diskCoefficient (t+0.0396) y := by
  rw [majorant, coefficient_convolution kernel_integrable (indicator_integrable _),
    kernel_coefficient]
  congr 1
  unfold coefficient diskCoefficient
  rw [← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards with z
  unfold discIndicator
  by_cases hz : z ∈ closedBall (0:ℂ) (t+0.0396)
  · simp [hz]
  · simp [hz]

theorem majorant_coefficient_grid (t : ℝ) (i j : ℤ) :
    coefficient (majorant t) (grid i j) =
      ((Real.sinc (Real.pi * (width : ℝ) * i)^2 *
      Real.sinc (Real.pi * (width : ℝ) * j)^2 : ℝ) : ℂ) *
      diskCoefficient (t+0.0396) (grid i j) := by
  exact majorant_coefficient t (grid i j)

end
end GlobalOptimality.DiscFourier
