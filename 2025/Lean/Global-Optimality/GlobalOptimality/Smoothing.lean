import GlobalOptimality.DiscIntegral
import GlobalOptimality.FourierSinc
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A continuous smoothing kernel for the disc majorant

The normalized square with side 7/250 is convolved with itself. Its
convolution is the product of the two overlap lengths, divided by the
square of the original area.
-/

namespace GlobalOptimality.DiscFourier
open MeasureTheory Set Metric ContinuousLinearMap
open scoped Convolution

noncomputable section

def side : ℝ := (width : ℝ)
def halfSide : ℝ := side / 2
def square : Set ℂ := {z | z.re ∈ Icc (-halfSide) halfSide ∧ z.im ∈ Icc (-halfSide) halfSide}
def box : ℂ → ℝ := square.indicator (fun _ => 1 / side^2)
def kernel : ℂ → ℝ := box ⋆[mul ℝ ℝ] box

theorem side_pos : 0 < side := by norm_num [side, width]
theorem halfSide_pos : 0 < halfSide := half_pos side_pos

theorem square_measurable : MeasurableSet square :=
  (measurableSet_Icc.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Icc.preimage Complex.continuous_im.measurable)

theorem box_integrable : Integrable box := by
  unfold box
  rw [integrable_indicator_iff square_measurable]
  have h : IsCompact square := by
    let A := Icc (-halfSide) halfSide
    have he : square = (fun p : ℝ × ℝ => point p.1 p.2) '' (A ×ˢ A) := by
      ext z
      constructor
      · intro hz
        exact ⟨(z.re,z.im), hz, by apply Complex.ext <;> rfl⟩
      · rintro ⟨p,hp,rfl⟩
        exact hp
    rw [he]
    exact (isCompact_Icc.prod isCompact_Icc).image (by
      have heq : (fun p : ℝ × ℝ => point p.1 p.2) = fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
        funext p
        apply Complex.ext <;> simp [point]
      rw [heq]
      fun_prop)
  exact continuous_const.continuousOn.integrableOn_compact h

theorem box_nonneg (z : ℂ) : 0 ≤ box z := by
  unfold box
  rw [indicator]
  split <;> positivity

private def overlap (t : ℝ) : Set ℝ :=
  Icc (max (-halfSide) (t-halfSide)) (min halfSide (t+halfSide))

private theorem mem_overlap (t x : ℝ) :
    x ∈ overlap t ↔ x ∈ Icc (-halfSide) halfSide ∧ t-x ∈ Icc (-halfSide) halfSide := by
  simp only [overlap, mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨⟨a,c⟩, by constructor <;> linarith⟩
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨⟨a,by linarith⟩,b,by linarith⟩

private def length (t : ℝ) := max (min halfSide (t+halfSide) - max (-halfSide) (t-halfSide)) 0

private theorem overlap_integral (t : ℝ) :
    (∫ x, (overlap t).indicator (fun _ => (1 : ℝ)) x) = length t := by
  unfold overlap
  rw [integral_indicator (measurableSet_Icc), setIntegral_const, smul_eq_mul,
    mul_one, Real.volume_real_Icc]
  rfl

theorem kernel_formula (y : ℂ) :
    kernel y = (1/side^2)^2 * (length y.re * length y.im) := by
  unfold kernel
  rw [convolution_mul, ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp']
  let f (t : ℝ) := (overlap t).indicator (fun _ => (1 : ℝ))
  have he : (fun z : ℝ × ℝ => box (point z.1 z.2) * box (y - point z.1 z.2)) =
      (fun z => (1/side^2)^2 * (f y.re z.1 * f y.im z.2)) := by
    funext z
    simp only [box, square, indicator, mem_ofPred_eq, point, Complex.sub_re, Complex.sub_im,
      f, mem_overlap]
    by_cases hz : z.1 ∈ Icc (-halfSide) halfSide ∧ z.2 ∈ Icc (-halfSide) halfSide
    · by_cases hx : y.re-z.1 ∈ Icc (-halfSide) halfSide ∧ y.im-z.2 ∈ Icc (-halfSide) halfSide
      · simp [hz, hx, pow_two]
      · by_cases hr : y.re-z.1 ∈ Icc (-halfSide) halfSide
        · have hi : y.im-z.2 ∉ Icc (-halfSide) halfSide := fun h => hx ⟨hr,h⟩
          simp [hi]
        · simp [hr]
    · by_cases hr : z.1 ∈ Icc (-halfSide) halfSide
      · have hi : z.2 ∉ Icc (-halfSide) halfSide := fun h => hz ⟨hr,h⟩
        simp [hi]
      · simp [hr]
  change (∫ z : ℝ × ℝ, box (point z.1 z.2) * box (y - point z.1 z.2)
    ∂volume.prod volume) = _
  rw [he, integral_const_mul, integral_prod_mul, overlap_integral, overlap_integral]

theorem kernel_continuous : Continuous kernel := by
  rw [show kernel = fun y => (1/side^2)^2 * (length y.re * length y.im) from funext kernel_formula]
  unfold length
  fun_prop

theorem kernel_nonneg (y : ℂ) : 0 ≤ kernel y := by
  unfold kernel
  rw [convolution_mul]
  exact integral_nonneg fun z => mul_nonneg (box_nonneg z) (box_nonneg _)


private theorem length_zero {t : ℝ} (h : side < |t|) : length t = 0 := by
  unfold length
  apply max_eq_right
  rcases lt_abs.mp h with h | h
  · have h₁ := min_le_left halfSide (t + halfSide)
    have h₂ := le_max_right (-halfSide) (t-halfSide)
    unfold halfSide at *
    linarith
  · have h₁ := min_le_right halfSide (t + halfSide)
    have h₂ := le_max_left (-halfSide) (t-halfSide)
    unfold halfSide at *
    linarith

theorem kernel_support {z : ℂ} (hz : kernel z ≠ 0) : ‖z‖ ≤ 0.0396 := by
  rw [kernel_formula] at hz
  have h₁ : |z.re| ≤ side := by
    by_contra! h
    exact hz (by rw [length_zero h, zero_mul, mul_zero])
  have h₂ : |z.im| ≤ side := by
    by_contra! h
    exact hz (by rw [length_zero h, mul_zero, mul_zero])
  have h₁' := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₂' := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₁' h₂'
  have hn := Complex.sq_norm z
  rw [Complex.normSq_apply] at hn
  norm_num [side, width] at h₁' h₂'
  nlinarith [norm_nonneg z]

theorem kernel_compactSupport : HasCompactSupport kernel := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) 0.0396)
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  exact kernel_support hz

theorem kernel_integrable : Integrable kernel :=
  kernel_continuous.integrable_of_hasCompactSupport kernel_compactSupport

theorem box_integral : ∫ z, box z = 1 := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp']
  let f := (Icc (-halfSide) halfSide).indicator (fun _ => (1:ℝ))
  have he : (fun z : ℝ × ℝ => box (point z.1 z.2)) =
      (fun z => (1/side^2) * (f z.1 * f z.2)) := by
    funext z
    simp [box, square, point, f, indicator]
    split_ifs <;> simp_all
  change (∫ z : ℝ × ℝ, box (point z.1 z.2) ∂volume.prod volume) = _
  rw [he, integral_const_mul, integral_prod_mul]
  have hf : (∫ x, f x) = side := by
    unfold f
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc, max_eq_left (by linarith [halfSide_pos])]
    unfold halfSide
    ring
  rw [hf, ← sq]
  exact div_mul_cancel₀ _ (pow_ne_zero _ side_pos.ne')

theorem kernel_mass : ∫ z, kernel z = 1 := by
  unfold kernel
  rw [integral_convolution _ box_integrable box_integrable, box_integral]
  simp

def discIndicator (t : ℝ) : ℂ → ℝ := (closedBall (0:ℂ) t).indicator (fun _ => 1)
def majorant (t : ℝ) : ℂ → ℝ := kernel ⋆[mul ℝ ℝ] discIndicator (t+0.0396)

theorem indicator_integrable (t : ℝ) : Integrable (discIndicator t) := by
  unfold discIndicator
  rw [integrable_indicator_iff measurableSet_closedBall]
  exact continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

theorem majorant_continuous (t : ℝ) : Continuous (majorant t) :=
  kernel_compactSupport.continuous_convolution_left _ kernel_continuous
    (indicator_integrable _).locallyIntegrable

theorem majorant_nonneg (t : ℝ) (z : ℂ) : 0 ≤ majorant t z := by
  unfold majorant
  rw [convolution_mul]
  apply integral_nonneg
  intro y
  apply mul_nonneg (kernel_nonneg y)
  unfold discIndicator
  rw [indicator]
  split <;> norm_num

theorem majorant_ge (t : ℝ) (z : ℂ) : discIndicator t z ≤ majorant t z := by
  by_cases hz : z ∈ closedBall (0:ℂ) t
  · rw [discIndicator, indicator_of_mem hz, majorant, convolution_mul]
    apply le_trans kernel_mass.ge
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : kernel y = 0
    · simp [hy]
    have h : z-y ∈ closedBall (0:ℂ) (t + 0.0396) := by
      rw [mem_closedBall, dist_zero_right]
      rw [mem_closedBall, dist_zero_right] at hz
      exact (norm_sub_le z y).trans (add_le_add hz (kernel_support hy))
    rw [discIndicator, indicator_of_mem h, mul_one]
  · rw [discIndicator, indicator_of_notMem hz]
    exact majorant_nonneg t z

theorem majorant_support {t : ℝ} {z : ℂ} (hz : majorant t z ≠ 0) : ‖z‖ ≤ t + 0.0792 := by
  by_contra! h
  apply hz
  unfold majorant
  rw [convolution_mul]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  by_cases hy : kernel y = 0
  · simp [hy]
  have h' : z-y ∉ closedBall (0:ℂ) (t + 0.0396) := by
    rw [mem_closedBall, dist_zero_right]
    intro h₁
    have h₂ := norm_add_le (z-y) y
    rw [sub_add_cancel] at h₂
    linarith [kernel_support hy]
  rw [discIndicator, indicator_of_notMem h', mul_zero]
  rfl

theorem majorant_integrable (t : ℝ) : Integrable (majorant t) := by
  apply (majorant_continuous t).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) (t+0.0792))
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  exact majorant_support hz

end
end GlobalOptimality.DiscFourier
