module

public import Ritangle2020.CornerArea

@[expose] public section

/-! The marked-corner Wulff estimate by a one-dimensional calibration.
At height y choose the point (±w(ly), ly) of the four-disc intersection,
with sign chosen by the vertical derivative. The integral of the first
term controls the variation of the primitive of w. -/
namespace Ritangle2020
open Set MeasureTheory Real
noncomputable section

def cornerPrimitive (v : ℝ) := ∫ t in (0:ℝ)..v, cornerWidth t

theorem cornerPrimitive_derivative (v : ℝ) : HasDerivAt cornerPrimitive (cornerWidth v) v :=
  intervalIntegral.integral_hasDerivAt_right (cornerWidth_continuous.intervalIntegrable _ _)
    cornerWidth_continuous.stronglyMeasurable.stronglyMeasurableAtFilter cornerWidth_continuous.continuousAt

theorem cornerPrimitive_lipschitz : LipschitzWith 1 cornerPrimitive := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun v => (cornerPrimitive_derivative v).differentiableAt)
  intro v
  rw [(cornerPrimitive_derivative v).deriv]
  change ‖cornerWidth v‖ ≤ (1:ℝ)
  rw [Real.norm_eq_abs,abs_le]
  have hb := cornerB_bounds
  have hu : √(1-|v|^2) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith⟩
  unfold cornerWidth cornerUpper cornerLower
  refine ⟨le_min (by linarith [sqrt_nonneg (1-|v|^2)]) (by linarith [sqrt_nonneg (1-(|v|+cornerB)^2)]),
    (min_le_left _ _).trans (by linarith)⟩

theorem cornerPrimitive_zero : cornerPrimitive 0 = 0 := by simp [cornerPrimitive]

theorem cornerPrimitive_top : cornerPrimitive (1-cornerB) = k^2/4 := cornerWidth_integral

theorem corner_support_calibration (v : ℝ) (hv : v ∈ Icc 0 (1-cornerB)) (x y : ℝ) :
    cornerWidth v * |y| - v*x ≤ cornerSupport (Wide.point y (-x)) := by
  have hv' : v ∈ Icc (-(1-cornerB)) (1-cornerB) := ⟨by linarith [hv.1,cornerB_bounds.2],hv.2⟩
  have hw := cornerWidth_nonneg hv'
  have hw' : Wide.point (cornerWidth v) v ∈ cornerW := by
    have h := cornerB_bounds.1
    have h₁ := min_le_left (cornerUpper |v|) (cornerLower |v|)
    have h₂ := min_le_right (cornerUpper |v|) (cornerLower |v|)
    rw [abs_of_nonneg hv.1] at h₁ h₂
    rw [cornerWidth,abs_of_nonneg hv.1] at hw
    change _ ≤ √(1-v^2) - cornerB at h₁
    change _ ≤ √(1-(v+cornerB)^2) at h₂
    have hs : 0 ≤ 1-v^2 := by nlinarith [hv.1,hv.2,cornerB_bounds.2]
    have hs' : 0 ≤ 1-(v+cornerB)^2 := by nlinarith [hv.1,hv.2]
    change (|cornerWidth v|+cornerB)^2+v^2 ≤ 1 ∧
      cornerWidth v^2+(|v|+cornerB)^2 ≤ 1
    rw [cornerWidth,abs_of_nonneg hv.1,abs_of_nonneg hw]
    constructor
    · nlinarith [sq_sqrt hs, sqrt_nonneg (1-v^2)]
    · nlinarith [sq_sqrt hs', sqrt_nonneg (1-(v+cornerB)^2)]
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy]
    simpa [PiLp.inner_apply, Fin.sum_univ_two,sub_eq_add_neg, mul_comm] using
      le_cornerSupport (Wide.point y (-x)) _ hw'
  · have hw'' : Wide.point (-cornerWidth v) v ∈ cornerW :=
      (cornerW_reflect (Wide.point (cornerWidth v) v) (Wide.point (-cornerWidth v) v) (by simp) rfl).mp hw'
    rw [abs_of_neg (lt_of_not_ge hy)]
    simpa [PiLp.inner_apply, Fin.sum_univ_two,sub_eq_add_neg, mul_comm] using
      le_cornerSupport (Wide.point y (-x)) _ hw''


theorem corner_calibration {x y : ℝ → ℝ} (hx : AbsolutelyContinuousOnInterval x 0 1)
    (hy : AbsolutelyContinuousOnInterval y 0 1) {l : ℝ} (hl : 0 < l)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, l*y t ∈ Icc 0 (1-cornerB)) :
    (∫ t in (0:ℝ)..1, |deriv (fun s => cornerPrimitive (l*y s)) t|) ≤
      l * (cornerArcAC hx hy).weight + l^2 * armMoment y x := by
  let g := fun t => cornerPrimitive (l*y t)
  have hg : AbsolutelyContinuousOnInterval g 0 1 :=
    cornerPrimitive_lipschitz.comp_absolutelyContinuousOnInterval (hy.const_mul l)
  have hJ := hx.intervalIntegrable_deriv.continuousOn_mul hy.continuousOn
  have hW : IntervalIntegrable (fun t => cornerSupport (cornerNormal x y t)) volume 0 1 := by
    let A := cornerArcAC hx hy
    apply intervalIntegrable_iff.mpr
    refine A.integrable.def'.norm.mono' (cornerSupport_lipschitz.continuous.comp_aestronglyMeasurable
      A.integrable.def'.aestronglyMeasurable) ?_
    filter_upwards with t
    have h₀ : cornerSupport 0 = 0 := by
      apply le_antisymm
      · simpa using corner_support_le 0 0
      · simpa using le_cornerSupport 0 0 cornerW_zero
    simpa [h₀,A,cornerArcAC] using cornerSupport_lipschitz.dist_le_mul (cornerNormal x y t) 0
  unfold CornerArc.weight armMoment
  change _ ≤ l * (∫ t in (0:ℝ)..1, cornerSupport (cornerNormal x y t)) + _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hW.const_mul l) (hJ.const_mul (l^2))]
  apply intervalIntegral.integral_mono_ae_restrict zero_le_one hg.intervalIntegrable_deriv.abs
    ((hW.const_mul l).add (hJ.const_mul (l^2)))
  filter_upwards [ae_restrict_mem measurableSet_Icc,hy.ae_differentiableAt.filter_mono
    (ae_mono Measure.restrict_le_self)] with t ht hd
  have hd' := (cornerPrimitive_derivative (l*y t)).comp t
    ((hd (by rw [uIcc_of_le zero_le_one]; exact ht)).hasDerivAt.const_mul l)
  rw [show deriv g t = _ from hd'.deriv, abs_mul,abs_mul,abs_of_pos hl,
    abs_of_nonneg (cornerWidth_nonneg ⟨by linarith [(hr t ht).1,cornerB_bounds.2],(hr t ht).2⟩)]
  have h := corner_support_calibration _ (hr t ht) (deriv x t) (deriv y t)
  change _ ≤ l * cornerSupport (Wide.point (deriv y t) (-deriv x t)) + l^2 * (y t * deriv x t)
  linarith [mul_le_mul_of_nonneg_left h hl.le]

theorem variation_from_zero {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    g t - g 0 ≤ ∫ s in (0:ℝ)..1, |deriv g s| := by
  have h : uIcc (0:ℝ) t ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht.1,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl ht.2
  rw [← (hg.mono h).integral_deriv_eq_sub]
  have hi := hg.intervalIntegrable_deriv.abs
  have h₀ := intervalIntegral.integral_mono_on ht.1 (hg.intervalIntegrable_deriv.mono_set h)
    (hi.mono_set h) (fun s _ => le_abs_self (deriv g s))
  have h₁ : uIcc t (1:ℝ) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht.2,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ht.1 le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set h) (hi.mono_set h₁)]
  exact h₀.trans (le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.2
    (fun _ _ => abs_nonneg _)))

theorem corner_variation {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    (hx₁ : AbsolutelyContinuousOnInterval x₁ 0 1)
    (hy₁ : AbsolutelyContinuousOnInterval y₁ 0 1)
    (hx₂ : AbsolutelyContinuousOnInterval x₂ 0 1)
    (hy₂ : AbsolutelyContinuousOnInterval y₂ 0 1)
    (hbottom : y₁ 0 = 0) (hjoin : y₁ 1 = y₂ 0)
    {l : ℝ} (hl : 0 < l) (hr₁ : ∀ t ∈ Icc (0:ℝ) 1, l*y₁ t ∈ Icc 0 (1-cornerB))
    (hr₂ : ∀ t ∈ Icc (0:ℝ) 1, l*y₂ t ∈ Icc 0 (1-cornerB))
    (htop : ∃ t ∈ Icc (0:ℝ) 1, l*y₁ t = 1-cornerB ∨ l*y₂ t = 1-cornerB) :
    k^2/4 ≤ l * ((cornerArcAC hx₁ hy₁).weight + (cornerArcAC hx₂ hy₂).weight) +
      l^2 * (armMoment y₁ x₁ + armMoment y₂ x₂) := by
  have h₁ := corner_calibration hx₁ hy₁ hl hr₁
  have h₂ := corner_calibration hx₂ hy₂ hl hr₂
  have hg₁ : AbsolutelyContinuousOnInterval (fun s => cornerPrimitive (l*y₁ s)) 0 1 :=
    cornerPrimitive_lipschitz.comp_absolutelyContinuousOnInterval (hy₁.const_mul l)
  have hg₂ : AbsolutelyContinuousOnInterval (fun s => cornerPrimitive (l*y₂ s)) 0 1 :=
    cornerPrimitive_lipschitz.comp_absolutelyContinuousOnInterval (hy₂.const_mul l)
  obtain ⟨t,ht,h⟩ := htop
  rcases h with he|he
  · have h₃ := variation_from_zero hg₁ ht
    simp only [he,hbottom,mul_zero,cornerPrimitive_zero,cornerPrimitive_top] at h₃
    have h₄ := variation_from_zero hg₂ (t := 0) (by simp)
    linarith
  · have h₃ := variation_from_zero hg₁ (t := 1) (by simp)
    have h₄ := variation_from_zero hg₂ ht
    simp only [he,hbottom,hjoin,mul_zero,cornerPrimitive_zero,cornerPrimitive_top]
      at h₃ h₄
    linarith

/-- The signed area on the left of the marked path is positive when
the path is traversed from the bottom wall towards the left wall. -/
theorem corner_bound_signed_area {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    (hx₁ : AbsolutelyContinuousOnInterval x₁ 0 1)
    (hy₁ : AbsolutelyContinuousOnInterval y₁ 0 1)
    (hx₂ : AbsolutelyContinuousOnInterval x₂ 0 1)
    (hy₂ : AbsolutelyContinuousOnInterval y₂ 0 1)
    (hbottom : y₁ 0 = 0) (hleft : x₂ 1 = 0)
    (hjoin : x₁ 1 = x₂ 0) (hjoin' : y₁ 1 = y₂ 0)
    (hn₁ : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ y₁ t)
    (hn₂ : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ y₂ t)
    {A : ℝ} (hA : 0 < A) (hm : armMoment y₁ x₁ + armMoment y₂ x₂ = -A) :
    cornerB * (x₁ 1 + y₁ 1) + k * √A ≤ armLength y₁ x₁ + armLength y₂ x₂ := by
  apply corner_bound_ac hx₁ hy₁ hx₂ hy₂ hbottom hleft hjoin hA.le
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (show ContinuousOn (fun z => max (y₁ z) (y₂ z)) (Icc 0 1) from
      (by simpa [uIcc_of_le zero_le_one] using hy₁.continuousOn.sup hy₂.continuousOn))
  let H := max (y₁ t) (y₂ t)
  have h₁ : ∀ s ∈ Icc (0:ℝ) 1, y₁ s ≤ H := fun s hs => (le_max_left _ _).trans (hmax hs)
  have h₂ : ∀ s ∈ Icc (0:ℝ) 1, y₂ s ≤ H := fun s hs => (le_max_right _ _).trans (hmax hs)
  have hH : 0 < H := by
    by_contra! h
    have h₁' : armMoment y₁ x₁ = 0 := by
      unfold armMoment
      rw [intervalIntegral.integral_congr (g := fun _ => 0) (by
        intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        dsimp
        rw [le_antisymm ((h₁ s hs).trans h) (hn₁ s hs),zero_mul])]
      simp
    have h₂' : armMoment y₂ x₂ = 0 := by
      unfold armMoment
      rw [intervalIntegral.integral_congr (g := fun _ => 0) (by
        intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        dsimp
        rw [le_antisymm ((h₂ s hs).trans h) (hn₂ s hs),zero_mul])]
      simp
    linarith
  let l := (1-cornerB)/H
  have hl : 0 < l := div_pos (by linarith [cornerB_bounds.2]) hH
  have he : l*H = 1-cornerB := div_mul_cancel₀ _ hH.ne'
  have hv := corner_variation hx₁ hy₁ hx₂ hy₂ hbottom hjoin' hl
    (fun s hs => ⟨mul_nonneg hl.le (hn₁ s hs), (mul_le_mul_of_nonneg_left (h₁ s hs) hl.le).trans he.le⟩)
    (fun s hs => ⟨mul_nonneg hl.le (hn₂ s hs), (mul_le_mul_of_nonneg_left (h₂ s hs) hl.le).trans he.le⟩)
    ⟨t,ht,by
      unfold H at he
      rcases max_choice (y₁ t) (y₂ t) with h|h
      · exact Or.inl (by rw [h] at he; exact he)
      · exact Or.inr (by rw [h] at he; exact he)⟩
  rw [hm] at hv
  unfold ReflectedBound
  rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq (by linarith [k_bounds.1] : 0 ≤ k),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by norm_num]
  apply le_of_mul_le_mul_left _ hl
  nlinarith [sq_nonneg (k/2-l*√A),congrArg (l^2 * ·) (Real.sq_sqrt hA.le)]
