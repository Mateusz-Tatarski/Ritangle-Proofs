module

public import Ritangle2020.Arm

@[expose] public section

/-! Sharp area bounds for absolutely continuous planar paths. -/
namespace Ritangle2020
open Set MeasureTheory
noncomputable section

namespace Isoperimetric
variable {x y : ℝ → ℝ} {H : ℝ}

private theorem Fp_end (hH : 0 < H) : Fp H⁻¹ H = Real.pi * H / 4 := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := H)
    (fun t => Real.sqrt (1 - t^2)) (inv_ne_zero hH.ne')
  simp only [mul_pow, mul_zero, inv_mul_cancel₀ hH.ne', inv_inv, smul_eq_mul] at h
  have he : F 1 = Real.pi / 4 := by
    rw [F_eq zero_le_one le_rfl, Real.arcsin_one]
    norm_num
    ring
  simp only [F, Fp, one_pow, one_mul] at he
  rw [Fp, h, he]
  ring

private theorem Fp_neg (p t : ℝ) : Fp p (-t) = -Fp p t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := t)
    (fun u => Real.sqrt (1 - p^2 * u^2))
  simp only [neg_sq, neg_zero, intervalIntegral.integral_symm 0 (-t)] at h
  exact (neg_eq_iff_eq_neg.mp h.symm)

private theorem Fp_ac (hy : AbsolutelyContinuousOnInterval y 0 1) (H : ℝ) :
    AbsolutelyContinuousOnInterval (Fp H⁻¹ ∘ y) 0 1 :=
  (Fp_lipschitz H⁻¹).comp_absolutelyContinuousOnInterval hy

/-- Project the velocity onto a unit vector with first component of magnitude
|y|/H. Its other component bounds the absolute rate of change of the
semicircle primitive, even on a path that reverses direction. -/
private theorem support (hx : AbsolutelyContinuousOnInterval x 0 1)
    (hy : AbsolutelyContinuousOnInterval y 0 1) (hH : 0 < H)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |y t| ≤ H) :
    |armMoment y x| / H + (∫ t in (0:ℝ)..1, |deriv (Fp H⁻¹ ∘ y) t|) ≤
      armLength y x := by
  have hJ := (hx.intervalIntegrable_deriv.continuousOn_mul hy.continuousOn).abs
  have hF := (Fp_ac hy H).intervalIntegrable_deriv.abs
  unfold armMoment armLength
  apply le_trans (add_le_add_left (div_le_div_of_nonneg_right
    (intervalIntegral.abs_integral_le_integral_abs zero_le_one) hH.le) _)
  rw [div_eq_mul_inv, mul_comm _ H⁻¹, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hJ.const_mul H⁻¹) hF]
  apply intervalIntegral.integral_mono_ae_restrict zero_le_one
    ((hJ.const_mul H⁻¹).add hF) (arm_speed_integrable hy hx)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hy.ae_differentiableAt.filter_mono
    (ae_mono Measure.restrict_le_self)] with t ht hd
  have he := (Fp_deriv H⁻¹ (y t)).comp t (hd (Icc_subset_uIcc ht)).hasDerivAt
  rw [he.deriv]
  have hp : |H⁻¹ * y t| ≤ 1 := by
    rw [abs_mul, abs_inv, abs_of_pos hH, inv_mul_le_iff₀ hH, mul_one]
    exact hb t ht
  simpa only [abs_mul, abs_inv, abs_of_pos hH, sq_abs, mul_pow, mul_assoc,
    abs_of_nonneg (Real.sqrt_nonneg _)] using
    arm_projection |H⁻¹ * y t| |deriv x t| |deriv y t|
      (by rw [abs_abs]; exact hp)

private theorem variation_bound {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v) :
    |f v - f u| ≤ ∫ t in u..v, |deriv f t| := by
  have hs := uIcc_subset_uIcc (Icc_subset_uIcc hu) (Icc_subset_uIcc hv)
  rw [← (hf.mono hs).integral_deriv_eq_sub]
  exact intervalIntegral.abs_integral_le_integral_abs huv

private theorem variation_two {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    |f u - f 0| + |f 1 - f u| ≤ ∫ t in (0:ℝ)..1, |deriv f t| := by
  have hi := hf.intervalIntegrable_deriv.abs
  have h₁ := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hu))
  have h₂ := hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hu) right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  exact add_le_add (variation_bound hf (by simp) hu hu.1) (variation_bound hf hu (by simp) hu.2)

private theorem variation_loop {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (he : f 0 = f 1) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    2 * |f v - f u| ≤ ∫ t in (0:ℝ)..1, |deriv f t| := by
  have h (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b) :
      2 * |f b - f a| ≤ ∫ t in (0:ℝ)..1, |deriv f t| := by
    have hi := hf.intervalIntegrable_deriv.abs
    have h₁ := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ha))
    have h₂ := hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ha) (Icc_subset_uIcc hb))
    have h₃ := hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hb) right_mem_uIcc)
    have hs := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
    have ht := intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hb))) h₃
    have hab' := abs_sub_le (f b) (f 0) (f a)
    rw [abs_sub_comm (f 0) (f a), abs_sub_comm (f b) (f 0)] at hab'
    have hb' := variation_bound hf hb (by simp) hb.2
    rw [← he] at hb'
    linarith [variation_bound hf (by simp) ha ha.1,
      variation_bound hf ha hb hab]
  rcases le_total u v with huv | huv
  · exact h u v hu hv huv
  · rw [abs_sub_comm]
    exact h v u hv hu huv

private theorem moment_swap (hx : AbsolutelyContinuousOnInterval x 0 1)
    (hy : AbsolutelyContinuousOnInterval y 0 1) (h : x 0 * y 0 = x 1 * y 1) :
    |armMoment x y| = |armMoment y x| := by
  unfold armMoment
  rw [hx.integral_mul_deriv_eq_deriv_mul hy, h, sub_self, zero_sub, abs_neg]
  simp only [mul_comm (deriv x _)]

private theorem support_shift (hx : AbsolutelyContinuousOnInterval x 0 1)
    (hy : AbsolutelyContinuousOnInterval y 0 1) (hx' : x 0 = x 1)
    {c : ℝ} (hH : 0 < H) (hb : ∀ t ∈ Icc (0:ℝ) 1, |y t - c| ≤ H) :
    |armMoment y x| / H +
      (∫ t in (0:ℝ)..1, |deriv (Fp H⁻¹ ∘ fun u => y u - c) t|) ≤ armLength y x := by
  let z := fun t => y t - c
  have hz : AbsolutelyContinuousOnInterval z 0 1 :=
    hy.sub (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hm : armMoment z x = armMoment y x := by
    unfold armMoment z
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub
      (hx.intervalIntegrable_deriv.continuousOn_mul hy.continuousOn)
      (hx.intervalIntegrable_deriv.const_mul c), intervalIntegral.integral_const_mul,
      hx.integral_deriv_eq_sub, hx', sub_self, mul_zero, sub_zero]
  have hs := support hx hz hH hb
  rw [hm] at hs
  simpa only [armLength, z, deriv_sub_const] using hs

end Isoperimetric
open Isoperimetric

/-- With both endpoints on the same wall, the semicircle primitive
must traverse its range once in each direction. -/
theorem wall_isoperimetric {x y : ℝ → ℝ}
    (hx : AbsolutelyContinuousOnInterval x 0 1) (hy : AbsolutelyContinuousOnInterval y 0 1)
    (hy₀ : y 0 = 0) (hy₁ : y 1 = 0) {H : ℝ} (hH : 0 < H)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |y t| ≤ H)
    (hmax : ∃ t ∈ Icc (0:ℝ) 1, y t = H) :
    |armMoment x y| / H + Real.pi * H / 2 ≤ armLength y x := by
  obtain ⟨t, ht, he⟩ := hmax
  rw [moment_swap hx hy (by simp [hy₀, hy₁])]
  apply le_trans _ (support hx hy hH hb)
  apply add_le_add_right
  have h := variation_two (Fp_ac hy H) ht
  simp only [Function.comp_apply, hy₀, hy₁, he, Fp_end hH, show Fp H⁻¹ 0 = 0 by simp [Fp],
    sub_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ Real.pi * H / 4)] at h
  linarith

/-- A path from the horizontal wall to the vertical wall need only
traverse the range of the primitive once. -/
theorem corner_isoperimetric {x y : ℝ → ℝ}
    (hx : AbsolutelyContinuousOnInterval x 0 1) (hy : AbsolutelyContinuousOnInterval y 0 1)
    (hy₀ : y 0 = 0) (hx₁ : x 1 = 0) {H : ℝ} (hH : 0 < H)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |y t| ≤ H)
    (hmax : ∃ t ∈ Icc (0:ℝ) 1, y t = H) :
    |armMoment x y| / H + Real.pi * H / 4 ≤ armLength y x := by
  obtain ⟨t, ht, he⟩ := hmax
  rw [moment_swap hx hy (by simp [hy₀, hx₁])]
  apply le_trans _ (support hx hy hH hb)
  apply add_le_add_right
  have h := variation_two (Fp_ac hy H) ht
  simp only [Function.comp_apply, hy₀, he, Fp_end hH, show Fp H⁻¹ 0 = 0 by simp [Fp],
    sub_zero, abs_of_nonneg (by positivity : 0 ≤ Real.pi * H / 4)] at h
  exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) h

/-- Isoperimetric inequality for absolutely continuous closed planar loops
with the signed area given by the line integral of x dy. The loop may
self-intersect, retrace its steps or have constant pieces. -/
theorem isoperimetric_ac {x y : ℝ → ℝ}
    (hx : AbsolutelyContinuousOnInterval x 0 1) (hy : AbsolutelyContinuousOnInterval y 0 1)
    (hx' : x 0 = x 1) (hy' : y 0 = y 1) :
    4 * Real.pi * |armMoment x y| ≤ (armLength y x)^2 := by
  rw [moment_swap hx hy (by rw [hx', hy'])]
  have hcont : ContinuousOn y (Icc (0:ℝ) 1) := hy.continuousOn.mono Icc_subset_uIcc
  obtain ⟨u, hu, hlo⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hcont
  obtain ⟨v, hv, hhi⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hcont
  rcases (show y u ≤ y v from hlo hv).eq_or_lt with he | he
  · have hzero : armMoment y x = 0 := by
      unfold armMoment
      have hconst : EqOn (fun t => y t * deriv x t) (fun t => y u * deriv x t)
          (uIcc (0:ℝ) 1) := by
        rw [uIcc_of_le zero_le_one]
        intro t ht
        dsimp
        rw [show y t = y u from le_antisymm ((show y t ≤ y v from hhi ht).trans he.ge) (hlo ht)]
      rw [intervalIntegral.integral_congr hconst, intervalIntegral.integral_const_mul,
        hx.integral_deriv_eq_sub, hx', sub_self, mul_zero]
    rw [hzero, abs_zero, mul_zero]
    exact sq_nonneg _
  let H := (y v - y u) / 2
  let c := (y u + y v) / 2
  let z := fun t => y t - c
  have hH : 0 < H := half_pos (sub_pos.mpr he)
  have hz : AbsolutelyContinuousOnInterval z 0 1 :=
    hy.sub (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hb : ∀ t ∈ Icc (0:ℝ) 1, |y t - c| ≤ H := by
    intro t ht
    rw [abs_le]
    constructor <;> dsimp [c, H] <;> linarith [show y u ≤ y t from hlo ht, show y t ≤ y v from hhi ht]
  have hs := support_shift hx hy hx' hH hb
  have hvary := variation_loop (Fp_ac hz H)
    (by simp [z, hy']) hu hv
  have hzu : z u = -H := by dsimp [z, c, H]; ring
  have hzv : z v = H := by dsimp [z, c, H]; ring
  simp only [Function.comp_apply, hzu, hzv, Fp_neg, Fp_end hH, sub_neg_eq_add,
    abs_of_nonneg (by positivity : 0 ≤ Real.pi * H / 4 + Real.pi * H / 4)] at hvary
  have hbound : |armMoment y x| / H + Real.pi * H ≤ armLength y x := by
    apply le_trans _ hs
    apply add_le_add_right
    have h : Real.pi * H ≤ 2 * (Real.pi * H / 4 + Real.pi * H / 4) := by linarith
    exact h.trans hvary
  have hm := mul_le_mul_of_nonneg_left hbound hH.le
  rw [mul_add, mul_div_cancel₀ _ hH.ne'] at hm
  nlinarith [mul_le_mul_of_nonneg_left hm Real.pi_pos.le,
    sq_nonneg (armLength y x - 2 * Real.pi * H)]

/-- The sharp bound for Lipschitz closed loops. -/
theorem isoperimetric {x y : ℝ → ℝ} {Kx Ky : NNReal}
    (hx : LipschitzOnWith Kx x (Icc 0 1)) (hy : LipschitzOnWith Ky y (Icc 0 1))
    (hx' : x 0 = x 1) (hy' : y 0 = y 1) :
    4 * Real.pi * |armMoment x y| ≤ (armLength y x)^2 := by
  rw [← uIcc_of_le zero_le_one] at hx hy
  exact isoperimetric_ac hx.absolutelyContinuousOnInterval hy.absolutelyContinuousOnInterval hx' hy'

end
end Ritangle2020
