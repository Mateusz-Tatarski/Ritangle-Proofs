module

public import Ritangle2020.MixedPaths
public import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section

/-! Relating the scalar estimates of Section 7 to absolutely continuous paths. -/
namespace Ritangle2020
open MeasureTheory Set Real
noncomputable section

/-- A bound on distance from the initial wall, also for an arm that doubles back. -/
theorem MixedPath.distance_bound (a : MixedPath) (h₀ : a.s 0 = 0)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 2*a.s t ≤ a.length + a.s 1 := by
  have h := arm_speed_integrable a.hs a.hz
  have hl := a.hs.intervalIntegrable_deriv
  have h₁ := intervalIntegral.integral_mono_on ht.1 (hl.mono_set (uIcc_subset_uIcc
    (left_mem_uIcc) (Icc_subset_uIcc ht))) (h.mono_set (uIcc_subset_uIcc
    (left_mem_uIcc) (Icc_subset_uIcc ht))) (fun x _ =>
      show deriv a.s x ≤ √(deriv a.z x ^ 2 + deriv a.s x ^ 2) from
        le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
  have h₂ := intervalIntegral.integral_mono_on ht.2
    (hl.neg.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ht) (right_mem_uIcc)))
    (h.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ht) (right_mem_uIcc))) (fun x _ =>
      show -deriv a.s x ≤ √(deriv a.z x ^ 2 + deriv a.s x ^ 2) from
        le_sqrt_of_sq_le (by rw [neg_sq]; exact le_add_of_nonneg_left (sq_nonneg _)))
  have hd := a.hs.integral_deriv_eq_sub
  have hs := (a.hs.mono (uIcc_subset_uIcc (left_mem_uIcc) (Icc_subset_uIcc ht))).integral_deriv_eq_sub
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at h₂
  unfold length armLength
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))
    (h.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ht) right_mem_uIcc))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hl.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))
    (hl.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ht) right_mem_uIcc))] at hd
  linarith

theorem MixedPath.weighted (a : MixedPath) (h₀ : a.s 0 = 0)
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ a.s t) (p : ℝ)
    (hp : |p| * ((a.length + a.s 1)/2) ≤ 1) :
    p*a.moment + Fp p (a.s 1) ≤ a.length := by
  apply arm_bound_ac a.hs a.hz h₀
  intro t ht
  rw [abs_mul, abs_of_nonneg (hpos t ht)]
  exact (mul_le_mul_of_nonneg_left (by linarith [a.distance_bound h₀ ht]) (abs_nonneg p)).trans hp

theorem MixedPath.unweighted (a : MixedPath) (h₀ : a.s 0 = 0)
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, a.s t ∈ Icc (0:ℝ) 1) :
    a.moment + F (a.s 1) ≤ a.length := by
  simpa only [one_mul,MixedPath.moment,MixedPath.length,F] using arm_bound_ac (p := 1) a.hs a.hz h₀
    (fun t ht => by simpa [abs_of_nonneg (hpos t ht).1] using (hpos t ht).2)

/-- Integration by parts for absolutely continuous coordinates on an interval. -/
theorem ac_parts {f g : ℝ → ℝ} {c : ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 c)
    (hg : AbsolutelyContinuousOnInterval g 0 c) :
    (∫ t in (0:ℝ)..c, deriv f t*g t) + (∫ t in (0:ℝ)..c, f t*deriv g t) =
      f c*g c - f 0*g 0 := by
  have h := (hf.mul hg).integral_deriv_eq_sub
  have h₁ := hf.intervalIntegrable_deriv.mul_continuousOn hg.continuousOn
  have h₂ := hg.intervalIntegrable_deriv.continuousOn_mul hf.continuousOn
  rw [← intervalIntegral.integral_add h₁ h₂]
  refine Eq.trans (intervalIntegral.integral_congr_ae ?_) h
  filter_upwards [hf.ae_differentiableAt,hg.ae_differentiableAt] with x hx hy hx'
  exact ((hx (uIoc_subset_uIcc hx')).hasDerivAt.mul (hy (uIoc_subset_uIcc hx')).hasDerivAt).deriv.symm


/-- A connector in chord coordinates. No restriction on backtracking is needed. -/
theorem connector_area_estimate {X Z : ℝ → ℝ} {c r : ℝ}
    (hc : 0 ≤ c)
    (hX : AbsolutelyContinuousOnInterval X 0 c)
    (hZ : AbsolutelyContinuousOnInterval Z 0 c)
    (hX₀ : X 0 = 0) (hX₁ : X c = r) (hZ₀ : Z 0 = 0) (hZ₁ : Z c = 0)
    (hunit : ∀ᵐ s ∂volume, s ∈ uIcc 0 c → (deriv X s)^2 + (deriv Z s)^2 = 1) :
    (∫ s in (0:ℝ)..c, Z s*deriv X s)^2 ≤ c^3/6*(c-r) := by
  let g := fun s => |Z s|
  have hLip : LipschitzWith 1 (fun x : ℝ => |x|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_abs_sub_abs_le_abs_sub _ _
  have hg : AbsolutelyContinuousOnInterval g 0 c := hLip.comp_absolutelyContinuousOnInterval hZ
  have hd : AbsolutelyContinuousOnInterval (fun s => c/2-s) 0 c :=
    (show LipschitzWith 1 (fun s => c/2-s) by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [Real.dist_eq,NNReal.coe_one,one_mul]
      rw [show c/2-x-(c/2-y) = y-x by ring, abs_sub_comm]).lipschitzOnWith.absolutelyContinuousOnInterval
  have hparts := ac_parts hd hg
  have hder : deriv (fun s : ℝ => c/2-s) = fun _ => -1 := by
    funext x
    exact ((hasDerivAt_id' x).const_sub (c/2)).deriv
  rw [hder] at hparts
  simp only [neg_one_mul,intervalIntegral.integral_neg,g,hZ₀,hZ₁,abs_zero,mul_zero,sub_zero] at hparts
  have hu : ∀ᵐ s ∂volume, s ∈ uIcc 0 c → (deriv X s)^2 + (deriv g s)^2 ≤ 1 := by
    filter_upwards [hunit,hZ.ae_differentiableAt] with s hs hd hm
    rcases lt_trichotomy (Z s) 0 with h|h|h
    · have e := (hasDerivAt_abs_neg h).comp s (hd hm).hasDerivAt
      change (deriv X s)^2 + (deriv ((|·|) ∘ Z) s)^2 ≤ 1
      rw [e.deriv, neg_one_mul, neg_sq, hs hm]
    · have hmin : IsLocalMin g s := Filter.Eventually.of_forall (fun x => by simp [g,h])
      rw [hmin.deriv_eq_zero]
      nlinarith [hs hm, sq_nonneg (deriv Z s)]
    · have e := (hasDerivAt_abs_pos h).comp s (hd hm).hasDerivAt
      change (deriv X s)^2 + (deriv ((|·|) ∘ Z) s)^2 ≤ 1
      rw [e.deriv, one_mul, hs hm]
  have hX' : ∫ t in (0:ℝ)..c, deriv X t = r := by rw [hX.integral_deriv_eq_sub,hX₀,hX₁,sub_zero]
  have hD2 : IntervalIntegrable (fun s => (deriv g s)^2) volume 0 c := by
    apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    · exact (measurable_deriv g).pow_const 2 |>.aestronglyMeasurable
    · filter_upwards [hu.filter_mono (ae_mono Measure.restrict_le_self), ae_restrict_mem measurableSet_uIoc] with s hs hm
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_one]
      nlinarith [hs (uIoc_subset_uIcc hm), sq_nonneg (deriv X s)]
  apply signed_area_bound hc Z (deriv X) (deriv g) hX' hu
    (by linarith) hg.continuousOn.intervalIntegrable
    (hX.intervalIntegrable_deriv.continuousOn_mul hZ.continuousOn)
    hX.intervalIntegrable_deriv hD2
    (hg.intervalIntegrable_deriv.continuousOn_mul hd.continuousOn)

/-- The end-region case expressed with four paths and one connector. Each
arm is oriented away from its wall. The connector is in chord coordinates.
The two middle areas are specified by the Green identities (7.2). -/
structure EndPaths where
  B₁ : MixedPath
  B₂ : MixedPath
  T₁ : MixedPath
  T₂ : MixedPath
  h₁ : ℝ
  h₂ : ℝ
  d : ℝ
  c : ℝ
  X : ℝ → ℝ
  Z : ℝ → ℝ
  b₁_start : B₁.s 0 = 0
  b₂_start : B₂.s 0 = 0
  t₁_start : T₁.s 0 = 0
  t₂_start : T₂.s 0 = 0
  b₁_end : B₁.s 1 = h₁
  b₂_end : B₂.s 1 = h₂
  t₁_end : T₁.s 1 = 1-h₁
  t₂_end : T₂.s 1 = 1-h₂
  b₁_range : ∀ t ∈ Icc (0:ℝ) 1, B₁.s t ∈ Icc 0 1
  b₂_range : ∀ t ∈ Icc (0:ℝ) 1, B₂.s t ∈ Icc 0 1
  t₁_range : ∀ t ∈ Icc (0:ℝ) 1, T₁.s t ∈ Icc 0 1
  t₂_range : ∀ t ∈ Icc (0:ℝ) 1, T₂.s t ∈ Icc 0 1
  bottom_perim : √π ≤ B₁.length+B₂.length+c
  top_perim : √π ≤ T₁.length+T₂.length+c
  hc : 0 ≤ c
  hX : AbsolutelyContinuousOnInterval X 0 c
  hZ : AbsolutelyContinuousOnInterval Z 0 c
  x_start : X 0 = 0
  x_end : X c = √(d^2+(h₁-h₂)^2)
  z_start : Z 0 = 0
  z_end : Z c = 0
  unit_speed : ∀ᵐ s ∂volume, s ∈ uIcc 0 c → (deriv X s)^2 + (deriv Z s)^2 = 1
  bottom_area : B₁.moment+B₂.moment = 1/2 - d*((h₁+h₂)/2) - ∫ s in (0:ℝ)..c, Z s*deriv X s
  top_area : T₁.moment+T₂.moment = 1/2 - d*(1-(h₁+h₂)/2) + ∫ s in (0:ℝ)..c, Z s*deriv X s

namespace EndPaths
variable (z : EndPaths)
def length := z.B₁.length + z.B₂.length + z.T₁.length + z.T₂.length + z.c

theorem chord : √(z.d^2+(z.h₁-z.h₂)^2) ≤ z.c := by
  rw [← z.x_end, ← sub_zero (z.X z.c), ← z.x_start, ← z.hX.integral_deriv_eq_sub]
  have h := intervalIntegral.integral_mono_ae_restrict z.hc z.hX.intervalIntegrable_deriv
    (intervalIntegrable_const (c := (1:ℝ))) (by
      filter_upwards [z.unit_speed.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_Icc] with s hs hm
      show deriv z.X s ≤ 1
      nlinarith [hs (Icc_subset_uIcc hm),sq_nonneg (deriv z.Z s)])
  simpa using h

def toGeometry : EndGeometry where
  h₁ := z.h₁
  h₂ := z.h₂
  h₁_mem := z.b₁_end ▸ z.b₁_range 1 (by simp)
  h₂_mem := z.b₂_end ▸ z.b₂_range 1 (by simp)
  d := z.d
  c := z.c
  S := ∫ s in (0:ℝ)..z.c, z.Z s * deriv z.X s
  b₁ := z.B₁.length
  b₂ := z.B₂.length
  t₁ := z.T₁.length
  t₂ := z.T₂.length
  Jb₁ := z.B₁.moment
  Jb₂ := z.B₂.moment
  Jt₁ := z.T₁.moment
  Jt₂ := z.T₂.moment
  b₁_min := by simpa [z.b₁_start,z.b₁_end] using z.B₁.height
  b₂_min := by simpa [z.b₂_start,z.b₂_end] using z.B₂.height
  t₁_min := by simpa [z.t₁_start,z.t₁_end] using z.T₁.height
  t₂_min := by simpa [z.t₂_start,z.t₂_end] using z.T₂.height
  left_span := by linarith [z.B₁.height,z.T₁.height,z.b₁_start,z.t₁_start,z.b₁_end,z.t₁_end]
  right_span := by linarith [z.B₂.height,z.T₂.height,z.b₂_start,z.t₂_start,z.b₂_end,z.t₂_end]
  bottom_perimeter := z.bottom_perim
  top_perimeter := z.top_perim
  chord := z.chord
  signed_area := connector_area_estimate z.hc z.hX z.hZ z.x_start z.x_end z.z_start z.z_end z.unit_speed
  area_B := z.bottom_area
  area_T := z.top_area
  bottom₁ := by
    rw [← z.b₁_end]
    exact z.B₁.weighted z.b₁_start (fun t ht => (z.b₁_range t ht).1)
  bottom₁_base := by
    rw [← z.b₁_end]
    exact z.B₁.unweighted z.b₁_start z.b₁_range
  bottom₂ := by
    rw [← z.b₂_end]
    exact z.B₂.weighted z.b₂_start (fun t ht => (z.b₂_range t ht).1)
  bottom₂_base := by
    rw [← z.b₂_end]
    exact z.B₂.unweighted z.b₂_start z.b₂_range
  top₁ := by
    rw [← z.t₁_end]
    exact z.T₁.weighted z.t₁_start (fun t ht => (z.t₁_range t ht).1)
  top₁_base := by
    rw [← z.t₁_end]
    exact z.T₁.unweighted z.t₁_start z.t₁_range
  top₂ := by
    rw [← z.t₂_end]
    exact z.T₂.weighted z.t₂_start (fun t ht => (z.t₂_range t ht).1)
  top₂_base := by
    rw [← z.t₂_end]
    exact z.T₂.unweighted z.t₂_start z.t₂_range

theorem lower : wideLength ≤ z.length := z.toGeometry.lower_all

end EndPaths
end
end Ritangle2020
