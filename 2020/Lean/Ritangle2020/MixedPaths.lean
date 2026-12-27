module

public import Ritangle2020.Cases

@[expose] public section

/-! Section 6. From absolutely continuous arms to the scalar asymmetric case. -/
namespace Ritangle2020
open Set MeasureTheory Real
noncomputable section

/-- The primitive of the second component of the vector used on the connector. -/
theorem mixedG_hasDerivAt (s : ℝ) :
    HasDerivAt (mixedG Fp) (√(1-(mixedQ s)^2)) s := by
  have hq : HasDerivAt mixedQ (2/5) s :=
    ((hasDerivAt_id' s).const_mul (2/5)).const_add (3/5) |>.congr_deriv (by ring)
  have hd := (((Fp_deriv 1 (mixedQ s)).comp s hq).sub_const (Fp 1 (3/5))).const_mul (5/2)
  convert hd using 1
  · rfl
  · ring_nf

theorem mixedG_lipschitz : LipschitzWith 1 (mixedG Fp) := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun t => (mixedG_hasDerivAt t).differentiableAt)
  intro t
  rw [(mixedG_hasDerivAt t).deriv]
  change ‖√(1-(mixedQ t)^2)‖ ≤ (1:ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), sqrt_le_iff]
  exact ⟨zero_le_one, by nlinarith [sq_nonneg (mixedQ t)]⟩

/-- Use the inward distance from the top, so the vertical component of the
tangent in the direction of increasing height is minus its derivative. -/
theorem mixed_connector {s z : ℝ → ℝ}
    (hs : AbsolutelyContinuousOnInterval s 0 1)
    (hz : AbsolutelyContinuousOnInterval z 0 1)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, s t ∈ Icc 0 1) :
    3/5 * (z 1-z 0) + 2/5 * armMoment s z + mixedG Fp (s 0) - mixedG Fp (s 1) ≤ armLength s z := by
  have hJ := hz.intervalIntegrable_deriv.continuousOn_mul hs.continuousOn
  have hG := mixedG_lipschitz.comp_absolutelyContinuousOnInterval hs
  have hi := hG.integral_deriv_eq_sub
  simp only [Function.comp_apply] at hi
  unfold armMoment armLength
  rw [add_sub_assoc, ← neg_sub (mixedG Fp (s 1)) (mixedG Fp (s 0)), ← hi, ← hz.integral_deriv_eq_sub,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hz.intervalIntegrable_deriv.const_mul _) (hJ.const_mul _),
    ← intervalIntegral.integral_neg, ← intervalIntegral.integral_add
      ((hz.intervalIntegrable_deriv.const_mul _).add (hJ.const_mul _)) (show IntervalIntegrable (fun t => -deriv (mixedG Fp ∘ s) t) volume 0 1 from hG.intervalIntegrable_deriv.neg)]
  apply intervalIntegral.integral_mono_ae_restrict zero_le_one
    (((hz.intervalIntegrable_deriv.const_mul _).add (hJ.const_mul _)).add hG.intervalIntegrable_deriv.neg)
    (arm_speed_integrable hs hz)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hs.ae_differentiableAt.filter_mono
    (ae_mono Measure.restrict_le_self)] with t ht hd
  have h := (mixedG_hasDerivAt (s t)).comp t
    (hd (by rw [uIcc_of_le zero_le_one]; exact ht)).hasDerivAt
  rw [Pi.neg_apply, h.deriv]
  have hp : |mixedQ (s t)| ≤ 1 := by
    rw [abs_le, mixedQ]
    constructor <;> linarith [(hr t ht).1, (hr t ht).2]
  have hproj := arm_projection _ (deriv z t) (-deriv s t) hp
  rw [neg_sq] at hproj
  unfold mixedQ at hproj ⊢
  linarith

/-- A single arc in coordinates adapted to a side of the rectangle. -/
structure MixedPath where
  s : ℝ → ℝ
  z : ℝ → ℝ
  hs : AbsolutelyContinuousOnInterval s 0 1
  hz : AbsolutelyContinuousOnInterval z 0 1

def MixedPath.length (a : MixedPath) := armLength a.s a.z
def MixedPath.moment (a : MixedPath) := armMoment a.s a.z

theorem MixedPath.projection (a : MixedPath) : a.z 1 - a.z 0 ≤ a.length := by
  unfold length armLength
  rw [← a.hz.integral_deriv_eq_sub]
  apply intervalIntegral.integral_mono_on zero_le_one a.hz.intervalIntegrable_deriv
    (arm_speed_integrable a.hs a.hz)
  intro t _
  exact le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem MixedPath.height (a : MixedPath) : a.s 1 - a.s 0 ≤ a.length := by
  unfold length armLength
  rw [← a.hs.integral_deriv_eq_sub]
  apply intervalIntegral.integral_mono_on zero_le_one a.hs.intervalIntegrable_deriv
    (arm_speed_integrable a.hs a.hz)
  intro t _
  exact le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- The four arms in Figure 5 and the connector. The coordinate s is the
distance to the starting wall, except on the connector where it measures
distance from the top. The coordinate z increases to the right, except on CD
where it increases upwards. -/
structure MixedPaths where
  AD : MixedPath
  AB : MixedPath
  BC : MixedPath
  CD : MixedPath
  PQ : MixedPath
  AD_start : AD.s 0 = 0
  AB_start : AB.s 0 = 0
  BC_start : BC.s 0 = 0
  CD_start : CD.s 0 = 0
  AD_range : ∀ t ∈ Icc (0:ℝ) 1, AD.s t ∈ Icc 0 1
  AB_range : ∀ t ∈ Icc (0:ℝ) 1, AB.s t ∈ Icc 0 1
  BC_range : ∀ t ∈ Icc (0:ℝ) 1, BC.s t ∈ Icc 0 1
  CD_range : ∀ t ∈ Icc (0:ℝ) 1, CD.s t ∈ Icc 0 2
  PQ_range : ∀ t ∈ Icc (0:ℝ) 1, PQ.s t ∈ Icc 0 1
  P_height : AD.s 1 = 1 - PQ.s 0
  P_top : AB.s 1 = PQ.s 0
  Q_top : BC.s 1 = PQ.s 1
  Q_right : CD.s 1 = 2 - PQ.z 1
  areaA : PQ.z 0 - 1/2 = AD.moment + AB.moment
  areaB : 1/2 = AB.moment + PQ.moment - BC.moment
  areaC : 1/2 - (2-PQ.z 1)*PQ.s 1 = BC.moment + CD.moment
  top_perim : √π ≤ AB.length + PQ.length + BC.length
  corner_perim : √(π/2) ≤ BC.length + CD.length

namespace MixedPaths
variable (g : MixedPaths)

def L : ℝ := g.AD.length + g.AB.length + g.BC.length + g.CD.length + g.PQ.length

/-- All the estimates for the arms and the connector follow from the AC
coordinates, the three area identities and two relative perimeter bounds. -/
def toGeometry : MixedGeometry Fp where
  x := g.PQ.z 0
  u := g.PQ.s 0
  v := g.PQ.s 1
  w := 2-g.PQ.z 1
  u_mem := g.PQ_range 0 (by simp)
  v_mem := g.PQ_range 1 (by simp)
  lAD := g.AD.length
  lAB := g.AB.length
  lBC := g.BC.length
  lCD := g.CD.length
  e := g.PQ.length
  JAD := g.AD.moment
  JAB := g.AB.moment
  JBC := g.BC.moment
  JCD := g.CD.moment
  J := g.PQ.moment
  areaA := g.areaA
  areaB := g.areaB
  areaC := g.areaC
  top_perim := g.top_perim
  corner_perim := g.corner_perim
  lower_arm := by linarith [g.AD.height, g.AD_start, g.P_height]
  right_arm := by linarith [g.CD.height, g.CD_start, g.Q_right]
  proj := by linarith [g.PQ.projection]
  span := by
    have h := span_bound g.AD.hs g.AD.hz g.AB.hs g.AB.hz g.AD_start g.AB_start
      g.P_height (by rw [g.P_top, sub_sub_cancel])
      (fun t ht => abs_le.mpr ⟨by linarith [(g.AD_range t ht).1], (g.AD_range t ht).2⟩)
      (fun t ht => abs_le.mpr ⟨by linarith [(g.AB_range t ht).1], (g.AB_range t ht).2⟩)
      (show 1/2 = g.PQ.z 0 - armMoment g.AD.s g.AD.z - armMoment g.AB.s g.AB.z from by
        simpa [MixedPath.moment] using (show 1/2 = g.PQ.z 0 - g.AD.moment - g.AB.moment by
          linarith [g.areaA]))
    rw [C_symm] at h
    exact h
  armAD := by
    rw [← g.P_height]
    exact arm_bound_ac g.AD.hs g.AD.hz g.AD_start (fun t ht => abs_le.mpr
      ⟨by linarith [(g.AD_range t ht).1], by linarith [(g.AD_range t ht).2]⟩)
  armAB := by
    rw [← g.P_top]
    simpa only [one_mul, MixedPath.length, MixedPath.moment] using arm_bound_ac (p := 1) g.AB.hs g.AB.hz g.AB_start
      (fun t ht => abs_le.mpr ⟨by linarith [(g.AB_range t ht).1], by linarith [(g.AB_range t ht).2]⟩)
  armBC := by
    rw [← g.Q_top]
    exact arm_bound_ac g.BC.hs g.BC.hz g.BC_start (fun t ht => abs_le.mpr
      ⟨by linarith [(g.BC_range t ht).1], by linarith [(g.BC_range t ht).2]⟩)
  armCD := by
    rw [← g.Q_right]
    exact arm_bound_ac g.CD.hs g.CD.hz g.CD_start (fun t ht => abs_le.mpr
      ⟨by linarith [(g.CD_range t ht).1], by linarith [(g.CD_range t ht).2]⟩)
  connector := by
    rw [sub_sub_cancel]
    exact mixed_connector g.PQ.hs g.PQ.hz g.PQ_range

theorem lower : wideLength < g.L := mixed_lower g.toGeometry

end MixedPaths
end
end Ritangle2020
