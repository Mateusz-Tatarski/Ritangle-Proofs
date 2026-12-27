module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

@[expose] public section

/-!
# The asymmetric four-leaf configuration

The scalar argument of Section 6. The four signed arm integrals and the connector
integral are kept explicit. The geometric inputs are the perimeter bounds for
the top and corner regions, the area identities and the estimates for the arms.
-/

namespace Ritangle2020
open Set
noncomputable section

/-- The table in Appendix A. The errors are absolute. -/
structure MixedBounds (Fp : ℝ → ℝ → ℝ) : Prop where
  full : Fp 1 1 = Real.pi / 4
  a : |Fp 1 (1/30) - 0.03333| < 0.00001
  b : |Fp 1 (3/40) - 0.07493| < 0.00001
  c : |Fp 1 (6/25) - 0.23768| < 0.00001
  d : |Fp 1 (5/16) - 0.30734| < 0.00001
  e : |Fp 1 (4/7) - 0.53859| < 0.00001
  f : |Fp 1 (3/5) - 0.56175| < 0.00001
  g : |Fp 1 (11/15) - 0.66089| < 0.00001
  h : |Fp 1 (21/25) - 0.72653| < 0.00001
  i : |Fp 1 (9/10) - 0.75604| < 0.00001

/-- The horizontal component of the unit vector used on the connector. -/
def mixedQ (s : ℝ) : ℝ := 3/5 + 2/5*s

/-- Primitive of the vertical component, i.e. G₀ in the paper. -/
def mixedG (Fp : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  (5/2) * (Fp 1 (mixedQ s) - Fp 1 (3/5))

def mixedPhi (Fp : ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  Fp (3/5) (1-u) + Fp 1 u + mixedG Fp u

def mixedPsi (Fp : ℝ → ℝ → ℝ) (w v : ℝ) : ℝ :=
  27/20 - 3/5*w + Fp (1/2) w + Fp (1/10) v - w*v/2 - mixedG Fp v

def mixedSlope (w v : ℝ) : ℝ :=
  Real.sqrt (1-v^2/100) - w/2 - Real.sqrt (1-(mixedQ v)^2)

variable {Fp : ℝ → ℝ → ℝ}
variable (hF : ∀ p h, Fp p h = ∫ s in (0:ℝ)..h, Real.sqrt (1-p^2*s^2))

include hF in
private theorem fp_deriv (p h : ℝ) :
    HasDerivAt (Fp p) (Real.sqrt (1-p^2*h^2)) h := by
  have hc : Continuous (fun s : ℝ => Real.sqrt (1-p^2*s^2)) := by fun_prop
  rw [show Fp p = (fun h => ∫ s in (0:ℝ)..h, Real.sqrt (1-p^2*s^2)) from funext (hF p)]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

include hF in
theorem mixed_scale (p h : ℝ) (hp : p ≠ 0) :
    Fp p h = Fp 1 (p*h) / p := by
  rw [hF, hF]
  have hc := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ => Real.sqrt (1-1^2*s^2)) (a := 0) (b := h) hp
  simp only [mul_zero, smul_eq_mul] at hc
  rw [div_eq_mul_inv, mul_comm, ← hc]
  simp only [one_pow, one_mul, mul_pow]

include hF in
private theorem mixedG_deriv (s : ℝ) :
    HasDerivAt (mixedG Fp) (Real.sqrt (1-(mixedQ s)^2)) s := by
  have hq : HasDerivAt mixedQ (2/5) s :=
    ((hasDerivAt_id' s).const_mul (2/5)).const_add (3/5) |>.congr_deriv (by ring)
  have hd := (((fp_deriv hF 1 (mixedQ s)).comp s hq).sub_const (Fp 1 (3/5))).const_mul (5/2)
  convert hd using 1
  · rfl
  · ring_nf

include hF in
private theorem phi_deriv (u : ℝ) :
    HasDerivAt (mixedPhi Fp) (-Real.sqrt (1-(3/5)^2*(1-u)^2) +
      Real.sqrt (1-u^2) + Real.sqrt (1-(mixedQ u)^2)) u := by
  have hd := (((fp_deriv hF (3/5) (1-u)).comp u ((hasDerivAt_id' u).const_sub 1)).add
    (fp_deriv hF 1 u)).add (mixedG_deriv hF u)
  convert hd using 1
  · rfl
  · ring_nf

include hF in
private theorem psi_deriv_w (w v : ℝ) :
    HasDerivAt (fun w => mixedPsi Fp w v)
      (-(3/5) + Real.sqrt (1-(1/2)^2*w^2) - v/2) w := by
  have hd := ((((((hasDerivAt_id' w).const_mul (3/5)).const_sub (27/20)).add
    (fp_deriv hF (1/2) w)).add_const (Fp (1/10) v)).sub
    (((hasDerivAt_id' w).mul_const v).div_const 2)).sub_const (mixedG Fp v)
  convert hd using 1
  · rfl
  · ring_nf

include hF in
private theorem psi_deriv_v (w v : ℝ) :
    HasDerivAt (mixedPsi Fp w) (mixedSlope w v) v := by
  have hd := (((fp_deriv hF (1/10) v).const_add (27/20 - 3/5*w + Fp (1/2) w)).sub
    (((hasDerivAt_id' v).const_mul w).div_const 2)).sub (mixedG_deriv hF v)
  convert hd using 1
  · rfl
  · unfold mixedSlope
    ring_nf

include hF in
private theorem phi_concave : ConcaveOn ℝ (Icc (3/5) 1) (mixedPhi Fp) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun x _ => (phi_deriv hF x).continuousAt.continuousWithinAt)
    (fun x _ => (phi_deriv hF x).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [(phi_deriv hF x).deriv, (phi_deriv hF y).deriv]
  obtain ⟨hl, hr⟩ := interior_subset hx
  obtain ⟨hl', hr'⟩ := interior_subset hy
  refine add_le_add (add_le_add (neg_le_neg (Real.sqrt_le_sqrt ?_)) (Real.sqrt_le_sqrt ?_))
    (Real.sqrt_le_sqrt ?_)
  · nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2 - x - y by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x + y by linarith)]
  · unfold mixedQ
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x + y + 3 by linarith)]

include hF in
private theorem psi_concave (v : ℝ) :
    ConcaveOn ℝ (Icc (5/8) (8/7)) (fun w => mixedPsi Fp w v) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun x _ => (psi_deriv_w hF x v).continuousAt.continuousWithinAt)
    (fun x _ => (psi_deriv_w hF x v).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [(psi_deriv_w hF x v).deriv, (psi_deriv_w hF y v).deriv]
  obtain ⟨hl, hr⟩ := interior_subset hx
  obtain ⟨hl', hr'⟩ := interior_subset hy
  refine sub_le_sub_right (add_le_add_right (Real.sqrt_le_sqrt ?_) _) _
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x + y by linarith)]

private theorem diff_mul_sum (x y : ℝ) : (x-y)*(x+y) = x^2-y^2 := by ring

private theorem slope_growth (w : ℝ) : MonotoneOn (fun v => mixedSlope w v - v/4) (Icc 0 1) := by
  intro x hx y hy hxy
  obtain ⟨hxl, hxr⟩ := hx
  obtain ⟨hyl, hyr⟩ := hy
  have sx : 0 < Real.sqrt (1-x^2/100) := Real.sqrt_pos.mpr (by nlinarith)
  have sy : 0 < Real.sqrt (1-y^2/100) := Real.sqrt_pos.mpr (by nlinarith)
  have sx1 : 0 ≤ 1-(mixedQ x)^2 := by unfold mixedQ; nlinarith
  have sy1 : 0 ≤ 1-(mixedQ y)^2 := by unfold mixedQ; nlinarith
  have h1 : Real.sqrt (1-x^2/100) - Real.sqrt (1-y^2/100) ≤ (y-x)/50 := by
    have hsum : 1 ≤ Real.sqrt (1-x^2/100) + Real.sqrt (1-y^2/100) := by
      have ha : 1/2 ≤ Real.sqrt (1-x^2/100) := by nlinarith [Real.sq_sqrt (show 0 ≤ 1-x^2/100 by nlinarith)]
      have hb : 1/2 ≤ Real.sqrt (1-y^2/100) := by nlinarith [Real.sq_sqrt (show 0 ≤ 1-y^2/100 by nlinarith)]
      linarith
    apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt (1-x^2/100) + Real.sqrt (1-y^2/100) by positivity)
    rw [diff_mul_sum, Real.sq_sqrt (show 0 ≤ 1-x^2/100 by nlinarith),
      Real.sq_sqrt (show 0 ≤ 1-y^2/100 by nlinarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2-x-y by linarith),
      mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hsum)]
  have h2 : 3/10*(y-x) ≤ Real.sqrt (1-(mixedQ x)^2) - Real.sqrt (1-(mixedQ y)^2) := by
    have ha : Real.sqrt (1-(mixedQ x)^2) ≤ 4/5 := Real.sqrt_le_iff.mpr
      ⟨by norm_num, by unfold mixedQ; nlinarith⟩
    have hb : Real.sqrt (1-(mixedQ y)^2) ≤ 4/5 := Real.sqrt_le_iff.mpr
      ⟨by norm_num, by unfold mixedQ; nlinarith⟩
    rcases hxy.eq_or_lt with h | h
    · simp [h]
    have hp : 0 < Real.sqrt (1-(mixedQ x)^2) := Real.sqrt_pos.mpr (by unfold mixedQ; nlinarith)
    apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt (1-(mixedQ x)^2) + Real.sqrt (1-(mixedQ y)^2) by positivity)
    rw [diff_mul_sum, Real.sq_sqrt sx1, Real.sq_sqrt sy1]
    unfold mixedQ at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x+y by linarith),
      mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 8/5 - Real.sqrt (1-(3/5+2/5*x)^2) -
        Real.sqrt (1-(3/5+2/5*y)^2) by linarith)]
  unfold mixedSlope
  linarith

include hF in
private theorem psi_tangent (w v v₀ : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (hv₀ : v₀ ∈ Icc (0:ℝ) 1) :
    mixedPsi Fp w v₀ - 2*(mixedSlope w v₀)^2 ≤ mixedPsi Fp w v := by
  let f := fun t => mixedPsi Fp w t - t^2/8
  have hd (t : ℝ) : HasDerivAt f (mixedSlope w t - t/4) t := by
    convert (psi_deriv_v hF w t).sub (((hasDerivAt_id' t).pow 2).div_const 8) using 1
    norm_num
    ring
  have hc : ConvexOn ℝ (Icc 0 1) f := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx y hy hxy
    rw [(hd x).deriv, (hd y).deriv]
    exact slope_growth w (interior_subset hx) (interior_subset hy) hxy
  have ht : (mixedSlope w v₀ - v₀/4)*(v-v₀) ≤ f v - f v₀ := by
    rcases lt_trichotomy v₀ v with h | h | h
    · have hs := hc.le_slope_of_hasDerivAt hv₀ hv h (hd v₀)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
      exact hs
    · simp [h]
    · have hs := hc.slope_le_of_hasDerivAt hv hv₀ h (hd v₀)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
      linarith
  dsimp [f] at ht
  nlinarith [sq_nonneg (v - v₀ + 4 * mixedSlope w v₀)]

include hF in
theorem mixed_phi_gt (num : MixedBounds Fp) {u : ℝ} (hu : u ∈ Icc (3/5) 1) :
    1.344 < mixedPhi Fp u := by
  refine lt_of_lt_of_le (lt_min ?_ ?_) ((phi_concave hF).min_le_of_mem_Icc
    ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hu)
  · unfold mixedPhi mixedG mixedQ
    rw [mixed_scale hF (3/5) _ (by norm_num), show (3/5:ℝ)*(1-3/5) = 6/25 by norm_num,
      show (3/5:ℝ) + 2/5*(3/5) = 21/25 by norm_num]
    linarith [(abs_lt.mp num.c).1, (abs_lt.mp num.f).2, (abs_lt.mp num.h).1]
  · unfold mixedPhi mixedG mixedQ
    rw [sub_self, hF (3/5) 0, intervalIntegral.integral_same, show (3/5:ℝ) + 2/5*1 = 1 by norm_num,
      num.full]
    linarith [Real.pi_gt_d4, (abs_lt.mp num.f).2]

private theorem slope_endpoints :
    |mixedSlope (5/8) (1/3)| < 0.015 ∧ |mixedSlope (8/7) (3/4)| < 0.015 := by
  constructor
  · unfold mixedSlope mixedQ
    rw [abs_lt]
    have h1 : (0.999:ℝ) ≤ Real.sqrt (1-(1/3)^2/100) := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1-(1/3)^2/100 by norm_num),
        Real.sqrt_nonneg (1-(1/3)^2/100)]
    have h2 : Real.sqrt (1-(1/3)^2/100) ≤ 1 := Real.sqrt_le_iff.mpr (by norm_num)
    have h3 : (0.679:ℝ) ≤ Real.sqrt (1-(3/5+2/5*(1/3))^2) := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1-(3/5+2/5*(1/3))^2 by norm_num),
        Real.sqrt_nonneg (1-(3/5+2/5*(1/3))^2)]
    have h4 : Real.sqrt (1-(3/5+2/5*(1/3))^2) ≤ 0.681 := Real.sqrt_le_iff.mpr (by norm_num)
    constructor <;> linarith
  · unfold mixedSlope mixedQ
    rw [abs_lt]
    have h1 : (0.997:ℝ) ≤ Real.sqrt (1-(3/4)^2/100) := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1-(3/4)^2/100 by norm_num),
        Real.sqrt_nonneg (1-(3/4)^2/100)]
    have h2 : Real.sqrt (1-(3/4)^2/100) ≤ 1 := Real.sqrt_le_iff.mpr (by norm_num)
    have h3 : (0.435:ℝ) ≤ Real.sqrt (1-(3/5+2/5*(3/4))^2) := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1-(3/5+2/5*(3/4))^2 by norm_num),
        Real.sqrt_nonneg (1-(3/5+2/5*(3/4))^2)]
    have h4 : Real.sqrt (1-(3/5+2/5*(3/4))^2) ≤ 0.436 := Real.sqrt_le_iff.mpr (by norm_num)
    constructor <;> linarith

include hF in
private theorem psi_endpoints (num : MixedBounds Fp) :
    1.5705 < mixedPsi Fp (5/8) (1/3) ∧ 1.5705 < mixedPsi Fp (8/7) (3/4) := by
  unfold mixedPsi mixedG mixedQ
  constructor
  · rw [mixed_scale hF (1/2) _ (by norm_num), mixed_scale hF (1/10) _ (by norm_num),
      show (1/2:ℝ)*(5/8) = 5/16 by norm_num, show (1/10:ℝ)*(1/3) = 1/30 by norm_num,
      show (3/5:ℝ) + 2/5*(1/3) = 11/15 by norm_num]
    linarith [(abs_lt.mp num.a).1, (abs_lt.mp num.d).1, (abs_lt.mp num.f).1, (abs_lt.mp num.g).2]
  · rw [mixed_scale hF (1/2) _ (by norm_num), mixed_scale hF (1/10) _ (by norm_num),
      show (1/2:ℝ)*(8/7) = 4/7 by norm_num, show (1/10:ℝ)*(3/4) = 3/40 by norm_num,
      show (3/5:ℝ) + 2/5*(3/4) = 9/10 by norm_num]
    linarith [(abs_lt.mp num.b).1, (abs_lt.mp num.e).1, (abs_lt.mp num.f).1, (abs_lt.mp num.i).2]

include hF in
theorem mixed_psi_gt (num : MixedBounds Fp) {w v : ℝ} (hw : w ∈ Icc (5/8) (8/7))
    (hv : v ∈ Icc 0 1) : 1.57 < mixedPsi Fp w v := by
  refine lt_of_lt_of_le (lt_min ?_ ?_) ((psi_concave hF v).min_le_of_mem_Icc
    ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hw)
  · have ht := psi_tangent hF (5/8) v (1/3) hv ⟨by norm_num, by norm_num⟩
    have hs := sq_lt_sq.mpr (show |mixedSlope (5/8) (1/3)| < |(0.015:ℝ)| by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 0.015)]
      exact slope_endpoints.1)
    linarith [(psi_endpoints hF num).1]
  · have ht := psi_tangent hF (8/7) v (3/4) hv ⟨by norm_num, by norm_num⟩
    have hs := sq_lt_sq.mpr (show |mixedSlope (8/7) (3/4)| < |(0.015:ℝ)| by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 0.015)]
      exact slope_endpoints.2)
    linarith [(psi_endpoints hF num).2]


/-- Scalar data for four arms and a connector, in the orientation of Figure 5.
The area identities are (6.2). Each weighted bound on an arm is an instance
of (5.1), with inward distance measured from its own wall. -/
structure MixedGeometry (Fp : ℝ → ℝ → ℝ) where
  x : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  u_mem : u ∈ Icc 0 1
  v_mem : v ∈ Icc 0 1
  lAD : ℝ
  lAB : ℝ
  lBC : ℝ
  lCD : ℝ
  e : ℝ
  JAD : ℝ
  JAB : ℝ
  JBC : ℝ
  JCD : ℝ
  J : ℝ
  areaA : x - 1/2 = JAD + JAB
  areaB : 1/2 = JAB + J - JBC
  areaC : 1/2 - w*v = JBC + JCD
  top_perim : Real.sqrt Real.pi ≤ lAB + e + lBC
  corner_perim : Real.sqrt (Real.pi/2) ≤ lBC + lCD
  lower_arm : 1 - u ≤ lAD
  right_arm : w ≤ lCD
  proj : 2 - w - x ≤ e
  span : Fp 1 u + Fp 1 (1-u) + |x - 1/2| ≤ lAD + lAB
  armAD : 3/5 * JAD + Fp (3/5) (1-u) ≤ lAD
  armAB : JAB + Fp 1 u ≤ lAB
  armBC : 1/10 * JBC + Fp (1/10) v ≤ lBC
  armCD : 1/2 * JCD + Fp (1/2) w ≤ lCD
  connector : 3/5 * (2-w-x) + 2/5 * J + mixedG Fp u - mixedG Fp v ≤ e

def MixedGeometry.L (z : MixedGeometry Fp) : ℝ :=
  z.lAD + z.lAB + z.lBC + z.lCD + z.e

theorem MixedGeometry.bound (z : MixedGeometry Fp) :
    mixedPhi Fp z.u + mixedPsi Fp z.w z.v ≤ z.L := by
  unfold mixedPhi mixedPsi MixedGeometry.L
  linarith [z.areaA, z.areaB, z.areaC, z.armAD, z.armAB, z.armBC, z.armCD, z.connector]

theorem MixedGeometry.location
    (hC : ∀ u ∈ Icc (0:ℝ) 1, Real.pi/4 ≤ Fp 1 u + Fp 1 (1-u))
    (hC' : ∀ u ∈ Icc (0:ℝ) 1, |u-1/2| ≤ 1/10 → 0.94 < Fp 1 u + Fp 1 (1-u))
    (z : MixedGeometry Fp) (hL : z.L ≤ 1 + Real.pi/3 + Real.sqrt 3/2) :
    z.u ∈ Icc (3/5) 1 ∧ z.w ∈ Icc (5/8) (8/7) := by
  have hs : Real.sqrt 3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ht : 1.772 < Real.sqrt Real.pi := by
    nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi, Real.pi_gt_d4]
  have hc : 1.253 < Real.sqrt (Real.pi/2) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ Real.pi/2 by positivity),
      Real.sqrt_nonneg (Real.pi/2), Real.pi_gt_d4]
  have hl : z.L < 2.914 := by linarith [Real.pi_lt_d4]
  unfold MixedGeometry.L at hl hL
  have hw : z.w < z.u + 1/7 := by
    linarith [z.top_perim, z.lower_arm, z.right_arm]
  have hw' : 5/8 < z.w := by
    linarith [z.corner_perim, z.proj, z.span, le_abs_self (z.x - 1/2), hC z.u z.u_mem,
      Real.pi_gt_d4, Real.pi_lt_d4]
  refine ⟨⟨?_, z.u_mem.2⟩, hw'.le, by linarith [z.u_mem.2]⟩
  by_contra! hu
  have hab : |z.u-1/2| ≤ 1/10 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [z.corner_perim, z.proj, z.span, le_abs_self (z.x - 1/2), hC' z.u z.u_mem hab]

include hF in
/-- Section 6. The asymmetric configuration cannot meet the proposed minimum. -/
theorem mixed_excluded (num : MixedBounds Fp)
    (hC : ∀ u ∈ Icc (0:ℝ) 1, Real.pi/4 ≤ Fp 1 u + Fp 1 (1-u))
    (hC' : ∀ u ∈ Icc (0:ℝ) 1, |u-1/2| ≤ 1/10 → 0.94 < Fp 1 u + Fp 1 (1-u))
    (z : MixedGeometry Fp) : 1 + Real.pi/3 + Real.sqrt 3/2 < z.L := by
  by_contra! hL
  obtain ⟨hu, hw⟩ := z.location hC hC' hL
  have hs : Real.sqrt 3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith [mixed_phi_gt hF num hu, mixed_psi_gt hF num hw z.v_mem, z.bound, Real.pi_lt_d4]

end
end Ritangle2020
