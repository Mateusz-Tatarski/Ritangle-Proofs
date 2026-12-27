module

public import Ritangle2020.Constants
public import Ritangle2020.Arm

@[expose] public section

/-! The pressure perturbation in Section 7. The quadratic remainder is
estimated directly on the integrand, using the difference of two squares. -/

namespace Ritangle2020
noncomputable section
open Real Set MeasureTheory

def U (h : ℝ) := ∫ t in (0:ℝ)..h, t^2 / √(1-t^2)

private theorem pointwise_change {p t : ℝ} (hp : 13/14 ≤ p) (hp' : p ≤ 15/14)
    (ht : 0 ≤ t) (ht' : t ≤ 2/3) :
    √(1-p^2*t^2) ≥ √(1-t^2) - (p-1)*(t^2 / √(1-t^2)) - (p-1)^2*(3/2*t^2) := by
  let a := √(1-t^2)
  let b := √(1-p^2*t^2)
  have ha : 0.74 ≤ a := by
    apply le_sqrt_of_sq_le
    nlinarith
  have hb : 0.69 ≤ b := by
    apply le_sqrt_of_sq_le
    have h : p*t ≤ 5/7 := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ p by linarith) ht]
  have ha' : a^2 = 1-t^2 := sq_sqrt (by nlinarith)
  have hb' : b^2 = 1-p^2*t^2 := by
    apply sq_sqrt
    have h : p*t ≤ 5/7 := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ p by linarith) ht]
  have ht2 : t^2 ≤ 4/9 := by nlinarith
  have h : (b-a)^2 ≤ (3/2)^2 * (p-1)^2 * t^4 := by
    have h₁ : (p+1)^2 ≤ (3/2)^2 * (b+a)^2 := by nlinarith
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (p-1)^2 * t^4 by positivity)
    have h₃ : (b-a)*(b+a) = -(p-1)*(p+1)*t^2 := by nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < (b+a)^2 by nlinarith)
    calc
      _ = ((b-a)*(b+a))^2 := by ring
      _ = (p+1)^2 * ((p-1)^2 * t^4) := by rw [h₃]; ring
      _ ≤ _ := by nlinarith
  have h₄ : (b-a)^2 ≤ (p-1)^2*t^2 := by
    have H := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ (p-1)^2*t^2 by positivity)
    nlinarith
  have h₅ := mul_le_mul_of_nonneg_left ha (show 0 ≤ (p-1)^2*t^2 by positivity)
  change b ≥ a - (p-1)*(t^2 / a) - (p-1)^2*(3/2*t^2)
  have hpos : 0 < a := by linarith
  apply le_of_mul_le_mul_right _ hpos
  field_simp
  nlinarith

private theorem U_integrable {s h : ℝ} (hs : 0 ≤ s) (hh : h ≤ 2/3) (hsh : s ≤ h) :
    IntervalIntegrable (fun t => t^2 / √(1-t^2)) volume s h := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hsh]
  refine (continuous_id.pow 2).continuousOn.div (by fun_prop) ?_
  intro t ht
  exact (sqrt_pos.mpr (by nlinarith [ht.1,ht.2] : 0 < 1 - t^2)).ne'

theorem Fp_change {p h : ℝ} (hp : 13/14 ≤ p) (hp' : p ≤ 15/14)
    (hh : 0 ≤ h) (hh' : h ≤ 2/3) :
    F h - (p-1)*U h - 3/20*(p-1)^2 ≤ Fp p h := by
  have hf : Continuous (fun t : ℝ => √(1-t^2)) := by fun_prop
  have hg : Continuous (fun t : ℝ => √(1-p^2*t^2)) := by fun_prop
  have hu := U_integrable (s := 0) le_rfl hh' hh
  have hk : Continuous (fun t : ℝ => 3/2*t^2) := by fun_prop
  have h₁ := hf.intervalIntegrable (μ := volume) 0 h
  have h₂ := hk.intervalIntegrable (μ := volume) 0 h
  have h₃ := intervalIntegral.integral_mono_on hh
      ((h₁.sub (hu.const_mul (p-1))).sub (h₂.const_mul ((p-1)^2)))
      (hg.intervalIntegrable _ _) (fun t ht => pointwise_change hp hp' ht.1 (ht.2.trans hh'))
  rw [intervalIntegral.integral_sub (h₁.sub (hu.const_mul (p-1))) (h₂.const_mul _),
    intervalIntegral.integral_sub h₁ (hu.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h₃
  have h₄ : ∫ t in (0:ℝ)..h, 3/2*t^2 = h^3/2 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s^3/2) (3/2*t^2) t := by
      intro t
      convert ((hasDerivAt_id' t).pow 3).div_const 2 using 1
      norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) h₂]
    norm_num
  rw [h₄] at h₃
  have h₅ : h^3/2 ≤ 3/20 := by
    linarith [pow_le_pow_left₀ hh hh' 3]
  unfold F Fp U
  simp only [one_pow, one_mul]
  linarith [mul_le_mul_of_nonneg_left h₅ (sq_nonneg (p-1))]


/-- The supporting line of U' at 1/2. The sign split avoids division
by a potentially negative factor when the line lies below zero. -/
theorem tangent_U {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2/3) :
    (7*t-2)/(3*√3) ≤ t^2/√(1-t^2) := by
  have hs : 0 < 1-t^2 := by nlinarith
  have h : 0 < √(1-t^2) := sqrt_pos.mpr hs
  rcases le_total (7*t) 2 with H | H
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by positivity)
  rw [div_le_div_iff₀ (by positivity) h]
  have h₁ : 0 ≤ 19*t^2+12*t-4 := by nlinarith
  have h₂ : (7*t-2)^2 * (1-t^2) ≤ 27*t^4 := by
    nlinarith [mul_nonneg (sq_nonneg (2*t-1)) h₁]
  have h₃ : ((7*t-2)*√(1-t^2))^2 ≤ (t^2*(3*√3))^2 := by
    rw [mul_pow, sq_sqrt hs.le, mul_pow, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    nlinarith
  nlinarith [show 0 ≤ t^2*(3*√3) by positivity]

private theorem U_diff {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 2/3) (hst : s ≤ t) :
    (7/2*(t^2-s^2)-2*(t-s))/(3*√3) ≤ U t - U s := by
  let g := fun x : ℝ => (7/2*x^2-2*x)/(3*√3)
  have hg : ∀ x : ℝ, HasDerivAt g ((7*x-2)/(3*√3)) x := by
    intro x
    convert ((((hasDerivAt_id' x).pow 2).const_mul (7/2)).sub
      ((hasDerivAt_id' x).const_mul 2)).div_const (3*√3) using 1
    norm_num; ring
  have hf : Continuous (fun x : ℝ => (7*x-2)/(3*√3)) := by fun_prop
  have hu := U_integrable hs ht hst
  have h := intervalIntegral.integral_mono_on hst (hf.intervalIntegrable _ _) hu
    (fun x hx => tangent_U (hs.trans hx.1) (hx.2.trans ht))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x)
    (hf.intervalIntegrable _ _)] at h
  unfold U
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (U_integrable (s := 0) le_rfl (hst.trans ht) hs) hu]
  unfold g at h
  rw [← sub_div] at h
  convert h using 1 <;> ring

theorem U_gain {a b m : ℝ} (ha : a ∈ Icc (1/3:ℝ) (2/3)) (hb : b ∈ Icc (1/3:ℝ) (2/3))
    (hm : 0 ≤ m) (he : a+b=1+2*m) :
    2*m/√3 ≤ U a - U (1-a) + (U b - U (1-b)) := by
  have h₁ := U_diff (s := 1-b) (t := a) (by linarith [hb.2]) ha.2 (by linarith)
  have h₂ := U_diff (s := 1-a) (t := b) (by linarith [ha.2]) hb.2 (by linarith)
  have h := add_le_add h₁ h₂
  rw [← add_div] at h
  have eq : 7/2*(a^2-(1-b)^2)-2*(a-(1-b)) + (7/2*(b^2-(1-a)^2)-2*(b-(1-a))) = 6*m := by
    linarith
  rw [eq, show 6*m/(3*√3)=2*m/√3 by ring] at h
  linarith


/-- The signed area of the connector in coordinates parallel and perpendicular
to the chord, with the endpoint terms already removed by integration by parts. -/
theorem signed_area_bound {c r : ℝ} (hc : 0 ≤ c)
    (z x dz : ℝ → ℝ)
    (hX : ∫ s in (0:ℝ)..c, x s = r)
    (hunit : ∀ᵐ s ∂volume, s ∈ uIcc 0 c → (x s)^2 + (dz s)^2 ≤ 1)
    (hparts : (∫ s in (0:ℝ)..c, |z s|) =
      ∫ s in (0:ℝ)..c, (c/2-s)*dz s)
    (hZ : IntervalIntegrable (fun s => |z s|) volume 0 c)
    (hprod : IntervalIntegrable (fun s => z s * x s) volume 0 c)
    (hXint : IntervalIntegrable x volume 0 c)
    (hD2 : IntervalIntegrable (fun s => (dz s)^2) volume 0 c)
    (hP : IntervalIntegrable (fun s => (c/2-s)*dz s) volume 0 c) :
    (∫ s in (0:ℝ)..c, z s * x s)^2 ≤ c^3/6 * (c-r) := by
  let A := ∫ s in (0:ℝ)..c, |z s|
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hc fun s _ => abs_nonneg _
  have hS : |∫ s in (0:ℝ)..c, z s * x s| ≤ A := by
    apply (intervalIntegral.abs_integral_le_integral_abs hc).trans
    apply intervalIntegral.integral_mono_ae_restrict hc hprod.abs hZ
    filter_upwards [ae_restrict_mem measurableSet_Icc, hunit.filter_mono (ae_mono Measure.restrict_le_self)] with s hs hu
    rw [abs_mul]
    have h : |x s| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [hu (Icc_subset_uIcc hs), sq_nonneg (dz s)]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  have hD' : (∫ s in (0:ℝ)..c, (dz s)^2) ≤ 2*(c-r) := by
    have h := intervalIntegral.integral_mono_ae_restrict hc hD2
      (((intervalIntegrable_const.sub hXint).const_mul 2)) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hunit.filter_mono (ae_mono Measure.restrict_le_self)] with s hs hu
        show (dz s)^2 ≤ 2*(1-x s)
        nlinarith [hu (Icc_subset_uIcc hs), sq_nonneg (1-x s)])
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const hXint,
      intervalIntegral.integral_const, hX] at h
    simpa using h
  have hC : Continuous (fun s : ℝ => (c/2-s)^2) := by fun_prop
  have hC' : (∫ s in (0:ℝ)..c, (c/2-s)^2) = c^3/12 := by
    have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => -(c/2-t)^3/3) ((c/2-s)^2) s := by
      intro s
      convert ((((hasDerivAt_id' s).const_sub (c/2)).pow 3).neg).div_const 3 using 1
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hC.intervalIntegrable _ _)]
    ring
  have hC2 := hC.intervalIntegrable (μ := volume) 0 c
  have hCS : A^2 ≤ c^3/12 * (∫ s in (0:ℝ)..c, (dz s)^2) := by
    rcases eq_or_lt_of_le hc with h | h
    · subst c
      simp [A]
    have hct : 0 < c^3/12 := by positivity
    let t := A / (c^3/12)
    have ht : 0 ≤ ∫ s in (0:ℝ)..c,
        (dz s)^2 - 2*t*((c/2-s)*dz s) + t^2*(c/2-s)^2 :=
      intervalIntegral.integral_nonneg hc fun s _ => by
        nlinarith [sq_nonneg (dz s - t*(c/2-s))]
    rw [intervalIntegral.integral_add (hD2.sub (hP.const_mul (2*t))) (hC2.const_mul (t^2)),
      intervalIntegral.integral_sub hD2 (hP.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hC', ← hparts] at ht
    change 0 ≤ _ - 2*t*A + t^2*(c^3/12) at ht
    unfold t at ht
    field_simp at ht
    linarith
  have hS' := pow_le_pow_left₀ (abs_nonneg _) hS 2
  rw [sq_abs] at hS'
  nlinarith [mul_le_mul_of_nonneg_left hD' (show 0 ≤ c^3/12 by positivity)]

/-- Data for the two end regions. The four entries in each pair of arms
are ordered by the end they touch. The integrals J run inwards from the walls.
The area term S is signed. Perimeters, displacement and areas are retained
separately, so that the weights in the arm inequalities can be changed. -/
structure EndGeometry where
  h₁ : ℝ
  h₂ : ℝ
  h₁_mem : h₁ ∈ Icc (0:ℝ) 1
  h₂_mem : h₂ ∈ Icc (0:ℝ) 1
  d : ℝ
  c : ℝ
  S : ℝ
  b₁ : ℝ
  b₂ : ℝ
  t₁ : ℝ
  t₂ : ℝ
  Jb₁ : ℝ
  Jb₂ : ℝ
  Jt₁ : ℝ
  Jt₂ : ℝ
  left_span : 1 ≤ b₁ + t₁
  right_span : 1 ≤ b₂ + t₂
  b₁_min : h₁ ≤ b₁
  b₂_min : h₂ ≤ b₂
  t₁_min : 1-h₁ ≤ t₁
  t₂_min : 1-h₂ ≤ t₂
  bottom_perimeter : √π ≤ b₁ + b₂ + c
  top_perimeter : √π ≤ t₁ + t₂ + c
  chord : √(d^2+(h₁-h₂)^2) ≤ c
  signed_area : S^2 ≤ c^3/6 * (c-√(d^2+(h₁-h₂)^2))
  area_B : Jb₁ + Jb₂ = 1/2 - d*((h₁+h₂)/2) - S
  area_T : Jt₁ + Jt₂ = 1/2 - d*(1-(h₁+h₂)/2) + S
  bottom₁ : ∀ p : ℝ, |p| * ((b₁+h₁)/2) ≤ 1 → p*Jb₁ + Fp p h₁ ≤ b₁
  bottom₂ : ∀ p : ℝ, |p| * ((b₂+h₂)/2) ≤ 1 → p*Jb₂ + Fp p h₂ ≤ b₂
  top₁ : ∀ p : ℝ, |p| * ((t₁+(1-h₁))/2) ≤ 1 → p*Jt₁ + Fp p (1-h₁) ≤ t₁
  top₂ : ∀ p : ℝ, |p| * ((t₂+(1-h₂))/2) ≤ 1 → p*Jt₂ + Fp p (1-h₂) ≤ t₂
  bottom₁_base : Jb₁ + F h₁ ≤ b₁
  bottom₂_base : Jb₂ + F h₂ ≤ b₂
  top₁_base : Jt₁ + F (1-h₁) ≤ t₁
  top₂_base : Jt₂ + F (1-h₂) ≤ t₂

namespace EndGeometry
variable (z : EndGeometry)
def L := z.b₁ + z.b₂ + z.t₁ + z.t₂ + z.c
def m := (z.h₁+z.h₂)/2 - 1/2
def Δ := z.h₁-z.h₂
def r := √(z.d^2+z.Δ^2)

theorem baseline : 1+z.c-z.d+C z.h₁+C z.h₂ ≤ z.L := by
  unfold L C
  linarith [z.area_B,z.area_T,z.bottom₁_base,z.bottom₂_base,z.top₁_base,z.top₂_base]

theorem loss : 2*Cstar - C z.h₁ - C z.h₂ ≤ 11/8*z.m^2 + 11/32*z.Δ^2 := by
  unfold m Δ
  linarith [(C_bounds z.h₁_mem.1 z.h₁_mem.2).2.2, (C_bounds z.h₂_mem.1 z.h₂_mem.2).2.2]

theorem location (hL : z.L ≤ wideLength) (hm : 0 ≤ z.m) :
    z.m < 1/14 ∧ 5/8 < z.c ∧ z.c < 11/12 ∧ 3/5 < z.d ∧ |z.Δ| < 4/21 ∧
    6/11 * z.Δ^2 ≤ z.r - z.d := by
  have hl : z.L < 2.91323 := hL.trans_lt wide_bounds.2
  have hp : 1.77245 ≤ √π := sqrt_pi_bounds.1
  have hm' : z.m < 1/14 := by
    unfold m
    unfold L at hl
    linarith [z.top_perimeter, z.b₁_min,z.b₂_min]
  have hc : 5/8 < z.c := by
    unfold L at hl
    linarith [z.bottom_perimeter,z.top_perimeter]
  have hc' : z.c < 11/12 := by
    unfold L at hl
    linarith [z.left_span,z.right_span]
  have hr : z.r ≤ z.c := z.chord
  have hr₂ : z.r^2 = z.d^2 + z.Δ^2 := sq_sqrt (by positivity)
  have hr₀ : 0 ≤ z.r := sqrt_nonneg _
  have hrd : z.d ≤ z.r := by nlinarith [sq_nonneg z.Δ]
  have htilt : 6/11 * z.Δ^2 ≤ z.r - z.d := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrd) (show 0 ≤ 11/6 - z.r - z.d by linarith)]
  have hL' : z.L ≤ 1+2*Cstar := by unfold Cstar; unfold wideLength at hL; linarith
  have he : z.c-z.d ≤ 11/8*z.m^2 + 11/32*z.Δ^2 := by linarith [z.loss,z.baseline]
  have hΔ : z.Δ^2 ≤ 64/9 * z.m^2 := by
    linarith [sq_nonneg z.m]
  have hδ : |z.Δ| < 4/21 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hd : 3/5 < z.d := by nlinarith
  exact ⟨hm',hc,hc',hd,hδ,htilt⟩

private theorem tilt_gate {a b x y p : ℝ} (h : a+b ≤ 8/7) (h' : x-y ≤ 4/21)
    (hy : y ≤ b) (hp : 0 ≤ p) (hp' : p ≤ 15/14) : |p| * ((a+x)/2) ≤ 1 := by
  rw [abs_of_nonneg hp]
  have h₁ : (a+x)/2 ≤ 2/3 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h₁ hp]

theorem improved (hL : z.L ≤ wideLength) (hm : 0 ≤ z.m) :
    1+z.c-z.d+C z.h₁+C z.h₂+2*z.d*z.m^2+2*z.m*z.S+
       (2/√3-3/5)*z.m^2 ≤ z.L := by
  obtain ⟨hm',_,_,_,hδ,_⟩ := z.location hL hm
  obtain ⟨hδ₁,hδ₂⟩ := abs_lt.mp hδ
  unfold Δ at hδ₁ hδ₂
  have h₁ : z.h₁ ∈ Icc (1/3:ℝ) (2/3) := by unfold m at hm hm'; constructor <;> linarith
  have h₂ : z.h₂ ∈ Icc (1/3:ℝ) (2/3) := by unfold m at hm hm'; constructor <;> linarith
  have ha : z.b₁+z.b₂ ≤ 8/7 := by
    unfold L at hL
    linarith [wide_bounds.2, sqrt_pi_bounds.1,z.top_perimeter]
  have hb : z.t₁+z.t₂ ≤ 8/7 := by
    unfold L at hL
    linarith [wide_bounds.2, sqrt_pi_bounds.1,z.bottom_perimeter]
  have b₁ := z.bottom₁ (1-z.m) (tilt_gate (p := 1-z.m) ha hδ₂.le
    z.b₂_min
    (by linarith) (by linarith))
  have b₂ := z.bottom₂ (1-z.m) (tilt_gate (p := 1-z.m) (by linarith : z.b₂+z.b₁ ≤ 8/7)
    (by linarith : z.h₂-z.h₁ ≤ 4/21) z.b₁_min (by linarith) (by linarith))
  have t₁ := z.top₁ (1+z.m) (tilt_gate (p := 1+z.m) hb (by linarith : (1-z.h₁)-(1-z.h₂) ≤ 4/21)
    z.t₂_min (by linarith) (by linarith))
  have t₂ := z.top₂ (1+z.m) (tilt_gate (p := 1+z.m) (by linarith : z.t₂+z.t₁ ≤ 8/7)
    (by linarith : (1-z.h₂)-(1-z.h₁) ≤ 4/21) z.t₁_min (by linarith) (by linarith))
  have hB₁ := Fp_change (p := 1-z.m) (by linarith) (by linarith) z.h₁_mem.1 h₁.2
  have hB₂ := Fp_change (p := 1-z.m) (by linarith) (by linarith) z.h₂_mem.1 h₂.2
  have hT₁ := Fp_change (p := 1+z.m) (by linarith) (by linarith)
    (by linarith [h₁.2] : 0 ≤ 1-z.h₁) (by linarith [h₁.1])
  have hT₂ := Fp_change (p := 1+z.m) (by linarith) (by linarith)
    (by linarith [h₂.2] : 0 ≤ 1-z.h₂) (by linarith [h₂.1])
  have hgain := mul_le_mul_of_nonneg_left
    (U_gain h₁ h₂ hm (by unfold m; ring)) hm
  rw [show z.m*(2*z.m/√3) = 2/√3*z.m^2 by ring] at hgain
  have he : z.Jt₁+z.Jt₂-(z.Jb₁+z.Jb₂) = 2*z.d*z.m+2*z.S := by
    rw [z.area_T,z.area_B]
    unfold m
    ring
  unfold L C
  linarith [congrArg (fun x => z.m*x) he, z.area_B,z.area_T]

theorem lower (hm : 0 ≤ z.m) : wideLength ≤ z.L := by
  by_contra! hL
  obtain ⟨_,hc,hc',hd,_,hΔ⟩ := z.location hL.le hm
  have hr : z.r ≤ z.c := z.chord
  have hs : z.S^2 ≤ z.c^3/6 * (z.c-z.r) := z.signed_area
  have h₁ : z.S^2 ≤ (z.c-z.r)/6 := by
    have hx : z.c^3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hr)]
  have h₂ : -z.m^2/6 ≤ z.c-z.r+2*z.m*z.S := by
    nlinarith [sq_nonneg (z.m+6*z.S)]
  have h₃ : 1.15 ≤ 2/√3 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [sqrt_three_bounds.2]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg z.m)
  have h₅ := mul_le_mul_of_nonneg_right hd.le (sq_nonneg z.m)
  have h₆ : wideLength = 1 + 2*Cstar := by unfold wideLength Cstar; ring
  linarith [z.loss, z.improved hL.le hm, sq_nonneg z.m, sq_nonneg z.Δ]

/-- Reflection in the horizontal midline exchanges the two middle regions. -/
def reflected : EndGeometry where
  h₁ := 1-z.h₁
  h₂ := 1-z.h₂
  h₁_mem := ⟨by linarith [z.h₁_mem.2], by linarith [z.h₁_mem.1]⟩
  h₂_mem := ⟨by linarith [z.h₂_mem.2], by linarith [z.h₂_mem.1]⟩
  d := z.d
  c := z.c
  S := -z.S
  b₁ := z.t₁
  b₂ := z.t₂
  t₁ := z.b₁
  t₂ := z.b₂
  Jb₁ := z.Jt₁
  Jb₂ := z.Jt₂
  Jt₁ := z.Jb₁
  Jt₂ := z.Jb₂
  left_span := by linarith [z.left_span]
  right_span := by linarith [z.right_span]
  b₁_min := z.t₁_min
  b₂_min := z.t₂_min
  t₁_min := by rw [sub_sub_cancel]; exact z.b₁_min
  t₂_min := by rw [sub_sub_cancel]; exact z.b₂_min
  bottom_perimeter := z.top_perimeter
  top_perimeter := z.bottom_perimeter
  chord := by rw [show (1-z.h₁-(1-z.h₂))^2 = (z.h₁-z.h₂)^2 by ring]; exact z.chord
  signed_area := by
    rw [neg_sq, show (1-z.h₁-(1-z.h₂))^2 = (z.h₁-z.h₂)^2 by ring]
    exact z.signed_area
  area_B := by rw [z.area_T]; ring
  area_T := by rw [z.area_B]; ring
  bottom₁ := z.top₁
  bottom₂ := z.top₂
  top₁ := by rw [sub_sub_cancel]; exact z.bottom₁
  top₂ := by rw [sub_sub_cancel]; exact z.bottom₂
  bottom₁_base := z.top₁_base
  bottom₂_base := z.top₂_base
  top₁_base := by rw [sub_sub_cancel]; exact z.bottom₁_base
  top₂_base := by rw [sub_sub_cancel]; exact z.bottom₂_base

theorem lower_all : wideLength ≤ z.L := by
  rcases le_total 0 z.m with h|h
  · exact z.lower h
  have hm : 0 ≤ z.reflected.m := by
    change 0 ≤ (1-z.h₁+(1-z.h₂))/2 - 1/2
    unfold m at h
    linarith
  have hl : z.reflected.L = z.L := by
    change z.t₁+z.t₂+z.b₁+z.b₂+z.c = z.b₁+z.b₂+z.t₁+z.t₂+z.c
    ring
  exact (z.reflected.lower hm).trans_eq hl

end EndGeometry
end
end Ritangle2020
