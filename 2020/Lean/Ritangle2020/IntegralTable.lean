module

public import Ritangle2020.Constants
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! Rational bounds for the quarter-disc integrals in Appendix A. The eighth
term is retained here. Squaring the approximating polynomial gives a
nonnegative remainder of order 18, so we can work with finite polynomials. -/
namespace Ritangle2020
noncomputable section
open Real Set

def diskIntegral (x : ℝ) := ∫ s in (0:ℝ)..x, √(1-s^2)

theorem disk_formula {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    diskIntegral x = (arcsin x + x * √(1-x^2)) / 2 := by
  let g := fun s : ℝ => (arcsin s + s * √(1-s^2)) / 2
  have hg : Continuous g := by unfold g; fun_prop
  have hd : ∀ s ∈ Ioo 0 x, HasDerivAt g (√(1-s^2)) s := by
    intro s hs
    have h : 0 < 1-s^2 := by nlinarith [hs.1, hs.2]
    have h₁ := hasDerivAt_arcsin (x := s) (by linarith [hs.1]) (by linarith [hs.2])
    have h₂ := ((hasDerivAt_id' s).pow 2).const_sub 1
    have h₃ := (h₁.add ((hasDerivAt_id' s).mul (h₂.sqrt h.ne'))).div_const 2
    convert h₃ using 1
    simp only [Pi.pow_apply]
    norm_num
    have ht := sq_sqrt h.le
    field_simp
    nlinarith
  unfold diskIntegral
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hg.continuousOn hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [g]

theorem disk_full : diskIntegral 1 = π / 4 := by
  rw [disk_formula (by norm_num) le_rfl, arcsin_one]
  norm_num; ring

theorem disk_complement {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    diskIntegral x = π/4 + x * √(1-x^2) - diskIntegral (√(1-x^2)) := by
  have h : 0 ≤ 1-x^2 := by nlinarith
  rw [disk_formula hx hy, disk_formula (sqrt_nonneg _) (by rw [sqrt_le_iff]; constructor <;> nlinarith)]
  rw [sq_sqrt h, show 1-(1-x^2) = x^2 by ring, sqrt_sq hx, ← arccos_eq_arcsin hx,
    arccos_eq_pi_div_two_sub_arcsin]
  ring

private def P (x : ℝ) : ℝ :=
  1 - 1/2 * x^2 -
    1/8 * x^4 -
    1/16 * x^6 -
    5/128 * x^8 -
    7/256 * x^10 -
    21/1024 * x^12 -
    33/2048 * x^14 -
    429/32768 * x^16

private def T (x : ℝ) : ℝ :=
  x - 1/6 * x^3 -
    1/40 * x^5 -
    1/112 * x^7 -
    5/1152 * x^9 -
    7/2816 * x^11 -
    21/13312 * x^13 -
    33/30720 * x^15 -
    429/557056 * x^17

private theorem P_bounds {x : ℝ} (hx : 0 ≤ x) (hy : x^2 ≤ 1/2) :
    P x - x^18/16 ≤ √(1-x^2) ∧ √(1-x^2) ≤ P x := by
  have h : 0 ≤ 1 - x^2 := by linarith
  have h₁ : x ≤ 1 := by nlinarith
  have h₂ : 0 ≤ P x := by
    unfold P
    have b1 : x^2 ≤ 1/2 := by
      calc
        _ = x^2 * x^0 := by ring
        _ ≤ (1/2) * 1 := mul_le_mul hy (pow_le_one₀ hx h₁) (by positivity) (by norm_num)
        _ = 1/2 := by ring
    have b2 : x^4 ≤ 1/2 := by
      calc
        _ = x^2 * x^2 := by ring
        _ ≤ (1/2) * 1 := mul_le_mul hy (pow_le_one₀ hx h₁) (by positivity) (by norm_num)
        _ = 1/2 := by ring
    have b3 : x^6 ≤ 1/2 := by
      calc
        _ = x^2 * x^4 := by ring
        _ ≤ (1/2) * 1 := mul_le_mul hy (pow_le_one₀ hx h₁) (by positivity) (by norm_num)
        _ = 1/2 := by ring
    have b4 : x^8 ≤ 1/2 := by
      calc
        _ = x^2 * x^6 := by ring
        _ ≤ (1/2) * 1 := mul_le_mul hy (pow_le_one₀ hx h₁) (by positivity) (by norm_num)
        _ = 1/2 := by ring
    have b5 : x^10 ≤ 1/2 := by
      calc
        _ = x^2 * x^8 := by ring
        _ ≤ (1/2) * 1 := mul_le_mul hy (pow_le_one₀ hx h₁) (by positivity) (by norm_num)
        _ = 1/2 := by ring
    have b6 : x^12 ≤ 1/2 := by
      calc
        _ = x^2 * x^10 := by ring
        _ ≤ (1/2) * 1 := mul_le_mul hy (pow_le_one₀ hx h₁) (by positivity) (by norm_num)
        _ = 1/2 := by ring
    have b7 : x^14 ≤ 1/2 := by
      calc
        _ = x^2 * x^12 := by ring
        _ ≤ (1/2) * 1 := mul_le_mul hy (pow_le_one₀ hx h₁) (by positivity) (by norm_num)
        _ = 1/2 := by ring
    have b8 : x^16 ≤ 1/2 := by
      calc
        _ = x^2 * x^14 := by ring
        _ ≤ (1/2) * 1 := mul_le_mul hy (pow_le_one₀ hx h₁) (by positivity) (by norm_num)
        _ = 1/2 := by ring
    linarith
  let R := 23429120/1073741824 * x^0 +
    8200192/1073741824 * x^2 +
    4313088/1073741824 * x^4 +
    2496000/1073741824 * x^6 +
    1478400/1073741824 * x^8 +
    855360/1073741824 * x^10 +
    453024/1073741824 * x^12 +
    184041/1073741824 * x^14
  have he : (P x)^2 - (1 - x^2) = x^18 * R := by unfold P R; ring
  have hr : 0 ≤ R := by unfold R; positivity
  have hr' : R ≤ 1/16 := by
    unfold R
    have b1 : x^2 ≤ 1 := pow_le_one₀ hx h₁
    have b2 : x^4 ≤ 1 := pow_le_one₀ hx h₁
    have b3 : x^6 ≤ 1 := pow_le_one₀ hx h₁
    have b4 : x^8 ≤ 1 := pow_le_one₀ hx h₁
    have b5 : x^10 ≤ 1 := pow_le_one₀ hx h₁
    have b6 : x^12 ≤ 1 := pow_le_one₀ hx h₁
    have b7 : x^14 ≤ 1 := pow_le_one₀ hx h₁
    linarith
  have h₃ : √(1-x^2) ≤ P x := by
    apply (sqrt_le_left h₂).mpr
    linarith [mul_nonneg (pow_nonneg hx 18) hr]
  have h₄ : 1/2 ≤ √(1-x^2) := by
    apply le_sqrt_of_sq_le
    linarith
  have h₅ := mul_le_mul_of_nonneg_left hr' (pow_nonneg hx 18)
  have h₆ := mul_le_mul_of_nonneg_left (show 1 ≤ P x + √(1-x^2) by linarith)
    (sub_nonneg.mpr h₃)
  exact ⟨by nlinarith [sq_sqrt h], h₃⟩

private theorem T_deriv (x : ℝ) : HasDerivAt T (P x) x := by
  have H := hasDerivAt_id' x
  have h1 : HasDerivAt (fun y : ℝ => 1/6 * y^3) (1/2 * x^2) x := by
    have hd := (H.pow 3).const_mul (1/6)
    convert hd using 1
    norm_num; ring
  have h2 : HasDerivAt (fun y : ℝ => 1/40 * y^5) (1/8 * x^4) x := by
    have hd := (H.pow 5).const_mul (1/40)
    convert hd using 1
    norm_num; ring
  have h3 : HasDerivAt (fun y : ℝ => 1/112 * y^7) (1/16 * x^6) x := by
    have hd := (H.pow 7).const_mul (1/112)
    convert hd using 1
    norm_num; ring
  have h4 : HasDerivAt (fun y : ℝ => 5/1152 * y^9) (5/128 * x^8) x := by
    have hd := (H.pow 9).const_mul (5/1152)
    convert hd using 1
    norm_num; ring
  have h5 : HasDerivAt (fun y : ℝ => 7/2816 * y^11) (7/256 * x^10) x := by
    have hd := (H.pow 11).const_mul (7/2816)
    convert hd using 1
    norm_num; ring
  have h6 : HasDerivAt (fun y : ℝ => 21/13312 * y^13) (21/1024 * x^12) x := by
    have hd := (H.pow 13).const_mul (21/13312)
    convert hd using 1
    norm_num; ring
  have h7 : HasDerivAt (fun y : ℝ => 33/30720 * y^15) (33/2048 * x^14) x := by
    have hd := (H.pow 15).const_mul (33/30720)
    convert hd using 1
    norm_num; ring
  have h8 : HasDerivAt (fun y : ℝ => 429/557056 * y^17) (429/32768 * x^16) x := by
    have hd := (H.pow 17).const_mul (429/557056)
    convert hd using 1
    norm_num; ring
  have sub {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) :
      HasDerivAt (fun y => f y - g y) (a-b) x := hf.sub hg
  exact (sub (sub (sub (sub (sub (sub (sub (sub H h1) h2) h3) h4) h5) h6) h7) h8)

private theorem disk_bounds {x : ℝ} (hx : 0 ≤ x) (hy : x^2 ≤ 1/2) :
    T x - 0.000005 ≤ diskIntegral x ∧ diskIntegral x ≤ T x := by
  have hp : Continuous P := by unfold P; fun_prop
  have hf : Continuous (fun t : ℝ => √(1-t^2)) := by fun_prop
  have hd : ∫ t in (0:ℝ)..x, P t = T x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => T_deriv t)
      (hp.intervalIntegrable _ _)]
    norm_num [T]
  have hi : ∫ t in (0:ℝ)..x, t^18/16 = x^19/304 := by
    have h := fun t : ℝ => ((hasDerivAt_id' t).pow 19).div_const 304
    have h' : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s^19/304) (t^18/16) t := by
      intro t
      convert h t using 1
      norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h' t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  have h₁ : ∀ t ∈ Icc 0 x, t^2 ≤ 1/2 := fun t ht => by nlinarith [ht.1,ht.2]
  have h₂ : x^19/304 ≤ 0.000005 := by
    have hh : x ≤ 0.71 := by nlinarith
    have hh' : (x^2)^9 ≤ (1/2)^9 := pow_le_pow_left₀ (sq_nonneg _) hy 9
    have h₃ := mul_le_mul hh' hh hx (by norm_num)
    nlinarith
  unfold diskIntegral
  constructor
  · have h₃ := intervalIntegral.integral_mono_on hx
      (hp.sub (show Continuous (fun t : ℝ => t^18/16) by fun_prop) |>.intervalIntegrable (μ := MeasureTheory.volume) 0 x)
      (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 x) (fun t ht => (P_bounds ht.1 (h₁ t ht)).1)
    simp only [Pi.sub_apply] at h₃
    rw [intervalIntegral.integral_sub (hp.intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ => t^18/16) by fun_prop).intervalIntegrable _ _), hd, hi] at h₃
    linarith
  · rw [← hd]
    exact intervalIntegral.integral_mono_on hx (hf.intervalIntegrable _ _) (hp.intervalIntegrable _ _)
      (fun t ht => (P_bounds ht.1 (h₁ t ht)).2)

private theorem disk_large {x l u : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1)
    (hl : 0 ≤ l) (hu : u^2 ≤ 1/2) (h₁ : l^2 ≤ 1-x^2) (h₂ : 1-x^2 ≤ u^2) (hu' : 0 ≤ u) :
    π/4 + x*l - T u ≤ diskIntegral x ∧ diskIntegral x ≤ π/4 + x*u - T l + 0.000005 := by
  have h : 0 ≤ 1-x^2 := by nlinarith
  have h₃ := (le_sqrt hl h).mpr h₁
  have h₄ := (sqrt_le_left hu').mpr h₂
  have h₅ : l^2 ≤ 1/2 := by linarith
  have hm : Monotone diskIntegral := by
    intro a b hab
    have hf : Continuous (fun t : ℝ => √(1-t^2)) := by fun_prop
    unfold diskIntegral
    have H := intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 a)
      (hf.intervalIntegrable (μ := MeasureTheory.volume) a b)
    have h' : 0 ≤ ∫ t in a..b, √(1-t^2) :=
      intervalIntegral.integral_nonneg hab fun _ _ => sqrt_nonneg _
    linarith
  rw [disk_complement hx hy]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₃ hx, hm h₄, (disk_bounds hu' hu).2]
  · linarith [mul_le_mul_of_nonneg_left h₄ hx, hm h₃, (disk_bounds hl h₅).1]

theorem disk_1 : |diskIntegral (1/30) - 0.03333| < 0.00001 := by
  rw [abs_lt]
  have h := disk_bounds (x := 1/30) (by norm_num) (by norm_num)
  norm_num [T] at h
  constructor <;> linarith [pi_gt_d6, pi_lt_d6]

theorem disk_2 : |diskIntegral (3/40) - 0.07493| < 0.00001 := by
  rw [abs_lt]
  have h := disk_bounds (x := 3/40) (by norm_num) (by norm_num)
  norm_num [T] at h
  constructor <;> linarith [pi_gt_d6, pi_lt_d6]

theorem disk_3 : |diskIntegral (6/25) - 0.23768| < 0.00001 := by
  rw [abs_lt]
  have h := disk_bounds (x := 6/25) (by norm_num) (by norm_num)
  norm_num [T] at h
  constructor <;> linarith [pi_gt_d6, pi_lt_d6]

theorem disk_4 : |diskIntegral (5/16) - 0.30734| < 0.00001 := by
  rw [abs_lt]
  have h := disk_bounds (x := 5/16) (by norm_num) (by norm_num)
  norm_num [T] at h
  constructor <;> linarith [pi_gt_d6, pi_lt_d6]

theorem disk_5 : |diskIntegral (4/7) - 0.53859| < 0.00001 := by
  rw [abs_lt]
  have h := disk_bounds (x := 4/7) (by norm_num) (by norm_num)
  norm_num [T] at h
  constructor <;> linarith [pi_gt_d6, pi_lt_d6]

theorem disk_6 : |diskIntegral (3/5) - 0.56175| < 0.00001 := by
  rw [abs_lt]
  have h := disk_bounds (x := 3/5) (by norm_num) (by norm_num)
  norm_num [T] at h
  constructor <;> linarith [pi_gt_d6, pi_lt_d6]

theorem disk_7 : |diskIntegral (11/15) - 0.66089| < 0.00001 := by
  rw [abs_lt]
  have h := disk_large (x := 11/15) (l := 0.67986926) (u := 0.67986927) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [T] at h
  constructor <;> linarith [pi_gt_d6, pi_lt_d6]

theorem disk_8 : |diskIntegral (21/25) - 0.72653| < 0.00001 := by
  rw [abs_lt]
  have h := disk_large (x := 21/25) (l := 0.54258639) (u := 0.54258640) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [T] at h
  constructor <;> linarith [pi_gt_d6, pi_lt_d6]

theorem disk_9 : |diskIntegral (9/10) - 0.75604| < 0.00001 := by
  rw [abs_lt]
  have h := disk_large (x := 9/10) (l := 0.43588989) (u := 0.43588990) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [T] at h
  constructor <;> linarith [pi_gt_d6, pi_lt_d6]

end
end Ritangle2020
