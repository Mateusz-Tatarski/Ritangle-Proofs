module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic

/-! # Asymptotics
From the unified counting estimate to the quantitative score limit.
-/

open Filter
open scoped Topology

@[expose] public section

namespace Achievability

noncomputable section

def target : ℝ := 30 / (1 - Real.pi / (2 * Real.sqrt 3))

/-- The radius parameter starts at 30, so the inner radii in the counting
estimates are positive for every index. -/
def radius (m : ℕ) : ℝ := 30 * ((m : ℝ) + 1)

def height (m : ℕ) : ℝ := 30 * (⌈Real.sqrt 3 * ((m : ℝ) + 1)⌉ : ℤ)

def area (m : ℕ) : ℝ := 2 * radius m * height m

theorem target_denominator_pos : 0 < 1 - Real.pi / (2 * Real.sqrt 3) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hs0 := Real.sqrt_nonneg 3
  have hs1 : (8:ℝ)/5 < Real.sqrt 3 := by nlinarith
  have hp := Real.pi_lt_d2
  have hn : 0 < 2 * Real.sqrt 3 := by linarith
  have : Real.pi / (2 * Real.sqrt 3) < 1 := (div_lt_iff₀ hn).2 (by linarith)
  linarith

theorem height_ge (m : ℕ) : Real.sqrt 3 * radius m ≤ height m := by
  unfold radius height
  have h := Int.le_ceil (Real.sqrt 3 * ((m : ℝ) + 1))
  linarith

theorem radius_pos (m : ℕ) : 0 < radius m := by
  unfold radius
  positivity

theorem inverse_radius_limit :
    Tendsto (fun m => (radius m)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto radius atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have hc := (tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) (b/30)
    filter_upwards [hc] with m hm
    unfold radius
    linarith [show (0:ℝ) ≤ m by positivity]
  exact h.inv_tendsto_atTop

/-- The two sides of the paper's single area comparison. -/
structure CountingEstimates (microCount repairCount : ℕ → ℕ) : Prop where
  inner (m : ℕ) :
    Real.pi * (radius m - 1)^2 + (repairCount m : ℝ) ≤
      area m - 30 * (microCount m : ℝ)
  outer (m : ℕ) :
    area m - 30 * (microCount m : ℝ) ≤ Real.pi * (radius m + 7)^2

def score (microCount repairCount : ℕ → ℕ) (m : ℕ) : ℝ :=
  area m / (1 + (microCount m : ℝ) + (repairCount m : ℝ))

/-- Quantitative version of the paper's final asymptotic estimate. -/
theorem score_error {microCount repairCount : ℕ → ℕ}
    (h : CountingEstimates microCount repairCount) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ m in atTop, |score microCount repairCount m - target| ≤ C / radius m := by
  let b := 2 * Real.sqrt 3
  let c := (b - Real.pi) / 30
  let a := fun m => area m / radius m ^ 2
  let d := fun m => (1 + (microCount m : ℝ) + (repairCount m : ℝ)) / radius m ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by
    have h₁ := (div_lt_iff₀ hb).mp
      (show Real.pi / b < 1 by dsimp [b]; linarith [target_denominator_pos])
    dsimp [c]
    linarith
  have htarget : target = b / c := by
    unfold target
    change 30 / (1 - Real.pi / b) = b / c
    have hc' : b - Real.pi ≠ 0 := by dsimp [c] at hc; linarith
    dsimp [c]
    field_simp [hb.ne', hc', target_denominator_pos.ne']
  have hAlo : ∀ m, b * radius m ^ 2 ≤ area m := by
    intro m
    dsimp [b, area]
    nlinarith [mul_nonneg (sub_nonneg.mpr (height_ge m)) (radius_pos m).le]
  have hAhi : ∀ m, area m ≤ b * radius m ^ 2 + 60 * radius m := by
    intro m
    have h₂ : height m ≤ Real.sqrt 3 * radius m + 30 := by
      unfold height radius
      linarith [Int.ceil_lt_add_one (Real.sqrt 3 * ((m : ℝ) + 1))]
    dsimp [b, area]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (radius_pos m).le]
  have ha : ∀ m, |a m - b| ≤ 60 / radius m := by
    intro m
    have hR := radius_pos m
    rw [show a m - b = (area m - b * radius m ^ 2) / radius m ^ 2 by
      dsimp [a]; field_simp [hR.ne']]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hR)]
    rw [show 60 / radius m = (60 * radius m) / radius m ^ 2 by field_simp [hR.ne']]
    apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hR)).2
    exact abs_le.mpr ⟨by linarith [hAlo m], by linarith [hAhi m]⟩
  have hd : ∀ m, |d m - c| ≤ 100 / radius m := by
    intro m
    have hR := radius_pos m
    have hR30 : 30 ≤ radius m := by unfold radius; linarith [show (0 : ℝ) ≤ m by positivity]
    have hπ0 := Real.pi_pos
    have hπ4 := Real.pi_lt_four
    have hπR := mul_nonneg (sub_nonneg.mpr hπ4.le) hR.le
    have hNlo := h.outer m
    have hNhi := h.inner m
    have hT : (repairCount m : ℝ) ≤ Real.pi * (16 * radius m + 48) := by
      nlinarith only [hNlo, hNhi]
    have hT0 : (0 : ℝ) ≤ repairCount m := by positivity
    have hraw : |1 + (microCount m : ℝ) + (repairCount m : ℝ) - c * radius m ^ 2|
        ≤ 100 * radius m := by
      apply abs_le.mpr
      dsimp [c]
      constructor <;> nlinarith [hAlo m, hAhi m]
    rw [show d m - c =
      (1 + (microCount m : ℝ) + (repairCount m : ℝ) - c * radius m ^ 2) / radius m ^ 2 by
      dsimp [d]; field_simp [hR.ne']]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hR)]
    rw [show 100 / radius m = (100 * radius m) / radius m ^ 2 by field_simp [hR.ne']]
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hR)).2 hraw
  have hdlim : Tendsto d atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun m => c - 100 / radius m) atTop (𝓝 c) by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (inverse_radius_limit.const_mul 100))
      (show Tendsto (fun m => c + 100 / radius m) atTop (𝓝 c) by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add (inverse_radius_limit.const_mul 100))
      (fun m => by linarith [(abs_le.mp (hd m)).1])
      (fun m => by linarith [(abs_le.mp (hd m)).2])
  have hlarge : ∀ᶠ m in atTop, c / 2 < d m :=
    hdlim.eventually (Ioi_mem_nhds (by linarith))
  refine ⟨(60 * c + 100 * b) / (c * (c / 2)), by positivity, ?_⟩
  filter_upwards [hlarge] with m hm
  have hdm : 0 < d m := by linarith
  have hR := radius_pos m
  have he : score microCount repairCount m = a m / d m := by
    simp [a, d, score, div_div_div_cancel_right₀ (pow_ne_zero 2 hR.ne')]
  rw [he, htarget]
  calc
    |a m / d m - b / c| =
        |(a m - b) * c - b * (d m - c)| / (d m * c) := by
      rw [show a m / d m - b / c =
        ((a m - b) * c - b * (d m - c)) / (d m * c) by
          field_simp [hdm.ne', hc.ne']; ring]
      rw [abs_div, abs_of_pos (mul_pos hdm hc)]
    _ ≤ (|a m - b| * c + b * |d m - c|) / (d m * c) := by
      apply div_le_div_of_nonneg_right _ (mul_pos hdm hc).le
      simpa only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hc, abs_of_pos hb] using
        abs_sub_le ((a m - b) * c) 0 (b * (d m - c))
    _ ≤ (60 / radius m * c + b * (100 / radius m)) / (d m * c) := by
      gcongr
      · exact ha m
      · exact hd m
    _ = ((60 * c + 100 * b) / radius m) / (d m * c) := by ring
    _ ≤ ((60 * c + 100 * b) / radius m) / (c * (c / 2)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr hm.le) hc.le]
    _ = (60 * c + 100 * b) / (c * (c / 2)) / radius m := by ring


/-- The counting estimates imply convergence to the proposed lower bound. -/
theorem score_tendsto {microCount repairCount : ℕ → ℕ}
    (h : CountingEstimates microCount repairCount) :
    Tendsto (score microCount repairCount) atTop (𝓝 target) := by
  obtain ⟨C, _, hC⟩ := score_error h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun m => target - C / radius m) atTop (𝓝 target) by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (inverse_radius_limit.const_mul C))
    (show Tendsto (fun m => target + C / radius m) atTop (𝓝 target) by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add (inverse_radius_limit.const_mul C)) ?_ ?_
  · filter_upwards [hC] with m hm
    linarith [(abs_le.mp hm).1]
  · filter_upwards [hC] with m hm
    linarith [(abs_le.mp hm).2]



end

end Achievability

end
