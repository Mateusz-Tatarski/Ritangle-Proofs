import GlobalOptimality.UniformBound
import GlobalOptimality.DiscFamilies
import Mathlib.Analysis.Asymptotics.Theta

/-! # A two-sided rate for the construction (Proposition 2.1)

The existing construction uses large discs of radius B with the horizontal
period 2B. We select a subsequence where rounding up the vertical period
leaves at least 27 extra units of height. The resulting loss of order B
in the orbit count supplies the lower estimate on the score gap.
-/

namespace GlobalOptimality
open Achievability Filter Asymptotics
open scoped Topology
noncomputable section

namespace ConstructionRate

/-- Four steps increase the rounding error by 7 − 4√3 modulo 1.
At most thirteen such steps suffice to reach the interval [0.9,1). -/
theorem next (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ n ≤ m+52 ∧ Real.sqrt 3 * radius n + 27 ≤ height n := by
  let x := Real.sqrt 3 * ((m : ℝ) + 1)
  let e := (⌈x⌉ : ℝ) - x
  let t := 7 - 4 * Real.sqrt 3
  have he : 0 ≤ e := sub_nonneg.mpr (Int.le_ceil x)
  have he' : e < 1 := sub_lt_iff_lt_add'.mpr (Int.ceil_lt_add_one x)
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hl : 0.07 < t := by dsimp [t]; nlinarith
  have hu : t < 0.08 := by dsimp [t]; nlinarith [Real.sqrt_nonneg 3]
  have ht : 0 < t := by linarith
  let k := ⌈(0.9-e)/t⌉₊
  have hk : k ≤ 13 := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ ht).mpr
    norm_num
    linarith
  have ha : 0.9 ≤ e + (k:ℝ)*t := by
    have := (div_le_iff₀ ht).mp (Nat.le_ceil ((0.9-e)/t))
    change 0.9-e ≤ (k:ℝ)*t at this
    linarith
  have hb : e + (k:ℝ)*t < 1 := by
    by_cases he0 : e ≤ 0.9
    · have h := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr he0) ht.le)
      have h' := (lt_div_iff₀ ht).mp (show (k:ℝ)-1 < (0.9-e)/t by
        change (k:ℝ) < (0.9-e)/t + 1 at h
        linarith)
      linarith
    have hk0 : k ≤ 0 := Nat.ceil_le.mpr (by
      simpa using div_nonpos_of_nonpos_of_nonneg (by linarith : 0.9-e ≤ 0) ht.le)
    simpa [Nat.eq_zero_of_le_zero hk0] using he'
  refine ⟨m+4*k,by omega,by omega,?_⟩
  have hc : ⌈Real.sqrt 3 * (((m+4*k:ℕ) : ℝ) + 1)⌉ = ⌈x⌉ + 7 * (k:ℤ) := by
    apply Int.ceil_eq_iff.mpr
    unfold e t x at ha hb
    dsimp [x]
    push_cast
    constructor <;> linarith only [ha,hb]
  unfold radius height
  rw [hc]
  unfold e t x at ha
  dsimp [x]
  push_cast
  linarith only [ha]

def index (m : ℕ) : ℕ := (next (53*m)).choose

theorem index_spec (m : ℕ) :
    53*m ≤ index m ∧ index m ≤ 53*m+52 ∧
    Real.sqrt 3 * radius (index m) + 27 ≤ height (index m) :=
  (next (53*m)).choose_spec

theorem increasing : StrictMono index := by
  intro m n h
  have := (index_spec m).2.1
  have := (index_spec n).1
  omega

/-- A rounding gain of 27 in height more than compensates for
the enlargement from B to B + 7 in the estimate for deleted sites. -/
private theorem area_bounds {n : ℕ} (hr : 100 ≤ radius n)
    (hh : Real.sqrt 3 * radius n + 27 ≤ height n) :
    (radius n + 7)^2 + radius n / 2 ≤ area n / (2 * Real.sqrt 3) ∧
    area n ≤ 6 * radius n ^ 2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hl : Real.sqrt 3 ≤ 1.8 := by nlinarith
  have hu : height n ≤ Real.sqrt 3 * radius n + 30 := by
    unfold height radius
    linarith [Int.ceil_lt_add_one (Real.sqrt 3 * ((n : ℝ) + 1))]
  have hp := radius_pos n
  constructor
  · calc
      _ ≤ radius n ^ 2 + 15 * radius n := by linarith
      _ ≤ area n / (2 * Real.sqrt 3) := by
        apply (le_div_iff₀ (by positivity)).mpr
        unfold area
        have h : Real.sqrt 3 * radius n + 15 * Real.sqrt 3 ≤ height n := by linarith
        linarith only [mul_le_mul_of_nonneg_left h hp.le]
  have h : height n ≤ 3 * radius n := by
    linarith [mul_le_mul_of_nonneg_right hl hp.le]
  unfold area
  linarith only [mul_le_mul_of_nonneg_left h hp.le]

private theorem gap {R A d : ℝ} (hr : 100 ≤ R) (hd : 0 < d)
    (ha : A ≤ 6*R^2) (he : R/20 ≤ d - A/bound) :
    1/R ≤ bound - A/d := by
  have hp : 0 < R := by linarith
  have hb : 300 < bound := by linarith [bound_gt]
  have hb' : 0 < bound := by linarith
  by_cases h : d ≤ A
  · have he' := mul_le_mul_of_nonneg_left he hb'.le
    rw [mul_sub, mul_div_cancel₀ _ hb'.ne'] at he'
    have hmul : 6*R ≤ bound*d - A := by
      linarith only [he',mul_le_mul_of_nonneg_right hb.le hp.le,hp]
    rw [show bound - A/d = (bound*d-A)/d by field_simp]
    exact (div_le_div_iff₀ hp hd).mpr (by
      linarith only [mul_le_mul_of_nonneg_right hmul hp.le,ha,h])
  have hq : A/d ≤ 1 := (div_le_one hd).mpr (le_of_not_ge h)
  have hR : 1/R ≤ 1 := (div_le_one hp).mpr (by linarith)
  linarith

theorem lower {n : ℕ} (hr : 100 ≤ radius n)
    (hh : Real.sqrt 3 * radius n + 27 ≤ height n) :
    1 / radius n ≤ bound - (approaching n).score := by
  obtain ⟨h₁,h₂⟩ := area_bounds hr hh
  have h₃ := (familyCountingEstimates.outer n)
  have hδ : area n / bound = (area n - Real.pi*(area n/(2*Real.sqrt 3)))/30 := by
    rw [bound,div_div_eq_mul_div]
    ring
  rw [approaching,ofPeriodicCover_score,construction_score,familyScore,score]
  apply gap hr (by positivity) h₂
  rw [hδ]
  have hπ : 3 ≤ Real.pi := by linarith [Real.pi_gt_d2]
  have h₄ := mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right hπ (radius_pos n).le,
    show (0:ℝ) ≤ (repairOrbits n).card by positivity]

def sequence (m : ℕ) : Arrangement := approaching (index m)

theorem limit : Tendsto (fun m => (sequence m).score) atTop (𝓝 bound) :=
  approaching_limit.comp increasing.tendsto_atTop

theorem rate :
    (fun m : ℕ => bound - (sequence m).score) =Θ[atTop] (fun m : ℕ => 1 / (m:ℝ)) := by
  constructor
  · obtain ⟨C,hC,h⟩ := achievability_rate
    apply IsBigO.of_bound C
    filter_upwards [increasing.tendsto_atTop.eventually h,eventually_ge_atTop 1] with m hm hm1
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hn : (m:ℝ) ≤ index m := by
      have := (index_spec m).1
      exact_mod_cast (show m ≤ index m by omega)
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0 ≤ 1/(m:ℝ)),
      sequence,approaching,ofPeriodicCover_score,abs_sub_comm,mul_one_div]
    exact hm.trans (div_le_div_of_nonneg_left hC.le hm' (by linarith))
  apply IsBigO.of_bound 3180
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨hl,hu,hh⟩ := index_spec m
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hl' : 53*(m:ℝ) ≤ index m := by exact_mod_cast hl
  have hu' : (index m:ℝ) ≤ 53*(m:ℝ)+52 := by exact_mod_cast hu
  have hr : 100 ≤ radius (index m) := by unfold radius; linarith
  have hq := lower hr hh
  have hp := radius_pos (index m)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1/(m:ℝ)),Real.norm_eq_abs]
  calc
    _ ≤ 3180 * (1 / radius (index m)) := by
      rw [mul_one_div]
      apply (div_le_div_iff₀ (by linarith : 0 < (m:ℝ)) hp).mpr
      unfold radius
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (hq.trans (le_abs_self _)) (by norm_num)

end ConstructionRate

/-- Proposition 2.1, including both directions of the asymptotic estimate. -/
theorem proposition_2_1 :
    ∃ F : ℕ → AdmissibleFamily,
      Tendsto (fun m => (F m).score) atTop (𝓝 bound) ∧
      (fun m => bound - (F m).score) =Θ[atTop] (fun m => 1 / (m:ℝ)) := by
  refine ⟨fun m => (ConstructionRate.sequence m).family,?_⟩
  simp only [Arrangement.family_score]
  exact ⟨ConstructionRate.limit, ConstructionRate.rate⟩

end
end GlobalOptimality
