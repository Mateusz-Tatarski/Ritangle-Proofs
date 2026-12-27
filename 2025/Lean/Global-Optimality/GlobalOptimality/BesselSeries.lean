import GlobalOptimality.BesselEnergy

/-! # The order-one Bessel bound at real frequencies

We enclose the initial energy at six by two finite alternating sums.
The rest of the frequency range follows from monotonicity.
-/

namespace GlobalOptimality.DiscFourier

noncomputable section
open Finset Nat

def term (k n : ℕ) (x : ℝ) : ℝ :=
  (x/2)^k * ((x/2)^2)^n / ((n.factorial:ℝ) * (k+n).factorial)

theorem series (k : ℕ) (x : ℝ) :
    HasSum (fun n => (-1)^n * term k n x) (Complex.besselJ k x).re := by
  let z := -((x:ℂ)/2)^2
  have hs := (Complex.summable_pow_mul_regularizedHGFunCoeff_zero
    (b := {(k:ℂ)+1}) z).hasSum.mul_left (((x:ℂ)/2)^k)
  have he : Complex.besselJ k x =
      ((x:ℂ)/2)^k * ∑' n, z^n * Complex.regularizedHGFunCoeff 0 {(k:ℂ)+1} n := by
    rw [Complex.besselJ, Complex.cpow_natCast, Complex.regularizedHGFun,
      FormalMultilinearSeries.sum, Complex.regularizedHGFunSeries,
      FormalMultilinearSeries.ofScalars_apply_eq']
    simp [z, mul_comm]
  rw [he]
  convert Complex.hasSum_re hs using 1
  funext n
  have hg : (k:ℂ) + 1 + n = ↑(k+n:ℕ)+1 := by push_cast; ring
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, hg, Complex.Gamma_nat_eq_factorial]
  rw [← Complex.ofReal_re ((-1)^n * term k n x)]
  congr 1
  unfold term z
  push_cast
  rw [← neg_one_mul (((x:ℂ)/2)^2), mul_pow (-1)]
  ring

theorem partial_bound (k : ℕ) :
    |(Complex.besselJ k 6).re - ∑ n ∈ range 14, (-1)^n * term k n 6| ≤ term k 14 6 := by
  let f (n : ℕ) := term k (n+14) 6
  have hs := series k 6
  have hf : Summable f := by
    have h := (summable_nat_add_iff 14).mpr hs.summable.norm
    convert h using 1
    funext n
    have : 0 ≤ term k (n+14) 6 := by unfold term; positivity
    simp [f, abs_of_nonneg this]
  have hm : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    unfold f term
    rw [show n+1+14 = n+14+1 by omega, show k+(n+14+1) = k+(n+14)+1 by omega,
      factorial_succ (n+14), factorial_succ (k+(n+14)), pow_succ]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (6/2:ℝ)^2 ≤ ((n:ℝ)+14+1)*(k+((n:ℝ)+14)+1) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h
      (show 0 ≤ (6/2:ℝ)^k * ((6/2)^2)^(n+14) *
        ((n+14).factorial:ℝ) * (k+(n+14)).factorial by positivity)]
  have hb := alternating_series_error_bound f hm hf 0
  have hsum := hs.summable.sum_add_tsum_nat_add 14
  rw [hs.tsum_eq] at hsum
  norm_num at hsum
  rw [← hsum, add_sub_cancel_left]
  simpa [f, pow_add, show (-1:ℝ)^14 = 1 by norm_num] using hb

theorem initial_bounds :
    0.15064 ≤ j₀ 6 ∧ j₀ 6 ≤ 0.15065 ∧ -0.27669 ≤ j₁ 6 ∧ j₁ 6 ≤ -0.27668 := by
  have h₀ := abs_le.mp (partial_bound 0)
  have h₁ := abs_le.mp (partial_bound 1)
  norm_num [term, Finset.sum_range_succ, Nat.factorial] at h₀ h₁
  unfold j₀ j₁
  norm_num
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem initial_energy : energy 6 ≤ 0.804^2 := by
  obtain ⟨h₀, h₀', h₁, h₁'⟩ := initial_bounds
  have ha : j₁ 6 ^ 2 ≤ 0.27669^2 := by nlinarith
  have hb : (6*j₀ 6 - j₁ 6 / 2)^2 ≤ (6*0.15065+0.27669/2)^2 := by
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  unfold energy
  calc
    _ ≤ (6*0.27669^2 + 6*(6*0.15065+0.27669/2)^2 / (6^2-3/4) : ℝ) := by gcongr
    _ ≤ _ := by norm_num

theorem decay {x : ℝ} (hx : 6 ≤ x) : Real.sqrt x * |j₁ x| ≤ 0.804 := by
  have h := (energy_lower hx).trans ((energy_decreasing (Set.mem_Ici.mpr le_rfl)
    hx hx).trans initial_energy)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, Real.sq_sqrt (by linarith), sq_abs]
  exact h

end
end GlobalOptimality.DiscFourier
