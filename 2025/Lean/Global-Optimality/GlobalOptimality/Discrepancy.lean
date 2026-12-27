import GlobalOptimality.ClassCounts
import GlobalOptimality.MeshCount

/-! # Sparse discrepancy certificates

The column counter bounds all translations at a single integer threshold.
For each interval we test the count at its upper endpoint and the increasing
quadratic majorant at its lower endpoint. This permits skipping intermediate
site-count changes without assuming any smoothness of the count.
-/

namespace GlobalOptimality.MeshCount

/-- Each row (d,n) covers the squared-radius range from the preceding
threshold up to d, in units of 1/m², with a site cap of n. The final
endpoint is open. -/
def discrepancyCheck (m B gamma stop : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | low, [] => decide (stop ≤ low)
  | low, (d,n) :: rows =>
    decide (1000000 * m^2 * n ≤ 3141592 * low + 1000 * gamma * m * low.sqrt) &&
      check m B d n && discrepancyCheck m B gamma stop d rows

theorem discrepancy_sound {m B gamma stop low : ℕ} {rows : List (ℕ × ℕ)}
    (hm : 0 < m) (hc : discrepancyCheck m B gamma stop low rows = true)
    {R : ℝ} (hR : 0 ≤ R) (hB : R ≤ B)
    (hlo : low ≤ (m : ℝ)^2 * R^2) (hhi : (m : ℝ)^2 * R^2 < stop) :
    SiteCap R (3.141592 * R^2 + (gamma : ℝ)/1000 * R) := by
  induction rows generalizing low with
  | nil =>
    have h : stop ≤ low := of_decide_eq_true hc
    exact False.elim ((not_lt_of_ge ((Nat.cast_le.mpr h).trans hlo)) hhi)
  | cons row rows ih =>
    obtain ⟨d,n⟩ := row
    simp only [discrepancyCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases ht : (m : ℝ)^2 * R^2 < d
    · intro c
      have hn : ((discSiteFinset c R).card : ℝ) ≤ n :=
        Nat.cast_le.mpr (check_sound hm hc.1.2 hB ht)
      have ht : (low.sqrt : ℝ)^2 ≤ low := by exact_mod_cast Nat.sqrt_le' low
      have hroot : (low.sqrt : ℝ) ≤ m * R := by
        nlinarith [mul_nonneg (Nat.cast_nonneg m) hR]
      have hineq : 1000000 * (m : ℝ)^2 * n ≤ 3141592 * low +
          1000 * (gamma : ℝ) * m * low.sqrt := by exact_mod_cast hc.1.1
      have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
      apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ)^2 by positivity)
      linarith only [hineq, hlo, mul_le_mul_of_nonneg_left hn (sq_nonneg (m : ℝ)),
        mul_le_mul_of_nonneg_left hroot (show 0 ≤ (gamma : ℝ) * m by positivity)]
    · exact ih hc.2 (le_of_not_gt ht)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The first seven sparse intervals starting at radius 75. -/
private theorem start_checked : discrepancyCheck 16 76 540 1443985 1440000
    [(1440625,17711), (1441250,17719), (1441700,17727), (1442321,17732),
     (1442897,17740), (1443569,17747), (1443985,17755)] = true := by
  decide +kernel

theorem discrepancy_start {R : ℝ} (hR : 75 ≤ R) (hR' : R ≤ 75.1) :
    SiteCap R (3.141592 * R^2 + 0.54 * R) := by
  have h := discrepancy_sound (R := R) (by decide) start_checked
    (by linarith) (by norm_num; linarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith)
  apply h.mono le_rfl
  norm_num


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem at200_checked : discrepancyCheck 16 201 372 10240777 10240000
    [(10240777,125738)] = true := by
  decide +kernel

/-- The first interval in the 200–300 band. -/
theorem discrepancy_200 {R : ℝ} (hR : 200 ≤ R) (hR' : R ≤ 200.007) :
    SiteCap R (3.141592 * R^2 + 0.372 * R) := by
  have h := discrepancy_sound (R := R) (by decide) at200_checked
    (by linarith) (by norm_num; linarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith)
  apply h.mono le_rfl
  norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem at340_checked : discrepancyCheck 24 341 253 66585760 66585600
    [(66585760,363254)] = true := by
  decide +kernel

/-- The first interval in the 340–345 band. -/
theorem discrepancy_340 {R : ℝ} (hR : 340 ≤ R) (hR' : R ≤ 340.0004) :
    SiteCap R (3.141592 * R^2 + 0.253 * R) := by
  have h := discrepancy_sound (R := R) (by decide) at340_checked
    (by linarith) (by norm_num; linarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith)
  apply h.mono le_rfl
  norm_num

end GlobalOptimality.MeshCount
