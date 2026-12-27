import GlobalOptimality.MeshCount
import GlobalOptimality.ClassCounts

/-! # Radius-dependent site bounds for the preliminary packing tests

Each row checks a constant bound on a half-open interval of squared
radii, scaled by the square of the mesh denominator. -/

namespace GlobalOptimality.MeshCount

def packingCheck (m B k rate stop : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | low, [] => decide (stop ≤ low)
  | low, (next, cap) :: rows =>
      decide (100000 * m^2 * cap ≤ 100000 * m^2 * k + rate * low) &&
        check m B next cap && packingCheck m B k rate stop next rows

theorem packingCheck_sound {m B k rate stop low : ℕ} {rows : List (ℕ × ℕ)}
    (hm : 0 < m) (hc : packingCheck m B k rate stop low rows = true)
    {r : ℝ} (hr : r ≤ B)
    (hlo : low ≤ (m : ℝ)^2 * r^2) (hhi : (m : ℝ)^2 * r^2 < stop) :
    SiteCap r (k + rate/100000 * r^2) := by
  intro c
  induction rows generalizing low with
  | nil =>
    have h : stop ≤ low := of_decide_eq_true hc
    exact False.elim ((not_lt_of_ge ((Nat.cast_le.mpr h).trans hlo)) hhi)
  | cons row rows ih =>
    obtain ⟨next, cap⟩ := row
    simp only [packingCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases ht : (m : ℝ)^2 * r^2 < next
    · have hcap : ((discSiteFinset c r).card : ℝ) ≤ cap :=
        Nat.cast_le.mpr (check_sound hm hc.1.2 hr ht)
      have hrate : 100000 * (m : ℝ)^2 * cap ≤ 100000 * (m : ℝ)^2 * k + rate * low := by
        exact_mod_cast hc.1.1
      have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
      apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ)^2 by positivity)
      linarith only [hrate, mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) rate),
        mul_le_mul_of_nonneg_left hcap (sq_nonneg (m : ℝ))]
    · exact ih hc.2 (le_of_not_gt ht)

theorem packingCheck_range {m A B k rate : ℕ} {rows : List (ℕ × ℕ)}
    (hm : 0 < m) (hc : packingCheck m B k rate (m^2 * B^2) (m^2 * A^2) rows = true)
    {r : ℝ} (hr : A ≤ r) (hB : r < B) :
    SiteCap r (k + rate/100000 * r^2) := by
  apply packingCheck_sound hm hc hB.le
  · push_cast
    gcongr
  · push_cast
    have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
    gcongr
    exact (Nat.cast_nonneg _).trans hr

end GlobalOptimality.MeshCount
