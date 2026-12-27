import GlobalOptimality.CapacityGeometry

/-! # Single-disc lattice counts

We use the diameter estimate for the 28-site threshold and an independent
mesh calculation for radius ten. The latter includes both ends of every
cell and credits a site at its minimum distance from that cell.
-/

namespace GlobalOptimality
open Finset

private theorem diameter_sq {c : ℂ} {r : ℝ} {p q : ℤ × ℤ}
    (hp : p ∈ discSiteFinset c r) (hq : q ∈ discSiteFinset c r)
    (hr : r ^ 2 < 17/2) : (p.1-q.1)^2 + (p.2-q.2)^2 < 34 := by
  have h := dist_triangle (grid p.1 p.2) c (grid q.1 q.2)
  rw [dist_comm c] at h
  have hd : dist (grid p.1 p.2) (grid q.1 q.2) ≤ 2*r := by
    linarith [mem_discSiteFinset.mp hp, mem_discSiteFinset.mp hq]
  have hs := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_sq_coordinates] at hs
  change ((p.1 : ℝ)-q.1)^2 + ((p.2 : ℝ)-q.2)^2 ≤ _ at hs
  exact_mod_cast (show ((p.1 : ℝ)-q.1)^2 + ((p.2 : ℝ)-q.2)^2 < 34 by nlinarith)

private theorem row_pair {S : Finset (ℤ × ℤ)}
    (h : ∀ p ∈ S, ∀ q ∈ S, (p.1-q.1)^2 + (p.2-q.2)^2 < 34)
    (y z d : ℤ) (hd : 2 ≤ d) (hgap : 34 ≤ (d+1)^2 + (y-z)^2) :
    let row (t : ℤ) := S.filter fun p => p.2 = t
    (row y).card + (row z).card ≤ (2*d+2).toNat := by
  intro row
  let X (t : ℤ) := (row t).image Prod.fst
  have he (t : ℤ) : (X t).card = (row t).card := by
    apply card_image_of_injOn
    intro a ha b hb heq
    exact Prod.ext heq ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hx {a t : ℤ} (ha : a ∈ X t) : (a,t) ∈ S := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨hm, heq⟩ := mem_filter.mp hp
    simpa only [← heq] using hm
  have span (t : ℤ) (ht : (X t).Nonempty) :
      ((X t).card : ℤ) ≤ (X t).max' ht - (X t).min' ht + 1 := by
    have hs : X t ⊆ Icc ((X t).min' ht) ((X t).max' ht) := by
      intro a ha
      exact mem_Icc.mpr ⟨min'_le _ _ ha, le_max' _ _ ha⟩
    have hc := card_le_card hs
    rw [Int.card_Icc] at hc
    have := min'_le (X t) _ (max'_mem (X t) ht)
    omega
  have single (t : ℤ) : (X t).card ≤ 6 := by
    by_cases ht : (X t).Nonempty
    · have hs := span t ht
      have hn := h _ (hx (max'_mem _ ht)) _ (hx (min'_mem _ ht))
      dsimp at hn
      have hle : (X t).max' ht - (X t).min' ht ≤ 5 := by
        by_contra! hc
        have hh : 6 ≤ (X t).max' ht - (X t).min' ht := by omega
        nlinarith
      omega
    · rw [not_nonempty_iff_eq_empty.mp ht, card_empty]
      norm_num
  rw [← he y, ← he z]
  by_cases hy : (X y).Nonempty
  · by_cases hz : (X z).Nonempty
    · have bound {a b : ℤ} (ha : a ∈ X y) (hb : b ∈ X z) :
          a - b ≤ d ∧ b - a ≤ d := by
        have hn := h _ (hx ha) _ (hx hb)
        dsimp at hn
        have ht : (a-b)^2 < (d+1)^2 := by linarith
        have hh : |a-b| < d+1 := by
          by_contra! hc
          nlinarith [sq_abs (a-b)]
        have := abs_lt.mp hh
        omega
      have h₁ := (bound (max'_mem _ hy) (min'_mem _ hz)).1
      have h₂ := (bound (min'_mem _ hy) (max'_mem _ hz)).2
      have := span y hy
      have := span z hz
      omega
    · rw [not_nonempty_iff_eq_empty.mp hz, card_empty]
      have := single y
      omega
  · rw [not_nonempty_iff_eq_empty.mp hy, card_empty]
    have := single z
    omega

/-- If the diameter is strictly less than √34, the paired rows contain at
most 6, 10 and 12 sites respectively. The endpoint is deliberately open. -/
theorem card_le_28 {c : ℂ} {r : ℝ} (hr : r^2 < 17/2) :
    (discSiteFinset c r).card ≤ 28 := by
  let S := discSiteFinset c r
  have h : ∀ p ∈ S, ∀ q ∈ S, (p.1-q.1)^2 + (p.2-q.2)^2 < 34 :=
    fun _ hp _ hq => diameter_sq hp hq hr
  by_cases hn : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := exists_min_image S Prod.snd hn
    let a := p.2
    let row (t : ℤ) := S.filter fun q => q.2 = t
    have hrows : ∀ q ∈ S, q.2 ∈ Icc a (a+5) := by
      intro q hq
      refine mem_Icc.mpr ⟨hmin q hq, ?_⟩
      have hz := h q hq p hp
      change q.2 ≤ p.2+5
      by_contra! hc
      have hh : 6 ≤ q.2-p.2 := by omega
      nlinarith [sq_nonneg (q.1-p.1)]
    have ht : S.card = ∑ t ∈ Icc a (a+5), (row t).card := by
      exact ((sum_card_fiberwise_eq_card_filter S (Icc a (a+5)) Prod.snd).trans
        (congrArg card (filter_true_of_mem hrows))).symm
    have hs : Icc a (a+5) = {a,a+1,a+2,a+3,a+4,a+5} := by
      ext t
      simp only [mem_Icc, mem_insert, mem_singleton]
      omega
    rw [hs] at ht
    simp [sum_insert, show a ≠ a+1 by omega, show a ≠ a+2 by omega,
      show a ≠ a+3 by omega, show a ≠ a+4 by omega, show a ≠ a+5 by omega,
      show a+1 ≠ a+2 by omega, show a+1 ≠ a+3 by omega, show a+1 ≠ a+4 by omega,
      show a+1 ≠ a+5 by omega, show a+2 ≠ a+3 by omega, show a+2 ≠ a+4 by omega,
      show a+2 ≠ a+5 by omega, show a+3 ≠ a+4 by omega, show a+3 ≠ a+5 by omega,
      show a+4 ≠ a+5 by omega] at ht
    have h₁ : (row a).card + (row (a+5)).card ≤ 6 :=
      row_pair h a (a+5) 2 (by decide) (by nlinarith)
    have h₂ : (row (a+1)).card + (row (a+4)).card ≤ 10 :=
      row_pair h (a+1) (a+4) 4 (by decide) (by nlinarith)
    have h₃ : (row (a+2)).card + (row (a+3)).card ≤ 12 :=
      row_pair h (a+2) (a+3) 5 (by decide) (by nlinarith)
    change S.card ≤ 28
    omega
  · change S.card ≤ 28
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    decide

end GlobalOptimality
