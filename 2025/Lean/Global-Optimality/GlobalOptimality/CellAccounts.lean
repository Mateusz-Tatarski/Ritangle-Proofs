import GlobalOptimality.CellWeighted

/-! # Disjoint accounting of repairs within a face

A single site is its own partner. For a two-site repair the partner
map interchanges the two sites. Consequently different missed sites
cannot charge the same extra partner. -/
namespace GlobalOptimality.Cells
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

structure Account (t : Plot) (r : ℝ) (β : ℕ) (K : ℝ) where
  fee : Lattice → ℝ
  mate : Lattice → Lattice
  total : ∀ T : Finset Lattice, (∀ z ∈ T, t.inside z) → ∑ z ∈ T, fee z ≤ K
  back : ∀ z, t.missed z → mate (mate z) = z
  hop : ∀ z, t.missed z → mate z ≠ z → Adj z (mate z)
  fixed : ∀ z, t.missed z → t.lonely r z → mate z = z
  base : ∀ z, t.missed z → (β:ℝ) ≤ fee z
  single : ∀ z, t.missed z → mate z = z → β + (3000000:ℝ) ≤ fee z
  both : ∀ z, t.missed z → t.inside (mate z) → (β:ℝ) ≤ fee (mate z)
  reserve : ∀ z, t.missed z → t.inside (mate z) → t.granted (mate z) → 3000000 ≤ fee (mate z)

namespace Account
variable {t : Plot} {r K : ℝ} {β : ℕ} {T D : Finset Lattice} (M : Account t r β K)

private theorem inj (h : ∀ z ∈ T, t.missed z) : Set.InjOn M.mate T := by
  intro z hz u hu he
  simpa only [M.back z (h z hz),M.back u (h u hu)] using congrArg M.mate he

def earned (T : Finset Lattice) (z : Lattice) := M.mate z = z ∨ M.mate z ∉ T

theorem extra (ht : ∀ z ∈ T, t.missed z) (hd : D ⊆ T) {a : ℝ}
    (_ha : 0 ≤ a) (hb : a ≤ 3000000)
    (he : ∀ z ∈ D, M.mate z ∉ T → t.inside (M.mate z) ∧ a ≤ M.fee (M.mate z)) :
    (β:ℝ)*T.card+a*(D.filter (M.earned T)).card ≤ K := by
  let U := D.filter (M.earned T)
  let S := U.filter (fun z => M.mate z = z)
  let E := U.filter (fun z => ¬ M.mate z = z)
  let V := E.image M.mate
  have hS : S ⊆ T := (filter_subset _ U).trans ((filter_subset _ D).trans hd)
  have hE : E ⊆ T := (filter_subset _ U).trans ((filter_subset _ D).trans hd)
  have hV : ∀ u ∈ V, u ∉ T ∧ t.inside u ∧ a ≤ M.fee u := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨hu,hn⟩ := mem_filter.mp hz
    obtain ⟨hd,ho⟩ := mem_filter.mp hu
    have hv : M.mate z ∉ T := ho.resolve_left hn
    exact ⟨hv,he z hd hv⟩
  have hv : V.card = E.card := card_image_of_injOn (M.inj fun z hz => ht z (hE hz))
  have hu : S.card+E.card = U.card := card_filter_add_card_filter_not _
  have b : (β:ℝ)*T.card+a*S.card ≤ ∑ z ∈ T, M.fee z := by
    have ht' : (∑ _z ∈ T, (β:ℝ)) + (∑ z ∈ T, if z ∈ S then a else 0) =
        β*T.card+a*S.card := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hS,sum_const,sum_const]
      simp only [nsmul_eq_mul]
      ring
    rw [← ht',← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    split
    · next h => exact (add_le_add le_rfl hb).trans (M.single z (ht z hz) (mem_filter.mp h).2)
    rw [add_zero]
    exact M.base z (ht z hz)
  have c : a*V.card ≤ ∑ z ∈ V, M.fee z := by
    simpa [mul_comm] using (sum_le_sum (s := V) (f := fun _ => a) (g := M.fee)
      fun z hz => (hV z hz).2.2)
  have hdj : Disjoint T V := disjoint_left.mpr fun z hz hg => (hV z hg).1 hz
  have hsum := M.total (T ∪ V) (by
    intro z hz
    rcases mem_union.mp hz with h | h
    · exact (ht z h).1
    exact (hV z h).2.1)
  rw [sum_union hdj] at hsum
  have hcu : (S.card:ℝ)+V.card = U.card := by exact_mod_cast (by omega : S.card+V.card=U.card)
  change (β:ℝ)*T.card+a*U.card ≤ K
  rw [← hcu,mul_add,← add_assoc]
  exact (add_le_add b c).trans hsum

include M in
theorem paid (hb : β ≤ 3000000) : RepairsPaid t r β K where
  single T ht := by
    let D := T.filter (t.lonely r)
    have hd : D ⊆ T := filter_subset _ _
    have hfix : ∀ z ∈ D, M.mate z = z := fun z hz =>
      M.fixed z (ht z (hd hz)) (mem_filter.mp hz).2
    have h₀ := M.extra ht hd (a := 3000000) (by norm_num) le_rfl (by
      intro z hz hn
      exact (hn (by rw [hfix z hz]; exact hd hz)).elim)
    rw [filter_true_of_mem (show ∀ z ∈ D, M.earned T z from fun z hz => Or.inl (hfix z hz))] at h₀
    exact h₀
  deep T ht i := by
    let D := T.filter (fun z => colour i z ∧ t.deep z)
    have hd : D ⊆ T := filter_subset _ _
    have hm : ∀ z ∈ D, t.missed z := fun z hz => ht z (hd hz)
    have h₀ := M.extra hm (Subset.refl _) (a := β) (by positivity) (by exact_mod_cast hb)
      (by
        intro z hz hn
        have he : M.mate z ≠ z := fun h => hn (h.symm ▸ hz)
        have hu := (mem_filter.mp hz).2.2 _ (M.hop z (hm z hz) he)
        exact ⟨hu,M.both z (hm z hz) hu⟩)
    have h₁ : ∀ z ∈ D, M.earned D z := by
      intro z hz
      by_cases h : M.mate z = z
      · exact Or.inl h
      exact Or.inr fun hu => (M.hop z (hm z hz) h).opposite (mem_filter.mp hz).2.1 (mem_filter.mp hu).2.1
    rw [filter_true_of_mem h₁] at h₀
    change 2*(β:ℝ)*D.card ≤ K
    linarith only [h₀]
  good T ht i := by
    let D := T.filter (fun z => colour i z ∧ t.good T z)
    let E := D.filter (fun z => ¬ M.earned T z)
    let H := T.filter (fun z => ¬ colour i z)
    have hd : D ⊆ T := filter_subset _ _
    have he : E ⊆ D := filter_subset _ _
    have h₀ := M.extra ht hd (a := 3000000) (by norm_num) le_rfl (by
      intro z hz hn
      have hm := ht z (hd hz)
      have hne : M.mate z ≠ z := fun h => hn (h.symm ▸ hd hz)
      have hu := (mem_filter.mp hz).2.2 _ (M.hop z hm hne)
      exact ⟨hu.1,M.reserve z hm hu.1 (hu.2.resolve_right hn)⟩)
    have h₁ : E.image M.mate ⊆ H := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      have hn := (mem_filter.mp hu).2
      have hne : M.mate u ≠ u := fun h => hn (Or.inl h)
      exact mem_filter.mpr ⟨by by_contra h;exact hn (Or.inr h),
        (M.hop u (ht u (hd (he hu))) hne).opposite (mem_filter.mp (he hu)).2.1⟩
    have h₂ := card_le_card h₁
    rw [card_image_of_injOn (M.inj fun z hz => ht z (hd (he hz)))] at h₂
    have h₃ : (D.filter (M.earned T)).card + E.card = D.card :=
      card_filter_add_card_filter_not _
    have h₄ : (D.card:ℝ) ≤ (D.filter (M.earned T)).card + (H.card:ℝ) := by
      exact_mod_cast h₃.ge.trans (Nat.add_le_add_left h₂ _)
    change (β:ℝ)*T.card+3000000*((D.card:ℝ)-H.card) ≤ K
    linarith only [h₀,h₄]

end Account
end
end GlobalOptimality.Cells
