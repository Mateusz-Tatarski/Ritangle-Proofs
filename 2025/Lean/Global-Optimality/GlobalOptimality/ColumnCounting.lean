import GlobalOptimality.ColumnStrips

/-! # Counting columns covered by short runs -/

namespace GlobalOptimality.Columns
open Finset
open scoped Classical
noncomputable section

variable {α : Type}

private theorem card_band {T : Finset ℕ} {c : ℕ}
    (h : ∀ i ∈ T, ∀ j ∈ T, j < i+c) : T.card ≤ c := by
  rcases T.eq_empty_or_nonempty with he|he
  · simp [he]
  have hs : T ⊆ Ico (T.min' he) (T.min' he+c) :=
    fun j hj => mem_Ico.mpr ⟨min'_le _ _ hj,h _ (min'_mem _ he) j hj⟩
  simpa using card_le_card hs

private def covered (M : Finset α) (n : ℕ) (P : ℕ → α → Prop) :=
  (range n).filter (fun i => ∃ e ∈ M, P i e)

private theorem covered_mem {M : Finset α} {n : ℕ} {P : ℕ → α → Prop} {i : ℕ}
    (hi : i ∈ range n) (h : ∃ e ∈ M, P i e) : i ∈ covered M n P := mem_filter.mpr ⟨hi,h⟩

private theorem card_covered (M : Finset α) (n c : ℕ) (P : ℕ → α → Prop)
    (h : ∀ e ∈ M, ∀ i j, i < n → j < n → P i e → P j e → j < i+c) :
    (covered M n P).card ≤ c*M.card := by
  let group (e : α) := (range n).filter (fun i => P i e)
  have hb (e : α) (he : e ∈ M) : (group e).card ≤ c := by
    apply card_band
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact h e he i j (mem_range.mp hi) (mem_range.mp hj) hi' hj'
  have hs : (range n).filter (fun i => ∃ e ∈ M, P i e) ⊆ M.biUnion group := by
    intro i hi
    obtain ⟨hi,e,he,hh⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨hi,hh⟩⟩
  calc
    _ ≤ (M.biUnion group).card := card_le_card hs
    _ ≤ ∑ e ∈ M, (group e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ M, c := sum_le_sum hb
    _ = c*M.card := by simp [Nat.mul_comm]

def Span (n c : ℕ) (f : ℕ → α) (M : Finset α) :=
  ∀ i j, i < n → j < n → f i ∈ M → f i = f j → j < i+c

theorem run_count (n m c b : ℕ) (f : ℕ → α) (M F : Finset α)
    (hsmall : Span n c f M) (hbig : Span n b f F)
    (hrun : ∀ i, i+m < n → f i ∈ F ∨ ∃ j ≤ m, f (i+j) ∈ M) :
    n ≤ (c+m)*M.card+b*F.card+m := by
  let P (i : ℕ) (e : α) := ∃ j ≤ m, f (i+j) = e
  let U := covered M (n-m) P
  let V := covered F (n-m) (fun i e => f i = e)
  have hU : U.card ≤ (c+m)*M.card := by
    apply card_covered M (n-m) (c+m) P
    rintro e he i j hi hj ⟨k,hk,hk'⟩ ⟨l,hl,hl'⟩
    have := hsmall (i+k) (j+l) (by omega) (by omega) (hk'.symm ▸ he) (hk'.trans hl'.symm)
    omega
  have hV : V.card ≤ b*F.card := by
    apply card_covered F (n-m) b (fun i e => f i = e)
    rintro e he i j hi hj h₁ h₂
    exact hbig i j (by omega) (by omega) (h₁.symm ▸ he) (h₁.trans h₂.symm)
  have hsub : range (n-m) ⊆ U ∪ V := by
    intro i hi
    have h := mem_range.mp hi
    rcases hrun i (by omega) with hl|⟨j,hj,hj'⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,_,hl,rfl⟩)
    · exact mem_union_left _ (covered_mem hi ⟨_,hj',j,hj,rfl⟩)
  have hh := (card_le_card hsub).trans (card_union_le U V)
  rw [card_range] at hh
  omega

theorem unique_count (n m c : ℕ) (f : ℕ → α) (M : Finset α)
    (hsmall : Span n c f M)
    (hwide : ∀ i j, i < n → j < n → f i ∉ M → f j ∉ M → j < i+m) :
    n ≤ c*M.card+m := by
  let U := (range n).filter (fun i => f i ∈ M)
  have hU : U.card ≤ c*M.card := by
    have h := card_covered M n c (fun i e => f i = e) (by
      rintro e he i j hi hj h₁ h₂
      exact hsmall i j hi hj (h₁.symm ▸ he) (h₁.trans h₂.symm))
    simpa [U,covered] using h
  have hV : ((range n).filter (fun i => f i ∉ M)).card ≤ m := by
    apply card_band
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact hwide i j (mem_range.mp hi) (mem_range.mp hj) hi' hj'
  have h := card_filter_add_card_filter_not (s := range n) (fun i => f i ∈ M)
  rw [card_range] at h
  dsimp [U] at hU
  omega

/-- If the wide owner propagates right before a cut and left after the cut,
two wide owners in the strip must be the same disc. -/
theorem toward_cut {n : ℕ} (f : ℕ → α) (wide : α → Prop) (P : ℕ → Prop)
    (hp : ∀ i j, i ≤ j → P j → P i)
    (hf : ∀ i, i+1 < n → P i → wide (f i) → f i = f (i+1))
    (hb : ∀ i, i+1 < n → ¬ P i → wide (f (i+1)) → f i = f (i+1)) :
    ∀ i j, i ≤ j → j < n → wide (f i) → wide (f j) → f i = f j := by
  suffices H : ∀ k i j : ℕ, j = i+k → j < n → wide (f i) → wide (f j) → f i = f j by
    intro i j h
    exact H (j-i) i j (by omega)
  intro k
  induction k with
  | zero =>
    intro i j h _ _ _
    rw [h,Nat.add_zero]
  | succ k ih =>
    intro i j hij hj hi' hj'
    by_cases h : P i
    · have he := hf i (by omega) h hi'
      exact he.trans (ih (i+1) j (by omega) hj (he ▸ hi') hj')
    · have he := hb (j-1) (by omega) (fun hu => h (hp i _ (by omega) hu))
        (by rwa [Nat.sub_add_cancel (show 1 ≤ j by omega)])
      rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at he
      exact (ih i (j-1) (by omega) (by omega) hi' (he.symm ▸ hj')).trans he

end
end GlobalOptimality.Columns
