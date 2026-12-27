module

public import GlobalOptimality.Basic

@[expose] public section

namespace GlobalOptimality.MovingArc

/-- Ticks are indexed from zero. The argument of the recurrence counts
available ticks, so a prefix of length n contains the ticks 0 to n-1. -/
def tickDP (weight : ℕ → ℕ) (gap : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (tickDP weight gap n)
      (weight n + tickDP weight gap (n-(gap-1)))
termination_by n => n
decreasing_by all_goals omega

def Spaced (gap : ℕ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → i+gap ≤ j

theorem tickDP_upper (weight : ℕ → ℕ) {gap : ℕ} (hg : 0 < gap)
    (n : ℕ) (s : Finset ℕ) (hs : Spaced gap s) (hb : ∀ j ∈ s, j < n) :
    ∑ j ∈ s, weight j ≤ tickDP weight gap n := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases n with
    | zero =>
      have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
        Nat.not_lt_zero j (hb j hj)
      simp [he, tickDP]
    | succ n =>
      rw [tickDP, show n-(gap-1) = n+1-gap by omega]
      by_cases hn : n ∈ s
      · have hs' : Spaced gap (s.erase n) := fun i hi j hj =>
          hs i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
        have hb' : ∀ i ∈ s.erase n, i < n+1-gap := by
          intro i hi
          obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
          have hi' := hb i hi
          have hi'' := hs i hi n hn (by omega)
          omega
        rw [← Finset.add_sum_erase _ _ hn]
        exact le_max_of_le_right (Nat.add_le_add_left (ih _ (by omega) _ hs' hb') _)
      · exact le_max_of_le_left (ih n (by omega) s hs (fun j hj => by
          have h := hb j hj
          have hne : j ≠ n := by rintro rfl; contradiction
          omega))

/-- Each value of the recurrence is attained by a spaced set of ticks. -/
theorem tickDP_attained (weight : ℕ → ℕ) {gap : ℕ} (hg : 0 < gap)
    (n : ℕ) : ∃ s : Finset ℕ, Spaced gap s ∧ (∀ j ∈ s, j < n) ∧
      ∑ j ∈ s, weight j = tickDP weight gap n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨∅, by simp [Spaced, tickDP]⟩
    | succ n =>
      rw [tickDP, show n-(gap-1) = n+1-gap by omega]
      rcases le_total (weight n + tickDP weight gap (n+1-gap)) (tickDP weight gap n) with h|h
      · rw [max_eq_left h]
        obtain ⟨s, hs, hb, he⟩ := ih n (by omega)
        exact ⟨s, hs, fun j hj => Nat.lt_succ_of_lt (hb j hj), he⟩
      · rw [max_eq_right h]
        obtain ⟨s, hs, hb, he⟩ := ih (n+1-gap) (by omega)
        have hn : n ∉ s := fun hn => by have := hb n hn; omega
        refine ⟨insert n s, ?_, ?_, by rw [Finset.sum_insert hn, he]⟩
        · intro i hi j hj hij
          rcases Finset.mem_insert.mp hi with rfl | hi' <;>
            rcases Finset.mem_insert.mp hj with rfl | hj'
          · omega
          · have := hb _ hj'
            omega
          · have := hb _ hi'
            omega
          · exact hs i hi' j hj' hij
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · omega
          · have := hb j hj
            omega

variable {Site : Type*}

/-- The weight counts all test intervals containing a tick. -/
def tickWeight (test : Finset Site) (lo hi : Site → ℕ) (j : ℕ) : ℕ :=
  (test.filter fun x => lo x ≤ j ∧ j ≤ hi x).card

theorem tickWeight_step (test : Finset Site) (lo hi : Site → ℕ)
    (h : ∀ x ∈ test, lo x ≤ hi x) (j : ℕ) :
    tickWeight test lo hi (j+1) + (test.filter fun x => hi x = j).card =
      tickWeight test lo hi j + (test.filter fun x => lo x = j+1).card := by
  simp only [tickWeight, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have := h x hx
  split_ifs <;> omega

variable [DecidableEq Site]

/-- A single centre can witness several sites, and a site may contribute
to several weights. The sum over the occupied ticks still bounds coverage. -/
theorem tick_missed (test hit : Finset Site) (lo hi : Site → ℕ)
    (hsub : hit ⊆ test) {n gap : ℕ} (hg : 0 < gap) (s : Finset ℕ)
    (hs : Spaced gap s) (hb : ∀ j ∈ s, j < n)
    (hcover : ∀ x ∈ hit, ∃ j ∈ s, lo x ≤ j ∧ j ≤ hi x) (clip : ℕ) :
    min clip (test.card - tickDP (tickWeight test lo hi) gap n) ≤ (test \ hit).card := by
  have hc : hit ⊆ s.biUnion (fun j => test.filter fun x => lo x ≤ j ∧ j ≤ hi x) := by
    intro x hx
    obtain ⟨j,hj,h⟩ := hcover x hx
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨hsub hx,h⟩⟩
  have hbound : hit.card ≤ tickDP (tickWeight test lo hi) gap n :=
    (Finset.card_le_card hc).trans (Finset.card_biUnion_le.trans (tickDP_upper _ hg n s hs hb))
  rw [Finset.card_sdiff_of_subset hsub]
  exact (min_le_right _ _).trans (Nat.sub_le_sub_left hbound _)

end GlobalOptimality.MovingArc
