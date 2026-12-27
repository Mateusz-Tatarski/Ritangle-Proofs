import Solution.Groups

/-! # Soundness of a weighted clique cover -/
namespace Ritangle2021.Proof

def pay (g : Group) (i : ℕ) := if i ∈ g.2 then g.1 else 0

theorem pay_le (g : Group) (i : ℕ) : pay g i ≤ g.1 := by
  unfold pay
  split <;> omega

theorem conflict_spec {i j : ℕ} (h : conflict i j = true) :
    i ≠ j ∧ ¬sep (unpack i) (unpack j) := by
  simp only [conflict, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, Nat.not_le.mpr h.2⟩

theorem clash {l : List ℕ} (h : testPairs conflict l = true) {i j : ℕ}
    (hi : i ∈ l) (hj : j ∈ l) : ¬sep (unpack i) (unpack j) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := Bool.and_eq_true_iff.mp h
    have hc := List.all_eq_true.mp ha
    rcases List.mem_cons.mp hi with rfl|hi <;> rcases List.mem_cons.mp hj with e|hj
    · subst j
      unfold sep
      simp only [dist2,Nat.dist_self]
      have hp : 0 < (unpack i).r := Nat.succ_pos _
      exact Nat.not_le.mpr (by positivity)
    · exact (conflict_spec (hc _ hj)).2
    · subst j
      exact fun t => (conflict_spec (hc _ hi)).2 (sep_symm t)
    · exact ih ht hi hj

theorem indicator_sum {l : List ℕ} (h : l.Nodup) (w i : ℕ) :
    (l.map fun j => if j = i then w else 0).sum = if i ∈ l then w else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    by_cases e : a = i
    · subst i
      simp [ih hl,ha]
    · simp [ih hl,e,Ne.symm e]

theorem ticket_col {g : Group} (hw : g.1 < radix) (h : testPairs conflict g.2 = true)
    (i : ℕ) : col (ticket g) i = pay g i := by
  have nd : g.2.Nodup := ((testPairs_iff _ _).mp h).imp fun h => (conflict_spec h).1
  have e (k : ℕ) : (g.2.map fun j => col (mark g.1 j) k).sum = pay g k := by
    simp only [col_mark hw,indicator_sum nd, pay]
  unfold ticket
  rw [col_sum, e]
  intro j _
  rw [e]
  exact lt_of_le_of_lt (pay_le _ _) hw

theorem tally_col {gs : List Group} (hw : fee gs < radix)
    (hok : ∀ g ∈ gs, testPairs conflict g.2 = true) (i : ℕ) :
    col (tally gs) i = (gs.map fun g => pay g i).sum := by
  have e (k : ℕ) :
      (gs.map fun g => col (ticket g) k) = (gs.map fun g => pay g k) := by
    apply List.map_congr_left
    intro g hg
    exact ticket_col (lt_of_le_of_lt (sum_subset (l := [g]) (m := gs) (f := Prod.fst)
      (by simp) (by simpa using hg)) hw) (hok g hg) k
  unfold tally
  rw [col_sum, e]
  intro j _
  rw [e]
  exact lt_of_le_of_lt (sum_mono (fun g _ => pay_le g _)) hw

theorem once {g : Group} (hg : testPairs conflict g.2 = true) {l : List Ball}
    (hs : l.Pairwise sep) (hk : ∀ a ∈ l, unpack (key a) = a) :
    (l.map fun a => pay g (key a)).sum ≤ g.1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hs
    simp only [List.map_cons, List.sum_cons]
    by_cases e : key a ∈ g.2
    · have z : (l.map fun b => pay g (key b)) = l.map fun _ => 0 := by
        apply List.map_congr_left
        intro b hb
        have hn : key b ∉ g.2 := by
          intro eb
          have h := clash hg e eb
          rw [hk a (by simp),hk b (by simp [hb])] at h
          exact h (ha b hb)
        simp [pay,hn]
      rw [z]
      simp [pay,e]
    · simpa [pay,e] using ih hl (fun b hb => hk b (by simp [hb]))

theorem group_bound {b c : P} {gs : List Group} (h : checkGroups b c gs = true)
    {l : List Ball} (hf : ∀ a ∈ l, fit b a) (hr : ∀ a ∈ l, a.r ≤ 8)
    (he : ∀ a ∈ l, sep a ⟨c,8⟩) (hs : l.Pairwise sep) : score l ≤ 307 := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hw,hg⟩ := Bool.and_eq_true_iff.mp h1
  have hw := of_decide_eq_true hw
  have hg := List.all_eq_true.mp hg
  have row (a : Ball) (ha : a ∈ l) :
      unpack (key a) = a ∧ 60 * value a.r ≤ col (tally gs) (key a) := by
    obtain ⟨p,hp,ep⟩ := is_origin (hf a ha)
    have hpos := (hf a ha).1
    have hl := hr a ha
    have tr := List.all_eq_true.mp h2 (a.r-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hpos] at tr
    have z := List.all_eq_true.mp tr p hp
    rw [← ep] at z
    simp only [checkEntry,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z
    exact z.resolve_left (Nat.not_lt.mpr (he a ha))
  have total : 60 * score l ≤ fee gs := by
    unfold score
    rw [← List.sum_map_mul_left]
    refine le_trans (b := (l.map fun a => (gs.map fun g => pay g (key a)).sum).sum) ?_ ?_
    · apply sum_mono
      intro a ha
      rw [← tally_col (by unfold radix; omega) hg]
      exact (row a ha).2
    · rw [sum_swap l gs (fun a g => pay g (key a))]
      exact sum_mono fun g hmem => once (hg g hmem) hs (fun a ha => (row a ha).1)
  omega

end Ritangle2021.Proof
