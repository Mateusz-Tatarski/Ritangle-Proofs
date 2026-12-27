import Solution.Walk

/-! Soundness of the branch certificates. No optimisation software enters the proof. -/
namespace Ritangle2022.Proof

theorem mem_graph (i j : ℕ) : (i,j) ∈ graph ↔
    i ∈ 0 :: vertices ∧ j ∈ vertices ∧ i < j ∧ usable (i,j) = true := by
  simp only [graph, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨u,hu,v,⟨hv,h⟩,rfl,rfl⟩
    exact ⟨hu,hv,h⟩
  · rintro ⟨hi,hj,h⟩
    exact ⟨i,hi,j,⟨hj,h⟩,rfl,rfl⟩

def inGraph (e : Edge) : Bool :=
  decide (e.1 ∈ 0 :: vertices ∧ e.2 ∈ vertices ∧ e.1 < e.2 ∧ usable e = true)

theorem subgraph {es : List Edge} (h : es.all inGraph = true) : es ⊆ graph := by
  rintro ⟨i,j⟩ he
  exact (mem_graph i j).mpr (of_decide_eq_true (List.all_eq_true.mp h _ he))

theorem first_graph : first ⊆ graph := subgraph (by decide +kernel)
theorem second_graph : second ⊆ graph := subgraph (by decide +kernel)

theorem contains_false (l : List Edge) (e : Edge) : l.contains e = false ↔ e ∉ l := by
  simp [← Bool.not_eq_true]

theorem sum_subset {xs ys : List Edge} (hn : xs.Nodup) (hs : xs ⊆ ys) (f : Edge → ℕ) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  obtain ⟨zs,hp,hsub⟩ := hn.subperm hs
  rw [(hp.map f).sum_eq.symm]
  clear hp hn hs
  induction hsub with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

theorem accounts (p : Prices) (es : List Edge) :
    (es.map p.bill).sum + (es.map p.surplus).sum =
      (es.map weight).sum + es.length * shift + (es.map p.credit).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have he : p.bill e + p.surplus e = weight e + shift + p.credit e := by
      unfold Prices.credit Prices.surplus
      omega
    omega

def Respects (es forced banned : List Edge) : Prop :=
  forced ⊆ es ∧ ∀ e ∈ es, e ∉ banned

def Bound (forced banned : List Edge) : Prop :=
  ∀ l : List ℕ, l.Perm vertices → tour l ⊆ graph →
    ¬ (tour l).Perm first → ¬ (tour l).Perm second →
    Respects (tour l) forced banned → target ≤ ((tour l).map weight).sum

theorem split_on (e : Edge) {f b : List Edge}
    (no : Bound f (b ++ [e])) (yes : Bound (f ++ [e]) b) : Bound f b := by
  intro l hl hs ha hb hr
  by_cases h : e ∈ tour l
  · apply yes l hl hs ha hb
    exact ⟨List.append_subset.mpr ⟨hr.1, by simpa using h⟩,hr.2⟩
  · apply no l hl hs ha hb
    refine ⟨hr.1,fun i hi him => ?_⟩
    rcases List.mem_append.mp him with he|he
    · exact hr.2 i hi he
    · exact h (List.mem_singleton.mp he ▸ hi)

theorem tour_facts {l : List ℕ} (hl : l.Perm vertices) :
    (tour l).length = 61 ∧ (tour l).Nodup := by
  have hlen : l.length = 60 := hl.length_eq.trans (by decide)
  have hn : l.Nodup := hl.nodup_iff.mpr (by decide)
  have hz : 0 ∉ l := fun h => (show 0 ∉ vertices by decide) (hl.mem_iff.mp h)
  exact ⟨by rw [tour, path_length, hlen],path_nodup (List.nodup_cons.mpr ⟨hz,hn⟩) hz
    (fun _ => by omega)⟩

/-- Charging credit on every available edge overestimates what a tour can use.
In the two close cases at least one edge of the specified exceptional tour
must be omitted. Subtract the least credit lost by such an omission. -/
theorem credit_bound {es f b : List Edge} {p : Prices} (hs : es ⊆ graph)
    (hsize : es.length = 61) (hn : es.Nodup) (hr : Respects es f b)
    (ha : ¬ es.Perm first) (hb : ¬ es.Perm second)
    (hc : p.saving = 0 ∨ ∀ e ∈ p.special,
      e ∈ f ∨ e ∉ b ∧ p.saving ≤ p.credit e) :
    p.saving + (es.map p.credit).sum ≤ ((available b).map p.credit).sum := by
  have sub : es ⊆ available b := by
    intro e he
    simp only [available, List.mem_filter, Bool.not_eq_true', contains_false]
    exact ⟨hs he,hr.2 e he⟩
  rcases hc with hc|hc
  · rw [hc, zero_add]
    exact sum_subset hn sub _
  have spec : p.special.length = 61 ∧ p.special.Nodup ∧ p.special ⊆ graph ∧
      ¬ es.Perm p.special := by
    have g1 : first ⊆ graph := first_graph
    have g2 : second ⊆ graph := second_graph
    unfold Prices.special
    split
    · exact ⟨second_size.1,second_size.2,g2,hb⟩
    · exact ⟨first_size.1,first_size.2,g1,ha⟩
  obtain ⟨hlen,hsn,hg,hne⟩ := spec
  have missing : ∃ e ∈ p.special, e ∉ es := by
    by_contra! hall
    exact hne ((hsn.subperm (show p.special ⊆ es from fun _ he => hall _ he)).perm_of_length_le
      (by omega)).symm
  obtain ⟨e,hem,he⟩ := missing
  obtain ⟨heB,hc'⟩ := (hc e hem).resolve_left (fun h => he (hr.1 h))
  have he' : e ∈ available b := by
    simp only [available, List.mem_filter, Bool.not_eq_true', contains_false]
    exact ⟨hg hem,heB⟩
  have hh := sum_subset (List.nodup_cons.mpr ⟨he,hn⟩) (List.cons_subset.mpr ⟨he',sub⟩) p.credit
  simp only [List.map_cons,List.sum_cons] at hh
  omega

theorem certify {p : Prices} {f b : List Edge} (hc : check p f b = true) : Bound f b := by
  intro l hl hs ha hb hr
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq,List.all_eq_true, Bool.not_eq_true', contains_false,
    List.contains_iff_mem] at hc
  obtain ⟨⟨⟨hcuts,hf⟩,hmiss⟩,hd⟩ := hc
  obtain ⟨hsize,hn⟩ := tour_facts hl
  have h1 := credit_bound hs hsize hn hr ha hb (p := p) hmiss
  have h2 := sum_subset hf hr.1 p.surplus
  have h3 := bill_sum hl p (List.all_eq_true.mpr hcuts)
  have h4 := accounts p (tour l)
  rw [hsize] at h4
  omega

end Ritangle2022.Proof
