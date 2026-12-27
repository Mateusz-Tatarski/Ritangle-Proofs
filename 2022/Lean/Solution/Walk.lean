import Solution.Prices

/-! Basic facts about cycles through a permutation of the summits. -/
namespace Ritangle2022.Proof

theorem edge_comm (a b : ℕ) : edge a b = edge b a := by
  unfold edge
  split_ifs <;> simp <;> omega

theorem eq_edge {a b x y : ℕ} (h : edge a b = edge x y) :
    a = x ∧ b = y ∨ a = y ∧ b = x := by
  unfold edge at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem path_length {α β : Type} (f : α → α → β) (a : α) (l : List α) (b : α) :
    (path f a l b).length = l.length + 1 := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [path, List.length_cons, ih]

theorem path_source {i j a b : ℕ} {l : List ℕ} (h : edge i j ∈ path edge a l b) :
    i ∈ a :: l ∨ j ∈ a :: l := by
  induction l generalizing a with
  | nil =>
    simp only [path, List.mem_singleton] at h
    simpa only [List.mem_singleton] using (eq_edge h).imp And.left And.right
  | cons x xs ih =>
    rw [path, List.mem_cons] at h
    rcases h with h | h
    · exact ((eq_edge h).imp And.left And.right).imp
        (fun e => List.mem_cons.mpr (.inl e)) (fun e => List.mem_cons.mpr (.inl e))
    · exact (ih h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem path_nodup {a b : ℕ} {l : List ℕ} (hn : (a :: l).Nodup)
    (hb : b ∉ l) (hsize : a = b → 2 ≤ l.length) : (path edge a l b).Nodup := by
  induction l generalizing a with
  | nil => simp [path]
  | cons x xs ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp hn
    simp only [List.mem_cons, not_or] at hb
    obtain ⟨hbx,hbs⟩ := hb
    rw [path, List.nodup_cons]
    refine ⟨?_, ih hx hbs (fun h => (hbx h.symm).elim)⟩
    cases xs with
    | nil =>
      simp only [path, List.mem_singleton]
      intro h
      rcases eq_edge h with h|h
      · exact ha (by simp [h.1])
      · have := hsize h.1
        simp at this
    | cons y ys =>
      rw [path, List.mem_cons]
      rintro (h|h)
      · rcases eq_edge h with h|h <;> exact ha (by simp [h.1])
      · rcases path_source h with h|h
        · exact ha (List.mem_cons_of_mem x h)
        · exact (List.nodup_cons.mp hx).1 h

theorem vertex_sum (p : Prices) (a b : ℕ) (l : List ℕ) :
    ((path edge a l b).map p.base).sum =
      p.vertex a + p.vertex b + 2 * (l.map p.vertex).sum := by
  have pair (i j : ℕ) : p.base (edge i j) = p.vertex i + p.vertex j := by
    unfold Prices.base edge
    split <;> simp [add_comm]
  induction l generalizing a with
  | nil => simp [path, pair]
  | cons x xs ih =>
    simp only [path, List.map_cons, List.sum_cons, pair, ih]
    omega

theorem cut_path (c : Cut) (hc : c.inside 0 = false) (a : ℕ) (l : List ℕ) :
    (c.inside a = true → c.price ≤ ((path edge a l 0).map c.pay).sum) ∧
    (c.inside a = false → (∃ x ∈ l, c.inside x = true) →
      2 * c.price ≤ ((path edge a l 0).map c.pay).sum) := by
  have pair (i j : ℕ) :
      c.pay (edge i j) = if c.inside i = c.inside j then 0 else c.price := by
    unfold Cut.pay edge
    split <;> simp [eq_comm]
  induction l generalizing a with
  | nil => simp [path, pair, hc]; intro h; simp [h]
  | cons x xs ih =>
    simp only [path, List.map_cons, List.sum_cons, pair]
    specialize ih x
    constructor
    · intro ha
      cases hx : c.inside x with
      | false => simp [ha]
      | true => simpa [ha, hx] using ih.1 hx
    · intro ha hex
      cases hx : c.inside x with
      | true => simp [ha]; have := ih.1 hx; omega
      | false =>
        obtain ⟨z,hz,h⟩ := hex
        have hz' := (List.mem_cons.mp hz).resolve_left (fun e => by rw [e, hx] at h; contradiction)
        simpa [ha, hx] using ih.2 hx ⟨z,hz',h⟩

theorem cuts_sum {l : List ℕ} (h : l.Perm vertices) (cs : List Cut)
    (hv : cs.all Cut.valid = true) :
    2 * (cs.map Cut.price).sum ≤
      ((tour l).map fun e => (cs.map fun c => c.pay e).sum).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hv
    obtain ⟨hc,ht⟩ := hv
    simp only [Cut.valid, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hc
    obtain ⟨h0,x,hx,hi⟩ := hc
    have h1 := (cut_path c h0 0 l).2 h0 ⟨x,h.mem_iff.mpr hx,hi⟩
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, Nat.mul_add]
    exact Nat.add_le_add h1 (ih ht)

theorem bill_sum {l : List ℕ} (h : l.Perm vertices) (p : Prices)
    (hv : p.cuts.all Cut.valid = true) :
    p.total ≤ ((tour l).map p.bill).sum := by
  unfold Prices.bill
  simp only [Prices.total, List.map_cons, List.sum_cons, List.sum_map_add]
  have h1 : ((tour l).map p.base).sum =
      p.vertex 0 + p.vertex 0 + 2 * (vertices.map p.vertex).sum := by
    rw [tour, vertex_sum, (h.map p.vertex).sum_eq]
  have h2 := cuts_sum h p.cuts hv
  omega

end Ritangle2022.Proof
