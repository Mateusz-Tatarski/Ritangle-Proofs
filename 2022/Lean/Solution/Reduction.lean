import Solution.Route
import Solution.Branches

/-!
Collapse both ends to vertex zero. A graph edge incident to zero uses a
lower bound on the squared distance to the shore. This works even when
Sabrina chooses different start and finish points.
-/
namespace Ritangle2022.Proof

def Known (a : Peak) := a ∈ sites ∨ ∃ q, Shore q ∧ a = sea q

theorem path_known {a b : Peak} {l : List Peak}
    (ha : Known a) (hb : Known b) (hl : l ⊆ sites)
    (hn : (code a :: l.map code).Nodup) (hd : code b ∉ l.map code)
    (hs : code a = code b → 0 < l.length) :
    ∀ e ∈ path Prod.mk a l b, Known e.1 ∧ Known e.2 ∧ code e.1 ≠ code e.2 := by
  induction l generalizing a with
  | nil =>
    intro e he
    rw [path, List.mem_singleton] at he
    subst e
    exact ⟨ha,hb,fun h => (Nat.lt_irrefl 0) (hs h)⟩
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, List.mem_cons, not_or] at hd
    obtain ⟨hx,hxs⟩ := List.cons_subset.mp hl
    have hk : Known x := .inl hx
    intro e he
    rw [path, List.mem_cons] at he
    rcases he with rfl|he
    · exact ⟨ha,hk,fun h => hn.1 (List.mem_cons.mpr (.inl h))⟩
    · exact ih hk hxs hn.2 hd.2 (fun h => (hd.1 h.symm).elim) e he

theorem leg_known {r : Route} (h : Valid speeds r) :
    ∀ e ∈ legs r, Known e.1 ∧ Known e.2 ∧ code e.1 ≠ code e.2 := by
  have hp := perm_codes h
  have h0 : 0 ∉ r.peaks.map code :=
    fun he => (show 0 ∉ vertices by decide) (hp.mem_iff.mp he)
  have hlen : r.peaks.length = 60 := by
    rw [← List.length_map (f := code),hp.length_eq]
    decide
  exact path_known (.inr ⟨r.start,h.1,rfl⟩) (.inr ⟨r.finish,h.2.1,rfl⟩)
    (perm_sites h).subset (List.nodup_cons.mpr ⟨h0,hp.nodup_iff.mpr (by decide)⟩) h0
      (fun _ => by omega)

theorem d2_comm (a b : Point) : d2 a b = d2 b a := by
  unfold d2
  rw [Nat.dist_comm a.x, Nat.dist_comm a.y]

theorem value_mono {d e s : ℕ} (h : d ≤ e) : value (d,s) ≤ value (e,s) := by
  have h1 := Real.sqrt_le_sqrt (Nat.cast_le.mpr h : (d:ℝ) ≤ e)
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 16))
    (min_le_min (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 4)) le_rfl)

theorem ordered_leg {a b : Peak} (ha : Known a) (hb : Known b)
    (hlt : code a < code b) (hr : canRun a b = true) :
    edge (code a) (code b) ∈ graph ∧
    value (key (edge (code a) (code b))) ≤ value (raw a b) := by
  rw [edge, ite_eq_left hlt.le, mem_graph]
  rcases hb with hb|⟨q,_,rfl⟩
  · rcases ha with ha|⟨q,hq,rfl⟩
    · refine ⟨⟨List.mem_cons_of_mem _ (code_mem ha),code_mem hb,hlt,?_⟩,?_⟩
      · simp [usable, decode ha, decode hb, hr]
      · rw [key, ite_eq_right (Nat.ne_of_gt (code_pos ha)), decode ha, decode hb]
    · refine ⟨⟨List.mem_cons.mpr (.inl rfl),code_mem hb,hlt,rfl⟩,?_⟩
      simp only [key,decode hb,raw,sea,zero_add]
      exact value_mono (near_bound hb hq)
  · exact (Nat.not_lt_zero _ hlt).elim

theorem reduced_leg {r : Route} (h : Valid speeds r) (e : Leg) (he : e ∈ legs r) :
    compressed e ∈ graph ∧ value (key (compressed e)) ≤ value (actual e) := by
  obtain ⟨ha,hb,hne⟩ := leg_known h e he
  have hr : canRun e.1 e.2 = true :=
    List.all_eq_true.mp ((legs_eq r).mp h.2.2.2.2) _ he
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ordered_leg ha hb hlt hr
  · have h' : canRun e.2 e.1 = true := by
      unfold canRun
      rw [Nat.dist_comm, d2_comm]
      exact hr
    have heq : raw e.1 e.2 = raw e.2 e.1 := by
      unfold raw
      rw [d2_comm, Nat.add_comm]
    rw [compressed, edge_comm, actual, heq]
    exact ordered_leg hb ha hlt h'

theorem tour_subgraph {r : Route} (h : Valid speeds r) : tour (r.peaks.map code) ⊆ graph := by
  rw [← compressed_eq]
  intro e he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
  exact (reduced_leg h u hu).1

theorem cost_reduction {r : Route} (h : Valid speeds r) :
    125/4 * (((tour (r.peaks.map code)).map key).map value).sum ≤ seconds speeds r := by
  rw [time_eq, ← compressed_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [List.map_map,Function.comp_def]
  exact List.sum_le_sum (fun e he => (reduced_leg h e he).2)

end Ritangle2022.Proof
