import Solution.Points

/-! # Soundness of a point certificate -/
namespace Ritangle2021.Proof

def corner (a : Ball) : P := ⟨a.p.x-a.r,a.p.y-a.r,a.p.z-a.r⟩
def footprint (b : P) (a : Ball) := cells b (corner a) a.r

theorem at_corner {b : P} {a : Ball} (h : fit b a) :
    corner a ∈ origins b a.r ∧ atOrigin (corner a) a.r = a := by
  obtain ⟨p,hp,e⟩ := is_origin h
  have : corner a = p := by rw [e]; simp [corner, atOrigin, plus, diag]
  rw [this]
  exact ⟨hp,e.symm⟩

theorem footprint_info {b : P} {a : Ball} {i : ℕ} (h : fit b a) (hi : i ∈ footprint b a) :
    ∃ p ∈ grid b, hits a p ∧ ix b p = i := by
  have hi' := cells_info (at_corner h).1 hi
  rwa [(at_corner h).2] at hi'

theorem disjoint_points {b : P} {l : List Ball} (hf : ∀ a ∈ l, fit b a)
    (hs : l.Pairwise sep) : (l.flatMap (footprint b)).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun a ha => cells_nd (at_corner (hf a ha)).1, ?_⟩
  apply hs.imp_of_mem
  intro a c ha hc hac i hi hj
  obtain ⟨p,hp,hit,e⟩ := footprint_info (hf a ha) hi
  obtain ⟨q,hq,hit',e'⟩ := footprint_info (hf c hc) hj
  obtain rfl := ix_inj hp hq (e.trans e'.symm)
  exact no_overlap (hf a ha).1 (hf c hc).1 hac hit hit'

theorem total_points {b : P} {l : List Ball} (hf : ∀ a ∈ l, fit b a) (hs : l.Pairwise sep)
    (w : ℕ) : (l.map fun a => ((footprint b a).map (col w)).sum).sum ≤ cost b w := by
  have eq (m : List Ball) : (m.map fun a => ((footprint b a).map (col w)).sum).sum =
      ((m.flatMap (footprint b)).map (col w)).sum := by
    induction m with
    | nil => rfl
    | cons a m ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons,
        List.map_append, List.sum_append, ih]
  rw [eq]
  apply sum_subset (disjoint_points hf hs)
  intro i hi
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hi
  obtain ⟨p,hp,_,rfl⟩ := footprint_info (hf a ha) h
  exact List.mem_range.mpr (ix_lt hp)

theorem payments_eq {b p : P} {w r : ℕ} (hw : cost b w < radix) (hp : p ∈ origins b r) :
    col (payments b r w) (ix b p) = ((cells b p r).map (col w)).sum := by
  have eq (i : ℕ) :
      ((mask r).map fun q => col (dropCols w (ix b q)) i).sum =
      (((mask r).map fun q => i + ix b q).map (col w)).sum := by
    simp only [List.map_map, Function.comp_def, col_shift, Nat.add_comm i]
  unfold payments
  rw [col_sum, eq]
  · simp only [cells, ix_plus]
  intro j hj
  rw [eq]
  refine lt_of_le_of_lt (sum_subset ?_ ?_) hw
  · apply List.Nodup.map_on _ (List.Nodup.filter _ (grid_nd _))
    intro x hx y hy h
    have e : ix b p + ix b x = ix b p + ix b y := by omega
    have ep := ix_inj (offset_grid hp hx) (offset_grid hp hy) (by rw [ix_plus, ix_plus, e])
    cases x; cases y
    simpa [plus] using ep
  · intro i hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    have lt := ix_lt (offset_grid hp hq)
    rw [ix_plus] at lt
    exact List.mem_range.mpr (by omega)

theorem field_bound {b : P} {R cap budget w : ℕ} (h : checkField b R cap budget w = true)
    (hb : budget ≤ 1610) {l : List Ball} (hf : ∀ a ∈ l, fit b a)
    (hc : ∀ a ∈ l, a.r ≤ cap) (hn : ∀ a ∈ l, needed R a = true)
    (hs : l.Pairwise sep) : score l ≤ budget := by
  obtain ⟨hw,ht⟩ := Bool.and_eq_true_iff.mp h
  have hw := of_decide_eq_true hw
  have hpay : 256 * score l ≤ (l.map fun a => ((footprint b a).map (col w)).sum).sum := by
    unfold score
    rw [← List.sum_map_mul_left]
    apply sum_mono
    intro a ha
    obtain ⟨hp,he⟩ := at_corner (hf a ha)
    have hpos := (hf a ha).1
    have hcap := hc a ha
    have ht' := List.all_eq_true.mp ht (a.r-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hpos] at ht'
    have hrow := List.all_eq_true.mp ht' (corner a) hp
    rw [he, hn a ha, Bool.not_true, Bool.false_or, payments_eq (by unfold radix; omega) hp] at hrow
    exact of_decide_eq_true hrow
  have := hpay.trans (total_points hf hs w)
  omega

end Ritangle2021.Proof
