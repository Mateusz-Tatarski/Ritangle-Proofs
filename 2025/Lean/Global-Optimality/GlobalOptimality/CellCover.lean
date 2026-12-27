import GlobalOptimality.CellLine

/-! # Checking that the direct and weighted intervals cover the range -/

namespace GlobalOptimality.Cells
open MeshWords
noncomputable section

structure Strip where
  lo : ℕ
  hi : ℕ
  r : Raster
  N : ℕ

def Strip.test (s : Strip) : Bool :=
  decide (s.hi*s.r.m*s.r.m ≤ 4096*(s.r.q+1) ∧
    409600000*s.N ≤ 819200000+323314*s.lo) && meshOK s.r s.N

def spans : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], x, y => decide (y ≤ x)
  | a::l, x, y => decide (a.1 ≤ x) && spans l (max x a.2) y

theorem spans_sound {L : List (ℕ × ℕ)} {l u : ℕ} {x : ℝ} (hl : l ≤ x)
    (hu : x < u) (h : spans L l u = true) :
    ∃ z ∈ L, z.1 ≤ x ∧ x < z.2 := by
  induction L generalizing l with
  | nil =>
    simp only [spans,decide_eq_true_eq] at h
    exact (hu.not_ge ((Nat.cast_le.mpr h).trans hl)).elim
  | cons z L ih =>
    simp only [spans,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases lt_or_ge x (z.2:ℝ) with hx | hx
    · exact ⟨z,by simp,(Nat.cast_le.mpr h.1).trans hl,hx⟩
    obtain ⟨w,hw,hs⟩ := ih (by rw [Nat.cast_max];exact max_le hl hx) h.2
    exact ⟨w,List.mem_cons_of_mem _ hw,hs⟩

def patched (L : List Strip) (V : List Line) :=
  ((L.map fun z => (z.lo,z.hi))++(V.map fun z => (z.lo,z.hi))).insertionSort
    (fun a b => a.1 ≤ b.1)

theorem patch {L : List Strip} {V : List Line} {x : ℝ}
    (hl : 581/64 < x) (hu : x < 100) (h : spans (patched L V) 37184 409600 = true) :
    (∃ s ∈ L, s.lo ≤ 4096*x ∧ 4096*x < s.hi) ∨ (∃ w ∈ V, w.applies x) := by
  obtain ⟨z,hz,ht⟩ := spans_sound (x := 4096*x) (by push_cast;linarith) (by push_cast;linarith) h
  rw [patched,List.mem_insertionSort,List.mem_append] at hz
  rcases hz with hz|hz
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
    exact Or.inl ⟨s,hs,ht⟩
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
  exact Or.inr ⟨s,hs,ht⟩

end
end GlobalOptimality.Cells
