import GlobalOptimality.CriticalFootprints

/-! # Independent displacement bounds for the four enlarged footprints -/

namespace GlobalOptimality.Critical

open Finset

def shellHits (A : Finset Site) (d : Site) := (A.filter fun p => p-d ∈ shell).card

def benefit (A : Finset Site) (d : Site) : ℤ :=
  (shellHits A d:ℤ) - 2*overlap A d

def positive (A : Finset Site) (d : Site) : ℕ := (benefit A d).toNat

def separated (s : Finset Site) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 29 ≤ sq (p-q)

def possible (w : Site → ℕ) : ℕ → List Site → ℕ
  | 0, _ => 0
  | _, [] => 0
  | k+1, d::ds => max (possible w k ds)
      (w d + possible w k (ds.filter fun e => decide (29 ≤ sq (d-e))))

theorem possible_upper (w : Site → ℕ) (k : ℕ) (ds : List Site)
    (s : Finset Site) (hs : separated s) (hsize : ds.length ≤ k)
    (hsub : ∀ p ∈ s, p ∈ ds) : ∑ p ∈ s, w p ≤ possible w k ds := by
  induction k generalizing s ds with
  | zero =>
    have hd : ds = [] := List.length_eq_zero_iff.mp (by omega)
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by simpa [hd] using hsub p hp
    simp [he, possible]
  | succ k ih =>
    cases ds with
    | nil =>
      have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by simpa using hsub p hp
      simp [he, possible]
    | cons d ds =>
      rw [possible]
      have hlen : ds.length ≤ k := by simpa using hsize
      by_cases hd : d ∈ s
      · rw [← add_sum_erase _ _ hd]
        apply le_max_of_le_right
        apply Nat.add_le_add_left
        apply ih
        · intro p hp q hq
          exact hs p (mem_of_mem_erase hp) q (mem_of_mem_erase hq)
        · exact (List.length_filter_le _ _).trans hlen
        · intro p hp
          obtain ⟨hne,hp⟩ := mem_erase.mp hp
          rw [List.mem_filter, decide_eq_true_eq]
          exact ⟨(List.mem_cons.mp (hsub p hp)).resolve_left hne,hs d hd p hp hne.symm⟩
      · apply le_max_of_le_left
        apply ih _ s hs hlen
        intro p hp
        exact (List.mem_cons.mp (hsub p hp)).resolve_left (fun h => hd (h ▸ hp))

def supportBox : Finset Site := Icc (-7:ℤ) 7 ×ˢ Icc (-7:ℤ) 7

def tableChecked (A : Finset Site) (ds : List Site) (k : ℕ) : Bool :=
  decide (∀ d ∈ supportBox, positive A d = 0 ∨ d ∈ ds) &&
    decide (possible (positive A) ds.length ds ≤ k)

def offsets0 : List Site := [
  (-5,2), (-4,-4), (-3,-5), (-5,-3), (-5,3), (6,0), (0,6), (-6,0), 
  (0,-6), (-6,1), (-1,-6), (-6,-1), (6,-1), (6,1), (1,6), (1,-6), 
  (-1,6), (6,-2), (2,-6), (-2,6), (6,2), (2,6), (5,-4), (4,-5), 
  (-4,5), (5,4), (4,5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem table0 : tableChecked A0 offsets0 11 = true := by
  decide +kernel

def offsets1 : List Site := [
  (-5,-2), (-4,-4), (-3,-5), (-5,3), (-6,0), (0,6), (0,-6), (-6,1), 
  (-1,-6), (1,-6), (-1,6), (1,6), (2,-6), (-2,6), (6,-2), (2,6), 
  (4,-5), (5,-4), (-4,5), (3,6), (6,3), (7,0), (7,1), (5,5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem table1 : tableChecked A1 offsets1 9 = true := by
  decide +kernel

def offsets2 : List Site := [
  (2,-5), (-5,2), (-4,-4), (-5,-3), (-3,-5), (3,-5), (-5,3), (6,0), 
  (-6,0), (0,6), (0,-6), (-6,-1), (-6,1), (1,-6), (-1,-6), (6,-1), 
  (6,1), (-1,6), (1,6), (6,-2), (-2,6), (6,2), (2,6), (5,-4), 
  (-4,5), (3,6), (6,3), (5,5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem table2 : tableChecked A2 offsets2 11 = true := by
  decide +kernel

def offsets3 : List Site := [
  (-2,-5), (-5,-2), (-4,-4), (3,-5), (-5,3), (-6,0), (0,-6), (-6,1), 
  (1,-6), (6,-2), (-2,6), (5,-4), (-4,5), (6,3), (3,6), (7,0), 
  (0,7), (7,1), (1,7), (5,5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem table3 : tableChecked A3 offsets3 11 = true := by
  decide +kernel

end GlobalOptimality.Critical
