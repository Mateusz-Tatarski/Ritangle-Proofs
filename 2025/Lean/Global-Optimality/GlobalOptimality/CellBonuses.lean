import GlobalOptimality.CellPlot

/-! # Counting the different kinds of guaranteed repair credits -/

namespace GlobalOptimality.Cells
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000

namespace Marks

/-- The auxiliary stream uses a flag for each site. After a positive
flag, 136 bits describe the eight quadratic tests. -/
def advance (b : ℕ) := b >>> (if b%2 == 1 then 137 else 1)

def count (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, w, b => (if f (code w) b then 1 else 0) + count f n (w >>> 16) (advance b)

theorem count_le {n w l : ℕ} {g : ℕ → Bool} (h : ok g n w l = true)
    (f : ℕ → ℕ → Bool) (P : Lattice → Prop) [DecidablePred P] (b : ℕ)
    (ht : ∀ i u, f i u = true → P (decode i)) :
    count f n w b ≤ ((set n w).filter P).card := by
  induction n generalizing w l b with
  | zero => simp [count]
  | succ n ih =>
    have hk := card h
    simp only [ok,Bool.and_eq_true] at h
    have ht' := card h.2
    have he : set (n+1) w = insert (decode (code w)) (set n (w >>> 16)) := by
      simp [set,values]
    rw [he] at hk
    have hne : decode (code w) ∉ set n (w >>> 16) := by
      intro hm
      rw [insert_eq_of_mem hm,ht'] at hk
      omega
    have hu := ih h.2 (advance b)
    rw [he,filter_insert,count]
    by_cases hp : P (decode (code w))
    · rw [ite_eq_left hp,card_insert_of_notMem (fun hm => hne (mem_filter.mp hm).1)]
      split <;> omega
    rw [ite_eq_right hp,ite_eq_right (fun hh => hp (ht _ _ hh)),zero_add]
    exact hu

end Marks

abbrev colour (i : ℕ) (z : Lattice) := (z.1+z.2)%2 = i

theorem Adj.opposite {z u : Lattice} (ha : Adj z u) {i : ℕ} (h : colour i z) :
    ¬colour i u := by
  obtain ⟨v,d,rfl⟩ := ha
  unfold colour at *
  cases v <;> cases d <;> simp only [hop,ite_true,Bool.false_eq_true,ite_false] <;> omega

/-- The charge in the right hand sides is measured in millionths
with a factor of three. Multiplication by two happens at the face. -/
structure RepairsPaid (t : Plot) (r : ℝ) (β : ℕ) (K : ℝ) : Prop where
  single : ∀ T : Finset Lattice, (∀ z ∈ T, t.missed z) →
    (β:ℝ)*T.card + 3000000*(T.filter (t.lonely r)).card ≤ K
  deep : ∀ T : Finset Lattice, (∀ z ∈ T, t.missed z) → ∀ i : ℕ,
    2*(β:ℝ)*(T.filter (fun z => colour i z ∧ t.deep z)).card ≤ K
  good : ∀ T : Finset Lattice, (∀ z ∈ T, t.missed z) → ∀ i : ℕ,
    (β:ℝ)*T.card + 3000000*(((T.filter (fun z => colour i z ∧ t.good T z)).card:ℝ)
      - (T.filter (fun z => ¬ colour i z)).card) ≤ K

theorem RepairsPaid.nonneg {t : Plot} {r K : ℝ} {β : ℕ} (h : RepairsPaid t r β K) :
    0 ≤ K := by simpa using h.single ∅ (by simp)

theorem RepairsPaid.base {t : Plot} {r K : ℝ} {β : ℕ} (h : RepairsPaid t r β K)
    (T : Finset Lattice) (ht : ∀ z ∈ T, t.missed z) :
    (β:ℝ)*T.card ≤ K :=
  (le_add_of_nonneg_right (by positivity)).trans (h.single T ht)

def Job.rebate (j : Job) := 3000000-j.g

def bonus (j : Job) (s : Frame) (p : Bool) (R tag n w : ℕ) : ℕ :=
  let b := j.rebate
  if tag == 2 then
    let f := fun i u => u%2 == 1 && s.alone j.mesh.m j.L R (decode i) (u >>> 1)
    b*n+3000000*Marks.count f n w (w >>> (16*n))
  else if tag == 3 || tag == 4 then
    let f := fun i (_ : ℕ) => decide (colour (tag-3) (decode i)) && s.deep j.mesh p (decode i)
    2*b*Marks.count f n w 0
  else if tag == 5 || tag == 6 then
    let c := fun i (_ : ℕ) => decide (colour (tag-5) (decode i))
    let f := fun i (_ : ℕ) => c i 0 && s.good j.mesh p n w (decode i)
    b*n+3000000*(Marks.count f n w 0+Marks.count c n w 0-n)
  else b*n

def repair (j : Job) (s : Frame) (p : Bool) (R w : ℕ) : ℕ :=
  let tag := w%16
  let n := (w >>> 4)%16
  let b := w >>> 8
  if tag == 0 then 0 else
  if Marks.ok (s.missed j.mesh p) n b 0 then bonus j s p R tag n b else 0

def weighted (j : Job) (p : Bool) (R : ℕ) : Reward :=
  fun t w => j.g * shared j.mesh t.s w + 2*repair j t.s p R (tail w)

end
end GlobalOptimality.Cells
