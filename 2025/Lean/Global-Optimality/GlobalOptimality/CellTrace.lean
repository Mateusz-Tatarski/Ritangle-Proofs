import GlobalOptimality.CellSplit

/-! # Replay of a finite interval subdivision

The data at a node contain the number of operations and their packed
integer operands. A branch carries a coordinate and a cut. Both child
trees are checked, regardless of the values proposed in the data.
-/
namespace GlobalOptimality.Cells
noncomputable section
set_option maxHeartbeats 800000

abbrev Reward := State → ℕ → ℕ

def Permitted (R : Reward) (j : Job) {p : Bool} (F : Triangle p j.L) (n : Counts) (C : ℝ) :=
  ∀ t : State, t.Has (j := j) F n C → ∀ w, (R t w:ℝ) ≤ C

namespace State

def size (op w : ℕ) : ℕ :=
  if op == 0 then 4 else
  if op ≤ 3 then 16 else
  if op == 4 then 74 else
  if op == 5 then 52 else
  if op == 6 then 36 else
  if op == 7 then 52 else
  if op ≤ 10 then 68 else
  if op ≤ 13 then 4 else
  20+w%65536

def advance (t : State) (j : Job) (p : Bool) (R : Reward) (op w : ℕ) : State :=
  if op == 0 then t.settle else
  if op == 1 then t.cap j (w%4) ((w >>> 2)%1024) else
  if op == 2 then t.floor j (w%4) ((w >>> 2)%1024) else
  if op == 3 then t.force j p (w%4) ((w >>> 2)%1024) else
  if op == 4 then t.crop j (w%4) ⟨⟨(w >>> 2)%131072,(w >>> 19)%131072⟩,
    ⟨(w >>> 36)%131072,(w >>> 53)%131072⟩⟩ else
  if op == 5 then t.limit j p (w%281474976710656) else
  if op == 6 then t.act j p 3 (w%65536) ((w >>> 16)%65536) 0 0 else
  if op == 7 then t.act j p 4 (w%281474976710656) 0 0 0 else
  if op ≤ 10 then t.act j p (op-8) (w%65536) ((w >>> 16)%65536) ((w >>> 32)%65536)
    ((w >>> 48)%65536) else
  if op ≤ 13 then t.act j p (op-11) 0 0 0 0 else
    { t with credit := max t.credit (R t (w >>> 16)) }

def applySteps (j : Job) (p : Bool) (R : Reward) (t : State) : ℕ → ℕ → State
  | 0, _ => t
  | n+1, w =>
    let op := w%16
    let u := w >>> 4
    (applySteps j p R t n (w >>> size op u)).advance j p R op u

def run (t : State) (j : Job) (p : Bool) (R : Reward) (w : ℕ) : State :=
  applySteps j p R t (w%256) (w >>> 8)

variable {j : Job} {p : Bool} {R : Reward} {F : Triangle p j.L} {n : Counts} {C : ℝ}
    {t : State} (h : t.Has (j := j) F n C) (g : Graded j F n) (f : Fails j F n C)
    (hr : Permitted R j F n C)

include h g f hr

theorem Has.advance (op w : ℕ) : (t.advance j p R op w).Has (j := j) F n C := by
  unfold State.advance
  split_ifs
  · exact h.settle
  · exact h.cap g _ _
  · exact h.floor g _ _
  · exact h.force g f _ _
  · exact h.crop g _ _
  · exact h.limit g f _
  · exact h.act .. 
  · exact h.act ..
  · exact h.act ..
  · exact h.act ..
  exact ⟨h.frame,h.bounds,h.max,by
    simp only [Nat.cast_max]
    exact max_le h.credit (hr _ h _)⟩

theorem Has.applySteps (k w : ℕ) :
    (State.applySteps j p R t k w).Has (j := j) F n C := by
  induction k generalizing w with
  | zero => exact h
  | succ k ih =>
    rw [State.applySteps]
    exact (ih _).advance g f hr _ _

theorem Has.run (w : ℕ) : (t.run j p R w).Has (j := j) F n C :=
  h.applySteps g f hr _ _

end State

inductive Tree where
  | geo (w : ℕ)
  | price (w : ℕ)
  | fork (w : ℕ) (l r : Tree)

namespace Tree

def check (j : Job) (p : Bool) (R : Reward) : Tree → State → Bool
  | .geo w, t => !(t.run j p R w).viable j.L
  | .price w, t => (t.run j p R w).impossible j p
  | .fork w l r, t =>
    let u := t.run j p R (w >>> 22)
    let i := w%16
    let k := (w >>> 4)%262144
    l.check j p R (u.half i k false) && r.check j p R (u.half i k true)

theorem sound {j : Job} {p : Bool} {R : Reward} {F : Triangle p j.L}
    {n : Counts} {C : ℝ} (g : Graded j F n) (f : Fails j F n C)
    (hr : Permitted R j F n C) {tr : Tree} {t : State}
    (h : t.Has (j := j) F n C) (ht : tr.check j p R t = true) : False := by
  induction tr generalizing t with
  | geo w =>
    simp only [check,(h.run g f hr w).viable,Bool.not_true,Bool.false_eq_true] at ht
  | price w => exact (h.run g f hr w).possible g f (by rwa [check] at ht)
  | fork w l r ih ih' =>
    simp only [check,Bool.and_eq_true] at ht
    obtain ⟨e,he⟩ := (h.run g f hr (w >>> 22)).halves (w%16) ((w >>> 4)%262144)
    cases e
    · exact ih he ht.1
    exact ih' he ht.2

end Tree

def root (j : Job) (start : ℕ) : State :=
  let a : Span := ⟨start,start+j.mesh.m-1⟩
  let b : Span := ⟨0,128*j.mesh.m⟩
  let u : Span := ⟨0,2*shift⟩
  let n : Span := ⟨0,j.N⟩
  ⟨⟨⟨a,a⟩,⟨b,b⟩,⟨b,b⟩,⟨u,u⟩,⟨u,u⟩,⟨u,u⟩⟩,⟨n,n,n⟩,(28*j.L+99)/100,0⟩

end
end GlobalOptimality.Cells
