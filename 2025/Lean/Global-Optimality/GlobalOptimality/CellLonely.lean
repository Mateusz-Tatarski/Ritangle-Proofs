import GlobalOptimality.CellObstruction

/-! # Excluding an adjacent partner in all four directions -/
namespace GlobalOptimality.Cells
noncomputable section
set_option maxHeartbeats 600000

def four (f : Bool → Bool → Bool) :=
  f false true && f false false && f true true && f true false

theorem four.all {f : Bool → Bool → Bool} (h : four f = true) (v d : Bool) :
    f v d = true := by
  simp only [four,Bool.and_eq_true] at h
  cases v <;> cases d <;> tauto

def Frame.get (s : Frame) (i : ℕ) := if i == 0 then s.a else if i == 1 then s.b else s.c

def Frame.prevent (s : Frame) (m L R : ℕ) (z : Lattice) (v h n : Bool) (w : ℕ) : Bool :=
  let l := (w >>> 4)%8192
  let a := s.get (w%4)
  let b := s.get ((w >>> 2)%4)
  if l == 0 then a.blocks m L R z v h n 0 5000
  else a.blocks m L R z v h n 0 l && b.blocks m L R z v h n l 5000

def address (v h : Bool) : ℕ :=
  (if v then 68 else 0)+(if h then 0 else 34)

def Frame.alone (s : Frame) (m L R : ℕ) (z : Lattice) (w : ℕ) : Bool :=
  four fun v h =>
    let t := w >>> address v h
    s.prevent m L R z v h true t && s.prevent m L R z v h false (t >>> 17)

def Clear (A B C U : Pt) (r s : ℝ) : Prop :=
  (r+s)^2 ≤ sqdist A U ∧ (r+s)^2 ≤ sqdist B U ∧ (r+s)^2 ≤ sqdist C U

def Lonely (A B C : Pt) (r : ℝ) (z : Lattice) : Prop :=
  ∀ U s, 0 ≤ s → s^2 < 1/2 → Clear A B C U r s → sqdist U (point z) ≤ s^2 →
    ∀ y, Adj z y → sqdist U (point y) ≤ s^2 → False

namespace Frame.Covers

variable {a : Frame} {m L R : ℕ} {A B C U : Pt} {r s : ℝ} {z : Lattice}
    {v h n : Bool} (t : a.Covers m A B C) (g : Gauge m L R r)

include t g

theorem prevent (hc : Clear A B C U r s) (hp : Pair s (relative z v h U))
    (hn : OnSide n (relative z v h U).2) {w : ℕ} (ht : a.prevent m L R z v h n w = true) :
    False := by
  let x := 10000*|(relative z v h U).2|
  have hu : x ≤ (5000:ℕ) := by unfold x;push_cast;linarith only [hp.transverse]
  have hl : (↑(0:ℕ):ℝ) ≤ x := by unfold x;push_cast;positivity
  have f (i l u : ℕ) (h₀ : l ≤ x) (h₁ : x ≤ u)
      (hw : (a.get i).blocks m L R z v h n l u = true) : False := by
    unfold get at hw
    split_ifs at hw
    · exact t.a.blocks g hp hn hc.1 hw h₀ h₁
    · exact t.b.blocks g hp hn hc.2.1 hw h₀ h₁
    exact t.c.blocks g hp hn hc.2.2 hw h₀ h₁
  simp only [Frame.prevent] at ht
  split at ht
  · exact f _ _ _ hl hu ht
  simp only [Bool.and_eq_true] at ht
  rcases le_total x (↑((w >>> 4)%8192):ℝ) with h | h
  · exact f _ _ _ hl h ht.1
  exact f _ _ _ h hu ht.2

theorem lonely {w : ℕ} (ht : a.alone m L R z w = true) :
    Lonely A B C r z := by
  intro U s hs hs' hc hz u hu hv
  obtain ⟨v,h,rfl⟩ := hu
  have hp := relative.pair hs hs' hz hv
  have hh := four.all ht v h
  simp only [Bool.and_eq_true] at hh
  rcases le_total (relative z v h U).2 0 with h₁ | h₁
  · exact t.prevent g hc hp (n := true) h₁ hh.1
  exact t.prevent g hc hp (n := false) h₁ hh.2

end Frame.Covers
end
end GlobalOptimality.Cells
