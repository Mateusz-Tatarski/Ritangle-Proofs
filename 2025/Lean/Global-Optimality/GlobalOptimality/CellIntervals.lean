import GlobalOptimality.RasterCount
import Mathlib.Basic.Real.Basic

/-! # Interval arithmetic for mesh squares

A position is the lower corner of a closed unit square in mesh units.
A displacement is the difference of two such corners. Stored displacement
bounds have a fixed offset so the checker only needs natural arithmetic.
-/
namespace GlobalOptimality.Cells
noncomputable section
set_option maxHeartbeats 600000

def shift : ℕ := 65536

structure Span where
  lo : ℕ
  hi : ℕ

structure Box where
  x : Span
  y : Span

namespace Span
variable (s t : Span)

def Holds (a : ℤ) : Prop := s.lo ≤ a ∧ a ≤ s.hi

def Step (a : ℤ) : Prop := s.Holds (a+shift)

def cut : Span := ⟨max s.lo t.lo,min s.hi t.hi⟩

def forward : Span := ⟨s.lo+t.lo-shift,s.hi+t.hi-shift⟩
def backward : Span := ⟨s.lo+shift-t.hi,s.hi+shift-t.lo⟩
def delta : Span := ⟨t.lo+shift-s.hi,t.hi+shift-s.lo⟩

def lower := max (s.lo-shift-1) (shift-s.hi-1)
def upper := max (s.hi-shift) (shift-s.lo)+1

def check : Bool := s.lo ≤ s.hi

variable {s t} {a b : ℤ}

theorem Holds.valid (h : s.Holds a) : s.check = true := by
  simp only [check,decide_eq_true_eq]
  unfold Holds at h
  omega

theorem Holds.zero (h : s.Holds a) : 0 ≤ a := h.1.trans' (Int.natCast_nonneg _)

theorem Holds.cut (h : s.Holds a) (k : t.Holds a) : (s.cut t).Holds a := by
  rw [Holds,Span.cut]
  unfold Holds at *
  dsimp
  omega

theorem Step.cut (h : s.Step a) (k : t.Step a) : (s.cut t).Step a :=
  Holds.cut h k

theorem Holds.delta (h : s.Holds a) (k : t.Holds b) (he : 0 ≤ b-a+shift) :
    (s.delta t).Step (b-a) := by
  simp only [Step,Holds,Span.delta] at *
  omega

theorem Holds.forward (h : s.Holds a) (k : t.Step (b-a)) (hb : 0 ≤ b) :
    (s.forward t).Holds b := by
  simp only [Step,Holds,Span.forward] at *
  omega

theorem Holds.backward (h : s.Holds b) (k : t.Step (b-a)) (ha : 0 ≤ a) :
    (s.backward t).Holds a := by
  simp only [Step,Holds,Span.backward] at *
  omega

theorem Step.low (h : s.Step a) : s.lower ≤ (max (a-1) (-a-1)).toNat := by
  unfold Step Holds at h
  unfold lower
  omega

theorem Step.high (h : s.Step a) : (max a (-a)).toNat+1 ≤ s.upper := by
  unfold Step Holds at h
  unfold upper
  omega

theorem Step.bounds {x : ℝ} (h : s.Step a) (hx : |x-a| ≤ 1) :
    s.lower ≤ |x| ∧ |x| ≤ s.upper := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  have hm : (s.lo:ℝ) ≤ (a:ℝ)+shift := by exact_mod_cast h.1
  have hn : (a:ℝ)+shift ≤ s.hi := by exact_mod_cast h.2
  constructor
  · rw [lower,Nat.cast_max]
    apply max_le
    · by_cases hh : shift+1 ≤ s.lo
      · rw [Nat.sub_sub,Nat.cast_sub hh]
        push_cast
        linarith [le_abs_self x]
      rw [Nat.sub_sub,Nat.sub_eq_zero_of_le (le_of_not_ge hh),Nat.cast_zero]
      positivity
    · by_cases hh : s.hi+1 ≤ shift
      · rw [Nat.sub_sub,Nat.cast_sub hh]
        push_cast
        linarith [neg_le_abs x]
      rw [Nat.sub_sub,Nat.sub_eq_zero_of_le (le_of_not_ge hh),Nat.cast_zero]
      positivity
  rw [abs_le]
  have hu₂ : (shift:ℝ)+1 ≤ (s.lo:ℝ)+s.upper := by
    exact_mod_cast (show shift+1 ≤ s.lo+s.upper by unfold upper;omega)
  have hu₃ : (s.hi:ℝ)+1 ≤ (shift:ℝ)+s.upper := by
    exact_mod_cast (show s.hi+1 ≤ shift+s.upper by unfold upper;omega)
  constructor <;> linarith

end Span

namespace Box

variable (s t : Box)
def Holds (a : ℤ × ℤ) : Prop := s.x.Holds a.1 ∧ s.y.Holds a.2
def Step (a : ℤ × ℤ) : Prop := s.x.Step a.1 ∧ s.y.Step a.2
def cut : Box := ⟨s.x.cut t.x,s.y.cut t.y⟩
def forward : Box := ⟨s.x.forward t.x,s.y.forward t.y⟩
def backward : Box := ⟨s.x.backward t.x,s.y.backward t.y⟩
def delta : Box := ⟨s.x.delta t.x,s.y.delta t.y⟩
def check : Bool := s.x.check && s.y.check
def low := s.x.lower*s.x.lower+s.y.lower*s.y.lower
def high := s.x.upper*s.x.upper+s.y.upper*s.y.upper
def surplus (L : ℕ) := 1024*s.low - L

variable {s t} {a b : ℤ × ℤ}

theorem Holds.valid (h : s.Holds a) : s.check = true :=
  by simp [check,h.1.valid,h.2.valid]

theorem Step.valid (h : s.Step a) : s.check = true :=
  by simp [check,Span.Holds.valid h.1,Span.Holds.valid h.2]

theorem Holds.cut (h : s.Holds a) (k : t.Holds a) : (s.cut t).Holds a :=
  ⟨h.1.cut k.1,h.2.cut k.2⟩

theorem Step.cut (h : s.Step a) (k : t.Step a) : (s.cut t).Step a :=
  ⟨h.1.cut k.1,h.2.cut k.2⟩

theorem Holds.delta (h : s.Holds a) (k : t.Holds b) {u : Box} (hu : u.Step (b-a)) :
    (s.delta t).Step (b-a) :=
  ⟨h.1.delta k.1 (Span.Holds.zero hu.1),h.2.delta k.2 (Span.Holds.zero hu.2)⟩

theorem Holds.forward (h : s.Holds a) (k : t.Step (b-a)) {u : Box} (hu : u.Holds b) :
    (s.forward t).Holds b :=
  ⟨h.1.forward k.1 hu.1.zero,h.2.forward k.2 hu.2.zero⟩

theorem Holds.backward (h : s.Holds b) (k : t.Step (b-a)) {u : Box} (hu : u.Holds a) :
    (s.backward t).Holds a :=
  ⟨h.1.backward k.1 hu.1.zero,h.2.backward k.2 hu.2.zero⟩

structure Length (a : ℤ × ℤ) (W : ℝ) : Prop where
  low : ∀ t : Box, t.Step a → (1024:ℝ)*t.low ≤ W
  high : ∀ t : Box, t.Step a → W ≤ 1024*(t.high:ℝ)

theorem length {X Y : ℝ} (hx : |X-a.1| ≤ 1) (hy : |Y-a.2| ≤ 1) :
    Length a (1024*(X^2+Y^2)) := by
  constructor <;> intro t ht
  · rw [low]
    push_cast
    have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg _) (ht.1.bounds hx).1 2
    have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) (ht.2.bounds hy).1 2
    rw [sq_abs] at h₁ h₂
    linarith
  rw [high]
  push_cast
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (ht.1.bounds hx).2 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (ht.2.bounds hy).2 2
  rw [sq_abs] at h₁ h₂
  linarith

theorem Length.surplus {L : ℕ} {w : ℝ} (h : Length a ((L:ℝ)+w)) (hw : 0 ≤ w)
    (hs : s.Step a) : (s.surplus L:ℝ) ≤ w := by
  unfold Box.surplus
  by_cases h₁ : L ≤ 1024*s.low
  · rw [Nat.cast_sub h₁]
    push_cast
    linarith [h.low _ hs]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h₁),Nat.cast_zero]
  exact hw

end Box
end
end GlobalOptimality.Cells
