import GlobalOptimality.CellIntervals

/-! # Refining one edge from the available squared length

The four proposed bounds on component magnitudes are square-root
witnesses. Squaring them gives inexpensive integer comparisons. Each
comparison counts a unit of possible variation at both end cells.
-/
namespace GlobalOptimality.Cells
noncomputable section
set_option maxHeartbeats 700000

namespace Span
variable (s : Span)

def trim (l u : ℕ) : Span :=
  ⟨max s.lo (if shift < s.lo+l then shift+l else shift-u),
   min s.hi (if s.hi < shift+l then shift-l else shift+u)⟩

def point (a : ℤ) : Span := ⟨(a+shift).toNat,(a+shift).toNat⟩

variable {s} {a : ℤ} {l u : ℕ}

theorem Step.point (h : s.Step a) : (Span.point a).Step a := by
  simp only [Step,Span.point,Holds] at *
  omega

theorem Step.trim (h : s.Step a)
    (hl : (l:ℤ) ≤ max a (-a)) (hu : max a (-a) ≤ u) : (s.trim l u).Step a := by
  simp only [Step,Span.trim,Holds] at *
  split_ifs <;> omega

theorem Step.not_small (h : s.Step a) (hn : max a (-a) < (l:ℤ)) : (Span.point a).upper ≤ l := by
  unfold Step Holds at h
  unfold Span.point upper
  dsimp
  omega

theorem Step.not_large (h : s.Step a) (hn : (u:ℤ) < max a (-a)) : u ≤ (Span.point a).lower := by
  unfold Step Holds at h
  unfold Span.point lower
  dsimp
  omega

end Span

namespace Box

def swap (s : Box) : Box := ⟨s.y,s.x⟩

variable {a : ℤ × ℤ} {W : ℝ} {s : Box} {L U : ℕ}

theorem Step.swap (h : s.Step a) : s.swap.Step a.swap := ⟨h.2,h.1⟩

theorem Length.swap (h : Length a W) : Length a.swap W := by
  constructor <;> intro t ht
  · simpa only [Box.low,Box.swap,add_comm] using h.low t.swap ht.swap
  simpa only [Box.high,Box.swap,add_comm] using h.high t.swap ht.swap

def trimX (s : Box) (L U l u : ℕ) : Box :=
  let m := if 1024*(l*l+s.y.upper*s.y.upper) < L then l else 0
  if U < 1024*(u*u+s.y.lower*s.y.lower) then ⟨s.x.trim m u,s.y⟩ else s

def trim (s : Box) (L U l u b t : ℕ) : Box :=
  ((s.trimX L U l u).swap.trimX L U b t).swap

theorem Step.trimX (hs : s.Step a) (h : Length a W) (hl : L ≤ W) (hu : W ≤ U)
    (l u : ℕ) : (s.trimX L U l u).Step a := by
  have hx : (Box.mk (Span.point a.1) s.y).Step a := ⟨hs.1.point,hs.2⟩
  simp only [Box.trimX]
  split
  · next hu' =>
    refine ⟨hs.1.trim ?_ ?_,hs.2⟩
    · split
      · next h' =>
        by_contra! hn
        have hc : L ≤ 1024*((Span.point a.1).upper*(Span.point a.1).upper+s.y.upper*s.y.upper) :=
          by exact_mod_cast hl.trans (h.high _ hx)
        have he := hs.1.not_small hn
        have := Nat.mul_le_mul he he
        omega
      · omega
    · by_contra! hn
      have hc : 1024*((Span.point a.1).lower*(Span.point a.1).lower+s.y.lower*s.y.lower) ≤ U :=
        by exact_mod_cast (h.low _ hx).trans hu
      have he := hs.1.not_large hn
      have := Nat.mul_le_mul he he
      omega
  assumption

theorem Step.trim (hs : s.Step a) (h : Length a W) (hl : L ≤ W) (hu : W ≤ U)
    (l u b t : ℕ) : (s.trim L U l u b t).Step a :=
  (((hs.trimX h hl hu l u).swap).trimX h.swap hl hu b t).swap

def viable (s : Box) (L U : ℕ) : Bool :=
  decide (L ≤ 1024*s.high) && decide (1024*s.low ≤ U) && s.check

theorem Step.viable (hs : s.Step a) (h : Length a W) (hl : L ≤ W) (hu : W ≤ U) :
    s.viable L U = true := by
  simp only [Box.viable,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by exact_mod_cast hl.trans (h.high _ hs),
    by exact_mod_cast (h.low _ hs).trans hu⟩,hs.valid⟩

def octant (s : Box) (L U l u : ℕ) : Box :=
  let p := if 2048*(l*l) < L then shift+l else shift
  let q := if U < 2048*(u*u) then min s.x.hi (shift+u) else s.x.hi
  s.cut ⟨⟨max p s.y.lo,s.x.hi⟩,⟨shift,q⟩⟩

theorem Step.octant (hs : s.Step a) (h : Length a W) (hl : L ≤ W) (hu : W ≤ U)
    (hy : 0 ≤ a.2) (hx : a.2 ≤ a.1) (l u : ℕ) :
    (s.octant L U l u).Step a := by
  have hh : (Box.mk (Span.point a.1) (Span.point a.2)).Step a := ⟨hs.1.point,hs.2.point⟩
  have h₁ : 2048*(l*l) < L → (l:ℤ) ≤ a.1 := by
    intro h₁
    by_contra! hn
    have hc : L ≤ 1024*((Span.point a.1).upper*(Span.point a.1).upper+
        (Span.point a.2).upper*(Span.point a.2).upper) := by exact_mod_cast hl.trans (h.high _ hh)
    have he := hs.1.not_small (l := l) (by omega)
    have hf := hs.2.not_small (l := l) (by omega)
    have := Nat.mul_le_mul he he
    have := Nat.mul_le_mul hf hf
    omega
  have h₂ : U < 2048*(u*u) → a.2 ≤ u := by
    intro h₂
    by_contra! hn
    have hc : 1024*((Span.point a.1).lower*(Span.point a.1).lower+
        (Span.point a.2).lower*(Span.point a.2).lower) ≤ U := by exact_mod_cast (h.low _ hh).trans hu
    have he := hs.1.not_large (u := u) (by omega)
    have hf := hs.2.not_large (u := u) (by omega)
    have := Nat.mul_le_mul he he
    have := Nat.mul_le_mul hf hf
    omega
  simp only [Box.octant]
  apply hs.cut
  simp only [Step,Span.Step,Span.Holds] at *
  split_ifs <;> omega

end Box
end
end GlobalOptimality.Cells
