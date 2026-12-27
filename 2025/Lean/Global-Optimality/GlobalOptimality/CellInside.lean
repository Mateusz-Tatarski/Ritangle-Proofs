import GlobalOptimality.CellGrants

/-! # Strict interior tests for individual sites

A site is admitted only when the three oriented determinants have
the required strict sign on the full closed boxes of the vertices.
Coordinates of points are in lattice units.
-/
namespace GlobalOptimality.Cells
noncomputable section
set_option maxHeartbeats 600000

abbrev Pt := ℝ × ℝ

structure Window where
  l : ℤ
  u : ℤ

def Span.atSite (s : Span) (d : ℤ) : Window := ⟨s.lo-d,(s.hi:ℤ)+1-d⟩

namespace Window
variable (w v : Window)

def Has (x : ℝ) : Prop := w.l ≤ x ∧ x ≤ w.u

def minprod : ℤ := min (min (w.l*v.l) (w.l*v.u)) (min (w.u*v.l) (w.u*v.u))
def maxprod : ℤ := max (max (w.l*v.l) (w.l*v.u)) (max (w.u*v.l) (w.u*v.u))

variable {w v} {x y : ℝ}

private theorem lower {a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) (y : ℝ) :
    min (a*y) (b*y) ≤ x*y := by
  rcases le_total 0 y with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha h)
  exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb h)

private theorem upper {a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) (y : ℝ) :
    x*y ≤ max (a*y) (b*y) := by
  rcases le_total 0 y with h | h
  · exact (mul_le_mul_of_nonneg_right hb h).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonpos_right ha h).trans (le_max_left _ _)

theorem Has.lower (h : w.Has x) (g : v.Has y) : (w.minprod v:ℝ) ≤ x*y := by
  simp only [minprod,Int.cast_min,Int.cast_mul]
  apply le_trans _ (Window.lower h.1 h.2 y)
  apply min_le_min
  · simpa only [mul_comm (w.l:ℝ)] using Window.lower g.1 g.2 w.l
  simpa only [mul_comm (w.u:ℝ)] using Window.lower g.1 g.2 w.u

theorem Has.upper (h : w.Has x) (g : v.Has y) : x*y ≤ (w.maxprod v:ℝ) := by
  simp only [maxprod,Int.cast_max,Int.cast_mul]
  apply le_trans (Window.upper h.1 h.2 y)
  apply max_le_max
  · simpa only [mul_comm (w.l:ℝ)] using Window.upper g.1 g.2 w.l
  simpa only [mul_comm (w.u:ℝ)] using Window.upper g.1 g.2 w.u

end Window

def Span.Covers (s : Span) (m : ℕ) (x : ℝ) : Prop :=
  s.lo ≤ m*x ∧ m*x ≤ s.hi+1

theorem Span.Covers.has {s : Span} {m : ℕ} {x : ℝ} (h : s.Covers m x) (d : ℤ) :
    (s.atSite d).Has (m*x-d) := by
  simp only [atSite,Window.Has,Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_natCast]
  exact ⟨sub_le_sub h.1 le_rfl,sub_le_sub h.2 le_rfl⟩

def Box.Covers (a : Box) (m : ℕ) (A : Pt) := a.x.Covers m A.1 ∧ a.y.Covers m A.2

def Box.cross (a b : Box) (m : ℕ) (z : Lattice) : Bool :=
  let x := m*z.1
  let y := m*z.2
  decide ((a.y.atSite y).maxprod (b.x.atSite x) < (a.x.atSite x).minprod (b.y.atSite y))

def det (A B : Pt) (z : Lattice) : ℝ :=
  (A.1-z.1)*(B.2-z.2)-(A.2-z.2)*(B.1-z.1)

theorem Box.Covers.det {a b : Box} {m : ℕ} {A B : Pt} {z : Lattice}
    (ha : a.Covers m A) (hb : b.Covers m B) (hc : a.cross b m z = true) :
    0 < Cells.det A B z := by
  simp only [cross,decide_eq_true_eq] at hc
  have h := ((ha.2.has (m*z.2)).upper (hb.1.has (m*z.1))).trans_lt
    ((Int.cast_lt (R := ℝ) |>.mpr hc).trans_le ((ha.1.has _).lower (hb.2.has _)))
  push_cast at h
  by_contra! he
  have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (m:ℝ)) he
  unfold Cells.det at hh
  linarith only [h,hh]

def Frame.inside (s : Frame) (p : Bool) (m : ℕ) (z : Lattice) : Bool :=
  if p then s.a.cross s.b m z && s.b.cross s.c m z && s.c.cross s.a m z
  else s.b.cross s.a m z && s.c.cross s.b m z && s.a.cross s.c m z

def Inside (p : Bool) (A B C : Pt) (z : Lattice) :=
  0 < sign p * det A B z ∧ 0 < sign p * det B C z ∧ 0 < sign p * det C A z

structure Frame.Covers (s : Frame) (m : ℕ) (A B C : Pt) : Prop where
  a : s.a.Covers m A
  b : s.b.Covers m B
  c : s.c.Covers m C

theorem Frame.Covers.inside {s : Frame} {m : ℕ} {p : Bool} {A B C : Pt} {z : Lattice}
    (h : s.Covers m A B C) (ht : s.inside p m z = true) : Inside p A B C z := by
  cases p <;> simp [Frame.inside] at ht <;> simp [Inside,sign]
  · have ha := h.b.det h.a ht.1.1
    have hb := h.c.det h.b ht.1.2
    have hc := h.a.det h.c ht.2
    unfold det at *
    exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc]⟩
  exact ⟨h.a.det h.b ht.1.1,h.b.det h.c ht.1.2,h.c.det h.a ht.2⟩

end
end GlobalOptimality.Cells
