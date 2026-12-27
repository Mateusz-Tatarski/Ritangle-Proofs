import GlobalOptimality.CellPlot

/-! # Squared distances and weighted sums for mesh rectangles -/
namespace GlobalOptimality.Cells
noncomputable section
set_option maxHeartbeats 650000

namespace Window
def plus (a b : Window) : Window := ⟨a.l+b.l,a.u+b.u⟩
def times (a : Window) (n : ℕ) : Window := ⟨n*a.l,n*a.u⟩

variable {a b : Window} {x y : ℝ}
theorem Has.plus (ha : a.Has x) (hb : b.Has y) : (a.plus b).Has (x+y) := by
  simp only [Window.plus,Has,Int.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem Has.times (ha : a.Has x) (n : ℕ) : (a.times n).Has (n*x) := by
  simp only [Window.times,Has,Int.cast_mul,Int.cast_natCast]
  exact ⟨mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg _),mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg _)⟩

theorem Has.size (ha : a.Has x) : |x| ≤ a.magnitude := by
  rw [abs_le]
  simp only [Window.magnitude,Int.cast_max,Int.cast_neg]
  constructor
  · linarith only [ha.1,le_max_left (-(a.l:ℝ)) (a.u:ℝ)]
  exact ha.2.trans (le_max_right _ _)

end Window

structure Rect where
  x : Window
  y : Window

def Box.relativeTo (a : Box) (o : Lattice) : Rect :=
  ⟨a.x.atSite o.1,a.y.atSite o.2⟩

def Rect.Holds (u : Rect) (x y : ℝ) : Prop := u.x.Has x ∧ u.y.Has y

def Rect.plus (a b : Rect) : Rect := ⟨a.x.plus b.x,a.y.plus b.y⟩
def Rect.times (a : Rect) (n : ℕ) : Rect := ⟨a.x.times n,a.y.times n⟩
def Rect.squared (a : Rect) : ℤ := a.x.magnitude^2+a.y.magnitude^2
def Rect.top (a : Rect) : ℤ := max a.x.magnitude a.y.magnitude

namespace Rect.Holds
variable {a b : Rect} {x y u v : ℝ}
theorem plus (ha : a.Holds x y) (hb : b.Holds u v) : (a.plus b).Holds (x+u) (y+v) :=
  ⟨ha.1.plus hb.1,ha.2.plus hb.2⟩
theorem times (ha : a.Holds x y) (n : ℕ) : (a.times n).Holds (n*x) (n*y) :=
  ⟨ha.1.times _,ha.2.times _⟩
theorem squared (ha : a.Holds x y) : x^2+y^2 ≤ a.squared := by
  simp only [Rect.squared,Int.cast_add,Int.cast_pow]
  rw [← sq_abs x,← sq_abs y]
  exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) ha.1.size _)
    (pow_le_pow_left₀ (abs_nonneg _) ha.2.size _)

theorem top (ha : a.Holds x y) : max |x| |y| ≤ a.top := by
  rw [Rect.top,Int.cast_max]
  exact max_le_max ha.1.size ha.2.size
end Rect.Holds

def pin (m : ℕ) (z : Lattice) : Lattice := (m*z.1,m*z.2)

variable {a b : Box} {m : ℕ} {x y o : Pt} {i : Lattice}

theorem Box.Covers.xyz (ha : a.Covers m x) (i : Lattice) :
    (a.relativeTo i).Holds (m*x.1-i.1) (m*x.2-i.2) :=
  ⟨ha.1.has _,ha.2.has _⟩

theorem Box.Covers.distance (ha : a.Covers m x)
    (hx : m*o.1 = i.1) (hy : m*o.2 = i.2) :
    (m:ℝ)^2 * sqdist x o ≤ (a.relativeTo i).squared := by
  have h := (ha.xyz i).squared
  rw [← hx,← hy] at h
  unfold sqdist; linarith only [h]

theorem Box.Covers.lattice (ha : a.Covers m x) (z : Lattice) :
    (m:ℝ)^2*sqdist x (point z) ≤ (a.relativeTo (pin m z)).squared :=
  ha.distance (by simp [point,pin]) (by simp [point,pin])

theorem Box.Covers.couple (ha : a.Covers m x) (hb : b.Covers m y) (z : Lattice) :
    let i := pin m z
    (m:ℝ)^2*((x.1-z.1+(y.1-z.1))^2+(x.2-z.2+(y.2-z.2))^2) ≤
      ((a.relativeTo i).plus (b.relativeTo i)).squared := by
  have h := ((ha.xyz (pin m z)).plus (hb.xyz (pin m z))).squared
  simp only [pin,Int.cast_mul,Int.cast_natCast] at h
  dsimp only [pin]
  linarith only [h]

end
end GlobalOptimality.Cells
