import GlobalOptimality.MixedFree

/-! # Labelled supported triangles

The comparison radius controls tangency. Original vertices additionally
satisfy the separation inequalities before shrinking. Each unordered
large-large side receives the fee for a single incident triangle.
-/

namespace GlobalOptimality.Mixed
open Real
open scoped EuclideanGeometry
noncomputable section
set_option maxHeartbeats 900000

inductive Tag
  | large
  | mid
  | free
  deriving DecidableEq

def Tag.rank : Tag → ℕ
  | .large => 0
  | .mid => 1
  | .free => 2

theorem order (a : Fin 3 → ℕ) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ a i ≤ a j ∧ a j ≤ a k := by
  rcases le_total (a 0) (a 1) with h|h
  · rcases le_total (a 1) (a 2) with g|g
    · exact ⟨0,1,2,by decide,by decide,by decide,h,g⟩
    rcases le_total (a 0) (a 2) with z|z
    · exact ⟨0,2,1,by decide,by decide,by decide,z,g⟩
    exact ⟨2,0,1,by decide,by decide,by decide,z,h⟩
  rcases le_total (a 0) (a 2) with g|g
  · exact ⟨1,0,2,by decide,by decide,by decide,h,g⟩
  rcases le_total (a 1) (a 2) with z|z
  · exact ⟨1,2,0,by decide,by decide,by decide,z,g⟩
  exact ⟨2,1,0,by decide,by decide,by decide,z,h⟩

theorem side_sum (E : Fin 3 → Fin 3 → ℝ) (hs : ∀ i j, E i j = E j i)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, E l (l+1) = E i j + E i k + E j k := by
  rw [sum_three _ hij hik hjk]
  rcases (show i+1 = j ∧ j+1 = k ∧ k+1 = i ∨ i+1 = k ∧ j+1 = i ∧ k+1 = j by omega)
      with ⟨g,h,l⟩|⟨g,h,l⟩
  · rw [g,h,l,hs k i,add_right_comm]
  rw [g,h,l,hs j i,hs k j,add_comm (E i k)]

/-- Local data suffice. Periodicity is only needed when the charges
on the triangles are added. -/
structure Layout (d : Fee) (r R : ℝ) extends Geometry where
  tag : Fin 3 → Tag
  hr : 0 < r
  valid : d.Applies (R/r)
  o : ℂ
  s : ℝ
  hs : 0 ≤ s
  upper : s < d.scale.base*r
  tangent : ∀ i, dist o (toGeometry.x i) =
    (if tag i = .large then R else d.scale.base*r)+s
  sep : ∀ i j, i ≠ j →
    (if tag i = .large then R else d.scale.base*r) +
    (if tag j = .large then R else d.scale.base*r) ≤ dist (toGeometry.x i) (toGeometry.x j)
  strong : ∀ i j, i ≠ j → tag i ≠ .free → tag j ≠ .free →
    (if tag i = .large then R else r) +
    (if tag j = .large then R else r) ≤ dist (toGeometry.x i) (toGeometry.x j)
  gap : ∀ i j, i ≠ j → tag i = .large → tag j = .large →
    2*(R+d.t*r) ≤ dist (toGeometry.x i) (toGeometry.x j)

namespace Layout
variable {d : Fee} {r R : ℝ} (F : Layout d r R)

def coeff (i : Fin 3) : ℝ :=
  match F.tag i with
  | .large => R^2+2*d.c*R*r
  | .mid => r^2*d.W/π
  | .free => 0

def corner (i : Fin 3) := F.coeff i * F.θ i

def edge (i j : Fin 3) : ℝ :=
  if F.tag i = .large ∧ F.tag j = .large then d.extra R r (dist (F.x i) (F.x j)) else 0

theorem edge_comm (i j : Fin 3) : F.edge i j = F.edge j i := by
  simp only [edge,and_comm,dist_comm]

include F

theorem large : 7.5*r ≤ R := (le_div_iff₀ F.hr).mp F.valid.large

theorem base_pos : 0 < (d.scale.base:ℝ)*r :=
  mul_pos (by linarith [d.scale.bounds.1]) F.hr

theorem base_lt : d.scale.base*r < r := by
  nlinarith only [mul_lt_mul_of_pos_right
    (show (d.scale.base:ℝ) < 1 by linarith [d.scale.bounds.2.1]) F.hr]

theorem weight_pos : 0 < (d.W:ℝ) := by linarith [F.valid.main.2.1]

theorem weight_upper : (d.W:ℝ) ≤ d.scale.top := F.valid.main.2.2.1

theorem small {i : Fin 3} (h : F.tag i ≠ .large) :
    dist F.o (F.x i) = d.scale.base*r+F.s := by rw [F.tangent,ite_eq_right h]

theorem big {i : Fin 3} (h : F.tag i = .large) :
    dist F.o (F.x i) = R+F.s := by rw [F.tangent,ite_eq_left h]

theorem near {i j : Fin 3} (hij : i ≠ j) (hi : F.tag i ≠ .large) (hj : F.tag j ≠ .large) :
    2*(d.scale.base*r) ≤ dist (F.x i) (F.x j) := by
  simpa only [ite_eq_right hi,ite_eq_right hj,two_mul] using F.sep i j hij

theorem across {i j : Fin 3} (hij : i ≠ j) (hi : F.tag i = .large) (hj : F.tag j ≠ .large) :
    R+d.scale.base*r ≤ dist (F.x i) (F.x j) := by
  simpa only [ite_eq_left hi,ite_eq_right hj] using F.sep i j hij

theorem outside {i j : Fin 3} (hij : i ≠ j) (hi : F.tag i = .large) (hj : F.tag j = .mid) :
    R+r ≤ dist (F.x i) (F.x j) := by
  simpa [hi,hj] using F.strong i j hij (by simp [hi]) (by simp [hj])

theorem middle {i j : Fin 3} (hij : i ≠ j) (hi : F.tag i = .mid) (hj : F.tag j = .mid) :
    2*r ≤ dist (F.x i) (F.x j) := by
  simpa [hi,hj,two_mul] using F.strong i j hij (by simp [hi]) (by simp [hj])

theorem minor (h : ∀ i, F.tag i ≠ .large) :
    F.T.circumradius ≤ 2*(d.scale.base*r) ∧
    ∀ i j, i ≠ j → 2*(d.scale.base*r) ≤ dist (F.x i) (F.x j) := by
  refine ⟨?_,fun i j hij => F.near hij (h i) (h j)⟩
  rw [F.radius (fun i => F.small (h i))]
  linarith [F.upper]

theorem all_middle (h : ∀ i, F.tag i = .mid) : 2*√3*r^2 ≤ F.D := by
  have hρ := (F.minor (by simp [h])).1
  exact F.equilateral F.hr (by linarith [F.base_lt]) fun i j hij => F.middle hij (h i) (h j)

end Layout
end
end GlobalOptimality.Mixed
