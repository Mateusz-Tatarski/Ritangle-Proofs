import Solution.Base

/-! # When a radius R−1 child is present

Its centre differs from the parent's by one unit on one axis. The only
possible sibling is a unit ball at the opposite end of that diameter.
-/
namespace Ritangle2021.Proof

def child (a c : Ball) : Prop :=
  0 < c.r ∧ c.r < a.r ∧ a.p ≠ c.p ∧ dist2 a.p c.p ≤ (a.r-c.r)^2

def far (p q R : ℕ) := if p < q then p-(R-1) else if q < p then p+(R-1) else p
def opposite (a c : Ball) : P :=
  ⟨far a.p.x c.p.x a.r, far a.p.y c.p.y a.r, far a.p.z c.p.z a.r⟩

theorem far_axis {p q x y z R k : ℕ} (hk : 0 < k) (hr : k < R)
    (hq : Nat.dist p q = 1) (hi : Nat.dist p x ^ 2 + y^2 + z^2 ≤ (R-k)^2)
    (he : (R-1+k)^2 ≤ Nat.dist q x ^ 2 + y^2 + z^2) :
    k = 1 ∧ x = far p q R ∧ y = 0 ∧ z = 0 := by
  have hx : Nat.dist p x ≤ R-k :=
    (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp (by omega)
  have hd : Nat.dist q x ≤ Nat.dist p x + 1 := by unfold Nat.dist at *; omega
  have hl := Nat.pow_le_pow_left (show R ≤ R-1+k by omega) 2
  have hu := Nat.pow_le_pow_left hd 2
  have hm := Nat.pow_le_pow_left (show R-k ≤ R-1 by omega) 2
  have hsub : R-1+1 = R := by omega
  have hx' : R-1 ≤ Nat.dist p x := by
    have eq : (R-1+1)^2 = R^2 := by rw [hsub]
    linarith
  have ek : k = 1 := by omega
  subst k
  have ex : Nat.dist p x = R-1 := by omega
  rw [ex] at hi hd
  have ey : y = 0 := by nlinarith
  have ez : z = 0 := by nlinarith
  subst y z
  have hj : R ≤ Nat.dist q x := by
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    simp only [Nat.reducePow, Nat.add_zero] at he
    omega
  refine ⟨rfl, ?_,rfl,rfl⟩
  unfold far Nat.dist at *
  split_ifs <;> omega

theorem sibling {a c t : Ball} (hc : child a c) (he : c.r = a.r-1)
    (ht : child a t) (hs : sep c t) : t.r = 1 ∧ t.p = opposite a c := by
  obtain ⟨_,hr,hne,hd⟩ := hc
  obtain ⟨hk,hrk,_,hi⟩ := ht
  have eq : a.r-c.r = 1 := by omega
  rw [eq] at hd
  unfold sep at hs
  rw [he] at hs
  have co := coord_le hd
  have axes : (Nat.dist a.p.x c.p.x = 1 ∧ a.p.y = c.p.y ∧ a.p.z = c.p.z) ∨
      (Nat.dist a.p.y c.p.y = 1 ∧ a.p.x = c.p.x ∧ a.p.z = c.p.z) ∨
      (Nat.dist a.p.z c.p.z = 1 ∧ a.p.x = c.p.x ∧ a.p.y = c.p.y) := by
    have ne : a.p.x ≠ c.p.x ∨ a.p.y ≠ c.p.y ∨ a.p.z ≠ c.p.z := by
      by_contra! hz
      exact hne (by rw [← show P.mk a.p.x a.p.y a.p.z = a.p from rfl, hz.1, hz.2.1, hz.2.2])
    unfold dist2 at hd
    have pos {u v : ℕ} (h : u ≠ v) : 1 ≤ Nat.dist u v ^ 2 :=
      Nat.pow_le_pow_left (Nat.dist_pos_of_ne h) 2
    have zx := @pos a.p.x c.p.x
    have zy := @pos a.p.y c.p.y
    have zz := @pos a.p.z c.p.z
    unfold Nat.dist at *
    omega
  unfold dist2 at hi hs
  have finish {v w : ℕ} (e : Nat.dist v w = 0) : w = far v v a.r := by
    simp [far, Nat.eq_of_dist_eq_zero e]
  rcases axes with ⟨e,ey,ez⟩|⟨e,ex,ez⟩|⟨e,ex,ey⟩
  · rw [← ey, ← ez] at hs
    obtain ⟨h,fx,fy,fz⟩ := far_axis hk hrk e hi hs
    refine ⟨h,?_⟩
    rw [opposite, ← ey, ← ez, ← fx, ← finish fy, ← finish fz]
  · rw [← ex, ← ez, Nat.add_comm (Nat.dist a.p.x t.p.x ^ 2)] at hs
    rw [Nat.add_comm (Nat.dist a.p.x t.p.x ^ 2)] at hi
    obtain ⟨h,fy,fx,fz⟩ := far_axis hk hrk e hi hs
    refine ⟨h,?_⟩
    rw [opposite, ← ex, ← ez, ← fy, ← finish fx, ← finish fz]
  · rw [← ex, ← ey, Nat.add_comm _ (Nat.dist c.p.z t.p.z ^ 2), ← Nat.add_assoc] at hs
    rw [Nat.add_comm _ (Nat.dist a.p.z t.p.z ^ 2), ← Nat.add_assoc] at hi
    obtain ⟨h,fz,fx,fy⟩ := far_axis hk hrk e hi hs
    refine ⟨h,?_⟩
    rw [opposite, ← ex, ← ey, ← fz, ← finish fx, ← finish fy]

theorem big_child {a c : Ball} {l : List Ball} (hc : child a c) (he : c.r = a.r-1)
    (hl : ∀ t ∈ l, child a t) (hs : (c::l).Pairwise sep) : score l ≤ 1 := by
  obtain ⟨ht,hp⟩ := List.pairwise_cons.mp hs
  have h (t : Ball) (hm : t ∈ l) := sibling hc he (hl t hm) (ht t hm)
  match l with
  | [] => decide
  | [t] => simp [score,(h t (by simp)).1,value]
  | s::t::_ =>
    have bad := (List.pairwise_cons.mp hp).1 t (by simp)
    obtain ⟨es,ps⟩ := h s (by simp)
    obtain ⟨et,pt⟩ := h t (by simp)
    simp [sep,es,et,ps,pt,dist2] at bad

end Ritangle2021.Proof
