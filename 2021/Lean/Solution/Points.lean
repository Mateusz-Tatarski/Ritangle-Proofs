import Solution.Field

/-! # Why the point weights bound every packing

The footprint uses only strictly interior points. Tangency therefore causes
no double counting. All geometry here is over the natural numbers.
-/
namespace Ritangle2021.Proof

theorem ix_plus (b p q : P) : ix b (plus p q) = ix b p + ix b q := by
  simp only [ix, plus]
  ring

theorem pair_lt {a b k : ℕ} (h : b < k) : a*k+b < (a+1)*k := by
  rw [Nat.succ_mul]
  omega

theorem pair_mono {a b c d k : ℕ} (h : b < k) (e : a*k+b = c*k+d) : c ≤ a := by
  have := pair_lt (a := a) h
  by_contra! hh
  have := Nat.mul_le_mul_right k (show a + 1 ≤ c from hh)
  omega

theorem ix_lt {b p : P} (h : p ∈ grid b) : ix b p < size b := by
  obtain ⟨hx,hy,hz⟩ := mem_grid.mp h
  exact (pair_lt hz).trans_le (Nat.mul_le_mul_right b.z
    ((pair_lt hy).trans_le (Nat.mul_le_mul_right b.y hx)))

theorem ix_inj {b p q : P} (hp : p ∈ grid b) (hq : q ∈ grid b)
    (h : ix b p = ix b q) : p = q := by
  obtain ⟨_,hpy,hpz⟩ := mem_grid.mp hp
  obtain ⟨_,hqy,hqz⟩ := mem_grid.mp hq
  unfold ix at h
  have he := le_antisymm (pair_mono hqz h.symm) (pair_mono hpz h)
  have hx := le_antisymm (pair_mono hqy he.symm) (pair_mono hpy he)
  rw [hx] at he h
  rw [he] at h
  have hy : p.y = q.y := by omega
  have hz : p.z = q.z := by omega
  cases p; cases q
  simp_all

theorem axis_ineq (a b r s : ℕ) :
    r*s*(a+b)^2 ≤ (r+s)*(s*a^2+r*b^2) := by
  have : 2*(s*a)*(r*b) ≤ (s*a)^2 + (r*b)^2 := by
    rcases le_total (s*a) (r*b) with h|h
    · nlinarith [Nat.mul_le_mul_right (r*b - s*a) h, Nat.sub_add_cancel h]
    · nlinarith [Nat.mul_le_mul_right (s*a - r*b) h, Nat.sub_add_cancel h]
  nlinarith

def twice (p : P) : P := ⟨2*p.x,2*p.y,2*p.z⟩
def mid (p : P) : P := ⟨2*p.x+1,2*p.y+1,2*p.z+1⟩
def hits (a : Ball) (p : P) := dist2 (twice a.p) (mid p) < (2*a.r)^2

theorem axis_tri (x y z r s : ℕ) :
    r*s*Nat.dist (2*x) (2*y)^2 ≤
    (r+s)*(s*Nat.dist (2*x) z ^ 2 + r*Nat.dist (2*y) z ^ 2) := by
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)) (axis_ineq _ _ _ _)
  unfold Nat.dist
  omega

theorem no_overlap {a c : Ball} {p : P} (ha : 0 < a.r) (hc : 0 < c.r)
    (hs : sep a c) (ua : hits a p) (uc : hits c p) : False := by
  have h : a.r*c.r*(4*dist2 a.p c.p) ≤
      (a.r+c.r)*(c.r*dist2 (twice a.p) (mid p)+a.r*dist2 (twice c.p) (mid p)) := by
    have t (x y z : ℕ) := axis_tri x y z a.r c.r
    have u := Nat.add_le_add (Nat.add_le_add
      (t a.p.x c.p.x (mid p).x) (t a.p.y c.p.y (mid p).y)) (t a.p.z c.p.z (mid p).z)
    simp only [Nat.dist_mul_left] at u
    unfold dist2 twice
    simp only
    linarith only [u]
  unfold hits at ua uc
  unfold sep at hs
  have lt := Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add
    (Nat.mul_lt_mul_of_pos_left ua hc) (Nat.mul_lt_mul_of_pos_left uc ha))
    (Nat.add_pos_left ha c.r)
  have lb := Nat.mul_le_mul_left (a.r*c.r) (Nat.mul_le_mul_left 4 hs)
  linarith only [h, lt, lb]

theorem is_origin {b : P} {a : Ball} (h : fit b a) :
    ∃ p ∈ origins b a.r, a = atOrigin p a.r := by
  refine ⟨⟨a.p.x-a.r,a.p.y-a.r,a.p.z-a.r⟩, ?_, ?_⟩
  · simp only [origins, mem_grid]
    unfold fit at h
    omega
  · rcases a with ⟨⟨x,y,z⟩,r⟩
    simp only [fit] at h
    simp [atOrigin, plus, diag, Nat.sub_add_cancel h.2.1, Nat.sub_add_cancel h.2.2.2.1,
      Nat.sub_add_cancel h.2.2.2.2.2.1]

theorem offset_grid {b p q : P} {r : ℕ} (hp : p ∈ origins b r)
    (hq : q ∈ mask r) : plus p q ∈ grid b := by
  simp only [origins, mask, List.mem_filter, mem_grid, diag, plus] at *
  omega

theorem offset_hits {p q : P} {r : ℕ} (hq : q ∈ mask r) :
    hits (atOrigin p r) (plus p q) := by
  have h := of_decide_eq_true (List.mem_filter.mp hq).2
  unfold hits
  rw [dist2_symm]
  simp only [atOrigin, plus, diag, mid, twice, dist2, Nat.left_distrib,
    Nat.add_assoc, Nat.dist_add_add_left] at *
  exact h

def cells (b p : P) (r : ℕ) := (mask r).map fun q => ix b (plus p q)

theorem cells_nd {b p : P} {r : ℕ} (hp : p ∈ origins b r) : (cells b p r).Nodup := by
  refine List.Nodup.map_on ?_ (List.Nodup.filter _ (grid_nd _))
  intro q hq v hv e
  have he := ix_inj (offset_grid hp hq) (offset_grid hp hv) e
  cases q; cases v
  simpa [plus] using he

theorem cells_info {b p : P} {r i : ℕ} (hp : p ∈ origins b r) (h : i ∈ cells b p r) :
    ∃ q ∈ grid b, hits (atOrigin p r) q ∧ ix b q = i := by
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  exact ⟨_,offset_grid hp hq,offset_hits hq,e⟩

end Ritangle2021.Proof
