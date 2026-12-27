import GlobalOptimality.CellCornerNumbers

/-! # The four possible unit squares of a small owner -/
namespace GlobalOptimality.Cells
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000

def block (z : Lattice) (u v : Bool) : Finset Lattice :=
  {along z u, above z v, diagonal z u v, z}

variable {c : ℂ} {r s : ℝ} {z y : Lattice} {u v : Bool}
    {f : Frame} {t : Plot} {j : Job} {R w : ℕ}

theorem block_mem : y ∈ block z u v ↔
    (y.1 = z.1 ∨ y.1 = offset z.1 u) ∧ (y.2 = z.2 ∨ y.2 = offset z.2 v) := by
  rcases y with ⟨a,b⟩
  rcases z with ⟨x,y⟩
  simp only [block,mem_insert,mem_singleton,along,above,diagonal,Prod.mk.injEq]
  tauto

private theorem signed_corner (x : ℤ) (u : Bool) {ε : ℝ} (h : |ε| = 1) :
    ∃ y : ℤ, (y = x ∨ y = offset x u) ∧ (y:ℝ) = midpoint x u + ε/2 := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with rfl|rfl <;> cases u
  · exact ⟨x,.inl rfl,by simp [midpoint,sign]; ring⟩
  · exact ⟨_,.inr rfl,by simp [offset,midpoint,sign]; ring⟩
  · exact ⟨_,.inr rfl,by simp [offset,midpoint,sign]; ring⟩
  exact ⟨x,.inl rfl,by simp [midpoint,sign]; ring⟩

theorem corners_sound (h : t.Fits f j.mesh) (g : Gauge j.mesh.m j.L R r)
    (hl : 707/1000 ≤ s) (hu : s ≤ 1)
    (hc : f.corners j.mesh.m j.L R z u v w = true)
    (sep : ∀ x, t.vertex x → r+s ≤ dist c (asComplex x))
    (cov : ∀ y ∈ block z u v, dist (grid y.1 y.2) c ≤ s) : False := by
  have he := squares_negative (o := squareCenter z u v) (i := middle j.mesh.m z u v)
    (a := w%16) (b := (w >>> 4)%16) (c := (w >>> 8)%16)
    h g (middle_eq g.even _ _) (middle_eq g.even _ _) hl hu hc
  apply he.not_ge
  apply four_corner_separation (c := c) (by linarith only [g.radius,Nat.cast_nonneg (α := ℝ) R])
    (by linarith only [hl]) (weights_nonneg _ _ _)
  · intro i
    fin_cases i
    · exact sep t.A (.inl rfl)
    · exact sep t.B (.inr (.inl rfl))
    exact sep t.C (.inr (.inr rfl))
  intro ε δ hε hδ
  obtain ⟨a,ha,ha'⟩ := signed_corner z.1 u hε
  obtain ⟨b,hb,hb'⟩ := signed_corner z.2 v hδ
  have heq : asComplex (squareCenter z u v) + Achievability.point (ε/2) (δ/2) = grid a b :=
    Complex.ext ha'.symm hb'.symm
  rw [heq,dist_comm]
  exact cov (a,b) (block_mem.mpr ⟨ha,hb⟩)

private theorem two_coords {x : ℤ} {a : ℝ} (h : |(x:ℝ)-a| < 1) :
    ∃ u, ∀ b : ℤ, |(b:ℝ)-a| < 1 → b = x ∨ b = offset x u := by
  rw [abs_lt] at h
  by_cases he : x ≤ a
  · refine ⟨true,fun b hb => ?_⟩
    rw [abs_lt] at hb
    have h₁ : x-1 < b := by exact_mod_cast (show (x:ℝ)-1 < b by linarith)
    have h₂ : b < x+2 := by exact_mod_cast (show (b:ℝ) < x+2 by linarith)
    simp only [offset,ite_true];omega
  refine ⟨false,fun b hb => ?_⟩
  rw [abs_lt] at hb
  have h₁ : x-2 < b := by exact_mod_cast (show (x:ℝ)-2 < b by linarith)
  have h₂ : b < x+1 := by exact_mod_cast (show (b:ℝ) < x+1 by linarith)
  simp only [offset,Bool.false_eq_true,ite_false];omega

theorem small_block (hs : s < 1) (hz : dist (grid z.1 z.2) c ≤ s) :
    ∃ u v, ∀ y : Lattice, dist (grid y.1 y.2) c ≤ s → y ∈ block z u v := by
  have pair (a : Lattice) (ha : dist (grid a.1 a.2) c ≤ s) :
      |(a.1:ℝ)-c.re| < 1 ∧ |(a.2:ℝ)-c.im| < 1 := by
    rw [dist_eq_norm] at ha
    exact ⟨(Complex.abs_re_le_norm _).trans_lt (ha.trans_lt hs),
      (Complex.abs_im_le_norm _).trans_lt (ha.trans_lt hs)⟩
  obtain ⟨u,hu⟩ := two_coords (pair z hz).1
  obtain ⟨v,hv⟩ := two_coords (pair z hz).2
  exact ⟨u,v,fun y hy => block_mem.mpr ⟨hu _ (pair y hy).1,hv _ (pair y hy).2⟩⟩

theorem separated_owners (hs : s < 1) (hz : dist (grid z.1 z.2) c ≤ s)
    (hy : dist (grid y.1 y.2) c ≤ s) (hh : separate z y = true) : False := by
  obtain ⟨u,v,h⟩ := small_block hs hz
  have he := block_mem.mp (h y hy)
  simp only [separate,decide_eq_true_eq] at hh
  unfold offset at he
  split_ifs at he <;> omega

end
end GlobalOptimality.Cells
