import GlobalOptimality.ColumnTiles

/-! # First exterior sites on intervals of columns -/

namespace GlobalOptimality.Columns
open Real Finset
open scoped Classical
noncomputable section

abbrev Direction := Bool × Bool × Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

def frame (v : Direction) (z : ℂ) : ℂ :=
  if v.1 then point (sign v.2.1*z.im) (sign v.2.2*z.re)
  else point (sign v.2.1*z.re) (sign v.2.2*z.im)

theorem frame_sub (v : Direction) (z w : ℂ) : frame v (z-w) = frame v z - frame v w := by
  rcases v with ⟨a,b,c⟩
  cases a <;> apply Complex.ext <;> simp [frame,point] <;> ring

theorem frame_dist (v : Direction) (z w : ℂ) : dist (frame v z) (frame v w) = dist z w := by
  apply le_antisymm <;> apply le_of_sq_le_sq _ dist_nonneg
  all_goals
    rw [dist_sq_coordinates,dist_sq_coordinates]
    rcases v with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> simp [frame,sign,point] <;> linarith

theorem frame_norm (v : Direction) (z : ℂ) : ‖frame v z‖ = ‖z‖ := by
  have h := frame_dist v z 0
  have h₀ : frame v 0 = 0 := by
    rcases v with ⟨a,b,c⟩
    cases a <;> apply Complex.ext <;> simp [frame,point]
  rw [h₀,dist_zero_right,dist_zero_right] at h
  exact h

theorem grid_frame (v : Direction) (X Y : ℤ) :
    ∃ a b : ℤ, frame v (grid a b) = grid X Y := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c
  · exact ⟨-X,-Y,by apply Complex.ext <;> simp [frame,sign,grid,point]⟩
  · exact ⟨-X,Y,by apply Complex.ext <;> simp [frame,sign,grid,point]⟩
  · exact ⟨X,-Y,by apply Complex.ext <;> simp [frame,sign,grid,point]⟩
  · exact ⟨X,Y,by apply Complex.ext <;> simp [frame,sign,grid,point]⟩
  · exact ⟨-Y,-X,by apply Complex.ext <;> simp [frame,sign,grid,point]⟩
  · exact ⟨Y,-X,by apply Complex.ext <;> simp [frame,sign,grid,point]⟩
  · exact ⟨-Y,X,by apply Complex.ext <;> simp [frame,sign,grid,point]⟩
  · exact ⟨Y,X,by apply Complex.ext <;> simp [frame,sign,grid,point]⟩


def dirs (oct : Bool) : Finset Direction := univ.filter fun v => oct = true ∨ v.2.1 = true

theorem card_dirs (oct : Bool) : (dirs oct).card = if oct then 8 else 4 := by
  cases oct <;> decide +kernel

def cone (oct : Bool) (z : ℂ) : Prop :=
  (oct = true → 0 < z.re) ∧ z.re < z.im ∧ -z.re < z.im

set_option maxHeartbeats 800000 in
theorem exclusive {oct : Bool} {v w : Direction} {z : ℂ}
    (hv : v ∈ dirs oct) (hw : w ∈ dirs oct)
    (h : cone oct (frame v z)) (h' : cone oct (frame w z)) : v = w := by
  rcases v with ⟨a,b,c⟩
  rcases w with ⟨d,e,f⟩
  cases oct
  · simp [dirs] at hv hw
    subst b e
    cases a <;> cases c <;> cases d <;> cases f <;>
      simp [cone,frame,sign,point] at h h' ⊢ <;> linarith
  · cases a <;> cases d <;> cases b <;> cases e <;> cases c <;> cases f <;>
      simp [cone,frame,sign,point] at h h' ⊢ <;> linarith

def part {α : Type} (oct : Bool) (p : α → ℂ) (M : Finset α) (v : Direction) : Finset α :=
  M.filter (fun e => cone oct (frame v (p e)))

theorem part_sum {α : Type} (oct : Bool) (p : α → ℂ) (M : Finset α) :
    ∑ v ∈ dirs oct, ((part oct p M v).card:ℝ) ≤ M.card := by
  have hm : (dirs oct).biUnion (part oct p M) ⊆ M := by
    intro e he
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp he
    exact (mem_filter.mp hv).1
  have hpair : (↑(dirs oct) : Set Direction).PairwiseDisjoint (part oct p M) := by
    intro v hv w hw hne
    rw [Function.onFun,disjoint_left]
    intro e he he'
    exact hne (exclusive hv hw (mem_filter.mp he).2 (mem_filter.mp he').2)
  have hc := card_le_card hm
  rw [card_biUnion hpair] at hc
  exact_mod_cast hc

/-- The ordinate is chosen just above the circle, including when
the lower site is on the circular boundary. -/
structure Strip (R lo hi : ℝ) (c : ℂ) (n : ℕ) where
  site : ℕ → ℂ
  lattice : ∀ i, ∃ a b : ℤ, site i = grid a b - c
  width : (hi-lo)*R-1 ≤ n
  horizontal : ∀ i j, (site j).re - (site i).re = (j:ℝ)-i
  left : ∀ i < n, lo*R ≤ (site i).re
  right : ∀ i < n, (site i).re ≤ hi*R
  tall : ∀ i < n, 0.733*R ≤ (site i).im
  exterior : ∀ i < n, R < ‖site i‖
  bottom : ∀ i < n, (site i).re^2+((site i).im-1)^2 ≤ R^2
  height : ∀ i < n, ‖site i‖ ≤ R+1
  delta : ∀ i j, ∃ k : ℤ, (site j).im - (site i).im = k

set_option maxHeartbeats 500000 in
theorem strip_exists {R lo hi : ℝ} (hR : 49 ≤ R) (hl : -0.68 ≤ lo) (hr : hi ≤ 0.68)
    (h : lo ≤ hi) (c : ℂ) : ∃ n, Nonempty (Strip R lo hi c n) := by
  let a := ⌈c.re+lo*R⌉
  let x (i : ℕ) := (a:ℝ)+i-c.re
  let H (i : ℕ) := Real.sqrt (R^2 - (x i)^2)
  let Y (i : ℕ) := ⌊c.im+H i⌋+1
  let y (i : ℕ) := (Y i:ℝ)-c.im
  let z (i : ℕ) := grid (a+i) (Y i)-c
  let n := ⌊(hi-lo)*R⌋₊
  have hp : 0 < R := by linarith
  have hn : (n:ℝ) ≤ (hi-lo)*R := Nat.floor_le (mul_nonneg (sub_nonneg.mpr h) hp.le)
  have hn' : (hi-lo)*R-1 ≤ (n:ℝ) := by
    dsimp [n]
    linarith [Nat.lt_floor_add_one ((hi-lo)*R)]
  have hx (i : ℕ) : lo*R ≤ x i := by
    dsimp [x,a]
    linarith [Int.le_ceil (c.re+lo*R),Nat.cast_nonneg (α:=ℝ) i]
  have hx' (i : ℕ) (hi' : i < n) : x i ≤ hi*R := by
    have hi'' : (i:ℝ)+1 ≤ n := by exact_mod_cast hi'
    dsimp [x,a]
    linarith [Int.ceil_lt_add_one (c.re+lo*R)]
  have hxu (i : ℕ) (hi' : i < n) : (x i)^2 ≤ (0.68*R)^2 := by
    rw [← sq_abs (x i)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact abs_le.mpr ⟨by linarith [hx i,mul_le_mul_of_nonneg_right hl hp.le],
      (hx' _ hi').trans (mul_le_mul_of_nonneg_right hr hp.le)⟩
  have hH (i : ℕ) (hi : i < n) : (H i)^2 = R^2-(x i)^2 :=
    Real.sq_sqrt (by linarith only [hxu i hi,sq_nonneg R])
  have hH' (i : ℕ) (hi : i < n) : 0.733*R ≤ H i := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    linarith only [hH i hi,hxu i hi,sq_nonneg R]
  have hy (i : ℕ) : H i < y i := by
    dsimp [y,Y]
    push_cast
    linarith [Int.lt_floor_add_one (c.im+H i)]
  have hy' (i : ℕ) : y i ≤ H i+1 := by
    dsimp [y,Y]
    push_cast
    linarith [Int.floor_le (c.im+H i)]
  have hz (i : ℕ) : (z i).re = x i := by simp [z,x,grid,point]
  have hz' (i : ℕ) : (z i).im = y i := by simp [z,y,grid,point]
  have hs (i : ℕ) : ‖z i‖^2 = (x i)^2+(y i)^2 := by
    rw [← dist_zero_right,dist_sq_coordinates,hz,hz']
    simp
  have he (i : ℕ) (hi : i < n) : R < ‖z i‖ := by
    by_contra! h
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) h 2
    have h₂ := pow_lt_pow_left₀ (hy i) (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    linarith [hs i,hH i hi]
  have ht (i : ℕ) (hi : i < n) : ‖z i‖ ≤ R+1 := by
    apply le_of_sq_le_sq _ (by linarith)
    have h₁ := pow_le_pow_left₀ (by linarith [hy i,hH' i hi] : 0 ≤ y i) (hy' i) 2
    have h₂ : H i ≤ R := by
      apply le_of_sq_le_sq _ (by linarith)
      linarith [hH i hi,sq_nonneg (x i)]
    linarith [hs i,hH i hi]
  refine ⟨n,⟨⟨z,fun i => ⟨a+i,Y i,rfl⟩,hn',?_,?_,?_,?_,he,?_,ht,?_⟩⟩⟩
  · intro i j; rw [hz,hz]; dsimp [x]; ring
  · intro i _; rw [hz]; exact hx i
  · intro i hi; rw [hz]; exact hx' i hi
  · intro i hi; rw [hz']; exact (hH' i hi).trans (hy i).le
  · intro i hi
    rw [hz,hz']
    have h₁ := pow_le_pow_left₀ (show 0 ≤ y i-1 by linarith [hy i,hH' i hi])
      (show y i-1 ≤ H i by linarith [hy' i]) 2
    linarith [hH i hi]
  · intro i j
    refine ⟨Y j-Y i,?_⟩
    rw [hz',hz']; dsimp [y]; push_cast; ring

variable {R lo hi : ℝ} {c : ℂ} {n : ℕ} (S : Strip R lo hi c n)

theorem Strip.edge {i j : ℕ} {X : ℝ} (hR : 49 ≤ R)
    (hi : i < n) (hj : j < n) (hl : -0.5 ≤ X) (hr : X ≤ 0.68*R)
    (hx : (S.site i).re^2 = X^2) (hy : (S.site j).re^2 = (X+1)^2)
    (hd : ((S.site i).re-(S.site j).re)^2 = 1) : Edge R X (S.site i) (S.site j) := by
  let Y := (S.site i).im
  let Z := (S.site j).im
  have hY : 0.73*R ≤ Y := by dsimp [Y]; linarith [S.tall _ hi]
  have hZ : 0.73*R ≤ Z := by dsimp [Z]; linarith [S.tall _ hj]
  have hu := S.bottom i hi
  have hv := S.bottom j hj
  rw [hx] at hu
  rw [hy] at hv
  change X^2+(Y-1)^2 ≤ R^2 at hu
  change (X+1)^2+(Z-1)^2 ≤ R^2 at hv
  have h₁ : ‖S.site i‖^2 = X^2+Y^2 := by
    rw [← dist_zero_right,dist_sq_coordinates]
    simp [Y,hx]
  have h₂ : ‖S.site j‖^2 = (X+1)^2+Z^2 := by
    rw [← dist_zero_right,dist_sq_coordinates]
    simp [Z,hy]
  refine ⟨hl,hr,⟨(S.exterior i hi).le,(S.exterior j hj).le⟩,⟨S.height i hi,S.height j hj⟩,
    Y,Z,hY,hZ,h₁,h₂,hu,hv,by rw [dist_sq_coordinates,hd],?_⟩
  obtain ⟨k,hk⟩ := S.delta i j
  change Z-Y = k at hk
  have hk₁ : k < 1 := by
    by_contra! h
    have hh : (1:ℝ) ≤ k := by exact_mod_cast h
    linarith only [hu,hv,h₁,hl,
      pow_le_pow_left₀ (show 0 ≤ Y by linarith) (show Y ≤ Z-1 by linarith) 2,
      pow_lt_pow_left₀ (S.exterior i hi) (by linarith) (by decide : 2 ≠ 0)]
  have hk₂ : -2 < k := by
    by_contra! h
    have hh : (k:ℝ) ≤ -2 := by exact_mod_cast h
    linarith only [hu,h₂,hr,hZ,hR,
      pow_le_pow_left₀ (show 0 ≤ Z+1 by linarith) (show Z+1 ≤ Y-1 by linarith) 2,
      pow_lt_pow_left₀ (S.exterior j hj) (by linarith) (by decide : 2 ≠ 0)]
  rcases (show k = 0 ∨ k = -1 by omega) with h|h
  · rw [h] at hk; norm_num at hk; left; linarith
  · rw [h] at hk; norm_num at hk; right; linarith

theorem Strip.advance {i : ℕ} :
    (S.site (i+1)).re = (S.site i).re+1 := by
  have h := S.horizontal i (i+1)
  push_cast at h
  linarith

theorem Strip.forward {i : ℕ} (hR : 49 ≤ R) (hr : hi ≤ 0.68)
    (h : i+1 < n) (hl : -0.5 ≤ (S.site i).re) :
    Edge R (S.site i).re (S.site i) (S.site (i+1)) := by
  have hhi := (S.right i (by omega)).trans (mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ R))
  apply S.edge hR (by omega) h hl hhi rfl
  · rw [S.advance]
  · rw [S.advance]; ring

theorem Strip.backward {i : ℕ} (hR : 49 ≤ R) (hl : -0.68 ≤ lo)
    (h : i+1 < n) (hr : (S.site i).re ≤ -0.5) :
    Edge R (-(S.site (i+1)).re) (S.site (i+1)) (S.site i) := by
  have h₁ := @Strip.advance _ _ _ _ _ S i
  have h₂ := (mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ R)).trans (S.left _ h)
  refine S.edge hR h (by omega) (by linarith) (by linarith) ?_ ?_ ?_
  · ring
  · rw [h₁]; ring
  · rw [h₁]; ring

theorem Strip.span (i j : ℕ) : (j:ℝ)-i ≤ dist (S.site i) (S.site j) := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_sq_coordinates,← S.horizontal i j]
  linarith only [sq_nonneg ((S.site i).im-(S.site j).im)]

end
end GlobalOptimality.Columns
