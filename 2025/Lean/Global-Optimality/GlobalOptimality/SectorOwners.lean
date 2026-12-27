import GlobalOptimality.OwnerDensity
import GlobalOptimality.InitialArea
import GlobalOptimality.StripClearance
import GlobalOptimality.StraightRows

/-! # Eight disjoint sectors of a large disc

Each strip of six consecutive columns has a small owner. An owner
can cover sites in at most two columns. The sectors are separated
by their signs and by the larger of the two coordinates.
-/

namespace GlobalOptimality
namespace SectorOwners

open Finset StraightRows
open scoped Classical
noncomputable section

variable {A : Arrangement}

/-- Remove a prefix ending after the last possible occurrence of
one small owner, then apply the same estimate to the tail. -/
private theorem count {α : Type} (small : α → Prop)
    (n : ℕ) (f : ℕ → α) (M : Finset α)
    (hmem : ∀ i < n, small (f i) → f i ∈ M)
    (hspan : ∀ i j, i < n → j < n → small (f i) → f i = f j → j ≤ i+1)
    (hrun : ∀ i, i+5 < n → ∃ j ≤ 5, small (f (i+j))) :
    n ≤ 7*M.card+5 := by
  induction n using Nat.strong_induction_on generalizing f M with
  | ind n ih =>
    by_cases h : n ≤ 5
    · omega
    obtain ⟨j,hj,hs⟩ := hrun 0 (by omega)
    rw [zero_add] at hs
    have hm := hmem j (by omega) hs
    let k := n-(j+2)
    let g (i : ℕ) := f (i+(j+2))
    have h₁ : k < n := by dsimp [k]; omega
    have h₂ : k ≤ 7*(M.erase (f j)).card + 5 := by
      apply ih k h₁ g (M.erase (f j))
      · intro i hi hsmall
        have h₃ : i+(j+2) < n := by dsimp [k] at hi; omega
        refine mem_erase.mpr ⟨?_, hmem _ h₃ hsmall⟩
        intro he
        have h₄ := hspan j (i+(j+2)) (by omega) h₃ hs he.symm
        omega
      · intro i l hi hl hsmall he
        have h₃ := hspan (i+(j+2)) (l+(j+2)) (by dsimp [k] at hi; omega)
          (by dsimp [k] at hl; omega) hsmall he
        omega
      · intro i hi
        obtain ⟨l,hl,hsmall⟩ := hrun (i+(j+2)) (by dsimp [k] at hi; omega)
        exact ⟨l,hl,by dsimp [g]; rw [show i+l+(j+2) = i+(j+2)+l by omega]; exact hsmall⟩
    rw [card_erase_of_mem hm] at h₂
    have h₃ := card_pos.mpr ⟨_,hm⟩
    dsimp [k] at h₂
    omega

abbrev Direction := Bool × Bool × Bool

private def sign (b : Bool) : ℝ := if b then 1 else -1

private def frame (v : Direction) (z : ℂ) : ℂ :=
  if v.1 then point (sign v.2.1*z.im) (sign v.2.2*z.re)
  else point (sign v.2.1*z.re) (sign v.2.2*z.im)

private theorem frame_sub (v : Direction) (z w : ℂ) : frame v (z-w) = frame v z - frame v w := by
  rcases v with ⟨a,b,c⟩
  cases a <;> apply Complex.ext <;> simp [frame,point] <;> ring

private theorem frame_dist (v : Direction) (z w : ℂ) : dist (frame v z) (frame v w) = dist z w := by
  apply le_antisymm <;> apply le_of_sq_le_sq _ dist_nonneg
  all_goals
    rw [dist_sq_coordinates,dist_sq_coordinates]
    rcases v with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> simp [frame,sign,point] <;> linarith

private theorem frame_norm (v : Direction) (z : ℂ) : ‖frame v z‖ = ‖z‖ := by
  have h := frame_dist v z 0
  have h₀ : frame v 0 = 0 := by
    rcases v with ⟨a,b,c⟩
    cases a <;> apply Complex.ext <;> simp [frame,point]
  rw [h₀,dist_zero_right,dist_zero_right] at h
  exact h

private theorem grid_frame (v : Direction) (X Y : ℤ) :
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

private theorem distinct_sector {z : ℂ} {v w : Direction}
    (h₁ : 0 < (frame v z).re) (h₂ : (frame v z).re < (frame v z).im)
    (h₃ : 0 < (frame w z).re) (h₄ : (frame w z).re < (frame w z).im) : v = w := by
  rcases v with ⟨a,b,c⟩
  rcases w with ⟨d,e,f⟩
  cases a <;> cases d <;> cases b <;> cases e <;> cases c <;> cases f <;>
    simp [frame,sign,point] at h₁ h₂ h₃ h₄ ⊢ <;> linarith


private structure Columns (R : ℝ) (n : ℕ) where
  site : ℕ → ℂ
  horizontal : ∀ i j, (site j).re - (site i).re = (j:ℝ)-i
  left : ∀ i < n, 2 ≤ (site i).re
  right : ∀ i < n, (site i).re ≤ 0.55*R
  tall : ∀ i < n, 0.835*R ≤ (site i).im
  exterior : ∀ i < n, R < ‖site i‖
  height : ∀ i < n, ‖site i‖ ≤ R+1
  step : ∀ i, i+1 < n → (site (i+1)).im = (site i).im ∨
    (site (i+1)).im = (site i).im-1

private theorem make_columns (R : ℝ) (hR : 150 < R) (c : ℂ) :
    ∃ n : ℕ, ∃ r : Columns R n, 0.55*R-3 ≤ n ∧
      ∀ i, ∃ a b : ℤ, r.site i = grid a b - c := by
  let a := ⌈c.re+2⌉
  let x (i : ℕ) := (a:ℝ)+i-c.re
  let H (i : ℕ) := Real.sqrt (R^2 - (x i)^2)
  let Y (i : ℕ) := ⌊c.im+H i⌋+1
  let y (i : ℕ) := (Y i:ℝ)-c.im
  let z (i : ℕ) := grid (a+i) (Y i)-c
  let n := ⌊0.55*R-3⌋₊+1
  have h₀ : 0 ≤ 0.55*R-3 := by linarith
  have hn : (n:ℝ) ≤ 0.55*R-3+1 := by
    dsimp [n]
    push_cast
    linarith [Nat.floor_le h₀]
  have hn' : 0.55*R-3 ≤ (n:ℝ) := by
    dsimp [n]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hx (i : ℕ) : 2 ≤ x i := by
    dsimp [x,a]
    linarith [Int.le_ceil (c.re+2),Nat.cast_nonneg (α:=ℝ) i]
  have hx' (i : ℕ) (hi : i < n) : x i ≤ 0.55*R := by
    have hi' : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    dsimp [x,a]
    linarith [Int.ceil_lt_add_one (c.re+2)]
  have hH (i : ℕ) (hi : i < n) : (H i)^2 = R^2-(x i)^2 :=
    Real.sq_sqrt (by nlinarith [hx i,hx' i hi])
  have hH' (i : ℕ) (hi : i < n) : 0.835*R ≤ H i := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    nlinarith [hH i hi, pow_le_pow_left₀ (by linarith [hx i] : 0 ≤ x i) (hx' i hi) 2]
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
      nlinarith [hH i hi]
    linarith [hs i,hH i hi]
  have hstep (i : ℕ) (hi : i+1 < n) : (z (i+1)).im = (z i).im ∨ (z (i+1)).im = (z i).im-1 := by
    have hx₁ : x (i+1) = x i+1 := by dsimp [x]; push_cast; ring
    have hA : H (i+1) ≤ H i := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      linarith [hH i (by omega),hH (i+1) hi,hx i, congrArg (fun t : ℝ => t^2) hx₁]
    have hB : H i ≤ H (i+1)+1 := by
      apply le_of_sq_le_sq _ (by linarith [hH' (i+1) hi])
      linarith [hH i (by omega),hH (i+1) hi,hx' i (by omega),hH' (i+1) hi,
        congrArg (fun t : ℝ => t^2) hx₁]
    have h₁ : (Y (i+1):ℝ) < (Y i:ℝ)+1 := by
      have h := hy i
      have h' := hy' (i+1)
      dsimp [y] at h h'
      linarith
    have h₂ : (Y i:ℝ) < (Y (i+1):ℝ)+2 := by
      have h := hy (i+1)
      have h' := hy' i
      dsimp [y] at h h'
      linarith
    have h₃ : Y (i+1) < Y i+1 := by exact_mod_cast h₁
    have h₄ : Y i < Y (i+1)+2 := by exact_mod_cast h₂
    rw [hz',hz']
    rcases (show Y (i+1) = Y i ∨ Y (i+1) = Y i - 1 by omega) with h | h
    · exact Or.inl (by dsimp [y]; rw [h])
    · exact Or.inr (by dsimp [y]; rw [h]; push_cast; ring)
  refine ⟨n,⟨z,?_,?_,?_,?_,he,ht,hstep⟩,hn',fun i => ⟨a+i,Y i,rfl⟩⟩
  · intro i j; rw [hz,hz]; dsimp [x]; ring
  · intro i _; rw [hz]; exact hx i
  · intro i hi; rw [hz]; exact hx' i hi
  · intro i hi; rw [hz']; exact (hH' i hi).trans (hy i).le


private theorem Columns.down {R : ℝ} {n : ℕ} (r : Columns R n) (hR : 150 < R)
    (i : ℕ) (hi : i+1 < n) (h : (r.site (i+1)).im = (r.site i).im-1) :
    ‖r.site (i+1)‖ ≤ R+0.73 := by
  have h₁ := r.horizontal i (i+1)
  push_cast at h₁
  have h₂ : ‖r.site i‖^2 - ‖r.site (i+1)‖^2 =
      2*((r.site i).im-(r.site i).re-1) := by
    rw [← dist_zero_right,← dist_zero_right (r.site (i+1)),dist_sq_coordinates,dist_sq_coordinates]
    simp
    rw [h,show (r.site (i+1)).re = (r.site i).re+1 by linarith]
    ring
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) (r.height i (by omega)) 2
  apply le_of_sq_le_sq _ (by linarith)
  nlinarith [r.tall i (by omega),r.right i (by omega)]

private theorem Columns.adj {R : ℝ} {n : ℕ} (r : Columns R n) (hR : 150 < R) (i : ℕ)
    (hi : i+1 < n) :
    (dist (r.site i) (r.site (i+1)) ≤ 1 ∧ ‖r.site (i+1)‖ ≤ R+1) ∨
    (dist (r.site i) (r.site (i+1)) ≤ 1.415 ∧ ‖r.site (i+1)‖ ≤ R+0.73) := by
  have h₁ := r.horizontal i (i+1)
  push_cast at h₁
  rcases r.step i hi with h | h
  · left
    refine ⟨?_, r.height _ hi⟩
    apply le_of_sq_le_sq _ (by norm_num)
    rw [dist_sq_coordinates,h]
    linarith [congrArg (fun t : ℝ => t^2) h₁]
  · right
    refine ⟨?_, r.down hR i hi h⟩
    apply le_of_sq_le_sq _ (by norm_num)
    rw [dist_sq_coordinates,h]
    linarith [congrArg (fun t : ℝ => t^2) h₁]

private theorem equal_owner {R w h E F : ℝ} {x y u v : ℂ}
    (hR : 150 < R) (hx : R < ‖x‖) (hy : R < ‖y‖)
    (hx' : ‖x‖ ≤ R+1) (hy' : ‖y‖ ≤ R+h) (hxy : dist x y ≤ w)
    (hu : R+2.915 ≤ ‖u‖) (hv : R+2.915 ≤ ‖v‖)
    (hcov : dist x u ≤ 2.915) (hcov' : dist y v ≤ 2.915)
    (hsep : 2.915+2.915 ≤ dist u v)
    (h₁ : h ≤ 1) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (he : 2*2.915-1 ≤ E^2) (hf : h*(2*2.915-h) ≤ F^2)
    (hcut : w+E+F ≤ 5.55) : False := by
  have hr : 0 < R := by linarith
  have err {x c : ℂ} {t Y : ℝ} (hx : R < ‖x‖) (hx' : ‖x‖ ≤ R+t) (ht : t ≤ 1)
      (hc : R+2.915 ≤ ‖c‖) (hcov : dist x c ≤ 2.915) (hY : 0 ≤ Y)
      (hY₂ : t*(2*2.915-t) ≤ Y^2) :
      dist (radialProjection R x) (radialProjection R c) ≤ Y := by
    have h₁ := deviation hr (by norm_num : (0:ℝ) ≤ 2.915) (sub_nonneg.mpr hc) hx.le hx'
      (show ‖c‖ = R+2.915+(‖c‖-(R+2.915)) by ring) hcov
    rw [max_eq_right (by linarith : 0 ≤ 2.915+(‖c‖-(R+2.915))-t)] at h₁
    apply le_of_sq_le_sq _ hY
    nlinarith [mul_nonneg (div_nonneg (show 0 ≤ (2.915:ℝ) by norm_num) hr.le)
      (sq_nonneg (dist (radialProjection R x) (radialProjection R c))),
      mul_nonneg (show 0 ≤ 2.915-t by linarith) (sub_nonneg.mpr hc)]
  have h₂ := err hx hx' le_rfl hu hcov hE (by linarith)
  have h₃ := err hy hy' h₁ hv hcov' hF hf
  have h₄ := radial_projection_dist_le hr hr.le hx.le hy.le
  rw [div_self hr.ne',one_mul] at h₄
  have h₅ : dist (radialProjection R u) (radialProjection R v) ≤ 5.55 := by
    linarith [dist_triangle (radialProjection R u) (radialProjection R x) (radialProjection R v),
      dist_triangle (radialProjection R x) (radialProjection R y) (radialProjection R v),
      dist_comm (radialProjection R u) (radialProjection R x)]
  have h₆ : ‖u‖ ≤ R+3.915 := by
    have h := norm_le_insert' u x
    rw [← dist_eq_norm,dist_comm] at h
    linarith
  have h₇ : ‖v‖ ≤ R+3.915 := by
    have h := norm_le_insert' v y
    rw [← dist_eq_norm,dist_comm] at h
    linarith
  have h₈ : (‖u‖-‖v‖)^2 ≤ 1 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) 2).trans_eq
      (by norm_num : (1:ℝ)^2 = 1)
  have h₉ := radial_projection_pair_identity R u v (by linarith) (by linarith)
  have h₁₀ := mul_le_mul (mul_le_mul h₆ h₇ (norm_nonneg _) (by linarith))
    (pow_le_pow_left₀ dist_nonneg h₅ 2) (sq_nonneg _) (by positivity)
  have h₁₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.915+2.915) hsep 2
  nlinarith only [h₉,h₁₀,mul_le_mul_of_nonneg_left h₈ (sq_nonneg R),
    mul_le_mul_of_nonneg_left h₁₁ (sq_nonneg R),mul_nonneg hr.le (show 0 ≤ R-150 by linarith),
    show 150 < R from hR]

private theorem same_middle {R a : ℝ} {x y u v : ℂ}
    (hR : 150 < R) (ha : 2.915 ≤ a)
    (hx : R < ‖x‖) (hy : R < ‖y‖)
    (hx' : ‖x‖ ≤ R+1) (hxy : (dist x y ≤ 1 ∧ ‖y‖ ≤ R+1) ∨
      (dist x y ≤ 1.415 ∧ ‖y‖ ≤ R+0.73))
    (hu : R+a ≤ ‖u‖) (hv : R+a ≤ ‖v‖)
    (hcov : dist x u ≤ a) (hcov' : dist y v ≤ a)
    (hsep : a+a ≤ dist u v) : False := by
  obtain ⟨p,hp,hp'⟩ := shrink_toward u x (by norm_num : (0:ℝ) ≤ 2.915)
    ha (le_refl 0) (by simpa using hcov)
  obtain ⟨q,hq,hq'⟩ := shrink_toward v y (by norm_num : (0:ℝ) ≤ 2.915)
    ha (le_refl 0) (by simpa using hcov')
  have h₁ : R+2.915 ≤ ‖p‖ := by
    have h := norm_le_insert' u p
    rw [← dist_eq_norm,dist_comm] at h
    linarith
  have h₂ : R+2.915 ≤ ‖q‖ := by
    have h := norm_le_insert' v q
    rw [← dist_eq_norm,dist_comm] at h
    linarith
  have h₃ := shrink_preserves_separation hsep hp hq
  rcases hxy with ⟨h,h'⟩ | ⟨h,h'⟩
  · exact equal_owner hR hx hy hx' h' h h₁ h₂ (by simpa using hp') (by simpa using hq')
      h₃ (by norm_num) (by norm_num : (0:ℝ) ≤ 2.198) (by norm_num : (0:ℝ) ≤ 2.198)
      (by norm_num) (by norm_num) (by norm_num)
  · exact equal_owner hR hx hy hx' h' h h₁ h₂ (by simpa using hp') (by simpa using hq')
      h₃ (by norm_num) (by norm_num : (0:ℝ) ≤ 2.198) (by norm_num : (0:ℝ) ≤ 1.93)
      (by norm_num) (by norm_num) (by norm_num)

private theorem no_long_run {R a : ℝ} {x y c : ℂ}
    (hR : 150 < R) (ha : 2.915 ≤ a) (ha' : a ≤ 3.1)
    (hx : R < ‖x‖) (hy : R < ‖y‖)
    (hx' : ‖x‖ ≤ R+1) (hy' : ‖y‖ ≤ R+1)
    (hxy : 5 ≤ dist x y) (hc : R+a ≤ ‖c‖)
    (hcov : dist x c ≤ a) (hcov' : dist y c ≤ a) : False := by
  have hr : 0 < R := by linarith
  have hu : 0 ≤ ‖c‖-(R+a) := sub_nonneg.mpr hc
  have h₁ : dist (radialProjection R x) (radialProjection R c) ≤ 2.3 := by
    have h := deviation hr (by linarith : 0 ≤ a) hu hx.le hx'
      (show ‖c‖ = R+a+(‖c‖-(R+a)) by ring) hcov
    rw [max_eq_right (by linarith : 0 ≤ a+(‖c‖-(R+a))-1)] at h
    apply le_of_sq_le_sq _ (by norm_num)
    nlinarith [mul_nonneg (div_nonneg (show 0 ≤ a by linarith) hr.le)
      (sq_nonneg (dist (radialProjection R x) (radialProjection R c))),
      mul_nonneg (show 0 ≤ a-1 by linarith) hu]
  have h₂ : dist (radialProjection R y) (radialProjection R c) ≤ 2.3 := by
    have h := deviation hr (by linarith : 0 ≤ a) hu hy.le hy'
      (show ‖c‖ = R+a+(‖c‖-(R+a)) by ring) hcov'
    rw [max_eq_right (by linarith : 0 ≤ a+(‖c‖-(R+a))-1)] at h
    apply le_of_sq_le_sq _ (by norm_num)
    nlinarith [mul_nonneg (div_nonneg (show 0 ≤ a by linarith) hr.le)
      (sq_nonneg (dist (radialProjection R y) (radialProjection R c))),
      mul_nonneg (show 0 ≤ a-1 by linarith) hu]
  have h₃ : dist (radialProjection R x) (radialProjection R y) ≤ 4.6 := by
    linarith [dist_triangle (radialProjection R x) (radialProjection R c) (radialProjection R y),
      dist_comm (radialProjection R c) (radialProjection R y)]
  have h₄ := radial_projection_pair_identity R x y (hr.trans hx) (hr.trans hy)
  have h₅ : (‖x‖-‖y‖)^2 ≤ 1 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) 2).trans_eq
      (by norm_num : (1:ℝ)^2 = 1)
  have h₆ : ‖x‖*‖y‖ ≤ (R+1)*(R+1) := mul_le_mul hx' hy' (norm_nonneg _) (by linarith)
  have h₇ := mul_le_mul h₆ (pow_le_pow_left₀ dist_nonneg h₃ 2) (sq_nonneg _) (by positivity)
  have h₈ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) hxy 2
  nlinarith only [h₄,h₇,mul_le_mul_of_nonneg_left h₈ (sq_nonneg R),
    mul_le_mul_of_nonneg_left h₅ (sq_nonneg R),mul_nonneg hr.le (show 0 ≤ R-150 by linarith), hR]


def sector (C : Classes A) (d : DiscAddress A) (v : Direction) : Finset (DiscAddress A) :=
  (C.owners d (C.R+2)).filter (fun e =>
    0 < (frame v (e.position-d.position)).re ∧
      (frame v (e.position-d.position)).re < (frame v (e.position-d.position)).im)

private theorem sector_count (C : Classes A)
    (hR : 150 < C.R) (hs : C.s < 1) (hr : 2.915 ≤ C.r) (hr' : C.r ≤ 3.1)
    (hmin : ∀ i, 0.707 ≤ A.radius i) (d : DiscAddress A) (hd : d.size = C.R)
    (v : Direction) : 0.55*C.R-8 ≤ 7*((sector C d v).card:ℝ) := by
  obtain ⟨n,r,hn,hgrid⟩ := make_columns C.R hR (frame v d.position)
  have hcover (i : ℕ) : ∃ e : DiscAddress A,
      dist (r.site i) (frame v (e.position-d.position)) ≤ e.size := by
    obtain ⟨a,b,he⟩ := hgrid i
    obtain ⟨u,w,huw⟩ := grid_frame v a b
    obtain ⟨e,hcov⟩ := A.covered_by_address u w
    refine ⟨e,?_⟩
    rw [he,← huw,frame_sub,dist_sub_right,frame_dist]
    exact hcov
  choose e hc using hcover
  let p (i : ℕ) := frame v ((e i).position-d.position)
  have hne (i : ℕ) (hi : i < n) : e i ≠ d := by
    intro he
    have h := hc i
    rw [he,sub_self,dist_eq_norm] at h
    have h₁ : frame v 0 = 0 := by
      rcases v with ⟨a,b,c⟩
      cases a <;> apply Complex.ext <;> simp [frame,point]
    rw [h₁,sub_zero,hd] at h
    exact (r.exterior i hi).not_ge h
  have hsep (i : ℕ) (hi : i < n) : C.R+(e i).size ≤ ‖p i‖ := by
    have h := DiscAddress.separation (hne i hi)
    rw [hd,dist_eq_norm] at h
    dsimp [p]
    rw [frame_norm,add_comm]
    exact h
  have hclass (i : ℕ) (hi : i < n) : (e i).size = C.s ∨ (e i).size = C.r := by
    rcases C.all (e i).index with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have he : (e i).size = C.R := h
      have h₁ := A.clearance_690 (by linarith : 75 ≤ C.R) hmin hd he (hne i hi).symm
      have h₂ := norm_le_insert' (p i) (r.site i)
      rw [← dist_eq_norm (p i) _,dist_comm] at h₂
      have h₃ : ‖p i‖ = dist d.position (e i).position := by
        dsimp [p]
        rw [frame_norm,dist_comm,dist_eq_norm]
      linarith [hc i,r.height i hi]
  have hdist (i j : ℕ) : |(j:ℝ)-i| ≤ dist (r.site i) (r.site j) := by
    apply le_of_sq_le_sq _ dist_nonneg
    rw [sq_abs,dist_sq_coordinates,← r.horizontal i j]
    nlinarith [sq_nonneg ((r.site i).im-(r.site j).im)]
  have hruns (i : ℕ) (hi : i+5 < n) : ∃ j ≤ 5, (e (i+j)).size = C.s := by
    by_contra! h
    have hs₁ (j : ℕ) (hj : j ≤ 5) : (e (i+j)).size = C.r :=
      (hclass (i+j) (by omega)).resolve_left (h j hj)
    have hsame (j : ℕ) (hj : j ≤ 5) : e i = e (i+j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        refine (ih (by omega)).trans ?_
        by_contra hne'
        have hsep' := DiscAddress.separation hne'
        have hsep₂ : C.r+C.r ≤ dist (p (i+j)) (p (i+j+1)) := by
          dsimp [p]
          rw [frame_dist,dist_sub_right]
          have h' := hs₁ j (by omega)
          have h'' := hs₁ (j+1) hj
          rw [h',h''] at hsep'
          exact hsep'
        have h₁ := hsep (i+j) (by omega)
        have h₂ := hsep (i+j+1) (by omega)
        have h₃ := hc (i+j)
        have h₄ := hc (i+j+1)
        rw [hs₁ j (by omega)] at h₁ h₃
        rw [show i+j+1 = i+(j+1) by omega,hs₁ (j+1) hj] at h₂ h₄
        exact same_middle hR hr (r.exterior _ (by omega)) (r.exterior _ (by omega))
          (r.height _ (by omega)) (r.adj hR (i+j) (by omega)) h₁ h₂ h₃ h₄ hsep₂
    have heq := hsame 5 le_rfl
    have h₀ : (e i).size = C.r := by simpa using hs₁ 0 (by omega)
    have h₁ := hsep i (by omega)
    have h₂ := hc i
    have h₃ := hc (i+5)
    rw [← heq,h₀] at h₃
    rw [h₀] at h₁ h₂
    have h₄ := hdist i (i+5)
    push_cast at h₄
    rw [add_sub_cancel_left,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 5)] at h₄
    exact no_long_run hR hr hr' (r.exterior _ (by omega)) (r.exterior _ hi)
      (r.height _ (by omega)) (r.height _ hi) h₄ h₁ h₂ h₃
  have hspan (i j : ℕ) (_hi : i < n) (_hj : j < n) (he : (e i).size = C.s)
      (heq : e i = e j) : j ≤ i+1 := by
    have h := hc j
    rw [← heq] at h
    have h₁ := dist_triangle (r.site i) (p i) (r.site j)
    rw [dist_comm (p i)] at h₁
    have h₂ : (j:ℝ)-i < 2 := by
      linarith [(abs_le.mp (hdist i j)).2,hc i]
    have h₃ : j < i+2 := by exact_mod_cast (show (j:ℝ) < (i:ℝ)+2 by linarith)
    omega
  have hmem (i : ℕ) (hi : i < n) (he : (e i).size = C.s) :
      e i ∈ sector C d v := by
    have hc' : dist (r.site i) (p i) ≤ C.s := (hc i).trans_eq he
    have h₁ : ‖p i‖ ≤ C.R+2 := by
      have h := norm_le_insert' (p i) (r.site i)
      rw [← dist_eq_norm (p i) _,dist_comm] at h
      linarith [r.height i hi]
    have h₂ : (p i).re > 0 ∧ (p i).re < (p i).im := by
      have h := pow_le_pow_left₀ dist_nonneg hc' 2
      rw [dist_sq_coordinates] at h
      have h₃ : |(r.site i).re-(p i).re| ≤ C.s := by
        apply le_of_sq_le_sq _ C.hs.le
        rw [sq_abs]
        nlinarith [sq_nonneg ((r.site i).im-(p i).im)]
      have h₄ : |(r.site i).im-(p i).im| ≤ C.s := by
        apply le_of_sq_le_sq _ C.hs.le
        rw [sq_abs]
        nlinarith [sq_nonneg ((r.site i).re-(p i).re)]
      constructor <;> linarith [r.left i hi,r.right i hi,r.tall i hi,(abs_le.mp h₃).1,
        (abs_le.mp h₃).2,(abs_le.mp h₄).2]
    refine mem_filter.mpr ⟨(C.mem_owners _ _ _).mpr ⟨he,?_⟩,h₂⟩
    dsimp [p] at h₁
    rw [frame_norm,← dist_eq_norm] at h₁
    exact h₁
  have h := count (fun f => f.size = C.s) n e (sector C d v) hmem hspan hruns
  have h₁ : (n:ℝ) ≤ 7*((sector C d v).card:ℝ)+5 := by exact_mod_cast h
  linarith


theorem all_sectors (C : Classes A)
    (hR : 150 < C.R) (hs : C.s < 1) (hr : 2.915 ≤ C.r) (hr' : C.r ≤ 3.1)
    (hmin : ∀ i, 0.707 ≤ A.radius i) (d : DiscAddress A) (hd : d.size = C.R) :
    8*(0.55*C.R-8)/7 ≤ (C.owners d (C.R+2)).card := by
  let M := univ.biUnion (sector C d)
  have hM : M ⊆ C.owners d (C.R+2) := by
    intro e he
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp he
    exact (mem_filter.mp hv).1
  have hpair : (↑(univ : Finset Direction) : Set Direction).PairwiseDisjoint (sector C d) := by
    intro u _ v _ huv
    change Disjoint (sector C d u) (sector C d v)
    rw [disjoint_left]
    intro e hu hv
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hu
    obtain ⟨_,h₃,h₄⟩ := mem_filter.mp hv
    exact huv (distinct_sector h₁ h₂ h₃ h₄)
  have h₁ : 8*(0.55*C.R-8) ≤ 7*(M.card:ℝ) := by
    dsimp [M]
    rw [card_biUnion hpair, Nat.cast_sum, mul_sum]
    have hh := sum_le_sum (s := (univ : Finset Direction))
      (fun v _ => sector_count C hR hs hr hr' hmin d hd v)
    rw [sum_const,nsmul_eq_mul,card_univ] at hh
    norm_num [Direction, Fintype.card_prod] at hh
    norm_num
    exact hh
  rw [div_le_iff₀ (by norm_num)]
  linarith [(show (M.card:ℝ) ≤ (C.owners d (C.R+2)).card by exact_mod_cast card_le_card hM)]

end
end SectorOwners

variable {A : Arrangement}

theorem Candidate.sector_owners (C : Candidate A)
    (hR : 150 < C.classes.R) (hs : C.classes.s < 1)
    (hr : C.classes.r^2 < 9.5) (hmin : 17/2 ≤ C.classes.r^2)
    (hb : 1/Real.sqrt 2 ≤ C.classes.s) (d : DiscAddress A) (hd : d.size = C.classes.R) :
    8*(0.55*C.classes.R-8)/7 ≤ (C.classes.owners d (C.classes.R+2)).card := by
  have h₁ : 2.915 ≤ C.classes.r := by nlinarith [C.classes.hs']
  have h₂ : C.classes.r ≤ 3.1 := by nlinarith [C.classes.hs']
  have h₃ : 0.707 ≤ C.classes.s := by
    refine le_trans ?_ hb
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  exact SectorOwners.all_sectors C.classes hR hs h₁ h₂
    (fun i => h₃.trans (C.classes.radius_min ⟨i,0,0⟩)) d hd

end GlobalOptimality
