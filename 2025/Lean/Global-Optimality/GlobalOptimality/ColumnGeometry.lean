import GlobalOptimality.ColumnSwitch

/-! # Two adjacent first exterior lattice points

In an outward step the absolute horizontal coordinate increases.
The two ordinates coincide or differ by one. Their radial difference
improves the upper bound on the projected distance.
-/

namespace GlobalOptimality.Columns
open Real
noncomputable section

set_option maxHeartbeats 600000

structure Edge (R X : ℝ) (x y : ℂ) : Prop where
  left : -0.5 ≤ X
  right : X ≤ 0.68*R
  high : R ≤ ‖x‖ ∧ R ≤ ‖y‖
  low : ‖x‖ ≤ R+1 ∧ ‖y‖ ≤ R+1
  coord : ∃ Y Z : ℝ, 0.73*R ≤ Y ∧ 0.73*R ≤ Z ∧
    ‖x‖^2 = X^2+Y^2 ∧ ‖y‖^2 = (X+1)^2+Z^2 ∧
    X^2+(Y-1)^2 ≤ R^2 ∧ (X+1)^2+(Z-1)^2 ≤ R^2 ∧
    dist x y^2 = 1+(Y-Z)^2 ∧ (Z = Y ∨ Z = Y-1)

def Shape (L u v h k D : ℝ) : Prop :=
  (h ≤ v-u ∧ k ≤ v ∧ D^2 ≤ 1-(u*L/(L+1))^2) ∨
  (h ≤ v+u^2/(2*L) ∧ k ≤ u+v^2/(2*L) ∧ D^2 ≤ 2-(((v-u)*L-1)/(L+1))^2)

private theorem projected {R L g c : ℝ} {x y : ℂ}
    (hL : 0 < L) (hR : L ≤ R) (hg : 0 ≤ g) (hc : 0 ≤ c) (hgc : c ≤ g*L)
    (h : R ≤ ‖x‖ ∧ R ≤ ‖y‖) (hh : ‖x‖ ≤ R+1 ∧ ‖y‖ ≤ R+1)
    (hd : 2*(g*R-c) ≤ ‖x‖^2-‖y‖^2) :
    dist (radialProjection R x) (radialProjection R y)^2 ≤
      dist x y^2-((g*L-c)/(L+1))^2 := by
  have hp := hL.trans_le hR
  have h₀ : 0 ≤ (g*L-c)/(L+1) := div_nonneg (sub_nonneg.mpr hgc) (by positivity)
  have h₁ : (g*L-c)/(L+1) ≤ ‖x‖-‖y‖ := by
    apply le_of_mul_le_mul_right _ (show 0 < ‖x‖+‖y‖ by linarith [h.1,h.2])
    have hmul := mul_le_mul_of_nonneg_left
      (show ‖x‖+‖y‖ ≤ 2*(R+1) by linarith [hh.1,hh.2]) h₀
    apply hmul.trans
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ L+1 by positivity),
      mul_nonneg (add_nonneg hg hc) (sub_nonneg.mpr hR)]
  let D := dist (radialProjection R x) (radialProjection R y)
  have h₂ := radial_projection_pair_identity R x y (hp.trans_le h.1) (hp.trans_le h.2)
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul h.1 h.2 hp.le (norm_nonneg x)) (sq_nonneg D)
  change (‖x‖*‖y‖)*D^2 = _ at h₂
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 2) (sq_nonneg R)
  change D^2 ≤ _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [h₂,h₃,h₄]

private theorem radial_bound {L R t H : ℝ}
    (hL : 0 < L) (hR : L ≤ R) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hh : H^2 ≤ R^2+2*R*t+1) :
    H ≤ R+t+(1-t^2)/(2*L) := by
  have hu : 0 ≤ 1-t^2 := by nlinarith
  have hp := hL.trans_le hR
  have he : 2*L*((1-t^2)/(2*L)) = 1-t^2 := by field_simp
  have hm := mul_le_mul_of_nonneg_right (show L ≤ R+t by linarith)
    (show 0 ≤ (1-t^2)/(2*L) by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hm,hh,he,sq_nonneg ((1-t^2)/(2*L))]

theorem Edge.shape {R L X : ℝ} {x y : ℂ} (h : Edge R X x y)
    (hL : 49 ≤ L) (hR : L ≤ R) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 0.68 ∧ 0.73 ≤ v ∧ u^2+v^2 = 1 ∧ u*R = max 0 X ∧
      Shape L u v (‖x‖-R) (‖y‖-R) (dist (radialProjection R x) (radialProjection R y)) := by
  obtain ⟨Y,Z,hY,hZ,hx,hy,hd,hd',hsq,hs⟩ := h.coord
  have hp : 0 < R := by linarith
  have hl : 0 < L := by linarith
  let u := max 0 X/R
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u ≤ 0.68 := (div_le_iff₀ hp).mpr (max_le (by positivity) h.right)
  have huR : u*R = max 0 X := div_mul_cancel₀ _ hp.ne'
  have hX : X ≤ u*R := by rw [huR]; exact le_max_right _ _
  have hX₀ : u*R ≤ X+0.5 := by rw [huR]; exact max_le (by linarith [h.left]) (by linarith)
  let v := √(1-u^2)
  have hv : 0 ≤ v := sqrt_nonneg _
  have ht : u^2+v^2 = 1 := by
    dsimp [v]
    rw [sq_sqrt (by nlinarith only [hu,hu'])]
    ring
  have hv' : 0.73 ≤ v := by nlinarith only [hv,hu,hu',ht]
  have hv₁ : v ≤ 1 := by nlinarith only [ht,hv,sq_nonneg u]
  have hXY : (u*R)^2+(v*R)^2 = R^2 := by
    rw [mul_pow,mul_pow,← add_mul,ht,one_mul]
  have hX₂ : (u*R)^2 ≤ X^2 := by
    rw [huR]
    rcases le_total 0 X with h|h
    · rw [max_eq_right h]
    · rw [max_eq_left h]; nlinarith only [sq_nonneg X]
  refine ⟨u,v,hu,hu',hv',ht,huR,?_⟩
  rcases hs with hZ'|hZ' <;> subst Z
  · left
    have hX₁ : (u*R)^2+2*u*R+1 ≤ (X+1)^2 ∨ X < 0 := by
      rcases lt_or_ge X 0 with hne | hne
      · exact Or.inr hne
      · left
        have hm : u*R = X := by rw [huR,max_eq_right hne]
        linarith [congrArg (fun t : ℝ => t^2) hm]
    have h₁ : ‖y‖ ≤ R+v := by
      rcases hX₁ with h₁|h₁
      · have h₃ : Y-1 ≤ v*R-u := by
          apply le_of_sq_le_sq _ (by nlinarith only [hv',hR,hL,hu',mul_le_mul_of_nonneg_right hv' hp.le])
          linarith only [hd',h₁,hXY,mul_nonneg (mul_nonneg hu hp.le) (sub_nonneg.mpr hv₁),
            sq_nonneg u]
        apply le_of_sq_le_sq _ (by positivity)
        linarith only [hy,hd',h₃,ht,show u^2 ≤ 2*u by nlinarith only [hu,hu']]
      · have hz : u = 0 := by
          rw [max_eq_left h₁.le] at huR
          exact (mul_eq_zero.mp huR).resolve_right hp.ne'
        have hv₀ : v = 1 := by rw [hz] at ht; nlinarith only [hv,ht]
        linarith [h.low.2]
    have h₂ : ‖x‖ ≤ R+v-u := by
      rcases le_total 0 X with h₁|h₁
      · have h₃ : Y-1 ≤ v*R := by
          apply le_of_sq_le_sq _ (by positivity)
          linarith only [hd,hX₂,hXY]
        apply le_of_sq_le_sq _ (by linarith)
        have hxu : u*R = X := by rw [huR,max_eq_right h₁]
        linarith only [hx,hd',h₃,hxu,sq_nonneg (v-u)]
      · have hz : u = 0 := by
          rw [max_eq_left h₁] at huR
          exact (mul_eq_zero.mp huR).resolve_right hp.ne'
        have hv₀ : v = 1 := by rw [hz] at ht; nlinarith only [hv,ht]
        linarith [h.low.1]
    refine ⟨by linarith,by linarith,?_⟩
    have h₄ := projected (x := y) (y := x) hl hR hu (le_refl (0:ℝ)) (by positivity)
      h.high.symm h.low.symm (by linarith)
    rw [dist_comm, dist_comm y x,hsq] at h₄
    rw [sub_zero] at h₄
    linarith only [h₄]
  · right
    have h₁ : Y-1 ≤ v*R := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hd,hX₂,hXY]
    have h₂ : v*R-1 ≤ Y-1 := by
      have h₃ : R^2 ≤ (X+1)^2+(Y-1)^2 := (pow_le_pow_left₀ hp.le h.high.2 2).trans_eq hy
      by_contra! hbad
      have h₄ := pow_le_pow_left₀ (show 0 ≤ Y-1 by linarith) hbad.le 2
      have h₅ := pow_le_pow_left₀ (show 0 ≤ X+1 by linarith [h.left])
        (show X+1 ≤ u*R+1 by linarith) 2
      linarith only [h₃,h₄,h₅,hXY,
        mul_le_mul_of_nonneg_right (show 0.05 ≤ v-u by linarith) hp.le,hL,hR]
    have h₃ := radial_bound (H := ‖x‖) hl hR hv hv₁ (by linarith only [hx,hd,h₁])
    have h₄ := radial_bound (H := ‖y‖) hl hR hu (by linarith) (by linarith only [hy,hd,hX])
    rw [show 1-v^2 = u^2 by linarith] at h₃
    rw [show 1-u^2 = v^2 by linarith] at h₄
    refine ⟨by linarith,by linarith,?_⟩
    have h₅ := projected hl hR (show 0 ≤ v-u by linarith) (show (0:ℝ) ≤ 1 by norm_num)
      (by nlinarith only [hL,hv',hu']) h.high h.low (by linarith only [hx,hy,hX,h₂])
    rw [hsq] at h₅
    linarith only [h₅]

end
end GlobalOptimality.Columns
