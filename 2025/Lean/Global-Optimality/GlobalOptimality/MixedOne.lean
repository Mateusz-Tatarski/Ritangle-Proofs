import GlobalOptimality.MixedAngles

/-! # Faces with exactly one large disc -/

namespace GlobalOptimality.Mixed
open Real
open scoped EuclideanGeometry
noncomputable section
set_option maxHeartbeats 1600000

/-- The alternatives correspond to two original middle vertices,
a single original vertex, and two free vertices. -/
def Neighbours (x y z : ℂ) (r R W w : ℝ) : Prop :=
  (R+r ≤ dist z x ∧ R+r ≤ dist z y ∧ 2*r ≤ dist x y ∧
    w ≤ r^2*W*(π-(∠ x z y))/π) ∨
  (R+r ≤ dist z x ∧ w ≤ r^2*W*(∠ z x y)/π) ∨
  (R+r ≤ dist z y ∧ w ≤ r^2*W*(∠ z y x)/π) ∨ w ≤ 0

theorem Neighbours.symm {x y z : ℂ} {r R W w : ℝ} (h : Neighbours x y z r R W w) :
    Neighbours y x z r R W w := by
  unfold Neighbours at *
  rw [dist_comm y x,EuclideanGeometry.angle_comm y z x]
  tauto

private theorem combine {r R W w z T c θ D : ℝ} (hr : 0 < r)
    (ht : w ≤ r^2*W*(T*π-z*θ)/π)
    (hb : T*W+((R/r)^2+2*c*(R/r)-z*W/π)*θ ≤ D/r^2) :
    w+(R^2+2*c*R*r)*θ ≤ D := by
  field_simp at hb ht
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [hb,ht]

private theorem ordered (a : Scale) {x y z o : ℂ} {r R s D W w c : ℝ}
    (hr : 0 < r) (hA : 7.5*r ≤ R) (hW : 3.46 ≤ W) (hW' : W ≤ a.top)
    (hc : c ≤ 1-W/4-(a.loss:ℝ)/(R/r))
    (hs : 0 ≤ s) (hs' : s ≤ a.base*r)
    (hx : dist o x = a.base*r+s) (hy : dist o y = a.base*r+s) (hz : dist o z = R+s)
    (hxy : 2*a.base*r ≤ dist x y) (hza : R+a.base*r ≤ dist z x)
    (hzb : R+a.base*r ≤ dist z y) (hord : dist z x ≤ dist z y)
    (hθ : 0 < ∠ x z y) (hθ' : ∠ x z y < π)
    (hD : D = dist z x*dist z y*sin (∠ x z y))
    (hDx : D = dist z x*dist x y*sin (∠ z x y))
    (hDy : D = dist z y*dist x y*sin (∠ z y x))
    (hw : Neighbours x y z r R W w) : w+(R^2+2*c*R*r)*(∠ x z y) ≤ D := by
  let A := R/r
  let α := dist z x/r
  let β := dist z y/r
  let p := (α+β)/2
  let t := (β-α)/2
  let L := dist x y/(2*r)
  let q := √(L^2-t^2)
  let Q := √(p^2-L^2)
  let ρ := s/r
  have hb := a.bounds
  have hb₀ : 0 < (a.base:ℝ) := by linarith [hb.1]
  have hR : 0 < R := by linarith
  have hA' : 7.5 ≤ A := (le_div_iff₀ hr).mpr hA
  have hα : A+a.base ≤ α := by unfold α A; rw [le_div_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne']; exact hza
  have hβ : β ≤ A+3*a.base := by
    unfold β A
    rw [div_le_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne']
    linarith [dist_triangle z o y,dist_comm z o]
  have ha : α ≤ β := div_le_div_of_nonneg_right hord hr.le
  have ht : 0 ≤ t := by unfold t; linarith
  have ht' : t ≤ 1 := by unfold t; linarith [hb.2.1]
  have ht₁ : t ≤ a.base := by unfold t; linarith
  have hp : A+(a.base:ℝ)+t ≤ p := by unfold p t; linarith
  have hL : (a.base:ℝ) ≤ L := by unfold L; rw [le_div_iff₀ (by positivity)]; linarith
  have hL' : L ≤ 2 := by
    unfold L
    rw [div_le_iff₀ (by positivity)]
    linarith [dist_triangle x o y,dist_comm x o,mul_le_mul_of_nonneg_right hb.2.1 hr.le]
  have hq₀ : 0 ≤ L^2-t^2 := sub_nonneg.mpr (pow_le_pow_left₀ ht (ht₁.trans hL) 2)
  have hQ₀ : 0 < p^2-L^2 := by nlinarith
  have hq : 0 ≤ q := sqrt_nonneg _
  have hQ : 0 < Q := sqrt_pos_of_pos hQ₀
  have hq' : q^2 = L^2-t^2 := sq_sqrt hq₀
  have hQ' : Q^2 = p^2-L^2 := sq_sqrt hQ₀.le
  have hproj : (p^2-q^2+(a.base+ρ)^2-L^2-(A+ρ)^2)^2*L^2 =
      4*q^2*Q^2*((a.base+ρ)^2-L^2) := by
    rw [hq',hQ']
    unfold p t L ρ A α β
    have hm := Collar.midpoint_projection x y z o (hx.trans hy.symm)
    dsimp at hm
    rw [hx,hz] at hm
    field_simp
    linear_combination 64*hm
  have hP : Projection a.base A p t L q Q ρ :=
    ⟨hA',ht,ht',hq,by nlinarith,hQ,by linarith,hQ',div_nonneg hs hr.le,
      (div_le_iff₀ hr).mpr hs',hproj⟩
  have hcos : (2*L)^2 = α^2+β^2-2*α*β*cos (∠ x z y) := by
    unfold L α β
    field_simp
    have hm := EuclideanGeometry.law_cos x z y
    rw [dist_comm x z,dist_comm y z] at hm
    linarith
  obtain ⟨hai,had⟩ := Florian.half_angle (show 0 < α by linarith) (show 0 < β by linarith)
    hθ hθ' hcos hq hQ hq' hQ'
  have he : D/r^2 = 2*q*Q := by
    rw [hD,← had]
    unfold α β
    ring
  have use_mode (j : Mode) (hp' : A+((j.info a).x:ℝ)+t ≤ p)
      (hL' : ((j.info a).m:ℝ) ≤ L) (hcl : j = .close → t ≤ 1/5) (hn : j = .near → 1/5 ≤ t)
      (hc₀ : w ≤ r^2*W*(((j.info a).T:ℝ)*π-(j.info a).z*(∠ x z y))/π) :
      w+(R^2+2*c*R*r)*(∠ x z y) ≤ D := by
    apply combine hr hc₀
    rw [hai,he]
    exact hP.budget j hW hW' hc hp' hL' hcl hn
  have hww : 0 ≤ r^2*W := by have : 0 < W := by linarith
                             positivity
  have hl' : 0 < dist x y := lt_of_lt_of_le (by positivity) hxy
  have hx' : 0 < dist z x := lt_of_lt_of_le (by positivity) hza
  have hpa (h : R+r ≤ dist z x) : A+1+t ≤ p := by
    have h' : A+1 ≤ α := by unfold A α; rw [le_div_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne']; linarith
    unfold t p
    linarith
  rcases hw with ⟨hx₁,_,hl₁,hw⟩|⟨hx₁,hw⟩|hw
  · apply use_mode .pair (by simpa [Mode.info] using hpa hx₁) _ (by simp) (by simp)
    · simpa [Mode.info] using hw
    · simp only [Mode.info,Rat.cast_one]
      unfold L
      rw [le_div_iff₀ (by positivity)]
      linarith
  · have hd := hDx.symm.trans hD
    by_cases ht₂ : t ≤ 1/5
    · have hh := close_angle hx' hl' hd hr (show t = _ by rfl) (show L = _ by rfl)
        (by linarith [hb.1])
      apply use_mode .close (by simpa [Mode.info] using hpa hx₁) hL (fun _ => ht₂) (by simp)
      apply hw.trans
      apply div_le_div_of_nonneg_right _ pi_pos.le
      apply mul_le_mul_of_nonneg_left _ hww
      norm_num [Mode.info]; linarith
    have ht₃ := hP.near_ratio (hpa hx₁) hL
    have hts : 2*t ≤ √3*L := by
      apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (hb₀.le.trans hL))
      rw [mul_pow (√3) L,Real.sq_sqrt (by norm_num)]
      have hh := pow_le_pow_left₀ ht ht₃ 2
      rw [mul_pow,Real.sq_sqrt (by norm_num)] at hh
      linarith only [hh,hq']
    have hh := near_angle hx' hl' hd hr (show t = _ by rfl) (show L = _ by rfl) hts
    apply use_mode .near (by simpa [Mode.info] using hpa hx₁) hL (by simp) (by intro; linarith)
    apply hw.trans
    apply div_le_div_of_nonneg_right _ pi_pos.le
    apply mul_le_mul_of_nonneg_left _ hww
    norm_num [Mode.info]; linarith
  apply use_mode .far hp hL (by simp) (by simp)
  norm_num [Mode.info]
  rcases hw with ⟨_,hw⟩|hw
  · have he' : dist z y*dist y x*sin (∠ z y x) = dist z y*dist z x*sin (∠ y z x) := by
      rw [dist_comm y x,EuclideanGeometry.angle_comm y z x,← hDy,hD]
      ring
    have ha' := end_angle (u := π/2) (hx'.trans_le hord) (by rwa [dist_comm]) he'
      (by positivity) (by linarith [pi_pos]) (by rw [cos_pi_div_two])
      (by rw [cos_pi_div_two]; linarith)
    rw [EuclideanGeometry.angle_comm y z x] at ha'
    exact hw.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hww) pi_pos.le)
  exact hw.trans (by positivity)

theorem one (a : Scale) {x y z o : ℂ} {r R s D W w c : ℝ}
    (hr : 0 < r) (hA : 7.5*r ≤ R) (hW : 3.46 ≤ W) (hW' : W ≤ a.top)
    (hc : c ≤ 1-W/4-(a.loss:ℝ)/(R/r))
    (hs : 0 ≤ s) (hs' : s ≤ a.base*r)
    (hx : dist o x = a.base*r+s) (hy : dist o y = a.base*r+s) (hz : dist o z = R+s)
    (hxy : 2*a.base*r ≤ dist x y) (hza : R+a.base*r ≤ dist z x)
    (hzb : R+a.base*r ≤ dist z y)
    (hθ : 0 < ∠ x z y) (hθ' : ∠ x z y < π)
    (hD : D = dist z x*dist z y*sin (∠ x z y))
    (hDx : D = dist z x*dist x y*sin (∠ z x y))
    (hDy : D = dist z y*dist x y*sin (∠ z y x))
    (hw : Neighbours x y z r R W w) : w+(R^2+2*c*R*r)*(∠ x z y) ≤ D := by
  rcases le_total (dist z x) (dist z y) with h|h
  · exact ordered a hr hA hW hW' hc hs hs' hx hy hz hxy hza hzb h hθ hθ' hD hDx hDy hw
  rw [EuclideanGeometry.angle_comm] at hθ hθ' hD ⊢
  rw [mul_comm (dist z x)] at hD
  rw [dist_comm x y] at hxy hDx hDy
  exact ordered a hr hA hW hW' hc hs hs' hy hx hz hxy hzb hza h hθ hθ' hD hDy hDx hw.symm


end
end GlobalOptimality.Mixed
