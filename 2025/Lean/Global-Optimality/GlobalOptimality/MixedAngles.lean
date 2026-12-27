import GlobalOptimality.MixedSupport

/-! # Angles at the ends of a short side -/

namespace GlobalOptimality.Mixed
open Real
open scoped EuclideanGeometry
noncomputable section
set_option maxHeartbeats 600000

/-- Bisecting the angle at the large disc expresses the difference
of the other two angles in terms of the two long sides. -/
private theorem bisect {x y z : ℂ} (h : 0 < dist z x)
    (hd : dist z x*dist x y*sin (∠ z x y) = dist z x*dist z y*sin (∠ x z y)) :
    dist x y*cos ((∠ z x y)+(∠ x z y)/2) =
      (dist z x-dist z y)*cos ((∠ x z y)/2) := by
  have h₁ := EuclideanGeometry.law_cos z x y
  have h₂ := EuclideanGeometry.law_cos x z y
  rw [dist_comm y x] at h₁
  rw [dist_comm x z,dist_comm y z] at h₂
  have he : dist x y*cos (∠ z x y) = dist z x-dist z y*cos (∠ x z y) := by
    apply mul_left_cancel₀ h.ne'
    linarith only [h₁,h₂]
  have hf : dist x y*sin (∠ z x y) = dist z y*sin (∠ x z y) := by
    apply mul_left_cancel₀ h.ne'
    linarith only [hd]
  rw [cos_add,mul_sub,← mul_assoc,he,← mul_assoc,hf]
  have hc : cos (∠ x z y)*cos ((∠ x z y)/2)+sin (∠ x z y)*sin ((∠ x z y)/2) =
      cos ((∠ x z y)/2) := by rw [← cos_sub]; ring_nf
  linarith only [congrArg (fun a => dist z y*a) hc]

theorem end_angle {x y z : ℂ} {u : ℝ} (hx : 0 < dist z x) (hl : 0 < dist x y)
    (hd : dist z x*dist x y*sin (∠ z x y) = dist z x*dist z y*sin (∠ x z y))
    (hu : 0 ≤ u) (hu' : u ≤ π) (hc : cos u ≤ 0)
    (hb : dist z y-dist z x ≤ -cos u*dist x y) :
    (∠ z x y)+(∠ x z y)/2 ≤ u := by
  have h₁ := EuclideanGeometry.angle_nonneg x z y
  have h₂ := EuclideanGeometry.angle_le_pi x z y
  have h₃ := EuclideanGeometry.angle_nonneg z x y
  have h₄ := EuclideanGeometry.angle_nonneg x y z
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi y (dist_pos.mp hx)
  rw [EuclideanGeometry.angle_comm z y x,EuclideanGeometry.angle_comm y x z] at hsum
  have hx' : 0 ≤ cos ((∠ x z y)/2) := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [pi_pos]) (by linarith)
  have hq : cos u ≤ cos ((∠ z x y)+(∠ x z y)/2) := by
    apply le_of_mul_le_mul_left _ hl
    rw [bisect hx hd]
    linarith only [mul_le_mul_of_nonneg_right hb hx',
      mul_le_mul_of_nonneg_right (cos_le_one ((∠ x z y)/2))
        (mul_nonneg (neg_nonneg.mpr hc) hl.le)]
  exact strictAntiOn_cos.le_iff_ge
    (show u ∈ Set.Icc (0:ℝ) π from ⟨hu,hu'⟩)
    (show (∠ z x y)+(∠ x z y)/2 ∈ Set.Icc (0:ℝ) π from ⟨by linarith,by linarith⟩) |>.mp hq

theorem near_angle {x y z : ℂ} {L t r : ℝ} (hx : 0 < dist z x) (hl : 0 < dist x y)
    (hd : dist z x*dist x y*sin (∠ z x y) = dist z x*dist z y*sin (∠ x z y))
    (hr : 0 < r) (ht : t = (dist z y/r-dist z x/r)/2) (hL : L = dist x y/(2*r))
    (hs : 2*t ≤ √3*L) :
    (∠ z x y)+(∠ x z y)/2 ≤ 5/6*π := by
  have h : cos (5/6*π) = -√3/2 := by
    rw [show 5/6*π = π-π/6 by ring,cos_pi_sub,cos_pi_div_six]; ring
  apply end_angle hx hl hd (by positivity) (by linarith [pi_pos])
  · rw [h]; linarith [sqrt_nonneg 3]
  · rw [h]
    rw [ht,hL] at hs
    field_simp at hs
    linarith only [hs]

theorem close_angle {x y z : ℂ} {L t r : ℝ} (hx : 0 < dist z x) (hl : 0 < dist x y)
    (hd : dist z x*dist x y*sin (∠ z x y) = dist z x*dist z y*sin (∠ x z y))
    (hr : 0 < r) (ht : t = (dist z y/r-dist z x/r)/2) (hL : L = dist x y/(2*r))
    (hs : 2*t ≤ L) :
    (∠ z x y)+(∠ x z y)/2 ≤ 2/3*π := by
  have h : cos (2/3*π) = -1/2 := by
    rw [show 2/3*π = π-π/3 by ring,cos_pi_sub,cos_pi_div_three]; ring
  apply end_angle hx hl hd (by positivity) (by linarith [pi_pos])
  · rw [h]; norm_num
  · rw [h]
    rw [ht,hL] at hs
    field_simp at hs
    linarith only [hs]

end
end GlobalOptimality.Mixed
