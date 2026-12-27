import GlobalOptimality.SupportAngles

/-! # A sharp density comparison for supported isosceles radius data

Take the vertex carrying the singleton radius as the apex. Split at
the apex angle of the contact triangle. In the second case use the
larger of the two base angles as the parameter.
-/

namespace GlobalOptimality.Florian
open Real EuclideanGeometry
noncomputable section
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {r R s F : ℝ} {x y z o : E}

private theorem projected (h : 0 < dist z x) :
    dist x y * cos (∠ y x z) + dist z y * cos (∠ x z y) = dist z x := by
  have h₁ := law_cos y x z
  have h₂ := law_cos x z y
  rw [dist_comm y x,dist_comm y z] at h₁
  rw [dist_comm x z,dist_comm y z] at h₂
  apply (mul_right_cancel₀ h.ne')
  linarith only [h₁,h₂]

private theorem sin_cross (x y z : E) :
    dist x y * sin (∠ y x z) = dist z y * sin (∠ x z y) := by
  have h := law_sin z x y
  rw [angle_comm z x y,angle_comm y z x,dist_comm y z] at h
  linarith only [h]

private theorem apex_arg (hb : 0 < dist x y) (hc : 0 < dist z x)
    (hcol : ¬Collinear ℝ ({x,z,y} : Set E)) :
    argA (∠ y x z) (dist x y / dist z x) = ∠ x z y := by
  have hb' : ¬Collinear ℝ ({y,x,z} : Set E) := by
    rwa [show ({y,x,z} : Set E) = {x,z,y} by grind]
  refine argA_eq (sin_pos_of_not_collinear hb') (by positivity)
    ⟨angle_pos_of_not_collinear hcol,angle_lt_pi_of_not_collinear hcol⟩ ?_
  field_simp
  linarith only [congrArg (fun q => q * sin (∠ x z y)) (projected (y := y) hc),
    congrArg (fun q => q * cos (∠ x z y)) (sin_cross x y z)]

private theorem obtuse_test (hb : 0 < dist x y) (hc : 0 < dist z x)
    (h : dist z x ≤ dist z y) :
    2*cos (∠ y x z) ≤ dist x y / dist z x := by
  have hl := law_cos y x z
  rw [dist_comm y x,dist_comm y z] at hl
  rw [le_div_iff₀ hc]
  apply (mul_le_mul_iff_left₀ hb).mp
  nlinarith only [hl,mul_self_le_mul_self hc.le h]

private theorem base_min {t : ℝ} (hcol : ¬Collinear ℝ ({x,z,y} : Set E))
    (h : dist z x ≤ dist z y) (hθ : ∠ x z y ≤ 2*arcsin t) :
    arccos t ≤ ∠ y x z := by
  have hh : ¬Collinear ℝ ({z,x,y} : Set E) := by
    rwa [show ({z,x,y} : Set E) = {x,z,y} by grind]
  have hu := (angle_le_iff_dist_le hh).mpr h
  rw [angle_comm z x y] at hu
  have hs := angle_add_angle_add_angle_eq_pi y (ne₁₂_of_not_collinear hcol).symm
  rw [arccos_eq_pi_div_two_sub_arcsin]
  linarith only [hu,hs,hθ]

private theorem rescale {θ D : ℝ} (hT : 0 < R+r)
    (h : π*(r/(R+r))^2+(1-2*(r/(R+r)))*θ ≤ F*(D/(R+r)^2)) :
    π*r^2 + (R^2-r^2)*θ ≤ F*D := by
  field_simp at h
  linarith only [h]

theorem Comparison.ordered (C : Comparison (r/(R+r)) F)
    (hr : 0 < r) (hR : 0 < R) (hs : 0 ≤ s) (hs' : s ≤ r) (hs'' : s ≤ R)
    (hx : dist o x = r+s) (hy : dist o y = r+s) (hz : dist o z = R+s)
    (hxy : 2*r ≤ dist x y) (hza : R+r ≤ dist z x) (hzb : R+r ≤ dist z y)
    (hcol : ¬Collinear ℝ ({x,z,y} : Set E)) (h : dist z x ≤ dist z y) :
    π*r^2 + (R^2-r^2)*∠ x z y ≤ F*(dist z x*dist z y*sin (∠ x z y)) := by
  have hT : 0 < R+r := by positivity
  have hb := lt_of_lt_of_le (by positivity : 0 < 2*r) hxy
  have hc := hT.trans_le hza
  apply rescale hT
  rcases le_total (2*arcsin (r/(R+r))) (∠ x z y) with hθ|hθ
  · refine (C.apex hθ (support_apex hR hr hs hs'' hs' hz hx hy hza hzb)).trans ?_
    apply mul_le_mul_of_nonneg_left _ ((abs_nonneg _).trans C.excess)
    rw [le_div_iff₀ (by positivity),sq,mul_comm (sin _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hza hzb hT.le hc.le)
      (sin_pos_of_not_collinear hcol).le
  have hv : (dist x y/(R+r))/(dist z x/(R+r)) = dist x y/dist z x := by
    field_simp
  have hh := C.base (b := dist x y/(R+r)) (c := dist z x/(R+r))
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hxy hT.le)
    ((one_le_div hT).mpr hza) (base_min hcol h hθ)
    (support_base hR hr hs hs'' hs' hz hx hy hza hxy)
    (by rw [hv]; exact obtuse_test hb hc h)
  rw [hv,apex_arg hb hc hcol] at hh
  refine hh.trans_eq ?_
  rw [mul_assoc (dist z x) (dist z y),← sin_cross]
  field_simp

theorem Comparison.local_bound (C : Comparison (r/(R+r)) F)
    (hr : 0 < r) (hR : 0 < R) (hs : 0 ≤ s) (hs' : s ≤ r) (hs'' : s ≤ R)
    (hx : dist o x = r+s) (hy : dist o y = r+s) (hz : dist o z = R+s)
    (hxy : 2*r ≤ dist x y) (hza : R+r ≤ dist z x) (hzb : R+r ≤ dist z y)
    (hcol : ¬Collinear ℝ ({x,z,y} : Set E)) :
    π*r^2 + (R^2-r^2)*∠ x z y ≤ F*(dist z x*dist z y*sin (∠ x z y)) := by
  rcases le_total (dist z x) (dist z y) with h|h
  · exact C.ordered hr hR hs hs' hs'' hx hy hz hxy hza hzb hcol h
  rw [angle_comm x z y,mul_comm (dist z x) (dist z y)]
  exact C.ordered hr hR hs hs' hs'' hy hx hz (by rwa [dist_comm]) hzb hza
    (by rwa [show ({y,z,x} : Set E) = {x,z,y} by grind]) h

end
end GlobalOptimality.Florian
