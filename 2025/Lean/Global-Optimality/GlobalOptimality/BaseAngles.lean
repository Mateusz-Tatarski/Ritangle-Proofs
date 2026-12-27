import GlobalOptimality.ContactEstimates

/-! # The larger of the angles at equal discs

Normalize the sum of the two radii to one. If a is the angle at a
base vertex and v is the ratio of the base to the adjacent side,
the apex angle is argA a v. We compare with the contact lengths at
fixed a, then minimize the resulting area surplus over a.
-/

namespace GlobalOptimality.Florian
open Real Set
noncomputable section
set_option maxHeartbeats 1400000

def argA (a v : ℝ) : ℝ := π/2 - arctan ((1/v-cos a)/sin a)

theorem argA_eq {a v θ : ℝ} (hs : 0 < sin a) (hv : 0 < v)
    (ht : θ ∈ Ioo (0:ℝ) π) (h : v*sin a*cos θ = (1-v*cos a)*sin θ) :
    argA a v = θ := by
  have ht' := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have he : (1/v-cos a)/sin a = tan (π/2-θ) := by
    rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub]
    field_simp
    linarith only [h]
  unfold argA
  rw [he,arctan_tan (by linarith [ht.2]) (by linarith [ht.1])]
  ring

theorem argA_deriv_ratio {a v : ℝ} (hs : 0 < sin a) (hv : 0 < v) :
    HasDerivAt (argA a) (sin a / (1+v^2-2*v*cos a)) v := by
  have hp : 0 < 1+v^2-2*v*cos a := by
    nlinarith only [sq_nonneg (v-cos a),sq_pos_of_pos hs,sin_sq_add_cos_sq a]
  have hw := (((hasDerivAt_id' v).inv hv.ne').sub_const (cos a)).div_const (sin a)
  have hd := ((hasDerivAt_arctan _).comp v hw).const_sub (π/2)
  unfold argA
  simp only [one_div]
  convert hd using 1
  · rfl
  · simp only [Pi.inv_apply]
    have hp' : 0 < 1 + v^2 - v*2*cos a := by linarith
    field_simp
    linear_combination v^2 * sin_sq_add_cos_sq a

/-- On the indicated ray the variation in the apex angle is bounded
by the variation in the length ratio times the sine of the base angle. -/
theorem argA_lipschitz {a u v : ℝ} (hs : 0 < sin a) (hu : 0 < u)
    (hu' : 2*cos a ≤ u) (huv : u ≤ v) :
    argA a u ≤ argA a v ∧ argA a v - argA a u ≤ (v-u)*sin a := by
  have deriv (x : ℝ) (hx : x ∈ Icc u v) :
      HasDerivAt (argA a) (sin a/(1+x^2-2*x*cos a)) x ∧ 1 ≤ 1+x^2-2*x*cos a :=
    ⟨argA_deriv_ratio hs (hu.trans_le hx.1),by nlinarith [hx.1]⟩
  have hc : ContinuousOn (argA a) (Icc u v) :=
    fun x hx => (deriv x hx).1.continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ (argA a) (Icc u v) :=
    fun x hx => (deriv x hx).1.differentiableAt.differentiableWithinAt
  have hm : MonotoneOn (argA a) (Icc u v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc (hd.mono interior_subset)
    intro x hx
    obtain ⟨he,hb⟩ := deriv x (interior_subset hx)
    rw [he.deriv]
    exact div_nonneg hs.le (by linarith)
  let f := fun x => x*sin a-argA a x
  have hdf (x : ℝ) (hx : x ∈ Icc u v) :
      HasDerivAt f (sin a-sin a/(1+x^2-2*x*cos a)) x := by
    convert ((hasDerivAt_id' x).mul_const (sin a)).sub (deriv x hx).1 using 1
    ring
  have hm' : MonotoneOn f (Icc u v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hdf x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hdf x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hdf x (interior_subset hx)).deriv,sub_nonneg]
      exact div_le_self hs.le (deriv x (interior_subset hx)).2
  refine ⟨hm (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv,?_⟩
  have hh := hm' (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  unfold f at hh
  linarith

theorem contact_lengths {a b c t F : ℝ} (hs : 0 < sin a) (ht : 0 < t)
    (hf : |1-2*t| ≤ F) (hb : 2*t ≤ b) (hc : 1 ≤ c)
    (h₁ : cos a ≤ t) (h₂ : 2*cos a ≤ b/c) :
    (1-2*t)*(argA a (b/c)-argA a (2*t)) ≤ F*(b*c-2*t)*sin a := by
  have hpos : 0 < c := by linarith
  have hb' : 0 < b := by linarith
  have hx : |b/c-2*t| ≤ b*c-2*t := by
    rw [abs_le]
    constructor
    · have hu : 2*b ≤ b*c+b/c := by
        rw [add_comm (b*c),← sub_le_iff_le_add,le_div_iff₀ hpos]
        nlinarith only [mul_nonneg (sq_nonneg (c-1)) hb'.le]
      linarith
    · have hu := div_le_self hb'.le hc
      nlinarith
  have hy : |argA a (b/c)-argA a (2*t)| ≤ (b*c-2*t)*sin a := by
    rcases le_total (b/c) (2*t) with h|h
    · obtain ⟨hm,hh⟩ := argA_lipschitz hs (div_pos hb' hpos) h₂ h
      rw [abs_of_nonpos (sub_nonpos.mpr hm)]
      have hx' := (abs_le.mp hx).1
      linarith [mul_le_mul_of_nonneg_right hx' hs.le]
    · obtain ⟨hm,hh⟩ := argA_lipschitz hs (by positivity) (by linarith) h
      rw [abs_of_nonneg (sub_nonneg.mpr hm)]
      exact hh.trans (mul_le_mul_of_nonneg_right (abs_le.mp hx).2 hs.le)
  rw [mul_assoc F]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hf hy (abs_nonneg _) ((abs_nonneg _).trans hf))

end
end GlobalOptimality.Florian
