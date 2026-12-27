import GlobalOptimality.CollarTwo

/-! # Analytic two-large collar inequality

Use a rational upper bound for arctan at the two base angles. Taking
a weighted mean of the denominators keeps the estimate sharp when the
height is close to the minimum. The two cases split at height two.
-/

namespace GlobalOptimality.Collar
open Real Set
noncomputable section

set_option maxHeartbeats 1200000

theorem atan_upper {t : ℝ} (ht : 0 ≤ t) :
    arctan t ≤ t - t^3 / (3 + 1.8*t^2) := by
  let f := fun x : ℝ => x - x^3 / (3 + 1.8*x^2) - arctan x
  have hd (x : ℝ) : HasDerivAt f (1.44*x^6 / ((1+x^2)*(3+1.8*x^2)^2)) x := by
    have h := hasDerivAt_id' x
    have hp : 0 < 3 + 1.8*x^2 := by positivity
    unfold f
    convert (h.sub ((h.pow 3).fun_div (((h.pow 2).const_mul 1.8).const_add 3)
      hp.ne')).sub (hasDerivAt_arctan x) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hd x).deriv]
      positivity
  simpa [f, sub_nonneg] using hm (mem_Ici.mpr le_rfl) ht ht

private theorem angle_tangent {a y K : ℝ} (ha : 0 < a) (hy : 0 < y) (hK : 0 < K) :
    arctan (y/a) * a ≤
      y * (1 - y^2 * (2*K - (3*a^2 + 1.8*y^2)) / K^2) := by
  have hd : 0 < 3*a^2 + 1.8*y^2 := by positivity
  have hm : (2*K - (3*a^2 + 1.8*y^2)) / K^2 ≤ 1 / (3*a^2 + 1.8*y^2) := by
    rw [div_le_div_iff₀ (by positivity) hd]
    nlinarith only [sq_nonneg (K - (3*a^2 + 1.8*y^2))]
  refine (mul_le_mul_of_nonneg_right (atan_upper (div_pos hy ha).le) ha.le).trans ?_
  calc
    _ = y * (1 - y^2 * (1/(3*a^2 + 1.8*y^2))) := by field_simp
    _ ≤ _ := by rw [mul_div_assoc]; gcongr

private theorem two_angles {H x y : ℝ} (hh : 0 < H) (hx : 0 ≤ x) (hx' : x < H)
    (hy : 0 < y) :
    (arctan (y/(H-x)) + arctan (y/(H+x))) * (H^2-x^2) ≤
      2*H*y * (1 - y^2/(3*H^2+1.8*y^2)) := by
  let K := 3*H^2 + 1.8*y^2
  have hK : 0 < K := by unfold K; positivity
  have ha := sub_pos.mpr hx'
  have hb := add_pos_of_pos_of_nonneg hh hx
  have h₁ := mul_le_mul_of_nonneg_right (angle_tangent ha hy hK) hb.le
  have h₂ := mul_le_mul_of_nonneg_right (angle_tangent hb hy hK) ha.le
  calc
    _ = arctan (y/(H-x)) * (H-x) * (H+x) + arctan (y/(H+x)) * (H+x) * (H-x) := by ring
    _ ≤ _ := add_le_add h₁ h₂
    _ = 2*H*y * (1 - y^2/K) - 6*H*y^3*x^2/K^2 := by
      unfold K
      field_simp
      ring
    _ ≤ _ := sub_le_self _ (by positivity)

private theorem price_lower {A : ℝ} (hA : 8 ≤ A) : A^2 ≤ cost A := by
  unfold cost rate
  split <;> linarith [weight_ratio.2]

/-- Monotonicity in the squared height allows the two offset variables to
be accounted for separately. -/
private theorem gain {A g x y : ℝ} (hA : 8 ≤ A) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 2)
    (hm : (A+1)^2 ≤ (A+g-x)^2 + y^2) :
    (0.666*A - 1)*(1-g) - 1.5*g + 2*x ≤ cost A * (y^2/(3*(A+g)^2+1.8*y^2)) := by
  let z := 2*A*(1-g) + (2*A-2)*x
  let E := 0.666*A - 1
  let d := 3*(A+g)^2+1.8*z
  have hA' : 0 < A := by linarith
  have hz : 0 ≤ z :=
    add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by linarith) hx)
  have hy : z ≤ y^2 := by
    unfold z
    nlinarith [mul_nonneg hg hx]
  have hd : 0 < d := by unfold d; positivity
  have hE : 0 ≤ E := by unfold E; linarith
  have hbase : E*(3*A^2+3.6*A) ≤ 2*A^3 := by
    unfold E
    nlinarith [pow_nonneg hA'.le 3]
  have hgap : E*(6*A+3) ≤ 1.5*(3*A^2) := by
    unfold E
    nlinarith
  have hxgain : 1.8*E*(2*A-2)+2*(3*(A+1)^2+1.8*(6*A-4)) ≤ A^2*(2*A-2) := by
    unfold E
    nlinarith [show 0 ≤ (A-8)^3 from pow_nonneg (by linarith) 3, sq_nonneg (A-8)]
  have hd₀ : 3*A^2 ≤ d := by unfold d; nlinarith
  have hd₁ : d ≤ 3*A^2+3.6*A+(6*A+3)*g+1.8*(2*A-2)*x := by
    unfold d z
    nlinarith
  have hd₂ : d ≤ 3*(A+1)^2+1.8*(6*A-4) := by
    unfold d z
    nlinarith [mul_le_mul_of_nonneg_left hx' (show 0 ≤ 2*A-2 by linarith)]
  have hmain : E*d ≤ 2*A^3+1.5*d*g+1.8*E*(2*A-2)*x := by
    linarith only [mul_le_mul_of_nonneg_left hd₁ hE, hbase,
      mul_le_mul_of_nonneg_right hgap hg, mul_le_mul_of_nonneg_right hd₀ hg]
  have haux : E*(1-g)*d ≤ 2*A^3*(1-g)+1.5*d*g+1.8*E*(2*A-2)*x := by
    have hp : 0 ≤ 1.5*d*g+1.8*E*(2*A-2)*x :=
      add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hx)
    linarith only [mul_le_mul_of_nonneg_right hmain (sub_nonneg.mpr hg'), mul_nonneg hp hg]
  calc
    _ ≤ A^2 * (z/d) := by
      rw [← mul_div_assoc, le_div_iff₀ hd]
      change (E*(1-g)-1.5*g+2*x)*d ≤ A^2*z
      have h := mul_le_mul_of_nonneg_right
        (show 1.8*E*(2*A-2)+2*d ≤ A^2*(2*A-2) by linarith only [hd₂,hxgain]) hx
      rw [show z = 2*A*(1-g) + (2*A-2)*x from rfl]
      linarith only [haux,h]
    _ ≤ _ := by
      refine mul_le_mul (price_lower hA) ?_ (by positivity) (cost_pos hA).le
      rw [div_le_div_iff₀ hd (by positivity)]
      unfold d
      linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg (A+g))]

private def slack (A g x y : ℝ) :=
  (A+g)^2-x^2-cost A+cost A*(y^2/(3*(A+g)^2+1.8*y^2))

private theorem low {A g x y : ℝ} (hA : 8 ≤ A) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 2) (hy : 1 ≤ y) (hy' : y ≤ 2)
    (hm : (A+1)^2 ≤ (A+g-x)^2+y^2) :
    √3 * (A+g) ≤ y * slack A g x y := by
  have hA' : 0 < A := by linarith
  have hxy : (A+1)^2 - y^2 ≤ (A+g)^2-x^2 := by
    nlinarith [mul_nonneg hx (show 0 ≤ A+g-x by linarith)]
  have hden : 0.2*(3*(A+g)^2+1.8*y^2) ≤ cost A := by
    nlinarith [price_lower hA, sq_nonneg (A-8), mul_le_mul_of_nonneg_left hg' hA'.le]
  have hterm : 0.2*y^2 ≤ cost A*(y^2/(3*(A+g)^2+1.8*y^2)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hden (sq_nonneg y)]
  let b := (2-2*rate A)*A+2.1026
  have hprice : √3*(A+g) ≤ b-0.8 := by
    have hh := mul_le_mul_of_nonneg_right sqrt_bounds.2 (by linarith : 0 ≤ A+g)
    unfold b rate
    split <;> linarith
  have hb : 6 ≤ b := by unfold b rate; split <;> linarith
  have hcube : y^3 - 1 ≤ 7*(y-1) := by
    nlinarith only [mul_nonneg (show 0 ≤ y-1 by linarith)
      (show 0 ≤ 6-y-y^2 by nlinarith)]
  have hsl : b-0.8*y^2 ≤ slack A g x y := by
    unfold b slack
    linarith only [hxy,hterm,weight_ratio.1,show cost A = A^2+2*rate A*A-weight/π from rfl]
  refine hprice.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hsl (by linarith : 0 ≤ y)))
  nlinarith only [hcube, mul_nonneg (show 0 ≤ b-5.6 by linarith) (sub_nonneg.mpr hy)]

private theorem high {A g x y : ℝ} (hA : 8 ≤ A) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 2) (hy : 2 ≤ y)
    (hm : (A+1)^2 ≤ (A+g-x)^2+y^2) :
    √3 * (A+g) ≤ y * slack A g x y := by
  have hA' : 0 < A := by linarith
  have hh := mul_le_mul_of_nonneg_right sqrt_bounds.2 (by linarith : 0 ≤ A+g)
  have hgain := gain hA hg hg' hx hx' hm
  have hsl : 0.446*A+1.25*A*g ≤ slack A g x y := by
    have hr : 2*rate A*A ≤ 0.22*A := by unfold rate; split <;> linarith
    unfold slack
    nlinarith [mul_le_mul_of_nonneg_right hA hg,weight_ratio.1,
      show cost A = A^2+2*rate A*A-weight/π from rfl]
  by_cases hc : 0.5 ≤ g
  · have hb : A ≤ slack A g x y := by
      nlinarith [mul_le_mul_of_nonneg_left hc hA'.le]
    exact le_trans (by linarith : √3*(A+g) ≤ 2*A) (mul_le_mul hy hb hA'.le (by linarith))
  have hz : 16*(1-g) ≤ y^2 := by
    nlinarith [mul_nonneg hg hx, mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr hg')]
  have hy₁ : 4 ≤ y*(1+g) := by
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (by linarith))
    rw [mul_pow]
    have hu : 0 ≤ g*(1-g-g^2) := mul_nonneg hg (by nlinarith)
    linarith only [hu, mul_le_mul_of_nonneg_right hz (sq_nonneg (1+g))]
  have hv : 0.434*(A+g)*(1+g) ≤ slack A g x y := by
    nlinarith [mul_le_mul_of_nonneg_right hA hg]
  linarith only [hh,hA,hg,mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ y),
    mul_le_mul_of_nonneg_left hy₁ (show 0 ≤ A+g by linarith)]

/-- The two-large estimate holds even without using the upper bound on
the distance to the farther endpoint. -/
theorem two_large : TwoLargeCheck := by
  intro A g x y hA hg hg' hx hx' hy hm _
  have hH : 0 < A+g := by linarith
  have hsl : √3 * (A+g) ≤ y * slack A g x y := by
    rcases le_total y 2 with h|h
    · exact low hA hg hg' hx hx' hy h hm
    · exact high hA hg hg' hx hx' h hm
  have hs := two_angles hH hx (by linarith) (by linarith : 0 < y)
  have hw := mul_le_mul_of_nonneg_left (show (A+g)^2-x^2 ≤ (A+g)^2 by
    linarith [sq_nonneg x]) (sqrt_nonneg 3)
  apply (mul_le_mul_iff_left₀ (show 0 < (A+g)^2-x^2 by nlinarith)).mp
  unfold slack at hsl
  unfold weight
  linarith only [hw, mul_le_mul_of_nonneg_left hsl hH.le,
    mul_le_mul_of_nonneg_left hs (cost_pos hA).le]

end
end GlobalOptimality.Collar
