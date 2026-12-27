import GlobalOptimality.SupportedIncidences

/-! # One-large collar estimate

Use the semisum p and half-difference t of the two large-to-unit
side lengths, the half base L, and q = √(L² − t²). The area is
q√(p² − L²), and the large angle is twice the arctangent of the
ratio q/√(p² − L²). The support circle constrains the small-q end.
-/

namespace GlobalOptimality.Collar
open Real
noncomputable section

def rate (A : ℝ) : ℝ := if 12 ≤ A then 0.11 else 0.08

def weight : ℝ := 2 * √3

def cost (A : ℝ) : ℝ := A^2 + 2*rate A*A - weight/π

theorem sqrt_bounds : 1.73205 ≤ √(3:ℝ) ∧ √(3:ℝ) ≤ 1.732051 := by
  constructor
  · rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [sqrt_le_iff]
    norm_num

theorem weight_ratio : 1.1026 ≤ weight/π ∧ weight/π ≤ 1.103 := by
  have hp := pi_pos
  unfold weight
  constructor
  · rw [le_div_iff₀ hp]
    linarith [sqrt_bounds.1,pi_lt_d6]
  · rw [div_le_iff₀ hp]
    linarith [sqrt_bounds.2,pi_gt_d6]

theorem cost_pos {A : ℝ} (hA : 8 ≤ A) : 0 < cost A := by
  unfold cost rate
  split <;> nlinarith [weight_ratio.2]


theorem bound_small_q {A q t : ℝ} (hA : 8 ≤ A) (hq : 0 ≤ q) (hq' : q ≤ 0.55)
    (ht : 0 ≤ t) (hl : 1 ≤ q^2+t^2)
    (hs : (A+1+t)*t + 2 - q^2 - t^2 ≤ √3*(A+1+t)*q) :
    0.5 ≤ q ∧ 0.866 - 0.62*(q-0.5) ≤ t ∧ 0.42 ≤ (A+2)*(q-0.5) := by
  have hr := sqrt_bounds
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hpos : 0 < A + 1 - √3*q := by nlinarith [hr.2]
  have h₀ : 2 - 4*q^2 ≤ (A+1-√3*q)*(√3*q-t) := by
    linear_combination hs + q^2 * hsq
  have hq₀ : 0.5 ≤ q := by
    by_contra! h
    have h₁ : √3*q ≤ t := by
      apply le_of_sq_le_sq _ ht
      rw [mul_pow,hsq]
      nlinarith
    nlinarith only [h₀,hq,h,mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr h₁)]
  have h₁ : √3/2 - 0.62*(q-0.5) ≤ t := by
    apply le_of_sq_le_sq _ ht
    have h₂ : 0 ≤ (q-0.5)*(0.55-q) :=
      mul_nonneg (sub_nonneg.mpr hq₀) (sub_nonneg.mpr hq')
    nlinarith only [hl,hsq,h₂,mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hq₀)]
  have h₂ : √3*q - t ≤ 2.353*(q-0.5) := by
    linarith [mul_le_mul_of_nonneg_right (show √3 ≤ 1.733 by linarith [hr.2]) (sub_nonneg.mpr hq₀)]
  have h₃ : A+1-√3*q ≤ A+0.134 := by nlinarith [hr.1]
  have h₄ := mul_le_mul h₃ h₂ (nonneg_of_mul_nonneg_right (h₀.trans' (by nlinarith [hq,hq'])) hpos) (by linarith : 0 ≤ A+0.134)
  refine ⟨hq₀,by linarith [hr.1],?_⟩
  nlinarith only [h₀,h₄,mul_nonneg (sub_nonneg.mpr hq₀) (sub_nonneg.mpr hq'),
    mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hq₀)]

/-- A polynomial lower comparison for the doubled area surplus.
The last term is the tangent bound on √(p²−L²) at p. -/
def clearance (A q t : ℝ) : ℝ :=
  q * (2*A*(1+t-rate A) + 2.1026 + 2*t - q^2) -
    1.732051*(A+1+t) + 0.866/(A+2)

theorem clearance_increasing {A q t u : ℝ} (hA : 8 ≤ A) (hq : 0.5 ≤ q)
    (ht : t ≤ u) : clearance A q t ≤ clearance A q u := by
  have hp : 0 ≤ q*(2*A+2) - 1.732051 := by nlinarith
  unfold clearance
  linarith only [mul_nonneg hp (sub_nonneg.mpr ht)]

theorem clearance_unit {A : ℝ} (hA : 8 ≤ A) : 0 ≤ clearance A 1 0 := by
  unfold clearance rate
  have hp : 0 < A+2 := by linarith
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_zero,mul_add,mul_div_cancel₀ _ hp.ne']
  split
  · rename_i h
    nlinarith [sq_nonneg (A-12)]
  · nlinarith [sq_nonneg (A-8)]

theorem clearance_high {A q t : ℝ} (hA : 8 ≤ A) (hq : 1 ≤ q) (hq' : q ≤ 2) (ht : 0 ≤ t) :
    0 ≤ clearance A q t := by
  apply (clearance_unit hA).trans
  apply le_trans _ (clearance_increasing hA (by linarith : 0.5 ≤ q) ht)
  have h₁ : rate A ≤ 0.11 := by unfold rate; split <;> norm_num
  have h₂ : 0 ≤ 2*A*(1-rate A) + 2.1026 - (q^2+q+1) := by nlinarith
  unfold clearance
  linarith only [mul_nonneg (sub_nonneg.mpr hq) h₂]

theorem clearance_middle {A q t : ℝ} (hA : 8 ≤ A) (hq : 0.65 ≤ q) (hq' : q ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 1 ≤ q^2 + t^2) : 0 ≤ clearance A q t := by
  have ht₀ : 1.65*(1-q) ≤ t := by
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq'),
      mul_nonneg ht (sub_nonneg.mpr ht')]
  apply (clearance_unit hA).trans
  apply le_trans _ (clearance_increasing hA (by linarith : 0.5 ≤ q) ht₀)
  have h₁ : 0.08 ≤ rate A := by unfold rate; split <;> norm_num
  have h₂ : 0 ≤ (1-q)*(2*A*(q*1.65-1+rate A) + q*(3.3+1+q) + 1 - 2.1026 - 1.732051*1.65) := by
    apply mul_nonneg (sub_nonneg.mpr hq')
    nlinarith [mul_nonneg (show 0 ≤ A by linarith) (sub_nonneg.mpr h₁),
      mul_nonneg (show 0 ≤ A by linarith) (sub_nonneg.mpr hq)]
  unfold clearance
  linarith only [h₂]

theorem clearance_band {A q t : ℝ} (hA : 8 ≤ A) (hq : 0.55 ≤ q) (hq' : q ≤ 0.65)
    (ht : 0 ≤ t) (hl : 1 ≤ q^2 + t^2) : 0 ≤ clearance A q t := by
  have ht₀ : 1.26 - 0.78*q ≤ t := by
    apply le_of_sq_le_sq _ ht
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq')]
  apply le_trans _ (clearance_increasing hA (by linarith : 0.5 ≤ q) ht₀)
  have hp : 0 < A+2 := by linarith
  have h₁ : 0 ≤ (q-0.55)*(2*A*(2.26-rate A-0.78*(q+0.55)) +
      4.6226 - 1.56*(q+0.55) - (q^2+0.55*q+0.55^2) + 1.732051*0.78) := by
    apply mul_nonneg (sub_nonneg.mpr hq)
    have hc : rate A ≤ 0.11 := by unfold rate; split <;> norm_num
    nlinarith [mul_nonneg (show 0 ≤ A by linarith) (sub_nonneg.mpr hq'),
      mul_nonneg (show 0 ≤ A by linarith) (sub_nonneg.mpr hc)]
  have h₂ : 0 ≤ clearance A 0.55 (1.26-0.78*0.55) := by
    unfold clearance rate
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_zero,mul_add,mul_div_cancel₀ _ hp.ne']
    split
    · rename_i h
      nlinarith [sq_nonneg (A-12)]
    · nlinarith [sq_nonneg (A-8)]
  apply h₂.trans
  unfold clearance
  linarith only [h₁]

theorem clearance_small {A q t : ℝ} (hA : 8 ≤ A) (hq : 0 ≤ q) (hq' : q ≤ 0.55)
    (ht : 0 ≤ t) (hl : 1 ≤ q^2 + t^2)
    (hs : (A+1+t)*t + 2 - q^2 - t^2 ≤ √3*(A+1+t)*q) :
    0 ≤ clearance A q t := by
  obtain ⟨hq₀,ht₀,hδ⟩ := bound_small_q hA hq hq' ht hl hs
  apply le_trans _ (clearance_increasing hA hq₀ ht₀)
  have hp : 0 < A+2 := by linarith
  let u := 2*A*(1.866-rate A) + 3.5846
  let v := 1.24*A + 2.29
  let k := u-0.55*v+1.732051*0.62
  have hv : 0 ≤ v := by unfold v;linarith
  have hk : 0 ≤ k := by
    have hc : rate A ≤ 0.11 := by unfold rate; split <;> norm_num
    unfold k u v
    nlinarith [mul_nonneg (show 0 ≤ A by linarith) (sub_nonneg.mpr hc)]
  have h₁ : 0 ≤ 0.5*u-1.732051*(A+1.866) + (0.866+0.42*k)/(A+2) := by
    unfold k u v rate
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_zero,mul_add,mul_div_cancel₀ _ hp.ne']
    split
    · rename_i h
      nlinarith [sq_nonneg (A-12)]
    · nlinarith [sq_nonneg (A-8)]
  have h₂ : (0.866+0.42*k)/(A+2) ≤ 0.866/(A+2) + (q-0.5)*k := by
    rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [mul_le_mul_of_nonneg_right hδ hk]
  have h₃ : q^2 ≤ 0.25+1.05*(q-0.5) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq₀) (sub_nonneg.mpr hq')]
  have h₄ := mul_nonneg hq (sub_nonneg.mpr h₃)
  have h₅ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hq₀)) hv
  unfold k u v at h₁ h₂
  unfold v at h₅
  unfold clearance
  linarith only [h₁,h₂,h₄,h₅]

theorem clearance_nonneg {A q t : ℝ} (hA : 8 ≤ A) (hq : 0 ≤ q) (hq' : q ≤ 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 1 ≤ q^2 + t^2)
    (hs : (A+1+t)*t + 2 - q^2 - t^2 ≤ √3*(A+1+t)*q) :
    0 ≤ clearance A q t := by
  rcases le_total q 0.55 with h|h
  · exact clearance_small hA hq h ht hl hs
  rcases le_total q 0.65 with h'|h'
  · exact clearance_band hA h h' ht hl
  rcases le_total q 1 with h''|h''
  · exact clearance_middle hA h' h'' ht ht' hl
  · exact clearance_high hA h'' hq' ht

theorem area_slack {A p q t Q : ℝ} (hA : 8 ≤ A) (hp : A+1+t ≤ p)
    (hq : 0 ≤ q) (hq' : q ≤ 2) (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 1 ≤ q^2 + t^2)
    (hs : (A+1+t)*t + 2 - q^2 - t^2 ≤ √3*(A+1+t)*q)
    (hQ : 0 < Q) (hQ' : Q^2 = p^2 - q^2 - t^2) :
    √3 * Q ≤ q * (Q^2 - cost A) := by
  have h₀ := clearance_nonneg hA hq hq' ht ht' hl hs
  let R := A+1+t
  let H := √(R^2 - q^2 - t^2)
  have hR : 9 ≤ R := by unfold R; linarith
  have hH : 0 < H := by unfold H; apply sqrt_pos_of_pos; nlinarith
  have hH' : H^2 = R^2 - q^2 - t^2 := by unfold H; rw [sq_sqrt (by nlinarith)]
  have hHQ : H ≤ Q := by
    apply le_of_sq_le_sq _ hQ.le
    rw [hH',hQ']
    nlinarith [show R ≤ p from hp]
  have h₁ : H ≤ R - 1/(2*(A+2)) := by
    have h₁ : H ≤ R := by nlinarith
    rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < 2*(A+2))]
    have h₂ : R ≤ A+2 := by unfold R;linarith
    nlinarith only [hl,hH',mul_le_mul_of_nonneg_left (show R+H ≤ 2*(A+2) by linarith)
      (sub_nonneg.mpr h₁)]
  have h₂ : √3 * H ≤ q * (H^2 - cost A) := by
    have h₃ : √3 * H ≤ 1.732051 * R - 0.866/(A+2) := by
      have h₄ := mul_le_mul_of_nonneg_right sqrt_bounds.2 hH.le
      have h₅ := mul_le_mul_of_nonneg_left h₁ (by norm_num : 0 ≤ (1.732051:ℝ))
      rw [mul_sub, ← mul_div_assoc,mul_one] at h₅
      have h₆ : 0.866/(A+2) ≤ 1.732051/(2*(A+2)) := by
        rw [← div_div]
        exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
      linarith
    have h₄ : 2*A*(1+t-rate A) + 2.1026 + 2*t - q^2 ≤ H^2 - cost A := by
      rw [hH']
      unfold R cost
      linarith [weight_ratio.1]
    unfold clearance at h₀
    unfold R at h₃
    linarith [mul_le_mul_of_nonneg_left h₄ hq]
  apply le_of_mul_le_mul_left _ hH
  have h₃ := mul_le_mul_of_nonneg_right h₂ hQ.le
  have h₄ := mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hHQ))
    (add_nonneg (mul_nonneg hH.le hQ.le) (cost_pos hA).le)
  linarith only [h₃,h₄]

theorem area_one {A p q t Q θ : ℝ} (hA : 8 ≤ A) (hp : A+1+t ≤ p)
    (hq : 0 ≤ q) (hq' : q ≤ 2) (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 1 ≤ q^2 + t^2)
    (hs : (A+1+t)*t + 2 - q^2 - t^2 ≤ √3*(A+1+t)*q)
    (hQ : 0 < Q) (hQ' : Q^2 = p^2 - q^2 - t^2)
    (hθ : θ ≤ 2*q/Q) :
    weight + cost A*θ ≤ 2*q*Q := by
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hθ (cost_pos hA).le) _)
  rw [← mul_div_assoc,add_div' (cost A * (2*q)) weight Q hQ.ne',div_le_iff₀ hQ]
  unfold weight
  linarith only [area_slack hA hp hq hq' ht ht' hl hs hQ hQ']

/-- A midpoint projection bound for a circle tangent to both unit
centres and to the large disc. -/
theorem midpoint_constraint {A p q t Q L ρ : ℝ}
    (hA : 8 ≤ A) (hp : A+1+t ≤ p) (hq : 0 ≤ q) (hq' : q ≤ 2)
    (ht : 0 ≤ t) (_hQ : 0 < Q) (hQ' : Q^2 = p^2 - q^2 - t^2)
    (hL : 1 ≤ L) (hL' : L^2 = q^2+t^2)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hproj : (p^2 - q^2 + (1+ρ)^2 - L^2 - (A+ρ)^2)^2 * L^2 ≤
      4 * q^2 * Q^2 * ((1+ρ)^2 - L^2)) :
    (A+1+t)*t + 2 - q^2 - t^2 ≤ √3*(A+1+t)*q := by
  let D := p^2 - q^2 + (1+ρ)^2 - L^2 - (A+ρ)^2
  have h₁ : D^2*L^2 ≤ (2*√3*q*p)^2 * L^2 := by
    apply hproj.trans
    have h₀ : (1+ρ)^2 - L^2 ≤ 3*L^2 := by nlinarith
    have hp' : Q^2 ≤ p^2 := by nlinarith
    have h₂ : 0 ≤ p^2 := sq_nonneg _
    have h₃ : Q^2*((1+ρ)^2-L^2) ≤ p^2*(3*L^2) :=
      (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hp' (by positivity))
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg q)]
  have h₂ : D ≤ 2*√3*q*p := by
    apply le_of_sq_le_sq ((mul_le_mul_iff_left₀ (by nlinarith : 0 < L^2)).mp h₁)
    have hp₀ : 0 ≤ p := by linarith
    positivity
  have h₃ : 2*√3*q ≤ p + (A+1+t) := by nlinarith [sqrt_bounds.2]
  have h₄ := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h₃)
  have h₅ := mul_nonneg (sub_nonneg.mpr hρ') (show 0 ≤ A-1 by linarith)
  unfold D at h₂
  linarith only [h₂,h₄,h₅,hL']

theorem dot_projection (x y z : ℂ) (h : planeDot y z = 0) :
    planeDot x z ^ 2 * ‖y‖^2 = (‖x‖^2 * ‖y‖^2 - planeDot x y ^ 2) * ‖z‖^2 := by
  rw [← planeDot_norm_sq x,← planeDot_norm_sq y,← planeDot_norm_sq z]
  unfold planeDot at h ⊢
  linear_combination (2*(x.re*y.re + x.im*y.im)*(x.re*z.re + x.im*z.im) -
    (x.re*x.re+x.im*x.im)*(y.re*z.re+y.im*z.im)) * h

theorem midpoint_projection (x y z o : ℂ) (h : dist o x = dist o y) :
    let p := (dist z x + dist z y)/2
    let t := (dist z y - dist z x)/2
    let L := dist x y / 2
    let R := dist o x
    let D := dist o z
    (p^2 - (L^2 - t^2) + R^2 - L^2 - D^2)^2 * L^2 =
      4 * (L^2 - t^2) * (p^2 - L^2) * (R^2 - L^2) := by
  let a := z - (x+y)/2
  let b := (y-x)/2
  let c := o - (x+y)/2
  have h1 : ‖a‖^2 = ((dist z x+dist z y)/2)^2 + ((dist z y-dist z x)/2)^2 - (dist x y/2)^2 := by
    rw [show ((dist z x+dist z y)/2)^2 + ((dist z y-dist z x)/2)^2 = (dist z x^2+dist z y^2)/2 by ring]
    simp only [a,dist_eq_norm,div_pow,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.div_ofNat_re,Complex.div_ofNat_im, Complex.add_re,Complex.add_im]
    ring
  have h2 : ‖b‖^2 = (dist x y / 2)^2 := by
    simp only [b,dist_eq_norm,div_pow,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.div_ofNat_re,Complex.div_ofNat_im]
    ring
  have h3 : ‖c‖^2 = dist o x ^ 2 - (dist x y/2)^2 := by
    have he := congrArg (· ^ 2) h
    simp only [c,dist_eq_norm,div_pow,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.div_ofNat_re,Complex.div_ofNat_im, Complex.add_re,Complex.add_im] at he ⊢
    linarith
  have h4 : planeDot b c = 0 := by
    have he := congrArg (· ^ 2) h
    simp only [b,c,planeDot,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.add_re,Complex.add_im] at he ⊢
    linarith
  have h5 : planeDot a b = - ((dist z x+dist z y)/2)*((dist z y-dist z x)/2) := by
    rw [show - ((dist z x+dist z y)/2)*((dist z y-dist z x)/2) = (dist z x^2-dist z y^2)/4 by ring]
    simp only [a,b,planeDot,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.add_re,Complex.add_im]
    ring
  have h6 : 2 * planeDot a c = ‖a‖^2 + ‖c‖^2 - dist o z ^ 2 := by
    have he := dist_sq_dot c a
    rw [dist_eq_norm,show c-a = o-z by unfold c a;ring,← dist_eq_norm] at he
    unfold planeDot at he ⊢
    linarith
  have h7 := dot_projection a b c h4
  rw [h1,h2,h3,h5] at h7
  rw [h1,h3] at h6
  dsimp
  rw [show ((dist z x+dist z y)/2)^2 - ((dist x y/2)^2 - ((dist z y-dist z x)/2)^2) +
    dist o x ^ 2 - (dist x y/2)^2 - dist o z ^ 2 = 2*planeDot a c by linarith]
  linear_combination 4*h7

theorem halfangle {α β L θ q Q : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hθ : 0 < θ) (hθ' : θ < π)
    (hc : (2*L)^2 = α^2 + β^2 - 2*α*β*cos θ)
    (hq : 0 ≤ q) (hQ : 0 < Q)
    (hq' : q^2 = L^2 - ((β-α)/2)^2) (hQ' : Q^2 = ((α+β)/2)^2 - L^2) :
    θ ≤ 2*q/Q ∧ α*β*sin θ = 2*q*Q := by
  let x := θ/2
  have hx : 0 < x := by unfold x; linarith
  have hx' : x < π/2 := by unfold x; linarith
  have hs := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have hc' := cos_pos_of_mem_Ioo (show x ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hx'⟩)
  rw [show θ = 2*x by unfold x; ring, cos_two_mul] at hc
  have hsq := sin_sq_add_cos_sq x
  have h₁ : q^2 = α*β*sin x^2 := by linarith only [hq',hc,congrArg (fun y => α*β*y) hsq]
  have h₂ : Q^2 = α*β*cos x^2 := by linarith only [hQ',hc]
  have h₃ : q*cos x = Q*sin x := by
    apply sq_eq_sq₀ (mul_nonneg hq hc'.le) (mul_nonneg hQ.le hs.le) |>.mp
    rw [mul_pow,mul_pow,h₁,h₂]
    ring
  constructor
  · have he : tan x = q/Q := by
      rw [tan_eq_sin_div_cos, div_eq_div_iff hc'.ne' hQ.ne']
      linarith only [h₃]
    have ha' := arctan_le_self (div_nonneg hq hQ.le)
    rw [← he,arctan_tan (by linarith [pi_pos]) hx',he] at ha'
    unfold x at ha'
    rw [mul_div_assoc]
    linarith
  · rw [show θ = 2*x by unfold x;ring,sin_two_mul]
    apply sq_eq_sq₀ (by positivity) (by positivity) |>.mp
    linear_combination -4*(q^2 * h₂ + α*β*cos x^2 * h₁)

open scoped EuclideanGeometry in
theorem one_face {x y z o : ℂ} {r R s D : ℝ} (hr : 0 < r) (hA : 8*r ≤ R)
    (hs : 0 ≤ s) (hs' : s ≤ r)
    (hx : dist o x = r+s) (hy : dist o y = r+s) (hz : dist o z = R+s)
    (hxy : 2*r ≤ dist x y) (hza : R+r ≤ dist z x) (hzb : R+r ≤ dist z y)
    (hθ : 0 < ∠ x z y) (hθ' : ∠ x z y < π)
    (hD : D = dist z x * dist z y * sin (∠ x z y)) :
    r^2 * weight + (R^2 + 2 * rate (R/r) * R * r - r^2 * weight/π) * (∠ x z y) ≤ D := by
  let A := R/r
  let α := dist z x/r
  let β := dist z y/r
  let p := (α+β)/2
  let t := |β-α|/2
  let L := dist x y / (2*r)
  let q := √(L^2 - t^2)
  let Q := √(p^2 - L^2)
  let ρ := s/r
  have hA' : 8 ≤ A := (le_div_iff₀ hr).mpr hA
  have hα : A+1 ≤ α := by unfold α A;rw [le_div_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne'];linarith
  have hβ : A+1 ≤ β := by unfold β A;rw [le_div_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne'];linarith
  have hα' : α ≤ A+3 := by
    unfold α A
    rw [div_le_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne']
    linarith [dist_triangle z o x,dist_comm z o]
  have hβ' : β ≤ A+3 := by
    unfold β A
    rw [div_le_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne']
    linarith [dist_triangle z o y,dist_comm z o]
  have hp : A+1+t ≤ p := by
    unfold p t
    rcases le_total β α with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)];linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)];linarith
  have hp₁ : 0 ≤ t := by unfold t; positivity
  have hp₂ : t ≤ 1 := by unfold t;rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),abs_le];constructor <;> linarith
  have hL : 1 ≤ L := by unfold L;rw [le_div_iff₀ (by positivity)];linarith
  have hL' : L ≤ 2 := by
    unfold L
    rw [div_le_iff₀ (by positivity)]
    linarith [dist_triangle x o y,dist_comm x o]
  have hq₀ : 0 ≤ L^2-t^2 := by nlinarith
  have hQ₀ : 0 < p^2-L^2 := by nlinarith
  have hq : 0 ≤ q := sqrt_nonneg _
  have hQ : 0 < Q := sqrt_pos_of_pos hQ₀
  have hq' : q^2 = L^2 - t^2 := Real.sq_sqrt hq₀
  have hQ' : Q^2 = p^2 - L^2 := Real.sq_sqrt hQ₀.le
  have hρ : 0 ≤ ρ := div_nonneg hs hr.le
  have hρ' : ρ ≤ 1 := (div_le_one hr).mpr hs'
  have ht : t^2 = ((β-α)/2)^2 := by unfold t;rw [div_pow,sq_abs,div_pow]
  have hproj : (p^2-q^2+(1+ρ)^2-L^2-(A+ρ)^2)^2 * L^2 ≤
      4*q^2*Q^2*((1+ρ)^2-L^2) := by
    rw [hq',hQ',ht]
    unfold p L ρ A α β
    have hm := midpoint_projection x y z o (hx.trans hy.symm)
    dsimp at hm
    rw [hx,hz] at hm
    apply le_of_eq
    field_simp
    linear_combination 64*hm
  have hq₂ : q ≤ 2 := by nlinarith
  have hL₂ : L^2 = q^2+t^2 := by linarith
  have hQ₂ : Q^2 = p^2-q^2-t^2 := by linarith
  have hconstraint := midpoint_constraint hA' hp hq hq₂ hp₁ hQ hQ₂ hL hL₂ hρ hρ' hproj
  have hc : (2*L)^2 = α^2+β^2 - 2*α*β*cos (∠ x z y) := by
    unfold L α β
    field_simp
    have hx := EuclideanGeometry.law_cos x z y
    rw [dist_comm x z,dist_comm y z] at hx
    linarith
  obtain ⟨htheta,harea⟩ := halfangle (show 0 < α by linarith) (show 0 < β by linarith)
    hθ hθ' hc hq hQ (by rw [hq',ht]) hQ'
  have hmain := area_one hA' hp hq hq₂ hp₁ hp₂ (by nlinarith) hconstraint hQ hQ₂ htheta
  rw [← harea] at hmain
  rw [hD]
  have hm := mul_le_mul_of_nonneg_left hmain (sq_nonneg r)
  unfold cost A α β at hm
  apply (mul_le_mul_iff_right₀ pi_pos).mp
  field_simp at hm ⊢
  linarith

end
end GlobalOptimality.Collar

