module

public import GlobalOptimality.RadialProjection

@[expose] public section

namespace GlobalOptimality

def planeDot (x y : ℂ) : ℝ := x.re*y.re+x.im*y.im

theorem planeDot_norm_sq (x : ℂ) : planeDot x x = ‖x‖^2 := by
  rw [← dist_zero_right x, dist_sq_coordinates]
  simp [planeDot]
  ring

theorem dist_sq_dot (x y : ℂ) :
    dist x y ^ 2 = ‖x‖^2 + ‖y‖^2 - 2*planeDot x y := by
  rw [← planeDot_norm_sq, ← planeDot_norm_sq, dist_sq_coordinates]
  simp only [planeDot]
  ring

private noncomputable def cosDouble (u : ℝ) := (u^2-1)/(1+u^2)
private noncomputable def sinDouble (u : ℝ) := 2*u/(1+u^2)

/-- At the tangent threshold the positive weights annihilate the
comparison Gram matrix. This is the angle-sum computation in rational
coordinates, using the three half-angle cotangents. -/
private theorem tangent_weight_row {p q t : ℝ} (hp : 0 < p) (ht : 0 < t)
    (h : p*q+q*t+t*p=1) :
    sinDouble q+sinDouble t*cosDouble p+sinDouble p*cosDouble t = 0 := by
  have hpt : 0 < p+t := by linarith
  have hq : q = (1-p*t)/(p+t) := by
    apply (eq_div_iff hpt.ne').2
    nlinarith
  have hs₁ : 1+p^2 ≠ 0 := by positivity
  have hs₂ : 1+t^2 ≠ 0 := by positivity
  have hs₃ : 1+q^2 ≠ 0 := by positivity
  unfold sinDouble cosDouble
  field_simp [hs₁,hs₂,hs₃]
  rw [hq]
  field_simp [hpt.ne']
  ring

private theorem tangent_quadratic {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t)
    (h : p*q+q*t+t*p=1) :
    (sinDouble q)^2+(sinDouble t)^2+(sinDouble p)^2+
      2*sinDouble q*sinDouble t*cosDouble p+
      2*sinDouble t*sinDouble p*cosDouble q+
      2*sinDouble p*sinDouble q*cosDouble t = 0 := by
  have h₁ := tangent_weight_row hp ht h
  have h₂ := tangent_weight_row hq hp (by linarith only [h, mul_comm p q, mul_comm q t, mul_comm t p] :
    q*t+t*p+p*q=1)
  have h₃ := tangent_weight_row ht hq (by linarith only [h] : t*p+p*q+q*t=1)
  linear_combination sinDouble q*h₁ + sinDouble t*h₂ + sinDouble p*h₃

/-- Three unit vectors cannot have all three pairwise dot products
strictly below the tangent comparisons. -/
private theorem tangent_dot_exclusion {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t)
    (h : p*q+q*t+t*p=1) {x y z : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    (hxy : planeDot x y < cosDouble p) (hyz : planeDot y z < cosDouble q)
    (hzx : planeDot z x < cosDouble t) : False := by
  let a := sinDouble q
  let b := sinDouble t
  let c := sinDouble p
  have ha : 0 < a := by unfold a sinDouble; positivity
  have hb : 0 < b := by unfold b sinDouble; positivity
  have hc : 0 < c := by unfold c sinDouble; positivity
  have hpos : 0 ≤ a^2+b^2+c^2+
      2*a*b*planeDot x y+2*b*c*planeDot y z+2*c*a*planeDot z x := by
    have hx' : planeDot x x = 1 := by rw [planeDot_norm_sq,hx]; norm_num
    have hy' : planeDot y y = 1 := by rw [planeDot_norm_sq,hy]; norm_num
    have hz' : planeDot z z = 1 := by rw [planeDot_norm_sq,hz]; norm_num
    have hn₁ := sq_nonneg (a*x.re+b*y.re+c*z.re)
    have hn₂ := sq_nonneg (a*x.im+b*y.im+c*z.im)
    unfold planeDot at hx' hy' hz' ⊢
    linear_combination (norm := skip) hn₁ + hn₂ + a^2*hx' + b^2*hy' + c^2*hz'
    ring_nf
    exact le_rfl
  have hzero := tangent_quadratic hp hq ht h
  change a^2+b^2+c^2+2*a*b*cosDouble p+2*b*c*cosDouble q+2*c*a*cosDouble t=0 at hzero
  linarith [mul_lt_mul_of_pos_left hxy (show 0 < 2*a*b by positivity),
    mul_lt_mul_of_pos_left hyz (show 0 < 2*b*c by positivity),
    mul_lt_mul_of_pos_left hzx (show 0 < 2*c*a by positivity)]

private noncomputable def cosineEstimate (p q D : ℝ) := (p^2+q^2-D^2)/(2*p*q)

private theorem cosine_mono_left {p P q D : ℝ}
    (hp : 0 < p) (hP : p ≤ P) (hq : 0 < q) (hD : q ≤ D) :
    cosineEstimate p q D ≤ cosineEstimate P q D := by
  have hP' := hp.trans_le hP
  have hD' : q^2 ≤ D^2 := pow_le_pow_left₀ hq.le hD 2
  have hfactor : 0 ≤ p*P-q^2+D^2 := by nlinarith [mul_pos hp hP']
  unfold cosineEstimate
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h := mul_nonneg (mul_nonneg (show 0 ≤ 2*q by positivity) (sub_nonneg.mpr hP)) hfactor
  nlinarith only [h]

private theorem cosine_mono_right {q Q p D : ℝ}
    (hq : 0 < q) (hQ : q ≤ Q) (hp : 0 < p) (hD : p ≤ D) :
    cosineEstimate p q D ≤ cosineEstimate p Q D := by
  have hsym (x y : ℝ) : cosineEstimate x y D = cosineEstimate y x D := by
    unfold cosineEstimate
    congr 1 <;> ring
  rw [hsym p q, hsym p Q]
  exact cosine_mono_left hq hQ hp hD

private noncomputable def unitDirection (x : ℂ) : ℂ :=
  (((‖x‖)⁻¹:ℝ):ℂ)*x

private theorem unitDirection_norm {x : ℂ} (hx : 0 < ‖x‖) : ‖unitDirection x‖=1 := by
  unfold unitDirection
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ hx.ne']

private theorem unitDirection_dot (x y : ℂ) :
    planeDot (unitDirection x) (unitDirection y) = planeDot x y/(‖x‖*‖y‖) := by
  simp only [planeDot, unitDirection, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The pairwise comparison obtained by moving both distances from the
common point out to their enlarged radii. -/
private theorem common_point_pair {a b h : ℝ} {x y : ℂ}
    (ha : h < a) (hb : h < b) (hh : 0 ≤ h)
    (hx : ‖x‖ ≤ a+h) (hy : ‖y‖ ≤ b+h) (hsep : a+b ≤ dist x y) :
    0 < ‖x‖ ∧ 0 < ‖y‖ ∧
      planeDot (unitDirection x) (unitDirection y) ≤ 1-2*a*b/((a+h)*(b+h)) := by
  have ha' : 0 < a := hh.trans_lt ha
  have hb' : 0 < b := hh.trans_lt hb
  have hx' : 0 < ‖x‖ := by
    by_contra! hn
    have hz : x=0 := norm_le_zero_iff.mp hn
    subst x
    rw [dist_zero_left] at hsep
    linarith
  have hy' : 0 < ‖y‖ := by
    by_contra! hn
    have hz : y=0 := norm_le_zero_iff.mp hn
    subst y
    rw [dist_zero_right] at hsep
    linarith
  refine ⟨hx',hy',?_⟩
  have hs := pow_le_pow_left₀ (show 0 ≤ a+b by positivity) hsep 2
  rw [dist_sq_dot] at hs
  have hd : planeDot (unitDirection x) (unitDirection y) ≤ cosineEstimate ‖x‖ ‖y‖ (a+b) := by
    rw [unitDirection_dot,cosineEstimate]
    have he : planeDot x y/(‖x‖*‖y‖) = (2*planeDot x y)/(2*‖x‖*‖y‖) := by
      field_simp [hx'.ne',hy'.ne']
    rw [he]
    apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hlarge := (cosine_mono_left hx' hx hy' (show ‖y‖ ≤ a+b by linarith)).trans
    (cosine_mono_right hy' hy (show 0 < a+h by positivity) (show a+h ≤ a+b by linarith))
  have he : cosineEstimate (a+h) (b+h) (a+b) = 1-2*a*b/((a+h)*(b+h)) := by
    unfold cosineEstimate
    field_simp [show a+h ≠ 0 by positivity,show b+h ≠ 0 by positivity]
    ring
  exact (hd.trans hlarge).trans_eq he

private theorem critical_cot_sq {u v w S Z : ℝ} (hZ : Z ≠ 0)
    (hs : S^2=u*v+v*w+w*u) (hz : Z=u+v+w+2*S) :
    ((u+v+S)/Z)^2 = Z⁻¹*u+Z⁻¹*v+(Z⁻¹*u)*(Z⁻¹*v) := by
  field_simp [hZ]
  rw [hz]
  linear_combination hs

private theorem critical_cot_sum {u v w S Z : ℝ} (hZ : Z ≠ 0)
    (hs : S^2=u*v+v*w+w*u) (hz : Z=u+v+w+2*S) :
    ((u+v+S)/Z)*((v+w+S)/Z)+((v+w+S)/Z)*((w+u+S)/Z)+
      ((w+u+S)/Z)*((u+v+S)/Z)=1 := by
  field_simp [hZ]
  rw [hz]
  linear_combination -hs

private theorem strict_pair_critical {a b h k p D : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 ≤ h) (hk : h < k)
    (hp : p^2 = k*a⁻¹+k*b⁻¹+(k*a⁻¹)*(k*b⁻¹))
    (hpair : D ≤ 1-2*a*b/((a+h)*(b+h))) :
    D < cosDouble p := by
  have hk' : 0 < k := hh.trans_lt hk
  have hpos : 0 < (a+h)*(b+h) := by positivity
  have hhprod : (a+h)*(b+h) < (a+k)*(b+k) := by
    exact (mul_lt_mul_of_pos_right (show a+h < a+k by linarith) (show 0 < b+h by positivity)).trans_le
      (mul_le_mul_of_nonneg_left (show b+h ≤ b+k by linarith) (show 0 ≤ a+k by positivity))
  have he : (a+k)*(b+k) = a*b*(1+p^2) := by
    rw [hp]
    field_simp [ha.ne',hb.ne']
    ring
  have hp' : 0 < 1+p^2 := by positivity
  have he' : 2*a*b/((a+k)*(b+k)) = 2/(1+p^2) := by
    rw [he]
    field_simp [ha.ne',hb.ne',hp'.ne']
  have hf := div_lt_div_of_pos_left (show 0 < 2*a*b by positivity) hpos hhprod
  rw [he'] at hf
  unfold cosDouble
  have hid : (p^2-1)/(1+p^2) = 1-2/(1+p^2) := by
    field_simp [hp'.ne']
    ring
  linarith

/-- Three separated discs with a common point after a positive additive
enlargement must pass the curvature inequality. Translate the common
point to zero. This proof uses a rational Gram comparison at the critical
enlargement, avoiding choices of oriented angle representatives. -/
theorem triple_clearance_necessary {a b c h : ℝ} {x y z : ℂ}
    (hh : 0 < h) (ha : h < a) (hb : h < b) (hc : h < c)
    (hx : ‖x‖ ≤ a+h) (hy : ‖y‖ ≤ b+h) (hz : ‖z‖ ≤ c+h)
    (hxy : a+b ≤ dist x y) (hyz : b+c ≤ dist y z) (hzx : c+a ≤ dist z x) :
    h⁻¹ ≤ a⁻¹+b⁻¹+c⁻¹+2*Real.sqrt (a⁻¹*b⁻¹+b⁻¹*c⁻¹+c⁻¹*a⁻¹) := by
  let u := a⁻¹
  let v := b⁻¹
  let w := c⁻¹
  have ha' := hh.trans ha
  have hb' := hh.trans hb
  have hc' := hh.trans hc
  have hu : 0 < u := inv_pos.mpr ha'
  have hv : 0 < v := inv_pos.mpr hb'
  have hw : 0 < w := inv_pos.mpr hc'
  let S := Real.sqrt (u*v+v*w+w*u)
  let Z := u+v+w+2*S
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have hS : S^2=u*v+v*w+w*u := Real.sq_sqrt (by positivity)
  have hZ : 0 < Z := by dsimp [Z]; positivity
  change h⁻¹ ≤ Z
  by_contra! hbad
  have hk : h < Z⁻¹ := by
    apply (lt_inv_comm₀ hh hZ).mpr
    simpa using hbad
  let p := (u+v+S)/Z
  let q := (v+w+S)/Z
  let t := (w+u+S)/Z
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hs₁ : p^2=Z⁻¹*u+Z⁻¹*v+(Z⁻¹*u)*(Z⁻¹*v) :=
    critical_cot_sq hZ.ne' hS rfl
  have hs₂ : q^2=Z⁻¹*v+Z⁻¹*w+(Z⁻¹*v)*(Z⁻¹*w) :=
    critical_cot_sq (u := v) (v := w) (w := u) hZ.ne' (by linarith only [hS]) (by dsimp [Z]; ring)
  have hs₃ : t^2=Z⁻¹*w+Z⁻¹*u+(Z⁻¹*w)*(Z⁻¹*u) :=
    critical_cot_sq (u := w) (v := u) (w := v) hZ.ne' (by linarith only [hS]) (by dsimp [Z]; ring)
  obtain ⟨hxn,hyn,hp'⟩ := common_point_pair ha hb hh.le hx hy hxy
  obtain ⟨_,hzn,hq'⟩ := common_point_pair hb hc hh.le hy hz hyz
  obtain ⟨_,_,ht'⟩ := common_point_pair hc ha hh.le hz hx hzx
  exact tangent_dot_exclusion hp hq ht (critical_cot_sum hZ.ne' hS rfl)
    (unitDirection_norm hxn) (unitDirection_norm hyn) (unitDirection_norm hzn)
    (strict_pair_critical ha' hb' hh.le hk hs₁ hp')
    (strict_pair_critical hb' hc' hh.le hk hs₂ hq')
    (strict_pair_critical hc' ha' hh.le hk hs₃ ht')

end GlobalOptimality

end
