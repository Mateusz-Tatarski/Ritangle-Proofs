import GlobalOptimality.AdditiveGeometry

/-! # Orientation and adjacency at additive Voronoi vertices

The rays to the tangent discs of an empty support circle are distinct.
Their cyclic order agrees with the orientation of the centres, even
for unequal radii. This permits the use of the envelope of radial
comparisons to select the directed sides of each support polygon.
-/

namespace GlobalOptimality.SupportedPacking
open Set Metric
noncomputable section

variable {A : Arrangement} {ι : Type} (P : SupportedPacking A ι)

def det (x y : ℂ) : ℝ := x.re*y.im - x.im*y.re

def turn (x y z : ℂ) : ℝ := det (y-x) (z-x)

theorem turn_cyclic (x y z : ℂ) : turn x y z = turn y z x := by
  simp only [turn,det,Complex.sub_re,Complex.sub_im]
  ring

theorem turn_swap (x y z : ℂ) : turn x y z = -turn x z y := by
  simp only [turn,det,Complex.sub_re,Complex.sub_im]
  ring

theorem turn_translate (x y z t : ℂ) : turn (t+x) (t+y) (t+z) = turn x y z := by
  simp [turn]

theorem turn_scale (x y z : ℂ) (r : ℝ) :
    turn (r • x) (r • y) (r • z) = r^2 * turn x y z := by
  simp [turn,det]
  ring

theorem dot_linear (x y z : ℂ) (t : ℝ) :
    planeDot x (y + t • (z-y)) = planeDot x y + t * (planeDot x z - planeDot x y) := by
  simp [planeDot]
  ring

theorem turn_zero_line {x y z : ℂ} (hne : x ≠ y) (h : turn x y z = 0) :
    ∃ t : ℝ, z = x + t • (y-x) := by
  simp only [turn,det,Complex.sub_re,Complex.sub_im] at h
  by_cases hr : y.re = x.re
  · have hi : y.im - x.im ≠ 0 := sub_ne_zero.mpr (fun he => hne (Complex.ext hr.symm he.symm))
    refine ⟨(z.im-x.im)/(y.im-x.im), Complex.ext ?_ ?_⟩
    · rw [Complex.add_re,Complex.smul_re,smul_eq_mul,Complex.sub_re,hr,sub_self,mul_zero,add_zero]
      rw [hr,sub_self,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at h
      exact (sub_eq_zero.mp (h.resolve_left hi))
    · rw [Complex.add_im,Complex.smul_im,smul_eq_mul,Complex.sub_im]
      field_simp
      ring
  · have hr' := sub_ne_zero.mpr hr
    refine ⟨(z.re-x.re)/(y.re-x.re), Complex.ext ?_ ?_⟩
    · rw [Complex.add_re,Complex.smul_re,smul_eq_mul,Complex.sub_re]
      field_simp
      ring
    · rw [Complex.add_im,Complex.smul_im,smul_eq_mul,Complex.sub_im]
      field_simp
      linarith

/-- Three points with strictly separating supports cannot be collinear. -/
theorem turn_ne_zero {x y z u v w : ℂ}
    (hxy : planeDot u y < planeDot u x) (hxz : planeDot u z < planeDot u x)
    (hyx : planeDot v x < planeDot v y) (hyz : planeDot v z < planeDot v y)
    (hzx : planeDot w x < planeDot w z) (hzy : planeDot w y < planeDot w z) :
    turn x y z ≠ 0 := by
  intro h
  obtain ⟨t,rfl⟩ := turn_zero_line (fun he => hxy.ne (congrArg (planeDot u) he.symm)) h
  rw [dot_linear] at hxz hyz hzx hzy
  have ht : 0 < t := by
    by_contra! ht
    nlinarith only [hxz, mul_nonneg_of_nonpos_of_nonpos ht (sub_nonpos.mpr hxy.le)]
  have ht' : t < 1 := by
    by_contra! ht'
    nlinarith only [hyz, mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hyx.le)]
  rcases le_total (planeDot w x) (planeDot w y) with h | h
  · nlinarith only [hzy, mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr h)]
  · nlinarith only [hzx, mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr h)]

theorem turn_sign {f : ℝ → ℝ} (hf : Continuous f) (hne : ∀ t ∈ Icc (0:ℝ) 1, f t ≠ 0) :
    0 < f 0 ↔ 0 < f 1 := by
  constructor
  · intro hp
    by_contra! h
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn
      (show 0 ∈ Icc (f 1) (f 0) from ⟨h,hp.le⟩)
    exact hne t ht he
  · intro hp
    by_contra! h
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
      (show 0 ∈ Icc (f 0) (f 1) from ⟨h,hp.le⟩)
    exact hne t ht he

/-- The unit ray from the support centre to a tangent disc. -/
def out (z : ℂ) (r : ℝ) (a : Address ι) : ℂ :=
  (P.size a + r)⁻¹ • (P.position a - z)

theorem tangent_len {r : ℝ} (hs : P.LocalSupport r) (a : Address ι) :
    0 < P.size a + r := add_pos_of_pos_of_nonneg (P.size_pos a) hs.nonneg

theorem out_norm {z : ℂ} {r : ℝ} (hs : P.LocalSupport r)
    {a : Address ι} (ha : P.tangent z r a) : ‖P.out z r a‖ = 1 := by
  unfold out
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (P.tangent_len hs a)),
    ← dist_eq_norm,dist_comm,ha,inv_mul_cancel₀ (P.tangent_len hs a).ne']

theorem out_mul {z : ℂ} {r : ℝ} (hs : P.LocalSupport r) (a : Address ι) :
    (P.size a + r) • P.out z r a = P.position a - z := by
  rw [out,smul_inv_smul₀ (P.tangent_len hs a).ne']

theorem out_pair {z : ℂ} {r : ℝ} (hs : P.LocalSupport r)
    {a d : Address ι} (hne : a ≠ d) (ha : P.tangent z r a) (hd : P.tangent z r d) :
    planeDot (P.out z r a) (P.out z r d) < 1 := by
  have h := P.support_dot hs hne ha hd
  rw [← P.out_mul hs a, ← P.out_mul hs d] at h
  have h₀ := P.tangent_len hs a
  have h₁ := P.tangent_len hs d
  have he : planeDot ((P.size a + r) • P.out z r a) ((P.size d + r) • P.out z r d) =
      (P.size a + r) * ((P.size d + r) * planeDot (P.out z r a) (P.out z r d)) := by
    simp [planeDot]
    ring
  rw [he] at h
  have hx := (mul_lt_mul_iff_right₀ h₀).mp h
  apply (mul_lt_mul_iff_right₀ h₁).mp
  linarith [P.size_pos d]

theorem out_separate {z : ℂ} {r : ℝ} (hs : P.LocalSupport r)
    {a d : Address ι} (hne : a ≠ d) (ha : P.tangent z r a) (hd : P.tangent z r d)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    planeDot (P.out z r a) ((1-t) • (P.position d - z) + t • P.out z r d) <
      planeDot (P.out z r a) ((1-t) • (P.position a - z) + t • P.out z r a) := by
  have h₁ := P.support_dot hs hne ha hd
  have h₂ := P.out_pair hs hne ha hd
  have he : planeDot (P.out z r a) (P.position d - z) < r := by
    rw [← P.out_mul hs a] at h₁
    have hx : planeDot ((P.size a+r) • P.out z r a) (P.position d - z) =
      (P.size a+r) * planeDot (P.out z r a) (P.position d - z) := by
      simp [planeDot]
      ring
    rw [hx] at h₁
    exact (mul_lt_mul_iff_right₀ (P.tangent_len hs a)).mp h₁
  have hb : planeDot (P.out z r a) (P.out z r a) = 1 := by
    rw [planeDot_norm_sq,P.out_norm hs ha,one_pow]
  have hx : planeDot (P.out z r a) (P.position a - z) = P.size a + r := by
    rw [← P.out_mul hs a]
    have h₃ := hb
    simp [planeDot] at h₃ ⊢
    linarith [congrArg (fun x => (P.size a+r) * x) h₃]
  have hlin (u v w : ℂ) : planeDot u ((1-t) • v + t • w) =
      (1-t) * planeDot u v + t * planeDot u w := by
    simp [planeDot]
    ring
  rw [hlin,hlin,hb,hx]
  have h₃ : planeDot (P.out z r a) (P.position d - z) < P.size a + r := by
    linarith [P.size_pos a]
  rcases ht.1.eq_or_lt with h | h
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₃ (by linarith))
      (mul_le_mul_of_nonneg_left h₂.le ht.1)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₃.le (sub_nonneg.mpr ht.2))
      (mul_lt_mul_of_pos_left h₂ h)

theorem tangent_order {z : ℂ} {r : ℝ} (hs : P.LocalSupport r)
    {a d e : Address ι} (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e)
    (ha : P.tangent z r a) (hd : P.tangent z r d) (he : P.tangent z r e) :
    0 < turn (P.position a) (P.position d) (P.position e) ↔
      0 < turn (P.out z r a) (P.out z r d) (P.out z r e) := by
  let g := fun i (t : ℝ) => (1-t) • (P.position i - z) + t • P.out z r i
  let f := fun t => turn (g a t) (g d t) (g e t)
  have hf : Continuous f := by unfold f g turn det; fun_prop
  have hn : ∀ t ∈ Icc (0:ℝ) 1, f t ≠ 0 := by
    intro t ht
    exact turn_ne_zero (P.out_separate hs had ha hd ht) (P.out_separate hs hae ha he ht)
      (P.out_separate hs had.symm hd ha ht) (P.out_separate hs hde hd he ht)
      (P.out_separate hs hae.symm he ha ht) (P.out_separate hs hde.symm he hd ht)
  have h₁ : f 0 = turn (P.position a) (P.position d) (P.position e) := by
    simp [f,g,turn]
  have h₂ : f 1 = turn (P.out z r a) (P.out z r d) (P.out z r e) := by
    simp [f,g]
  rw [← h₁, ← h₂]
  exact turn_sign hf hn

/-- Derivative of the affine radial comparison along positive rotation
of the unit circle about the cell centre. -/
def slope (a d : Address ι) (u : ℂ) : ℝ := planeDot (Complex.I * u) (P.gradient a d)

theorem slope_formula {z : ℂ} {r : ℝ} (hs : P.LocalSupport r)
    {a d : Address ι} (had : a ≠ d) (ha : P.tangent z r a) (hd : P.tangent z r d) :
    P.slope a d (P.direction a z) =
      -det (P.out z r a) (P.out z r d) /
        ((P.size a + r) * (1 - planeDot (P.out z r a) (P.out z r d))) := by
  let x := P.out z r a
  let y := P.out z r d
  let u := P.size a + r
  let v := P.size d + r
  have hu : 0 < u := P.tangent_len hs a
  have hv : 0 < v := P.tangent_len hs d
  have hc : 0 < 1 - planeDot x y := sub_pos.mpr (P.out_pair hs had ha hd)
  have hx : P.direction a z = -x := by
    unfold x out direction
    rw [ha,← smul_neg,neg_sub]
  have hy : P.position d - P.position a = v • y - u • x := by
    unfold u v x y
    rw [P.out_mul hs a,P.out_mul hs d,sub_sub_sub_cancel_right]
  have hlim : P.limit a d = 2*u*v*(1-planeDot x y) := by
    have h := dist_sq_dot (P.position a-z) (P.position d-z)
    rw [dist_eq_norm,sub_sub_sub_cancel_right,← dist_eq_norm,
      ← dist_eq_norm,← dist_eq_norm,dist_comm (P.position a) z,dist_comm (P.position d) z,ha,hd] at h
    have hdot : planeDot (P.position a-z) (P.position d-z) = u*v*planeDot x y := by
      rw [← P.out_mul hs a,← P.out_mul hs d]
      unfold u v x y
      simp [planeDot]
      ring
    rw [hdot] at h
    unfold limit
    dsimp [u,v] at h ⊢
    linarith
  rw [slope,hx,gradient,hy,hlim]
  have hl : planeDot (Complex.I * (-x)) ((2 / (2*u*v*(1-planeDot x y)) : ℝ) • (v • y - u • x)) =
      (2 / (2*u*v*(1-planeDot x y))) * (-v * det x y) := by
    simp only [planeDot,det,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.neg_re,Complex.neg_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.sub_re,
      Complex.sub_im]
    ring
  rw [hl]
  change _ = -det x y / (u*(1-planeDot x y))
  field_simp

theorem unit_turn_formula {x y z : ℂ} (hx : ‖x‖ = 1) :
    turn x y z = det x y * (1-planeDot x z) - det x z * (1-planeDot x y) := by
  have h := planeDot_norm_sq x
  rw [hx,one_pow] at h
  simp only [turn,det,planeDot,Complex.sub_re,Complex.sub_im] at h ⊢
  linear_combination -(y.re*z.im-y.im*z.re) * h

theorem slope_order {z : ℂ} {r : ℝ} (hs : P.LocalSupport r)
    {a d e : Address ι} (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e)
    (ha : P.tangent z r a) (hd : P.tangent z r d) (he : P.tangent z r e) :
    P.slope a d (P.direction a z) < P.slope a e (P.direction a z) ↔
      0 < turn (P.position a) (P.position d) (P.position e) := by
  rw [P.slope_formula hs had ha hd,P.slope_formula hs hae ha he,
    P.tangent_order hs had hae hde ha hd he,unit_turn_formula (P.out_norm hs ha)]
  have hu := P.tangent_len hs a
  have hv := sub_pos.mpr (P.out_pair hs had ha hd)
  have hw := sub_pos.mpr (P.out_pair hs hae ha he)
  rw [div_lt_div_iff₀ (mul_pos hu hv) (mul_pos hu hw)]
  constructor
  · intro h
    apply pos_of_mul_pos_right _ hu.le
    linarith only [h]
  · intro h
    linarith only [mul_pos hu h]

theorem slope_injective {z : ℂ} {r : ℝ} (hs : P.LocalSupport r)
    {a d e : Address ι} (had : a ≠ d) (hae : a ≠ e)
    (ha : P.tangent z r a) (hd : P.tangent z r d) (he : P.tangent z r e)
    (h : P.slope a d (P.direction a z) = P.slope a e (P.direction a z)) : d = e := by
  by_contra hne
  have hc := turn_ne_zero (P.out_separate hs had ha hd ⟨le_rfl,zero_le_one⟩)
    (P.out_separate hs hae ha he ⟨le_rfl,zero_le_one⟩)
    (P.out_separate hs had.symm hd ha ⟨le_rfl,zero_le_one⟩)
    (P.out_separate hs hne hd he ⟨le_rfl,zero_le_one⟩)
    (P.out_separate hs hae.symm he ha ⟨le_rfl,zero_le_one⟩)
    (P.out_separate hs (Ne.symm hne) he hd ⟨le_rfl,zero_le_one⟩)
  simp [turn] at hc
  have h₁ := (P.slope_order hs had hae hne ha hd he).not.mp h.not_lt
  have h₂ := (P.slope_order hs hae had (Ne.symm hne) ha he hd).not.mp h.not_gt
  rw [turn_swap] at h₂
  exact hc (by unfold turn at h₁ h₂; linarith)

open Filter
open scoped Topology

def rot (u : ℂ) (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I) * u

theorem rot_zero (u : ℂ) : rot u 0 = u := by simp [rot]

theorem rot_norm (u : ℂ) (t : ℝ) : ‖rot u t‖ = ‖u‖ := by simp [rot,Complex.norm_exp]

theorem rot_cont (u : ℂ) : Continuous (rot u) := by unfold rot; fun_prop

theorem score_deriv (a d : Address ι) (u : ℂ) (t : ℝ) :
    HasDerivAt (fun x => P.score a d (rot u x)) (P.slope a d (rot u t)) t := by
  have h : (fun x => P.score a d (rot u x)) = fun x =>
      Real.cos x * planeDot u (P.gradient a d) +
      Real.sin x * planeDot (Complex.I * u) (P.gradient a d) + P.intercept a d := by
    ext x
    simp only [score,rot,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,planeDot,Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [h]
  have hd := (((Real.hasDerivAt_cos t).mul_const (planeDot u (P.gradient a d))).add
    ((Real.hasDerivAt_sin t).mul_const (planeDot (Complex.I * u) (P.gradient a d)))).add_const
    (P.intercept a d)
  convert hd using 1
  simp only [slope,rot,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,planeDot,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem sign_left {f : ℝ → ℝ} {x r : ℝ} (h : HasDerivAt f r x) (hr : r < 0) :
    ∀ᶠ t in 𝓝[<] x, f x < f t := by
  have h₁ := (h.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x)).eventually
    (eventually_lt_nhds hr)
  filter_upwards [h₁,self_mem_nhdsWithin] with t ht ht'
  have h₂ : t < x := ht'
  rw [slope_def_field] at ht
  exact sub_pos.mp ((div_neg_iff.mp ht).resolve_right (fun h => h.2.asymm (sub_neg.mpr h₂))).1

theorem sign_right {f : ℝ → ℝ} {x r : ℝ} (h : HasDerivAt f r x) (hr : r < 0) :
    ∀ᶠ t in 𝓝[>] x, f t < f x := by
  have h₁ := (h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).eventually
    (eventually_lt_nhds hr)
  filter_upwards [h₁,self_mem_nhdsWithin] with t ht ht'
  have h₂ : x < t := ht'
  rw [slope_def_field] at ht
  exact sub_neg.mp ((div_neg_iff.mp ht).resolve_left (fun h => h.2.asymm (sub_pos.mpr h₂))).1

theorem score_continuous (a d : Address ι) : Continuous (P.score a d) := by
  unfold score planeDot
  fun_prop

theorem score_negative {a d : Address ι} (had : a ≠ d) :
    ∃ u, ‖u‖ = 1 ∧ P.score a d u < 0 := by
  let v := P.gradient a d
  have h : (P.intercept a d)^2 < ‖v‖^2 := by
    rw [← sub_pos]
    exact (P.gradient_identity a d).symm ▸ div_pos (by norm_num) (P.limit_pos had)
  have hv : 0 < ‖v‖ := by nlinarith [norm_nonneg v,sq_nonneg (P.intercept a d)]
  let u := -(‖v‖⁻¹ • v)
  refine ⟨u, ?_, ?_⟩
  · unfold u
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']
  · have hdot : planeDot u v = -‖v‖ := by
      have h₁ := planeDot_norm_sq v
      unfold u
      simp [planeDot] at h₁ ⊢
      field_simp
      linarith
    change planeDot u v + P.intercept a d < 0
    rw [hdot]
    nlinarith

theorem rot_reaches {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ t : ℝ, t < 0 ∧ rot u t = v := by
  have h : ‖v/u‖ = 1 := by rw [norm_div,hu,hv,one_div,inv_one]
  let t := Complex.arg (v/u) - 2*Real.pi
  refine ⟨t,by unfold t; linarith [Complex.arg_le_pi (v/u),Real.pi_pos],?_⟩
  have h₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu];norm_num)
  have he := Complex.norm_mul_exp_arg_mul_I (v/u)
  rw [h,Complex.ofReal_one,one_mul] at he
  unfold rot t
  rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.exp_two_pi_mul_I,div_one,he,div_mul_cancel₀ _ h₀]

/-- The first switch on a clockwise arc of the radial envelope.
The derivative at every initial tie singles out the same winner. -/
theorem first_switch {J : Type} (F : Finset J) (g : J → ℝ → ℝ)
    (hc : ∀ j ∈ F, Continuous (g j))
    (h0 : ∀ j ∈ F, 0 ≤ g j 0)
    (hs : ∀ j ∈ F, g j 0 = 0 → ∃ r < 0, HasDerivAt (g j) r 0)
    (hbad : ∃ t < 0, ∃ j ∈ F, g j t < 0) :
    ∃ t < 0, (∀ s ∈ Icc t 0, ∀ j ∈ F, 0 ≤ g j s) ∧
      (∃ j ∈ F, g j t = 0) ∧
      (∀ j ∈ F, g j t = 0 → ∀ r, HasDerivAt (g j) r t → 0 ≤ r) := by
  let B := {x : ℝ | x < 0 ∧ ∃ j ∈ F, g j x < 0}
  have hn : B.Nonempty := hbad
  have hbd : BddAbove B := ⟨0,fun _ hx => hx.1.le⟩
  have hleft : ∀ᶠ s in 𝓝[<] (0:ℝ), ∀ j ∈ F, 0 ≤ g j s := by
    apply (eventually_all_finset F).mpr
    intro j hj
    rcases (h0 j hj).eq_or_lt with he | he
    · obtain ⟨r,hr,h⟩ := hs j hj he.symm
      filter_upwards [sign_left h hr] with s hs'
      exact he.trans_le hs'.le
    · exact ((hc j hj).continuousAt.continuousWithinAt.eventually
        (eventually_gt_nhds he)).mono fun _ h => h.le
  obtain ⟨b,hb,hbl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hleft
  have ht : sSup B < 0 := by
    refine (csSup_le hn (show ∀ x ∈ B, x ≤ b from ?_)).trans_lt hb
    intro x hx
    by_contra! h
    obtain ⟨j,hj,hxj⟩ := hx.2
    exact hxj.not_ge (hbl ⟨h,hx.1⟩ j hj)
  have hB (s : ℝ) (h : s ∈ Icc (sSup B) 0) (j : J) (hj : j ∈ F) : 0 ≤ g j s := by
    by_contra! hn'
    have h₁ : s < 0 := lt_of_le_of_ne h.2 fun he => hn'.not_ge (he ▸ h0 j hj)
    have ho : IsOpen ({x | g j x < 0} ∩ Iio (0:ℝ)) :=
      (isOpen_lt (hc j hj) continuous_const).inter isOpen_Iio
    have h₂ : s ∈ {x | g j x < 0} ∩ Iio (0:ℝ) := ⟨hn',h₁⟩
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h₂)
    have h₃ := hball (show s+r/2 ∈ ball s r by
      rw [mem_ball,Real.dist_eq,abs_of_pos (by linarith : 0 < s+r/2-s)]
      linarith)
    have h₄ : s+r/2 ∈ B := ⟨h₃.2,j,hj,h₃.1⟩
    linarith [le_csSup hbd h₄,h.1]
  refine ⟨sSup B,ht,hB,?_,?_⟩
  · by_contra h
    have hh : ∀ᶠ x in 𝓝 (sSup B), ∀ j ∈ F, 0 < g j x := by
      apply (eventually_all_finset F).mpr
      intro j hj
      exact (hc j hj).continuousAt.eventually (eventually_gt_nhds
        (lt_of_le_of_ne (hB _ ⟨le_rfl,ht.le⟩ j hj) (fun he => h ⟨j,hj,he.symm⟩)))
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hh
    obtain ⟨s,hs,hx⟩ := exists_lt_of_lt_csSup hn (show sSup B-r < sSup B by linarith)
    have h₁ : s ∈ ball (sSup B) r := by
      rw [mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith,by linarith [le_csSup hbd hs]⟩
    obtain ⟨j,hj,hj'⟩ := hs.2
    exact hj'.not_gt (hball h₁ j hj)
  · intro j hj h r hr
    by_contra! hn'
    have hh := sign_right hr hn'
    obtain ⟨s,hs,hs'⟩ := ((hh.and (eventually_lt_nhds ht |>.filter_mono nhdsWithin_le_nhds)).and
      self_mem_nhdsWithin).exists
    exact (hs.1.trans_eq h).not_ge (hB _ ⟨hs'.le,hs.2.le⟩ j hj)

/-- A directed edge of the support polygon. All remaining tangent
centres lie strictly to its left. This works for any multiplicity. -/
structure DirectedSide (z : ℂ) (a d : Address ι) : Prop where
  distinct : a ≠ d
  left : a ∈ P.active z
  right : d ∈ P.active z
  third : ∃ e ∈ P.active z, a ≠ e ∧ d ≠ e
  positive : ∀ e ∈ P.active z, a ≠ e → d ≠ e →
    0 < turn (P.position a) (P.position d) (P.position e)

variable [Fintype ι]

theorem score_max {a : Address ι} {F : Finset (Address ι)}
    (hF : P.cell a = {z | ∀ d ∈ F, P.clearance a z ≤ P.clearance d z})
    (ha : a ∉ F) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ j ∈ F, 0 < P.score a j u := by
  obtain ⟨r,⟨hr,hy,hy'⟩,_⟩ := P.ray_boundary a u hu
  by_contra hn
  let s := r+1
  have hs : 0 < s := by unfold s; linarith
  have hcmp : P.position a + (s:ℂ)*u ∈ P.cell a := by
    rw [hF]
    intro d hd
    apply (P.score_bound (a := a) (d := d) (fun h => ha (h ▸ hd)) hu hs).mpr
    have hh : P.score a d u ≤ 0 := le_of_not_gt fun h => hn ⟨d,hd,h⟩
    exact hh.trans (by positivity)
  have hi := P.radial_interior hcmp (div_nonneg hr.le hs.le)
    ((div_lt_one hs).mpr (by unfold s; linarith : r < s))
  rw [add_sub_cancel_left,← mul_assoc,← Complex.ofReal_mul,div_mul_cancel₀ _ hs.ne'] at hi
  exact hy' hi

theorem score_active {a d : Address ι} (had : a ≠ d)
    {F : Finset (Address ι)} (hF : P.cell a = {z | ∀ e ∈ F, P.clearance a z ≤ P.clearance e z})
    (ha : a ∉ F) (u : ℂ) (hu : ‖u‖ = 1) (h : ∀ e ∈ F, P.score a e u ≤ P.score a d u) :
    ∃ z : ℂ, a ∈ P.active z ∧ d ∈ P.active z ∧ P.direction a z = u ∧
      ∀ e, a ≠ e → (e ∈ P.active z ↔ P.score a e u = P.score a d u) := by
  obtain ⟨j,hj,hj'⟩ := P.score_max hF ha u hu
  have hd := hj'.trans_le (h j hj)
  let r := 1 / P.score a d u
  have hr : 0 < r := by unfold r; positivity
  let z := P.position a + (r:ℂ)*u
  have heq : 1/r = P.score a d u := by unfold r; rw [one_div,one_div,inv_inv]
  have hz : z ∈ P.cell a := by
    rw [hF]
    intro e he
    apply (P.score_bound (a := a) (d := e) (fun hx => ha (hx ▸ he)) hu hr).mpr
    exact (h e he).trans_eq heq.symm
  have hza : dist z (P.position a) = r := by
    rw [dist_eq_norm,show z - P.position a = _ from add_sub_cancel_left _ _,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one]
  have hdir : P.direction a z = u := by
    unfold direction
    rw [hza, show z - P.position a = _ from add_sub_cancel_left _ _]
    change (r⁻¹:ℝ) • (r • u) = u
    exact inv_smul_smul₀ hr.ne' u
  have he (e : Address ι) (hne : a ≠ e) :
      e ∈ P.active z ↔ P.score a e u = P.score a d u := by
    rw [P.active_eq hz,P.score_tie hne hu hr,heq]
  exact ⟨z,hz,(he d had).mpr rfl,hdir,he⟩

omit [Fintype ι] in
theorem active_score {a d : Address ι} (had : a ≠ d)
    {z : ℂ} (ha : a ∈ P.active z) (hd : d ∈ P.active z) :
    ‖P.direction a z‖ = 1 ∧
      ∀ e, a ≠ e → P.score a e (P.direction a z) ≤ P.score a d (P.direction a z) ∧
        (e ∈ P.active z ↔ P.score a e (P.direction a z) = P.score a d (P.direction a z)) := by
  have h := (P.support_of_tie had ha hd).1
  unfold clearance at h
  have hr : 0 < dist z (P.position a) := by linarith [P.size_pos a]
  have hu := P.direction_norm hr
  have heq := (P.score_tie had hu hr).mp
    (by rw [P.direction_point hr]; exact (P.active_eq ha).mp hd)
  refine ⟨hu,fun e hne => ⟨?_,?_⟩⟩
  · rw [heq]
    apply (P.score_bound hne hu hr).mp
    rw [P.direction_point hr]
    exact ha e
  · rw [heq,← P.score_tie hne hu hr,P.direction_point hr]
    exact P.active_eq ha

/-- At a directed side the two-disc tie extends clockwise from
one support centre to another. At the second centre the same
segment has the opposite orientation. -/
theorem arc_opp {a d : Address ι} {z : ℂ} (h : P.DirectedSide z a d) :
    ∃ w, w ≠ z ∧ P.DirectedSide w d a ∧ ∃ t < 0, P.direction a w = rot (P.direction a z) t ∧
      ∀ s ∈ Icc t 0, ∃ y, a ∈ P.active y ∧ d ∈ P.active y ∧
        P.direction a y = rot (P.direction a z) s := by
  classical
  let u := P.direction a z
  obtain ⟨hu,hscore⟩ := P.active_score h.distinct h.left h.right
  obtain ⟨hs,htan⟩ := P.support_active h.distinct h.left h.right
  obtain ⟨F,ha,hF⟩ := P.finite_cell a
  let J := F.erase d
  let g := fun e t => P.score a d (rot u t) - P.score a e (rot u t)
  have hne (e : Address ι) (he : e ∈ J) : a ≠ e ∧ d ≠ e := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp he
    exact ⟨fun h => ha (h ▸ h₂),Ne.symm h₁⟩
  have hc (e : Address ι) (_ : e ∈ J) : Continuous (g e) :=
    ((P.score_continuous a d).comp (rot_cont u)).sub ((P.score_continuous a e).comp (rot_cont u))
  have h0 (e : Address ι) (he : e ∈ J) : 0 ≤ g e 0 := by
    unfold g
    rw [rot_zero]
    exact sub_nonneg.mpr (hscore e (hne e he).1).1
  have hder (e : Address ι) (t : ℝ) :
      HasDerivAt (g e) (P.slope a d (rot u t) - P.slope a e (rot u t)) t :=
    (P.score_deriv a d u t).sub (P.score_deriv a e u t)
  have hh (e : Address ι) (he : e ∈ J) (heq : g e 0 = 0) :
      ∃ r < 0, HasDerivAt (g e) r 0 := by
    have he' := hne e he
    unfold g at heq
    rw [rot_zero] at heq
    have hz := (hscore e he'.1).2.mpr (sub_eq_zero.mp heq).symm
    refine ⟨_,?_,hder e 0⟩
    rw [rot_zero]
    apply sub_neg.mpr
    exact (P.slope_order hs.toLocalSupport h.distinct he'.1 he'.2 (htan a |>.mpr h.left)
      (htan d |>.mpr h.right) (htan e |>.mpr hz)).mpr (h.positive e hz he'.1 he'.2)
  have hb : ∃ t < 0, ∃ j ∈ J, g j t < 0 := by
    obtain ⟨v,hv,hv'⟩ := P.score_negative h.distinct
    obtain ⟨t,ht,he⟩ := rot_reaches hu hv
    obtain ⟨j,hj,hj'⟩ := P.score_max hF ha v hv
    refine ⟨t,ht,j,Finset.mem_erase.mpr ⟨fun h => ?_,hj⟩,?_⟩
    · exact hv'.not_gt (h ▸ hj')
    · unfold g
      rw [he]
      exact sub_neg.mpr (hv'.trans hj')
  obtain ⟨t,ht,hbound,⟨e,he,heq⟩,hsl⟩ := first_switch J g hc h0 hh hb
  have hmax (f : Address ι) (hf : f ∈ F) :
      P.score a f (rot u t) ≤ P.score a d (rot u t) := by
    by_cases heq : f = d
    · rw [heq]
    · exact sub_nonneg.mp (hbound t ⟨le_rfl,ht.le⟩ f (Finset.mem_erase.mpr ⟨heq,hf⟩))
  obtain ⟨w,hw,hw',hdir,hactive⟩ := P.score_active h.distinct hF ha (rot u t)
    ((rot_norm u t).trans hu) hmax
  obtain ⟨hE,hT⟩ := P.support_active h.distinct hw hw'
  have he' := hne e he
  have hwe := (hactive e he'.1).mpr (sub_eq_zero.mp heq).symm
  have hpos (f : Address ι) (hf : f ∈ P.active w) (hdf : d ≠ f) (haf : a ≠ f) :
      0 < turn (P.position d) (P.position a) (P.position f) := by
    have hsl' : P.slope a f (P.direction a w) < P.slope a d (P.direction a w) := by
      apply lt_of_le_of_ne
      · rw [hdir]
        by_contra! hneg
        have hd' := sign_right (hder f t) (sub_neg.mpr hneg)
        have heq' : g f t = 0 := sub_eq_zero.mpr ((hactive f haf).mp hf).symm
        obtain ⟨s,hs',hgt⟩ := ((hd'.and ((eventually_lt_nhds ht).filter_mono
          nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
        obtain ⟨y,hy,hy',_,_⟩ := P.score_active h.distinct hF ha (rot u s)
          ((rot_norm u s).trans hu) (by
            intro j hj
            by_cases hje : j = d
            · rw [hje]
            · exact sub_nonneg.mp (hbound s ⟨hgt.le,hs'.2.le⟩ j (Finset.mem_erase.mpr ⟨hje,hj⟩)))
        have hc' := ((P.active_score h.distinct hy hy').2 f haf).1
        rw [show P.direction a y = rot u s from by assumption] at hc'
        exact (hs'.1.trans_eq heq').not_ge (sub_nonneg.mpr hc')
      · exact fun heq => hdf (P.slope_injective hE.toLocalSupport haf h.distinct
          ((hT a).mpr hw) ((hT f).mpr hf) ((hT d).mpr hw') heq).symm
    exact (P.slope_order hE.toLocalSupport haf h.distinct hdf.symm
      ((hT a).mpr hw) ((hT f).mpr hf) ((hT d).mpr hw')).mp hsl' |>.trans_eq
      (turn_cyclic _ _ _ |>.trans (turn_cyclic _ _ _))
  refine ⟨w,?_,⟨h.distinct.symm,hw',hw,⟨e,hwe,he'.2,he'.1⟩,hpos⟩,t,ht,hdir,?_⟩
  · intro hweq
    have h₁ := hpos e hwe he'.2 he'.1
    rw [turn_cyclic,turn_swap] at h₁
    exact (h.positive e (hweq ▸ hwe) he'.1 he'.2).not_ge (by linarith)
  · intro s hs'
    obtain ⟨y,hy,hy',hdir',_⟩ := P.score_active h.distinct hF ha (rot u s)
      ((rot_norm u s).trans hu) (by
        intro j hj
        by_cases hje : j = d
        · rw [hje]
        · exact sub_nonneg.mp (hbound s hs' j (Finset.mem_erase.mpr ⟨hje,hj⟩)))
    exact ⟨y,hy,hy',hdir'⟩

theorem opposite_support {a d : Address ι} {z : ℂ} (h : P.DirectedSide z a d) :
    ∃ w, w ≠ z ∧ P.DirectedSide w d a := by
  obtain ⟨w,hw,hw',_⟩ := P.arc_opp h
  exact ⟨w,hw,hw'⟩

omit [Fintype ι] in
/-- When the support radius is smaller than b, the active direction
lies in an open semicircle facing the other tangent centre. -/
theorem intercept_bound {a d : Address ι} (had : a ≠ d) :
    P.intercept a d < 1 / (P.size a + P.b) := by
  unfold intercept
  rw [div_lt_div_iff₀ (P.limit_pos had) (add_pos (P.size_pos a) P.b_pos)]
  have h₀ := P.size_pos a
  have h₁ := P.size_pos d
  have h₂ : P.b ≤ P.size a := P.radius_ge _
  have h₃ := pow_le_pow_left₀ (add_nonneg h₀.le h₁.le) (P.separate had) 2
  unfold limit
  nlinarith only [h₃,mul_pos h₀ h₀,mul_pos h₀ P.b_pos,
    mul_nonneg (sub_nonneg.mpr h₂) h₁.le]

omit [Fintype ι] in
theorem active_score_bound {a d : Address ι} (had : a ≠ d)
    {z : ℂ} (ha : a ∈ P.active z) (hd : d ∈ P.active z) :
    1 / (P.size a + P.b) < P.score a d (P.direction a z) := by
  have h := P.support_of_tie had ha hd
  have hr : 0 < dist z (P.position a) := by
    have h₀ := h.1
    unfold clearance at h₀
    linarith [P.size_pos a]
  have hs := h.2.1
  unfold clearance at hs
  rw [(P.score_tie had (P.direction_norm hr) hr).mp
    (by rw [P.direction_point hr]; exact (P.active_eq ha).mp hd)]
  exact one_div_lt_one_div_of_lt hr (by linarith)

omit [Fintype ι] in
theorem score_interpolation (a d : Address ι) (u : ℂ) {θ t : ℝ}
    (hθ : 0 < θ) (hθ' : θ < Real.pi) (ht : t ∈ Icc 0 θ)
    {k : ℝ} (hk : P.intercept a d < k)
    (h₀ : k < P.score a d u) (h₁ : k < P.score a d (rot u θ)) :
    k < P.score a d (rot u t) := by
  let f := fun s => planeDot (rot u s) (P.gradient a d)
  have h (s : ℝ) : f s = Real.cos s * planeDot u (P.gradient a d) +
      Real.sin s * planeDot (Complex.I*u) (P.gradient a d) := by
    simp only [f,rot,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,planeDot,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  have he : Real.sin θ * f t =
      Real.sin (θ-t) * planeDot u (P.gradient a d) + Real.sin t * f θ := by
    rw [h t,h θ,Real.sin_sub]
    ring
  have h₂ := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.2) (by linarith [ht.1])
  have h₃ := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hθ'.le)
  have h₄ := Real.sin_add_le_sin_add_sin h₂ h₃
  rw [sub_add_cancel] at h₄
  have h₅ := Real.sin_pos_of_pos_of_lt_pi hθ hθ'
  unfold score at h₀ h₁ ⊢
  change k < f t + P.intercept a d
  apply lt_of_mul_lt_mul_left _ h₅.le
  have h₆ : 0 < Real.sin (θ-t) ∨ 0 < Real.sin t := by
    by_contra! hn
    linarith
  rcases h₆ with hp|hp
  · linarith only [he, mul_lt_mul_of_pos_left (sub_lt_iff_lt_add.mpr h₀) hp,
      mul_le_mul_of_nonneg_left (sub_lt_iff_lt_add.mpr h₁).le h₃,
      mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr hk.le)]
  · linarith only [he, mul_le_mul_of_nonneg_left (sub_lt_iff_lt_add.mpr h₀).le h₂,
      mul_lt_mul_of_pos_left (sub_lt_iff_lt_add.mpr h₁) hp,
      mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr hk.le)]

omit [Fintype ι] in
theorem score_tie_orientation {a d e : Address ι}
    (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e) {u : ℂ} (hu : ‖u‖ = 1)
    (h : 1 / (P.size a + P.b) < P.score a d u)
    (he : P.score a d u = P.score a e u) :
    P.slope a d u < P.slope a e u ↔ 0 < turn (P.position a) (P.position d) (P.position e) := by
  let s := 1 / P.score a d u
  have hp := add_pos (P.size_pos a) P.b_pos
  have hpos := (one_div_pos.mpr hp).trans h
  have hs : 0 < s := one_div_pos.mpr hpos
  have hs' : s < P.size a + P.b := by
    unfold s
    rw [div_lt_iff₀ hpos]
    linarith [((div_lt_iff₀ hp).mp h)]
  let z := P.position a + (s:ℂ)*u
  have hz : dist z (P.position a) = s := by
    rw [dist_eq_norm,show z - P.position a = _ from add_sub_cancel_left _ _,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,hu,mul_one]
  have hdir : P.direction a z = u := by
    unfold direction
    rw [hz,show z - P.position a = _ from add_sub_cancel_left _ _]
    change (s⁻¹:ℝ) • (s • u) = u
    exact inv_smul_smul₀ hs.ne' _
  have h₁ : P.clearance a z = P.clearance d z :=
    (P.score_tie had hu hs).mpr (by unfold s; rw [one_div,one_div,inv_inv])
  have h₂ : P.clearance a z = P.clearance e z :=
    (P.score_tie hae hu hs).mpr (by rw [← he]; unfold s; rw [one_div,one_div,inv_inv])
  let r := P.clearance a z
  have hr : 0 ≤ r := by
    have hsep := P.separate had
    have htri := dist_triangle (P.position a) z (P.position d)
    rw [dist_comm (P.position a) z] at htri
    unfold r clearance
    unfold clearance at h₁
    linarith
  have hr' : r < P.b := by unfold r clearance; rw [hz]; linarith
  have ha : P.tangent z r a := by unfold tangent r clearance; ring
  have hd : P.tangent z r d := by unfold tangent r; rw [h₁]; unfold clearance; ring
  have he' : P.tangent z r e := by unfold tangent r; rw [h₂]; unfold clearance; ring
  -- Only the three tangencies and the radius bound enter the orientation test.
  rw [← hdir]
  exact P.slope_order ⟨hr,hr'⟩ had hae hde ha hd he'

/-- A function with a strictly negative derivative at every zero
cannot leave its negative region on an interval to the right. -/
theorem negative_interval {f r : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hc : Continuous f)
    (h₀ : f 0 = 0) (hd : ∀ x ∈ Icc 0 t, f x = 0 → r x < 0 ∧ HasDerivAt f (r x) x) :
    f t < 0 := by
  have h := hd 0 ⟨le_rfl,ht.le⟩ h₀
  obtain ⟨s,hs,hs'⟩ := ((sign_right h.2 h.1).and
    ((eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin |>.exists
  let S := {x | f x = 0} ∩ Icc s t
  have hc' : IsCompact S :=
    (isCompact_Icc.of_isClosed_subset ((isClosed_eq hc continuous_const).inter isClosed_Icc)
      inter_subset_right)
  by_contra! hn
  have hS : S.Nonempty := by
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc hs.2.le hc.continuousOn
      (show 0 ∈ Icc (f s) (f t) from ⟨(hs.1.trans_eq h₀).le,hn⟩)
    exact ⟨x,he,hx⟩
  obtain ⟨z,hz,hmin⟩ := hc'.exists_isMinOn hS continuous_id.continuousOn
  have hm : s < z := lt_of_le_of_ne hz.2.1 (fun he => (hs.1.trans_eq h₀).ne (he ▸ hz.1))
  have h := hd z ⟨hs'.le.trans hm.le,hz.2.2⟩ hz.1
  obtain ⟨x,hx,hx'⟩ := ((sign_left h.2 h.1).and
    ((eventually_gt_nhds hm).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin |>.exists
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc hx.2.le hc.continuousOn
    (show 0 ∈ Icc (f s) (f x) from ⟨(hs.1.trans_eq h₀).le,(hz.1.symm.trans_lt hx.1).le⟩)
  have hw' : w ∈ S := ⟨he,hw.1,hw.2.trans (hx'.le.trans hz.2.2)⟩
  exact (hw.2.trans_lt hx').not_ge (hmin hw')

omit [Fintype ι] in
theorem active_unique_forward {a d : Address ι} {z w : ℂ}
    (hz : P.DirectedSide z a d) (hwa : a ∈ P.active w) (hwd : d ∈ P.active w)
    {t : ℝ} (ht : 0 < t) (ht' : t < Real.pi)
    (he : rot (P.direction a z) t = P.direction a w) : False := by
  obtain ⟨e,he',hae,hde⟩ := hz.third
  let u := P.direction a z
  let g := fun x => P.score a d (rot u x) - P.score a e (rot u x)
  have h₁ := P.active_score hz.distinct hz.left hz.right
  have h₂ := P.active_score hz.distinct hwa hwd
  have h₀ : g 0 = 0 := by
    unfold g u
    rw [rot_zero, (h₁.2 e hae).2.mp he',sub_self]
  have h : g t < 0 := by
    apply negative_interval (r := fun x => P.slope a d (rot u x) - P.slope a e (rot u x))
      ht (((P.score_continuous a d).comp (rot_cont u)).sub
        ((P.score_continuous a e).comp (rot_cont u))) h₀
    intro x hx h
    have hb := P.score_interpolation a d u ht ht' hx (P.intercept_bound hz.distinct)
      (P.active_score_bound hz.distinct hz.left hz.right)
      (he.symm ▸ P.active_score_bound hz.distinct hwa hwd :
        1 / (P.size a + P.b) < P.score a d (rot u t))
    have hsl := P.score_tie_orientation hz.distinct hae hde ((rot_norm u x).trans h₁.1)
      hb (sub_eq_zero.mp h)
    exact ⟨sub_neg.mpr (hsl.mpr (hz.positive e he' hae hde)),
      (P.score_deriv a d u x).sub (P.score_deriv a e u x)⟩
  unfold g u at h
  rw [he] at h
  exact (sub_neg.mp h).not_ge (h₂.2 e hae).1

omit [Fintype ι] in
theorem directed_unique_forward {a d : Address ι} {z w : ℂ}
    (hz : P.DirectedSide z a d) (hw : P.DirectedSide w a d)
    {t : ℝ} (ht : 0 < t) (ht' : t < Real.pi)
    (he : rot (P.direction a z) t = P.direction a w) : False :=
  P.active_unique_forward hz hw.left hw.right ht ht' he

omit [Fintype ι] in
theorem directed_unique {a d : Address ι} {z w : ℂ}
    (hz : P.DirectedSide z a d) (hw : P.DirectedSide w a d) : z = w := by
  let u := P.direction a z
  let v := P.direction a w
  have hu : ‖u‖ = 1 := (P.active_score hz.distinct hz.left hz.right).1
  have hv : ‖v‖ = 1 := (P.active_score hw.distinct hw.left hw.right).1
  have h₀ : 0 < planeDot u (P.gradient a d) := by
    have h₁ : P.intercept a d < P.score a d u :=
      (P.intercept_bound hz.distinct).trans (P.active_score_bound hz.distinct hz.left hz.right)
    unfold score at h₁
    linarith
  have h₁ : 0 < planeDot v (P.gradient a d) := by
    have h₂ : P.intercept a d < P.score a d v :=
      (P.intercept_bound hw.distinct).trans (P.active_score_bound hw.distinct hw.left hw.right)
    unfold score at h₂
    linarith
  have hne : v ≠ -u := by
    intro h
    rw [h] at h₁
    simp [planeDot] at h₀ h₁
    linarith
  let t := Complex.arg (v/u)
  have h : ‖v/u‖ = 1 := by rw [norm_div,hu,hv,one_div,inv_one]
  have h₀' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu];norm_num)
  have he : rot u t = v := by
    have h₂ := Complex.norm_mul_exp_arg_mul_I (v/u)
    rw [h,Complex.ofReal_one,one_mul] at h₂
    unfold rot t
    rw [h₂,div_mul_cancel₀ _ h₀']
  have hlt : t < Real.pi := by
    apply lt_of_le_of_ne (Complex.arg_le_pi _)
    intro h
    change t = Real.pi at h
    rw [h] at he
    exact hne (by simpa [rot, Complex.exp_pi_mul_I] using he.symm)
  rcases lt_trichotomy t 0 with ht|ht|ht
  · have hr : rot v (-t) = u := by
      rw [← he]
      unfold rot
      rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg,← mul_assoc,
        inv_mul_cancel₀ (Complex.exp_ne_zero _),one_mul]
    exact (P.directed_unique_forward hw hz (by linarith)
      (by linarith [Complex.neg_pi_lt_arg (v/u), show t = _ from rfl]) hr).elim
  · rw [ht,rot_zero] at he
    have h₃ := (P.support_of_tie hz.distinct hz.left hz.right).1
    have h₄ := (P.support_of_tie hw.distinct hw.left hw.right).1
    unfold clearance at h₃ h₄
    have hr : 0 < dist z (P.position a) := by linarith [P.size_pos a]
    have hr' : 0 < dist w (P.position a) := by linarith [P.size_pos a]
    have h₅ := (P.score_tie hz.distinct hu hr).mp
      (by rw [P.direction_point hr]; exact (P.active_eq hz.left).mp hz.right)
    have h₆ := (P.score_tie hw.distinct hv hr').mp
      (by rw [P.direction_point hr']; exact (P.active_eq hw.left).mp hw.right)
    have h₇ := h₅.symm.trans ((congrArg (P.score a d) he).trans h₆)
    rw [one_div, one_div, inv_inj] at h₇
    rw [← P.direction_point hr, ← P.direction_point hr', h₇]
    exact congrArg (fun x => P.position a + (dist w (P.position a):ℂ)*x) he
  · exact (P.directed_unique_forward hz hw ht hlt he).elim

end
end GlobalOptimality.SupportedPacking

