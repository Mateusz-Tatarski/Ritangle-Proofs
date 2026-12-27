import GlobalOptimality.FourIndices

/-! # Local directions of the owners of exterior sites

A displacement is measured in arc length on the large circle. All
points here are in the upper half-plane, so the principal argument
gives one common coordinate for the entire short arc.
-/

namespace GlobalOptimality
namespace FourDirections

open StraightRows

private theorem cosine_rule (x y : ℂ) :
    dist x y ^ 2 = ‖x‖^2 + ‖y‖^2 - 2*‖x‖*‖y‖*Real.cos (x.arg-y.arg) := by
  have hx : ‖x‖^2 = x.re^2+x.im^2 := by simpa using dist_sq_coordinates x 0
  have hy : ‖y‖^2 = y.re^2+y.im^2 := by simpa using dist_sq_coordinates y 0
  rw [dist_sq_coordinates, Real.cos_sub]
  have h₁ := congrArg₂ (· * ·) (Complex.norm_mul_cos_arg x) (Complex.norm_mul_cos_arg y)
  have h₂ := congrArg₂ (· * ·) (Complex.norm_mul_sin_arg x) (Complex.norm_mul_sin_arg y)
  linarith only [hx,hy,h₁,h₂]

private theorem arc_chord {R : ℝ} {x y : ℂ} (_hR : 0 < R)
    (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    dist (radialProjection R x) (radialProjection R y) ^ 2 =
      (2*R*Real.sin ((x.arg-y.arg)/2)) ^ 2 := by
  have h₁ := radial_projection_pair_identity R x y hx hy
  rw [cosine_rule x y] at h₁
  have h₂ := Real.sin_sq_eq_half_sub ((x.arg-y.arg)/2)
  rw [two_mul,add_halves] at h₂
  apply le_antisymm <;> apply le_of_mul_le_mul_left _ (mul_pos hx hy)
  all_goals linarith only [h₁,congrArg (fun z : ℝ => R^2*‖x‖*‖y‖*z) h₂]

private theorem angle_range {x y : ℂ} (hx : 0 ≤ x.im) (hy : 0 ≤ y.im) :
    |x.arg-y.arg| ≤ Real.pi := by
  exact abs_le.mpr ⟨by linarith [Complex.arg_nonneg_iff.mpr hx,Complex.arg_le_pi y],
    by linarith [Complex.arg_nonneg_iff.mpr hy,Complex.arg_le_pi x]⟩

private theorem arc_formula {R : ℝ} {x y : ℂ} (hR : 0 < R)
    (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) (hx' : 0 ≤ x.im) (hy' : 0 ≤ y.im) :
    dist (radialProjection R x) (radialProjection R y) =
      2*R*Real.sin (|x.arg-y.arg|/2) := by
  have h := arc_chord hR hx hy
  have ht : 0 ≤ Real.sin (|x.arg-y.arg|/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [angle_range hx' hy',Real.pi_pos])
  apply le_antisymm <;> apply le_of_sq_le_sq _ (by positivity)
  all_goals
    rcases le_total 0 (x.arg-y.arg) with h₁ | h₁
    · rw [abs_of_nonneg h₁, h]
    · rw [abs_of_nonpos h₁, neg_div, Real.sin_neg, mul_neg, neg_sq, h]

theorem arc_comparison {R : ℝ} {x y : ℂ} (hR : 345 ≤ R)
    (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) (hx' : 0 ≤ x.im) (hy' : 0 ≤ y.im)
    (hD : dist (radialProjection R x) (radialProjection R y) ≤ 25) :
    let D := dist (radialProjection R x) (radialProjection R y)
    D ≤ R*|x.arg-y.arg| ∧ R*|x.arg-y.arg| ≤ D*(1+D^2/(22*R^2)) := by
  intro D
  let t := |x.arg-y.arg|/2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ Real.pi/2 := by dsimp [t]; linarith [angle_range hx' hy']
  have hR' : 0 < R := by linarith
  have h₀ : D = 2*R*Real.sin t := arc_formula hR' hx hy hx' hy'
  have h₁ : 0 ≤ D := dist_nonneg
  have h₂ : D ≤ 25 := hD
  constructor
  · have h := mul_le_mul_of_nonneg_left (Real.sin_le ht) hR'.le
    dsimp [t] at h₀ h
    linarith
  · have h₃ : t ≤ 2*Real.sin t := by
      have h := Real.mul_le_sin ht ht'
      rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h
      nlinarith [Real.pi_lt_four,Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos])]
    have h₄ := mul_le_mul_of_nonneg_left h₃ hR'.le
    have h₅ : t ≤ 0.08 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) ht]
    have h₆ : 0.998*t ≤ Real.sin t := by
      nlinarith [Real.sin_ge_sub_cube ht, mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ht h₅ 2) ht]
    have h₇ : t ≤ 1.003*Real.sin t := by linarith
    have h₈ := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube ht) hR'.le
    have h₉ : 2*R*t ≤ D + D^3/(22*R^2) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      have h₁₀ := pow_le_pow_left₀ ht h₇ 3
      have h₁₁ := mul_le_mul_of_nonneg_right h₁₀ (show 0 ≤ R^3 by positivity)
      have h₁₂ := mul_le_mul_of_nonneg_right h₈ (sq_nonneg R)
      rw [h₀]
      linarith only [h₁₁,h₁₂, mul_nonneg (show 0 ≤ R^3 by positivity)
        (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos])) 3)]
    dsimp [t] at h₉
    convert h₉ using 1 <;> ring




private noncomputable def rayPoint (R θ : ℝ) := point (R*Real.cos θ) (R*Real.sin θ)

private theorem ray_dist (R θ : ℝ) (c : ℂ) :
    dist (rayPoint R θ) c ^ 2 = R^2 + ‖c‖^2 - 2*R*‖c‖*Real.cos (θ-c.arg) := by
  have h : ‖c‖^2 = c.re^2+c.im^2 := by simpa using dist_sq_coordinates c 0
  rw [dist_sq_coordinates, Real.cos_sub]
  simp [rayPoint,point]
  linarith only [h,congrArg (fun t : ℝ => 2*R*Real.cos θ*t) (Complex.norm_mul_cos_arg c),
    congrArg (fun t : ℝ => 2*R*Real.sin θ*t) (Complex.norm_mul_sin_arg c),
    congrArg (fun t : ℝ => R^2*t) (Real.sin_sq_add_cos_sq θ)]

private theorem rayPoint_norm (R θ : ℝ) (hR : 0 ≤ R) : ‖rayPoint R θ‖ = R := by
  have h : ‖rayPoint R θ‖^2 = R^2 := by
    rw [← dist_zero_right,dist_sq_coordinates]
    simp [rayPoint,point]
    linarith only [congrArg (fun t : ℝ => R^2*t) (Real.sin_sq_add_cos_sq θ)]
  exact le_antisymm (le_of_sq_le_sq h.le hR) (le_of_sq_le_sq h.ge (norm_nonneg _))

/-- At a common height slightly greater than the permitted site height,
the point of the same direction is interior to its owner. -/
private theorem inside {R a : ℝ} {x c : ℂ}
    (hr : 345 ≤ R) (ha : 0.78 ≤ a)
    (hx : R ≤ ‖x‖) (hx' : ‖x‖ ≤ R+0.779)
    (hc : R+a ≤ ‖c‖) (hcov : dist x c ≤ a) :
    dist (rayPoint (R+0.7791) x.arg) c < a := by
  have hR : 0 < R := by linarith
  have hx₀ : 0 < ‖x‖ := by linarith
  have h₁ := pow_le_pow_left₀ dist_nonneg hcov 2
  rw [cosine_rule] at h₁
  have h₂ : (R+0.7791)*‖x‖ < ‖c‖^2-a^2 := by
    nlinarith [pow_le_pow_left₀ (show 0 ≤ R+a by linarith) hc 2,
      mul_le_mul_of_nonneg_left hx' (show 0 ≤ R+0.7791 by linarith),
      mul_le_mul_of_nonneg_left ha hR.le]
  have h₃ : dist (rayPoint (R+0.7791) x.arg) c ^ 2 < a^2 := by
    rw [ray_dist]
    apply lt_of_mul_lt_mul_left _ hx₀.le
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ R+0.7791 by linarith),
      mul_lt_mul_of_pos_right h₂ (show 0 < R+0.7791-‖x‖ by linarith)]
  by_contra! h
  exact h₃.not_ge (pow_le_pow_left₀ (by linarith) h 2)

private theorem between_inside {R a : ℝ} {x c : ℂ} {θ : ℝ}
    (hr : 345 ≤ R) (ha : 0.78 ≤ a)
    (hx : R ≤ ‖x‖) (hx' : ‖x‖ ≤ R+0.779)
    (hc : R+a ≤ ‖c‖) (hcov : dist x c ≤ a)
    (hi : 0 ≤ x.im) (hi' : 0 ≤ c.im)
    (hθ : min x.arg c.arg ≤ θ) (hθ' : θ ≤ max x.arg c.arg) :
    dist (rayPoint (R+0.7791) θ) c < a := by
  have h₀ := inside hr ha hx hx' hc hcov
  have h₁ : |θ-c.arg| ≤ |x.arg-c.arg| := by
    rcases le_total x.arg c.arg with h | h
    · rw [min_eq_left h] at hθ
      rw [max_eq_right h] at hθ'
      rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr hθ')]
      linarith
    · rw [min_eq_right h] at hθ
      rw [max_eq_left h] at hθ'
      rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr hθ)]
      linarith
  have h₂ : Real.cos (x.arg-c.arg) ≤ Real.cos (θ-c.arg) := by
    rw [← Real.cos_abs, ← Real.cos_abs (θ-c.arg)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (angle_range hi hi') h₁
  have h₃ : dist (rayPoint (R+0.7791) θ) c ≤ dist (rayPoint (R+0.7791) x.arg) c := by
    apply le_of_sq_le_sq _ dist_nonneg
    rw [ray_dist,ray_dist]
    linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*(R+0.7791)*‖c‖ by
      exact mul_nonneg (by linarith) (norm_nonneg _))]
  exact h₃.trans_lt h₀

private theorem owner_order {R a b : ℝ} {x y c d : ℂ}
    (hr : 345 ≤ R) (ha : 0.78 ≤ a) (hb : 0.78 ≤ b)
    (hx : R ≤ ‖x‖) (hx' : ‖x‖ ≤ R+0.779)
    (hy : R ≤ ‖y‖) (hy' : ‖y‖ ≤ R+0.779)
    (hc : R+a ≤ ‖c‖) (hd : R+b ≤ ‖d‖)
    (hcov : dist x c ≤ a) (hcov' : dist y d ≤ b)
    (hi : 0 ≤ x.im) (hi' : 0 ≤ y.im) (hi₁ : 0 ≤ c.im) (hi₂ : 0 ≤ d.im)
    (hsep : a+b ≤ dist c d) (harg : y.arg ≤ x.arg) :
    d.arg ≤ c.arg := by
  by_contra! h
  let θ := max (min x.arg c.arg) (min y.arg d.arg)
  have h₁ : θ ≤ max x.arg c.arg := by
    exact max_le (min_le_max) ((min_le_left _ _).trans (harg.trans (le_max_left _ _)))
  have h₂ : θ ≤ max y.arg d.arg := by
    exact max_le ((min_le_right _ _).trans (h.le.trans (le_max_right _ _))) min_le_max
  have hp := between_inside hr ha hx hx' hc hcov hi hi₁ (le_max_left _ _) h₁
  have hq := between_inside hr hb hy hy' hd hcov' hi' hi₂ (le_max_right _ _) h₂
  linarith [dist_triangle c (rayPoint (R+0.7791) θ) d,dist_comm c (rayPoint (R+0.7791) θ)]


private theorem scale_up {L R a b u v δ : ℝ}
    (hL : 345 ≤ L) (hR : L ≤ R)
    (hb : 0.78 ≤ b) (ha : b ≤ a) (hu : 0 ≤ u) (hu' : u ≤ v) (_hv : v ≤ 0.779)
    (hδ : δ ≤ v) (hδ' : -0.779 ≤ δ) :
    R*(2*b+δ)*(1+(a+u)/R) ≤ R*(2*a+δ)*(1+(b+v)/L) := by
  have hL' : 0 < L := by linarith
  have hR' : 0 < R := by linarith
  have h₁ : R*(1+(a+u)/R) ≤ R*(1+(a+v)/L) := by
    exact mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div₀ (by linarith)
      (by linarith) hL' hR) _) hR'.le
  have h₂ : (2*b+δ)*(1+(a+v)/L) ≤ (2*a+δ)*(1+(b+v)/L) := by
    rw [mul_add,mul_add,mul_one,mul_one,← mul_div_assoc,← mul_div_assoc]
    apply le_of_mul_le_mul_left _ hL'
    rw [mul_add L _ (_ / L),mul_add L _ (_ / L),mul_div_cancel₀ _ hL'.ne',mul_div_cancel₀ _ hL'.ne']
    linarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 2*L+2*v-δ by linarith)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*b+δ by linarith),
    mul_le_mul_of_nonneg_left h₂ hR'.le]

private theorem min_gap {p q z w δ K : ℝ} (h₀ : -w ≤ δ) (h₁ : δ ≤ z)
    (hk₀ : K ≤ (2*p+z)*(2*q-z)) (hk₁ : K ≤ (2*p-w)*(2*q+w)) :
    K ≤ (2*p+δ)*(2*q-δ) := by
  rcases le_total 0 (z+w) with h | h
  · rcases h.eq_or_lt with he | he
    · have hd : δ = z := by linarith
      rw [hd]
      exact hk₀
    · apply le_of_mul_le_mul_left _ he
      linarith only [mul_le_mul_of_nonneg_left hk₀ (sub_nonneg.mpr h₀),
        mul_le_mul_of_nonneg_left hk₁ (sub_nonneg.mpr h₁),
        mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁),
        mul_nonneg he.le (mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁))]
  · have hd : δ = z := by linarith
    rw [hd]
    exact hk₀

structure Gap (L p q z w D : ℝ) : Prop where
  hL : 345 ≤ L
  hp : 0.78 ≤ p
  hq : 0.78 ≤ q
  hz : z ≤ 0.779
  hw : w ≤ 0.779
  hD : 0 ≤ D
  bound₁ : D^2*(1+(p+z)/L)*(1+(q+w)/L) ≤ (2*p+z)*(2*q-z)
  bound₂ : D^2*(1+(p+z)/L)*(1+(q+w)/L) ≤ (2*p-w)*(2*q+w)

/-- The denominator and the numerator are compared together. The
actual radii may be larger than their tabulated lower bounds. -/
theorem Gap.projected {L p q z w D R a b u v : ℝ} {c d : ℂ}
    (T : Gap L p q z w D) (hr : L ≤ R)
    (ha : p ≤ a) (hb : q ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ z) (hv' : v ≤ w)
    (hc : ‖c‖ = R+a+u) (hd : ‖d‖ = R+b+v) (hsep : a+b ≤ dist c d) :
    D ≤ dist (radialProjection R c) (radialProjection R d) := by
  have hR : 0 < R := by linarith [T.hL]
  have hL : 0 < L := by linarith [T.hL]
  have hmin := min_gap (p := p) (q := q) (δ := u-v)
    (by linarith : -w ≤ u-v) (by linarith : u-v ≤ z) T.bound₁ T.bound₂
  have h₀ := scale_up T.hL hr T.hp ha hu hu' T.hz
    (show u-v ≤ z by linarith) (show -0.779 ≤ u-v by linarith [T.hw])
  have h₁ := scale_up T.hL hr T.hq hb hv hv' T.hw
    (show v-u ≤ w by linarith) (show -0.779 ≤ v-u by linarith [T.hz])
  have h₂ : 0 ≤ R*(2*q+(v-u))*(1+(b+v)/R) := by
    have : 0 ≤ 2*q+(v-u) := by linarith [T.hq,T.hz]
    have : 0 ≤ b := by linarith [T.hq]
    positivity
  have h₃ : 0 ≤ R*(2*a+(u-v))*(1+(p+z)/L) := by
    have : 0 ≤ 2*a+(u-v) := by linarith [T.hp,T.hw]
    have : 0 ≤ p := by linarith [T.hp]
    have : 0 ≤ z := by linarith
    positivity
  have h₄ := mul_le_mul h₀ h₁ h₂ h₃
  have h₅ : 0 < (1+(p+z)/L)*(1+(q+w)/L) := by
    have : 0 ≤ p+z := by linarith [T.hp]
    have : 0 ≤ q+w := by linarith [T.hq]
    positivity
  have h₆ : (R+a+u)*(R+b+v)*D^2 ≤ R^2*((2*a+(u-v))*(2*b+(v-u))) := by
    apply le_of_mul_le_mul_left _ h₅
    have h₇ := mul_le_mul_of_nonneg_left hmin (show 0 ≤ (R+a+u)*(R+b+v) by
      exact mul_nonneg (by linarith [T.hp]) (by linarith [T.hq]))
    have h₈ : R*(1+(a+u)/R) = R+a+u := by field_simp; ring
    have h₉ : R*(1+(b+v)/R) = R+b+v := by field_simp; ring
    linarith only [h₄,h₇,congrArg (fun t : ℝ => t*(R+b+v)*(2*p+(u-v))*(2*q+(v-u))) h₈,
      congrArg (fun t : ℝ => t*(R*(1+(a+u)/R))*(2*p+(u-v))*(2*q+(v-u))) h₉]
  have hsep₂ := pow_le_pow_left₀ (by linarith [T.hp,T.hq] : 0 ≤ a+b) hsep 2
  have hid := radial_projection_pair_identity R c d (by linarith [T.hp]) (by linarith [T.hq])
  rw [hc,hd] at hid
  apply le_of_sq_le_sq _ dist_nonneg
  apply le_of_mul_le_mul_left _ (show 0 < (R+a+u)*(R+b+v) by
    exact mul_pos (by linarith [T.hp]) (by linarith [T.hq]))
  linarith only [h₆,hid,mul_le_mul_of_nonneg_left hsep₂ (sq_nonneg R)]


/-- A site and its owner relative to the large centre. -/
structure Local (R : ℝ) where
  site : ℂ
  centre : ℂ
  size : ℝ
  minimum : 0.78 ≤ size
  maximum : size ≤ 11.5
  above : 0 ≤ site.im
  above' : 0 ≤ centre.im
  exterior : R ≤ ‖site‖
  height : ‖site‖ ≤ R+0.779
  separation : R+size ≤ ‖centre‖
  coverage : dist site centre ≤ size

namespace Local
variable {R : ℝ}

noncomputable def excess (s : Local R) : ℝ := ‖s.centre‖-(R+s.size)

noncomputable def offset (s : Local R) : ℝ := R*(s.site.arg-s.centre.arg)

theorem excess_nonneg (s : Local R) : 0 ≤ s.excess :=
  sub_nonneg.mpr s.separation

theorem excess_le (s : Local R) {H : ℝ} (h : ‖s.site‖ ≤ R+H) : s.excess ≤ H := by
  have h₁ := norm_le_insert' s.centre s.site
  rw [← dist_eq_norm, dist_comm] at h₁
  dsimp [excess]
  linarith [s.coverage]

private theorem radial (s : Local R) (hr : 345 ≤ R)
    {H : ℝ} (h : ‖s.site‖ ≤ R+H) (hH : H ≤ 0.779) :
    (1+s.size/R) * dist (radialProjection R s.site) (radialProjection R s.centre)^2 ≤
      s.size^2-(s.size+s.excess-H)^2 := by
  have hr' : 0 < R := by linarith
  have h₁ := deviation hr' (by linarith [s.minimum]) s.excess_nonneg s.exterior h
    (show ‖s.centre‖ = R+s.size+s.excess by dsimp [excess]; ring) s.coverage
  rw [max_eq_right (by linarith [s.minimum,s.excess_nonneg] : 0 ≤ s.size+s.excess-H)] at h₁
  exact h₁

private theorem arc_estimate (s : Local R) (hr : 345 ≤ R) :
    |s.offset|^2 ≤ 1.000021 * dist (radialProjection R s.site) (radialProjection R s.centre)^2 := by
  have hr' : 0 < R := by linarith
  let D := dist (radialProjection R s.site) (radialProjection R s.centre)
  have hD : 0 ≤ D := dist_nonneg
  have h₁ : D ≤ 5 := by
    have h := s.radial hr s.height le_rfl
    have h₂ : 1 ≤ 1+s.size/R := by
      have h' : 0 ≤ s.size := by linarith [s.minimum]
      simp [div_nonneg h' hr'.le]
    apply le_of_sq_le_sq _ (by norm_num)
    change (1+s.size/R)*D^2 ≤ _ at h
    have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg D)
    nlinarith [s.excess_nonneg,s.maximum,s.minimum,mul_nonneg s.excess_nonneg
      (show 0 ≤ s.size-0.779 by linarith [s.minimum])]
  have h₂ := arc_comparison hr (show 0 < ‖s.site‖ by linarith [s.exterior])
    (show 0 < ‖s.centre‖ by linarith [s.separation,s.minimum]) s.above s.above' (h₁.trans (by norm_num))
  have h₃ : D^2/(22*R^2) ≤ 0.00001 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hD h₁ 2]
  have h₄ : |s.offset| ≤ D*1.00001 := by
    unfold offset
    rw [abs_mul,abs_of_pos hr']
    exact h₂.2.trans (mul_le_mul_of_nonneg_left (by linarith) hD)
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) h₄ 2, sq_nonneg D]

theorem offset_bound (s : Local R) (hr : 345 ≤ R)
    {U B H F : ℝ} (hu : R ≤ U) (hb : s.size ≤ B)
    (h : ‖s.site‖ ≤ R+H) (hH : H ≤ 0.779) (hF : 0 ≤ F)
    (hcut : 1.000021*H*(2*B-H) ≤ F^2*(1+B/U)) :
    |s.offset| ≤ F := by
  have hr' : 0 < R := by linarith
  have hu' : 0 < U := by linarith
  have ha : 0 ≤ s.size := by linarith [s.minimum]
  have hB : 0 ≤ B := ha.trans hb
  have hh : 0 ≤ H := by linarith [s.exterior]
  have h₁ := s.radial hr h hH
  have h₂ := s.arc_estimate hr
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+s.size/R by positivity)
  have h₄ : (1+s.size/U)*|s.offset|^2 ≤ 1.000021*H*(2*s.size-H) := by
    have h₅ := div_le_div_of_nonneg_left ha hr' hu
    have h₆ := mul_le_mul_of_nonneg_right h₅ (sq_nonneg |s.offset|)
    nlinarith only [h₁,h₃,h₆,sq_nonneg s.excess,
      mul_nonneg s.excess_nonneg (show 0 ≤ s.size-H by linarith [s.minimum])]
  have h₅ : 1.000021*H*(2*s.size-H)*(1+B/U) ≤ 1.000021*H*(2*B-H)*(1+s.size/U) := by
    apply le_of_mul_le_mul_left _ hu'
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hb)
      (show 0 ≤ H*(2*U+H) by positivity)]
  have h₆ := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ 1+B/U by positivity)
  have h₇ := mul_le_mul_of_nonneg_right hcut (show 0 ≤ 1+s.size/U by positivity)
  apply le_of_sq_le_sq _ hF
  apply le_of_mul_le_mul_left _ (show 0 < (1+s.size/U)*(1+B/U) by positivity)
  linarith only [h₅,h₆,h₇]

theorem excess_bound (s : Local R) (hr : 345 ≤ R)
    {B H E D : ℝ} (hb : s.size ≤ B)
    (h : ‖s.site‖ ≤ R+H) (hH : H ≤ 0.779)
    (hd : D ≤ |s.offset|) (hd' : 0 ≤ D) (hE : 0 ≤ E) (hE' : E ≤ H)
    (hcut : 1.0002*(H-E)*(2*B-H+E) ≤ D^2) :
    s.excess ≤ E := by
  have hr' : 0 < R := by linarith
  have ha : 0 ≤ s.size := by linarith [s.minimum]
  have h₁ := s.radial hr h hH
  have h₂ := s.arc_estimate hr
  have h₂' := show |s.offset|^2 ≤ 1.0002 * dist (radialProjection R s.site) (radialProjection R s.centre)^2 by
    linarith [sq_nonneg (dist (radialProjection R s.site) (radialProjection R s.centre))]
  have h₃ := mul_nonneg (div_nonneg ha hr'.le) (sq_nonneg
    (dist (radialProjection R s.site) (radialProjection R s.centre)))
  have h₄ := pow_le_pow_left₀ hd' hd 2
  by_contra! hbad
  have h₅ : 0 < s.size+E-H := by linarith [s.minimum]
  have h₆ := pow_lt_pow_left₀ (show s.size+E-H < s.size+s.excess-H by linarith) h₅.le
    (by decide : 2 ≠ 0)
  linarith only [h₁,h₂',h₃,h₄,h₆,hcut,mul_nonneg (sub_nonneg.mpr hE') (sub_nonneg.mpr hb)]

end Local


namespace Local
variable {R : ℝ}

private theorem shrink (s : Local R) (_hr : 345 ≤ R) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ s.size) :
    ∃ c : ℂ, dist c s.centre ≤ s.size-a ∧ dist s.site c ≤ a ∧ R+a ≤ ‖c‖ := by
  obtain ⟨c, hc, hcov⟩ := shrink_toward s.centre s.site ha ha' (le_refl (0:ℝ)) (by simpa using s.coverage)
  refine ⟨c,hc,by simpa using hcov,?_⟩
  have h := norm_le_insert' s.centre c
  rw [← dist_eq_norm,dist_comm] at h
  linarith [s.separation]

theorem same {s t : Local R} {L a b e f w E F U V : ℝ}
    (T : Test L a b e f w E F U V) (hR : L ≤ R) (hr : 345 ≤ R)
    (ha : a ≤ s.size) (hb : b ≤ t.size)
    (hx : ‖s.site‖ ≤ R+e) (hy : ‖t.site‖ ≤ R+f)
    (hxy : R*|s.site.arg-t.site.arg| ≤ w)
    (hsep : s.centre = t.centre ∨ s.size+t.size ≤ dist s.centre t.centre) :
    s.centre = t.centre := by
  rcases hsep with h | h
  · exact h
  obtain ⟨c,hc,hxc,hcn⟩ := s.shrink hr (T.hb.trans T.larger) ha
  obtain ⟨d,hd,hyd,hdn⟩ := t.shrink hr T.hb hb
  have hsep' := shrink_preserves_separation h hc hd
  have hw : dist (radialProjection R s.site) (radialProjection R t.site) ≤ w := by
    have hr' : 0 < R := by linarith
    rw [arc_formula hr' (hr'.trans_le s.exterior) (hr'.trans_le t.exterior) s.above t.above]
    linarith [mul_le_mul_of_nonneg_left (Real.sin_le (by positivity : 0 ≤ |s.site.arg-t.site.arg|/2)) hr'.le]
  exact (switch_projected T hR s.exterior t.exterior hx hy hw hcn hdn hxc hyd hsep').elim

theorem different {s t : Local R} {L p q z w D : ℝ}
    (T : Gap L p q z w D) (hR : L ≤ R)
    (ha : p ≤ s.size) (hb : q ≤ t.size) (hz : s.excess ≤ z) (hw : t.excess ≤ w)
    (hxy : t.site.arg ≤ s.site.arg)
    (hsep : s.size+t.size ≤ dist s.centre t.centre) :
    s.offset ≤ t.offset + R*(s.site.arg-t.site.arg) - D := by
  have hr := T.hL.trans hR
  have hr' : 0 < R := by linarith
  have horder := owner_order hr s.minimum t.minimum s.exterior s.height t.exterior t.height
    s.separation t.separation s.coverage t.coverage s.above t.above s.above' t.above' hsep hxy
  have hgap := T.projected hR ha hb s.excess_nonneg t.excess_nonneg hz hw
    (show ‖s.centre‖ = R+s.size+s.excess by dsimp [excess]; ring)
    (show ‖t.centre‖ = R+t.size+t.excess by dsimp [excess]; ring) hsep
  have h₁ : D ≤ R*|s.centre.arg-t.centre.arg| := by
    rw [arc_formula hr' (by linarith [s.separation,s.minimum]) (by linarith [t.separation,t.minimum])
      s.above' t.above'] at hgap
    linarith [mul_le_mul_of_nonneg_left (Real.sin_le (by positivity : 0 ≤ |s.centre.arg-t.centre.arg|/2)) hr'.le]
  rw [abs_of_nonneg (sub_nonneg.mpr horder)] at h₁
  unfold offset
  linarith

end Local


/-- An interval can be empty. Using a reversed pair of endpoints for
the empty interval makes the narrowing operation uniform. -/
structure Interval where
  lo : ℚ
  hi : ℚ

def Interval.Contains (I : Interval) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)
def Interval.empty (I : Interval) : Bool := decide (I.hi < I.lo)
def Interval.inter (I J : Interval) : Interval := ⟨max I.lo J.lo,min I.hi J.hi⟩
def Interval.hull (I J : Interval) : Interval :=
  if I.empty then J else if J.empty then I else ⟨min I.lo J.lo,max I.hi J.hi⟩

theorem Interval.not_contains {I : Interval} {x : ℝ} (h : I.empty = true)
    (hx : I.Contains x) : False := by
  have h₁ : I.hi < I.lo := of_decide_eq_true h
  exact (Rat.cast_lt.mpr h₁).not_ge (hx.1.trans hx.2)

theorem Interval.inter_contains {I J : Interval} {x : ℝ} (h : I.Contains x) (h' : J.Contains x) :
    (I.inter J).Contains x := by
  simp only [inter,Contains,Rat.cast_max,Rat.cast_min]
  exact ⟨max_le h.1 h'.1,le_min h.2 h'.2⟩

theorem Interval.hull_contains {I J : Interval} {x : ℝ} (h : I.Contains x ∨ J.Contains x) :
    (I.hull J).Contains x := by
  unfold hull
  split
  · rename_i hI
    exact h.resolve_left (I.not_contains hI)
  · split
    · rename_i hJ
      exact h.resolve_right (J.not_contains hJ)
    · simp only [Contains,Rat.cast_min,Rat.cast_max]
      rcases h with h | h
      · exact ⟨(min_le_left _ _).trans h.1,h.2.trans (le_max_left _ _)⟩
      · exact ⟨(min_le_right _ _).trans h.1,h.2.trans (le_max_right _ _)⟩

/-- A common owner at two sites leaves a translated copy of the other
site's interval. Distinct owners leave a one-sided interval. -/
def common (J : Interval) (lo hi : ℚ) : Interval := ⟨J.lo+lo,J.hi+hi⟩
def separate (I J : Interval) (lo hi D : ℚ) (before : Bool) : Interval :=
  if before then ⟨I.lo,J.hi+hi-D⟩ else ⟨J.lo+lo+D,I.hi⟩

theorem common_contains {I : Interval} {lo hi : ℚ} {x y : ℝ}
    (h : I.Contains y) (hl : (lo:ℝ) ≤ x-y) (hh : x-y ≤ (hi:ℝ)) :
    (common I lo hi).Contains x := by
  simp only [common,Interval.Contains,Rat.cast_add]
  constructor <;> linarith [h.1,h.2]

theorem separate_contains {I J : Interval} {lo hi D : ℚ} {x y : ℝ} {before : Bool}
    (h : I.Contains x) (h' : J.Contains y)
    (h₁ : before = true → x ≤ y+(hi:ℝ)-D)
    (h₂ : before = false → y+(lo:ℝ)+D ≤ x) :
    (separate I J lo hi D before).Contains x := by
  cases before
  · simp only [separate,Interval.Contains, Bool.false_eq_true,ite_false,Rat.cast_add]
    exact ⟨by linarith [h₂ rfl,h'.1],h.2⟩
  · simp only [separate,Interval.Contains,ite_true,Rat.cast_sub,Rat.cast_add]
    exact ⟨h.1,by linarith [h₁ rfl,h'.2]⟩


/-- A single restriction at site i, class a, based on site j. Each of
the two classes at j contributes a possible distinct-owner interval.
If a switch is ruled out, that contribution is empty. -/
structure Step where
  i : ℕ
  a : Bool
  j : ℕ
  lo : ℚ
  hi : ℚ
  smallGap : Option ℚ
  middleGap : Option ℚ

abbrev State := ℕ → Bool → Interval

def Step.gap (p : Step) (b : Bool) : Option ℚ :=
  if b then p.middleGap else p.smallGap

def Step.bound (p : Step) (I : State) (b : Bool) : Interval :=
  match p.gap b with
  | none => ⟨1,0⟩
  | some D => (I p.i p.a).inter (separate (I p.i p.a) (I p.j b) p.lo p.hi D (decide (p.i < p.j)))

def Step.restrict (p : Step) (I : State) : Interval :=
  ((I p.i p.a).inter (common (I p.j p.a) p.lo p.hi)).hull
    ((p.bound I false).hull (p.bound I true))

def Step.update (p : Step) (I : State) : State :=
  fun i a => if i = p.i ∧ a = p.a then p.restrict I else I i a

structure Data (R : ℝ) where
  sites : ℕ → Local R
  kind : ℕ → Bool
  kind_eq : ∀ i j, (sites i).centre = (sites j).centre → kind i = kind j
  separation : ∀ i j, (sites i).centre = (sites j).centre ∨
    (sites i).size + (sites j).size ≤ dist (sites i).centre (sites j).centre
  order : ∀ i j, i < j → (sites j).site.arg ≤ (sites i).site.arg

def Data.fits {R : ℝ} (v : Data R) (I : State) : Prop :=
  ∀ i, (I i (v.kind i)).Contains (v.sites i).offset

structure Step.Valid {R : ℝ} (p : Step) (v : Data R) (I : State) : Prop where
  distinct : p.i ≠ p.j
  lower : (p.lo : ℝ) ≤ R*((v.sites p.i).site.arg-(v.sites p.j).site.arg)
  upper : R*((v.sites p.i).site.arg-(v.sites p.j).site.arg) ≤ (p.hi : ℝ)
  gaps : v.kind p.i = p.a → (v.sites p.i).centre ≠ (v.sites p.j).centre →
    ∃ D : ℚ, p.gap (v.kind p.j) = some D ∧
      (p.i < p.j → (v.sites p.i).offset ≤ (v.sites p.j).offset + (p.hi:ℝ) - D) ∧
      (p.j < p.i → (v.sites p.j).offset + (p.lo:ℝ) + D ≤ (v.sites p.i).offset)

theorem Step.Valid.sound {R : ℝ} {p : Step} {v : Data R} {I : State}
    (h : p.Valid v I) (hI : v.fits I) : v.fits (p.update I) := by
  intro i
  unfold Step.update
  split
  · rename_i h₀
    obtain ⟨rfl,hi⟩ := h₀
    have h₁ := hI p.i
    rw [hi] at h₁
    have h₂ := hI p.j
    apply Interval.hull_contains
    by_cases he : (v.sites p.i).centre = (v.sites p.j).centre
    · left
      have he' := v.kind_eq p.i p.j he
      rw [← he',hi] at h₂
      apply Interval.inter_contains h₁
      apply common_contains h₂
      · unfold Local.offset
        rw [he]
        linarith [h.lower]
      · unfold Local.offset
        rw [he]
        linarith [h.upper]
    · right
      obtain ⟨D,hD,h₃,h₄⟩ := h.gaps hi he
      have h₅ : (p.bound I (v.kind p.j)).Contains (v.sites p.i).offset := by
        unfold Step.bound
        rw [hD]
        apply Interval.inter_contains h₁
        apply separate_contains h₁ h₂
        · exact fun he => h₃ (of_decide_eq_true he)
        · exact fun he => h₄ (by have hk := of_decide_eq_false he; have := h.distinct; omega)
      apply Interval.hull_contains
      cases hb : v.kind p.j <;> rw [hb] at h₅
      · exact Or.inl h₅
      · exact Or.inr h₅
  · exact hI i

def run (I : State) : List Step → State
  | [] => I
  | p::ps => run (p.update I) ps

def ValidChain {R : ℝ} (v : Data R) (I : State) : List Step → Prop
  | [] => True
  | p::ps => p.Valid v I ∧ ValidChain v (p.update I) ps

theorem chain_sound {R : ℝ} {v : Data R} {I : State} {ps : List Step}
    (hI : v.fits I) (h : ValidChain v I ps) : v.fits (run I ps) := by
  induction ps generalizing I with
  | nil => exact hI
  | cons p ps ih =>
    rw [ValidChain] at h
    exact ih (h.1.sound hI) h.2

theorem impossible {R : ℝ} {v : Data R} {I : State} {ps : List Step}
    (hI : v.fits I) (h : ValidChain v I ps) (i : ℕ)
    (h₀ : ((run I ps) i false).empty = true) (h₁ : ((run I ps) i true).empty = true) : False := by
  have hfit := chain_sound hI h i
  cases hkind : v.kind i <;> rw [hkind] at hfit
  · exact Interval.not_contains h₀ hfit
  · exact Interval.not_contains h₁ hfit


/-- Rational enclosures for a finite set of sites. The bounds for the
angular separation and the height are independent of owner assignments. -/
structure Table where
  L : ℚ
  U : ℚ
  minimum : Bool → ℚ
  maximum : Bool → ℚ
  height : ℕ → ℚ
  lo : ℕ → ℕ → ℚ
  hi : ℕ → ℕ → ℚ

structure Table.Covers {R : ℝ} (T : Table) (v : Data R) : Prop where
  lower : (T.L:ℝ) ≤ R
  upper : R ≤ (T.U:ℝ)
  large : 345 ≤ R
  minimum : ∀ i, (T.minimum (v.kind i):ℝ) ≤ (v.sites i).size
  maximum : ∀ i, (v.sites i).size ≤ (T.maximum (v.kind i):ℝ)
  height : ∀ i, ‖(v.sites i).site‖ ≤ R + (T.height i:ℝ)
  lo : ∀ i j, (T.lo i j:ℝ) ≤ R*((v.sites i).site.arg-(v.sites j).site.arg)
  hi : ∀ i j, R*((v.sites i).site.arg-(v.sites j).site.arg) ≤ (T.hi i j:ℝ)

def Table.initValid (T : Table) (I : State) (i : ℕ) (a : Bool) : Bool :=
  let F := (I i a).hi
  let H := T.height i
  let B := T.maximum a
  decide (0 ≤ F ∧ (I i a).lo = -F ∧ H ≤ 0.779 ∧
    1.000021*H*(2*B-H) ≤ F^2*(1+B/T.U))

theorem Table.initSound {R : ℝ} {T : Table} {v : Data R} {I : State}
    (C : T.Covers v) (h : ∀ i a, T.initValid I i a = true) :
    v.fits I := by
  intro i
  obtain ⟨hF,hlo,hH,hcut⟩ := of_decide_eq_true (h i (v.kind i))
  have h₁ := Rat.cast_le (K:=ℝ) |>.mpr hcut
  have h₂ := Rat.cast_le (K:=ℝ) |>.mpr hH
  norm_num at h₁ h₂
  have h₃ := (v.sites i).offset_bound (F := ((I i (v.kind i)).hi:ℝ)) C.large C.upper (C.maximum i) (C.height i)
    (by norm_num; exact h₂) (by exact_mod_cast hF) (by norm_num; exact h₁)
  rw [Interval.Contains, hlo, Rat.cast_neg]
  exact abs_le.mp h₃

def Table.liftValid (T : Table) (I : State) (i : ℕ) (a : Bool) (Z : ℚ) : Bool :=
  let H := T.height i
  let B := T.maximum a
  let D := max 0 (max (I i a).lo (-(I i a).hi))
  decide (0 ≤ Z ∧ Z ≤ H ∧ H ≤ 0.779 ∧
    (Z = H ∨ 1.0002*(H-Z)*(2*B-H+Z) ≤ D^2))

theorem Table.liftSound {R : ℝ} {T : Table} {v : Data R} {I : State} {i : ℕ} {a : Bool} {Z : ℚ}
    (C : T.Covers v) (hI : v.fits I) (ha : v.kind i = a) (h : T.liftValid I i a Z = true) :
    (v.sites i).excess ≤ (Z:ℝ) := by
  subst a
  obtain ⟨hZ,hZ',hH,hcut⟩ := of_decide_eq_true h
  rcases hcut with hcut | hcut
  · rw [hcut]
    exact (v.sites i).excess_le (C.height i)
  · have h₁ := Rat.cast_le (K:=ℝ) |>.mpr hcut
    have h₂ := Rat.cast_le (K:=ℝ) |>.mpr hH
    norm_num at h₁ h₂
    have h₃ := hI i
    have h₄ : max 0 (max ((I i (v.kind i)).lo:ℝ) (-((I i (v.kind i)).hi:ℝ))) ≤
        |(v.sites i).offset| :=
      max_le (abs_nonneg _) (max_le (h₃.1.trans (le_abs_self _)) ((neg_le_neg h₃.2).trans (neg_le_abs _)))
    apply (v.sites i).excess_bound C.large (C.maximum i) (C.height i) (by norm_num; exact h₂)
      h₄ (le_max_left _ _) (by exact_mod_cast hZ) (by exact_mod_cast hZ')
    norm_num
    exact h₁

structure Separation where
  z : ℚ
  w : ℚ
  D : ℚ

def Separation.valid (s : Separation) (L p q : ℚ) : Bool :=
  decide (345 ≤ L ∧ 0.78 ≤ p ∧ 0.78 ≤ q ∧ s.z ≤ 0.779 ∧ s.w ≤ 0.779 ∧ 0 ≤ s.D ∧
    s.D^2*(1+(p+s.z)/L)*(1+(q+s.w)/L) ≤ (2*p+s.z)*(2*q-s.z) ∧
    s.D^2*(1+(p+s.z)/L)*(1+(q+s.w)/L) ≤ (2*p-s.w)*(2*q+s.w))

theorem Separation.sound {s : Separation} {L p q : ℚ} (h : s.valid L p q = true) :
    Gap L p q s.z s.w s.D := by
  obtain ⟨hL,hp,hq,hz,hw,hD,h₁,h₂⟩ := of_decide_eq_true h
  constructor
  · exact_mod_cast hL
  · have h := Rat.cast_le (K:=ℝ) |>.mpr hp; norm_num at h ⊢; exact h
  · have h := Rat.cast_le (K:=ℝ) |>.mpr hq; norm_num at h ⊢; exact h
  · have h := Rat.cast_le (K:=ℝ) |>.mpr hz; norm_num at h ⊢; exact h
  · have h := Rat.cast_le (K:=ℝ) |>.mpr hw; norm_num at h ⊢; exact h
  · exact_mod_cast hD
  · exact_mod_cast h₁
  · exact_mod_cast h₂


structure Contact where
  E : ℚ
  F : ℚ
  U : ℚ
  V : ℚ

def Contact.valid (c : Contact) (L a b e f w : ℚ) : Bool :=
  decide (0 < L ∧ b ≤ a ∧ 0 ≤ b ∧ e ≤ b ∧ f + 1/2 ≤ a ∧ 1 ≤ w ∧
    e*(2*a-e) ≤ c.E^2 ∧ b^2-max 0 (b-f)^2 ≤ c.F^2 ∧
    0 ≤ c.E ∧ 0 ≤ c.F ∧ c.E ≤ a-e ∧ 1 ≤ c.U ∧ 1 ≤ c.V ∧
    1+a/L ≤ c.U^2 ∧ 1+b/L ≤ c.V^2 ∧
    (c.U*c.V*w+c.V*c.E+c.U*c.F)^2*(1+(a+b)/L) ≤ L ∧
    (c.U*c.V*w+c.V*c.E+c.U*c.F)^2 < 4*a*b)

theorem Contact.sound {c : Contact} {L a b e f w : ℚ}
    (h : c.valid L a b e f w = true) :
    Test L a b e f w c.E c.F c.U c.V := by
  obtain ⟨hL,hab,hb,he,hf,hw,hE₂,hF₂,hE,hF,hsl,hU,hV,hU₂,hV₂,hchg,hcut⟩ :=
    of_decide_eq_true h
  constructor
  · exact_mod_cast hL
  · exact_mod_cast hab
  · exact_mod_cast hb
  · exact_mod_cast he
  · have hf' := Rat.cast_le (K := ℝ) |>.mpr hf
    push_cast at hf'
    exact hf'
  · exact_mod_cast hw
  · exact_mod_cast hE₂
  · exact_mod_cast hF₂
  · exact_mod_cast hE
  · exact_mod_cast hF
  · exact_mod_cast hsl
  · exact_mod_cast hU
  · exact_mod_cast hV
  · exact_mod_cast hU₂
  · exact_mod_cast hV₂
  · exact_mod_cast hchg
  · exact_mod_cast hcut

inductive Check where
  | empty
  | common (c : Contact) (swap : Bool)
  | apart (s : Separation)

def Check.gap : Check → Option ℚ
  | .apart s => some s.D
  | _ => none

def Table.span (T : Table) (i j : ℕ) : ℚ := max 1 (max (-(T.lo i j)) (T.hi i j))

def Check.valid (c : Check) (T : Table) (I : State) (i j : ℕ) (a b : Bool) : Bool :=
  match c with
  | .empty => (I i a).empty || (I j b).empty
  | .common c swap =>
    if swap then c.valid T.L (T.minimum b) (T.minimum a) (T.height j) (T.height i) (T.span i j)
    else c.valid T.L (T.minimum a) (T.minimum b) (T.height i) (T.height j) (T.span i j)
  | .apart s =>
    T.liftValid I i a s.z && T.liftValid I j b s.w &&
      s.valid T.L (T.minimum a) (T.minimum b)

theorem Table.span_bound {R : ℝ} {T : Table} {v : Data R} (C : T.Covers v) (i j : ℕ) :
    R*|(v.sites i).site.arg-(v.sites j).site.arg| ≤ (T.span i j:ℝ) := by
  have hR : 0 < R := by linarith [C.large]
  have h₀ : R*|(v.sites i).site.arg-(v.sites j).site.arg| = |R*((v.sites i).site.arg-(v.sites j).site.arg)| := by rw [abs_mul,abs_of_pos hR]
  rw [h₀,abs_le,Table.span,Rat.cast_max,Rat.cast_max,Rat.cast_neg]
  have h₁ : -(T.lo i j:ℝ) ≤ max (-(T.lo i j:ℝ)) (T.hi i j:ℝ) := le_max_left _ _
  have h₂ : (T.hi i j:ℝ) ≤ max (-(T.lo i j:ℝ)) (T.hi i j:ℝ) := le_max_right _ _
  have h₃ : max (-(T.lo i j:ℝ)) (T.hi i j:ℝ) ≤ max (1:ℝ) (max (-(T.lo i j:ℝ)) (T.hi i j:ℝ)) :=
    le_max_right _ _
  rw [Rat.cast_one]
  exact ⟨by linarith [C.lo i j],by linarith [C.hi i j]⟩

theorem Check.sound {R : ℝ} {T : Table} {v : Data R} {I : State} {i j : ℕ} {c : Check}
    (C : T.Covers v) (hI : v.fits I) (h : c.valid T I i j (v.kind i) (v.kind j) = true)
    (he : (v.sites i).centre ≠ (v.sites j).centre) :
    ∃ D : ℚ, c.gap = some D ∧
      (i < j → (v.sites i).offset ≤ (v.sites j).offset + (T.hi i j:ℝ) - D) ∧
      (j < i → (v.sites j).offset + (T.lo i j:ℝ) + D ≤ (v.sites i).offset) := by
  cases c with
  | empty =>
    rw [valid, Bool.or_eq_true] at h
    rcases h with h | h
    · exact (Interval.not_contains h (hI i)).elim
    · exact (Interval.not_contains h (hI j)).elim
  | common c swap =>
    rw [valid] at h
    cases swap
    · exact (he (Local.same (Contact.sound h) C.lower C.large (C.minimum i) (C.minimum j)
        (C.height i) (C.height j) (Table.span_bound C i j) (v.separation i j))).elim
    · have hw := Table.span_bound C i j
      rw [abs_sub_comm] at hw
      exact (he (Local.same (Contact.sound h) C.lower C.large (C.minimum j) (C.minimum i)
        (C.height j) (C.height i) hw (v.separation j i)).symm).elim
  | apart s =>
    simp only [valid,Bool.and_eq_true] at h
    have hz := Table.liftSound C hI rfl h.1.1
    have hw := Table.liftSound C hI rfl h.1.2
    have g := Separation.sound h.2
    have hsep := (v.separation i j).resolve_left he
    refine ⟨s.D,rfl,?_,?_⟩
    · intro hij
      linarith [Local.different g C.lower (C.minimum i) (C.minimum j) hz hw
        (v.order i j hij) hsep, C.hi i j]
    · intro hji
      have g' : Gap T.L (T.minimum (v.kind j)) (T.minimum (v.kind i)) s.w s.z s.D := by
        refine ⟨g.hL,g.hq,g.hp,g.hw,g.hz,g.hD,?_,?_⟩
        · linarith only [g.bound₂]
        · linarith only [g.bound₁]
      rw [dist_comm, add_comm] at hsep
      linarith [Local.different g' C.lower (C.minimum j) (C.minimum i) hw hz
        (v.order j i hji) hsep, C.lo i j]


structure Action where
  i : ℕ
  a : Bool
  j : ℕ
  small : Check
  middle : Check

def Action.check (u : Action) (b : Bool) : Check := if b then u.middle else u.small

def Action.step (u : Action) (T : Table) : Step :=
  ⟨u.i,u.a,u.j,T.lo u.i u.j,T.hi u.i u.j,u.small.gap,u.middle.gap⟩

def Action.valid (u : Action) (T : Table) (I : State) : Bool :=
  decide (u.i ≠ u.j) && u.small.valid T I u.i u.j u.a false && u.middle.valid T I u.i u.j u.a true

theorem Action.sound {R : ℝ} {T : Table} {v : Data R} {I : State} {u : Action}
    (C : T.Covers v) (hI : v.fits I) (h : u.valid T I = true) : (u.step T).Valid v I := by
  simp only [Action.valid,Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1,C.lo _ _,C.hi _ _,?_⟩
  intro hi he
  have hcheck : (u.check (v.kind u.j)).valid T I u.i u.j (v.kind u.i) (v.kind u.j) = true := by
    change v.kind u.i = u.a at hi
    rw [hi]
    cases (v.kind u.j)
    · exact h.1.2
    · exact h.2
  obtain ⟨D,hD,h₁,h₂⟩ := Check.sound C hI hcheck he
  refine ⟨D,?_,h₁,h₂⟩
  simp only [Action.step,Step.gap,Action.check] at hD ⊢
  by_cases hb : v.kind u.j = true <;> simp [hb] at hD ⊢ <;> exact hD

def Table.verify (T : Table) (I : State) (k : ℕ) : List Action → Bool
  | [] => (I k false).empty && (I k true).empty
  | p::ps => p.valid T I && T.verify ((p.step T).update I) k ps

theorem Table.verify_sound {R : ℝ} {T : Table} {v : Data R} {I : State} {k : ℕ} {ps : List Action}
    (C : T.Covers v) (hI : v.fits I) (h : T.verify I k ps = true) : False := by
  induction ps generalizing I with
  | nil =>
    rw [verify,Bool.and_eq_true] at h
    have h' := hI k
    cases hb : v.kind k <;> rw [hb] at h'
    · exact Interval.not_contains h.1 h'
    · exact Interval.not_contains h.2 h'
  | cons p ps ih =>
    rw [verify,Bool.and_eq_true] at h
    exact ih ((Action.sound C hI h.1).sound hI) h.2

end FourDirections
end GlobalOptimality
