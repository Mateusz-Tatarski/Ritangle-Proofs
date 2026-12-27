import GlobalOptimality.SupportFan
import GlobalOptimality.UnitSector
import GlobalOptimality.FanRays
import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-! # Geometry of the support fans

A supported triangle avoids every foreign packing disc. The angles
at a centre telescope to angles of radial arcs on its Voronoi cell.
-/

namespace GlobalOptimality.SupportedPacking
open Set Real EuclideanGeometry MeasureTheory
open scoped ENNReal
noncomputable section

variable {A : Arrangement} {ι : Type} (P : SupportedPacking A ι)

theorem support_foreign_dot {z : ℂ} {r : ℝ} (hs : P.Support z r)
    {a d : Address ι} (hne : a ≠ d) (hd : P.tangent z r d)
    {q : ℂ} (hdir : P.position a - z = dist z (P.position a) • q) :
    planeDot q (P.position d - z) < dist z (P.position a) - P.size a := by
  let L := dist z (P.position a)
  have hL : P.size a + r ≤ L := by rw [add_comm]; exact hs.empty _
  have hL' : 0 < L := (P.tangent_len hs.toLocalSupport a).trans_le hL
  have h := dist_sq_dot (P.position a - z) (P.position d - z)
  rw [dist_eq_norm,sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,
    dist_comm (P.position a) z, dist_comm (P.position d) z,hd] at h
  rw [hdir] at h
  have hdot : planeDot (dist z (P.position a) • q) (P.position d - z) =
      L * planeDot q (P.position d - z) := by
    unfold L
    simp [planeDot]
    ring
  rw [hdot] at h
  have hsep := pow_le_pow_left₀ (add_nonneg (P.size_pos a).le (P.size_pos d).le)
    (P.separate hne) 2
  apply lt_of_mul_lt_mul_left _ hL'.le
  change L * _ < L * (L - P.size a)
  change _ = L^2 + _ - _ at h
  have hk : 0 ≤ (L-P.size a-r)*(L-P.size a+r) :=
    mul_nonneg (by linarith) (by linarith [hs.nonneg])
  have ht : 0 < P.size d * (P.size a-r) :=
    mul_pos (P.size_pos d) (sub_pos.mpr (hs.small.trans_le (P.radius_ge a.1)))
  linear_combination (h+hsep+hk+2*ht)/2

/-- The entire convex hull of the tangent centres avoids the closed
disc of every other address, including discs that are not tangent. -/
theorem support_foreign {z : ℂ} {r : ℝ} (hs : P.Support z r)
    {a : Address ι} {J : Set (Address ι)} (hne : a ∉ J)
    (ht : ∀ d ∈ J, P.tangent z r d)
    {x : ℂ} (hx : x ∈ convexHull ℝ (P.position '' J)) :
    P.size a < dist x (P.position a) := by
  let L := dist z (P.position a)
  have hL : 0 < L := (P.tangent_len hs.toLocalSupport a).trans_le
    (by rw [add_comm]; exact hs.empty a)
  let q := L⁻¹ • (P.position a-z)
  have hq : ‖q‖ = 1 := by
    unfold q
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL),← dist_eq_norm,dist_comm,
      inv_mul_cancel₀ hL.ne']
  have hdir : P.position a - z = L • q := (smul_inv_smul₀ hL.ne' _).symm
  let S := {x : ℂ | planeDot q (x-z) < L - P.size a}
  have hconv : Convex ℝ S := by
    intro y hy w hw t u ht hu htu
    change planeDot q (t • y + u • w - z) < L - P.size a
    have h : planeDot q (t • y + u • w - z) =
        t * planeDot q (y-z) + u * planeDot q (w-z) := by
      simp [planeDot]
      linear_combination (q.re*z.re+q.im*z.im)*htu
    rw [h]
    change planeDot q (y-z) < L - P.size a at hy
    change planeDot q (w-z) < L - P.size a at hw
    rcases ht.eq_or_lt with he|he
    · rw [← he,zero_mul,zero_add, show u = 1 by linarith,one_mul]
      exact hw
    · linarith [mul_lt_mul_of_pos_left hy he,mul_le_mul_of_nonneg_left hw.le hu,
        congrArg (fun x => x * (L - P.size a)) htu]
  have hsub : P.position '' J ⊆ S := by
    rintro _ ⟨d,hd,rfl⟩
    exact P.support_foreign_dot hs (a := a) (fun he => hne (he ▸ hd)) (ht d hd) hdir
  have h₁ : planeDot q (x-z) < L - P.size a := convexHull_min hsub hconv hx
  have hdot := dot_bound q (P.position a - x)
  rw [hq,one_mul,← dist_eq_norm,dist_comm] at hdot
  have he : planeDot q (P.position a - x) =
      L - planeDot q (x-z) := by
    have h := planeDot_norm_sq q
    rw [hq,one_pow] at h
    have h' : planeDot q (P.position a - z) = L := by
      rw [hdir]
      simp [planeDot] at h ⊢
      linarith [congrArg (fun x => L*x) h]
    simp [planeDot] at h' ⊢
    linarith
  linarith

def offset (a d : Address ι) (z : ℂ) : ℝ :=
  Complex.arg ((P.position d - P.position a) / P.direction a z)

theorem arg_ratio {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Complex.arg y - Complex.arg x ∈ Ioc (-π) π) :
    Complex.arg (y/x) = Complex.arg y - Complex.arg x := by
  rw [← Complex.arg_coe_angle_toReal_eq_arg, Complex.arg_div_coe_angle hy hx, ← Real.Angle.coe_sub]
  exact Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr h

theorem offset_range {z : ℂ} {a d : Address ι} (had : a ≠ d)
    (ha : a ∈ P.active z) (hd : d ∈ P.active z) :
    P.offset a d z ∈ Ioo (-(π/2)) (π/2) := by
  have hu := (P.active_score had ha hd).1
  have h₁ := (P.intercept_bound had).trans (P.active_score_bound had ha hd)
  unfold score at h₁
  have hp : 0 < planeDot (P.direction a z) (P.gradient a d) := by linarith
  unfold gradient at hp
  have h₂ : 0 < planeDot (P.direction a z) (P.position d-P.position a) := by
    have he : planeDot (P.direction a z) ((2 / P.limit a d:ℝ) • (P.position d-P.position a)) =
      (2 / P.limit a d) * planeDot (P.direction a z) (P.position d-P.position a) := by
      simp [planeDot]
      ring
    rw [he] at hp
    exact pos_of_mul_pos_right hp (div_nonneg (by norm_num) (P.limit_pos had).le)
  have hre : 0 < ((P.position d-P.position a) / P.direction a z).re := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq,hu,one_pow,div_one]
    unfold planeDot at h₂
    linarith
  exact abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))

theorem arg_angle {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (h : 0 < det x y) :
    InnerProductGeometry.angle x y = Complex.arg (y/x) := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  rw [Complex.orientation.angle_eq_abs_oangle_toReal hx hy, Complex.oangle,
    Complex.arg_coe_angle_toReal_eq_arg]
  have h₁ : 0 < (star x*y).im := by
    simp [Complex.mul_im, det] at h ⊢
    linarith
  change |Complex.arg (star x*y)| = _
  rw [abs_of_nonneg (Complex.arg_nonneg_iff.mpr h₁.le)]
  rw [div_eq_mul_inv,Complex.inv_def,← mul_assoc,mul_comm y]
  exact (Complex.arg_mul_ofReal _ (inv_pos.mpr (Complex.normSq_pos.mpr hx))).symm

theorem angle_offset {z : ℂ} {a d e : Address ι}
    (had : a ≠ d) (hae : a ≠ e)
    (ha : a ∈ P.active z) (hd : d ∈ P.active z) (he : e ∈ P.active z)
    (h : 0 < turn (P.position a) (P.position d) (P.position e)) :
    ∠ (P.position d) (P.position a) (P.position e) = P.offset a e z - P.offset a d z := by
  let x := P.position d - P.position a
  let y := P.position e - P.position a
  let u := P.direction a z
  have hx : x ≠ 0 := sub_ne_zero.mpr (P.position_ne had.symm)
  have hy : y ≠ 0 := sub_ne_zero.mpr (P.position_ne hae.symm)
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by
    change ‖P.direction a z‖ ≠ 0
    rw [(P.active_score had ha hd).1]
    norm_num)
  have hb := P.offset_range had ha hd
  have hc := P.offset_range hae ha he
  change InnerProductGeometry.angle x y = Complex.arg (y/u) - Complex.arg (x/u)
  rw [arg_angle hx hy h,← arg_ratio (div_ne_zero hx hu) (div_ne_zero hy hu)]
  · rw [div_div_div_cancel_right₀ hu]
  · change P.offset a e z - P.offset a d z ∈ Ioc (-π) π
    exact ⟨by linarith [hb.2,hc.1],by linarith [hb.1,hc.2]⟩

theorem direction_shift (a : Address ι) (z : ℂ) (g : Period) :
    P.direction (shift g a) (A.periodTranslation g+z) = P.direction a z := by
  simp only [direction,position_shift,dist_add_left,add_sub_add_left_eq_sub]

theorem offset_shift (a d : Address ι) (z : ℂ) (g : Period) :
    P.offset (shift g a) (shift g d) (A.periodTranslation g+z) = P.offset a d z := by
  simp only [offset,position_shift,add_sub_add_left_eq_sub,direction_shift]

variable [Fintype ι]

def cornerAngle (j : P.Incidence) : ℝ := ∠ (P.position j.second) (P.position j.first) (P.position j.third)

def leftOffset (j : P.Incidence) : ℝ := P.offset j.first j.second j.centre

def rightOffset (j : P.Incidence) : ℝ :=
  let k := P.pairing j
  P.offset k.second k.first k.centre

def angularSpan (j : P.Incidence) : ℝ := P.rightOffset j - P.leftOffset j

omit [Fintype ι] in
theorem corner_angle (j : P.Incidence) :
    P.cornerAngle j = P.offset j.first j.third j.centre - P.leftOffset j := by
  obtain ⟨ha,hd,he,had,hae,_⟩ := P.corner_active j.corner
  exact P.angle_offset had hae ha hd he (P.corner_positive j.corner)

open Classical in
theorem offset_sum (i : ι) :
    (∑ j : P.Incidence, if j.first.1 = i then P.cornerAngle j else 0) =
      ∑ j : P.Incidence, if j.first.1 = i then P.angularSpan j else 0 := by
  classical
  have hs (p : Prop) [Decidable p] (a b : ℝ) :
      (if p then a - b else 0) = (if p then a else 0) - (if p then b else 0) := by
    split <;> simp
  simp_rw [P.corner_angle,angularSpan,hs,Finset.sum_sub_distrib]
  apply congrArg (· - ∑ j : P.Incidence, if j.first.1 = i then P.leftOffset j else 0)
  let e : P.Incidence ≃ P.Incidence := (Equiv.refl P.Face).prodCongr (Equiv.addRight 2)
  rw [← (P.pairing.trans e.symm).sum_comp (fun j =>
    if j.first.1 = i then P.offset j.first j.third j.centre else 0)]
  apply Finset.sum_congr rfl
  intro j _
  let k := P.pairing j
  have h : (e.symm k).first = k.second := by
    change k.1.corner (k.2 + (-2)) = k.1.corner (k.2+1)
    rw [show k.2 + (-2) = k.2 + 1 by rfl]
  have h' : (e.symm k).third = k.first := by
    change k.1.corner (k.2 + (-2) + 2) = k.1.corner k.2
    rw [add_assoc,neg_add_cancel,add_zero]
  change (if (e.symm k).first.1 = i then P.offset (e.symm k).first (e.symm k).third k.centre else 0)
    = (if j.first.1 = i then P.offset k.second k.first k.centre else 0)
  have hf := congrArg (fun a : Address ι => a.1) (P.pairing_second j)
  change k.second.1 = j.first.1 at hf
  rw [h,h',hf]

theorem internal_span (j : P.Incidence) (h : ¬ P.DirectedSide j.centre j.first j.second) :
    P.angularSpan j = 0 := by
  have hk := P.pair_spec j
  obtain ⟨hg,hc,_⟩ := hk.2.2.resolve_left (fun he => h he.1)
  have h₁ := hk.1
  have h₂ := hk.2.1
  rw [hg,shift_zero] at h₁ h₂
  change P.offset (P.pair j).second (P.pair j).first (P.pair j).centre - _ = 0
  rw [hc,h₁,h₂]
  exact sub_self _

theorem support_pair (j : P.Incidence) (h : P.DirectedSide j.centre j.first j.second) :
    P.DirectedSide (A.periodTranslation (P.edgeShift j) + (P.pairing j).centre) j.second j.first := by
  have hk := (P.pair_spec j).2.2.resolve_right (fun he => he.2.2.1 h)
  have h' := P.directed_shift hk.2 (P.edgeShift j)
  rw [show shift (P.edgeShift j) (P.pair j).first = j.second from P.pairing_first j,
    show shift (P.edgeShift j) (P.pair j).second = j.first from P.pairing_second j] at h'
  exact h'

theorem angularSpan_eq (j : P.Incidence) :
    P.angularSpan j =
      P.offset j.first j.second (A.periodTranslation (P.edgeShift j) + (P.pairing j).centre) -
        P.offset j.first j.second j.centre := by
  unfold angularSpan rightOffset leftOffset
  rw [← P.offset_shift (P.pairing j).second (P.pairing j).first _ (P.edgeShift j),
    P.pairing_second,P.pairing_first]

omit [Fintype ι] in
/-- The signed offset really measures the directed arc. There is no
branch cut on the interval, because every active ray projects positively
onto the line joining the two centres. -/
theorem offset_on_arc {a d : Address ι} (had : a ≠ d) {z w : ℂ}
    (ha : a ∈ P.active z) (hd : d ∈ P.active z)
    {t : ℝ} (ht : t < 0)
    (h : ∀ s ∈ Icc t 0, ∃ y, a ∈ P.active y ∧ d ∈ P.active y ∧
        P.direction a y = rot (P.direction a z) s)
    (hw : P.direction a w = rot (P.direction a z) t) :
    P.offset a d w = P.offset a d z - t := by
  let x := P.position d - P.position a
  let u := P.direction a z
  let p := P.offset a d z
  have hx : x ≠ 0 := sub_ne_zero.mpr (P.position_ne had.symm)
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by
    change ‖P.direction a z‖ ≠ 0
    rw [(P.active_score had ha hd).1]
    norm_num)
  have h₀ : p ∈ Ioo (-(π/2)) (π/2) := P.offset_range had ha hd
  have harg {s : ℝ} (hs : p - s ≤ π/2) (hs₀ : s ≤ 0) :
      Complex.arg (x / rot u s) = p - s := by
    have he : x / rot u s = x / u * Complex.exp ((↑(-s:ℝ):ℂ)*Complex.I) := by
      rw [rot,Complex.ofReal_neg,neg_mul,Complex.exp_neg,div_mul_eq_div_div_swap]
      rfl
    have h₁ : Complex.arg (Complex.exp ((↑(-s:ℝ):ℂ)*Complex.I)) = -s := by
      rw [Complex.exp_mul_I,Complex.arg_cos_add_sin_mul_I]
      exact ⟨by linarith [pi_pos],by linarith [h₀.1]⟩
    rw [he,Complex.arg_mul (div_ne_zero hx hu) (Complex.exp_ne_zero _) (by
      rw [h₁]
      change p + -s ∈ Ioc (-π) π
      rw [← sub_eq_add_neg]
      exact ⟨by linarith [h₀.1,pi_pos],by linarith [pi_pos]⟩),h₁]
    exact (sub_eq_add_neg _ _).symm
  have hp : p - t < π/2 := by
    by_contra! hn
    let s := p - π/2
    obtain ⟨y,hy,hy',he⟩ := h s ⟨by unfold s; linarith,by unfold s; linarith [h₀.2]⟩
    have hr := P.offset_range had hy hy'
    unfold offset at hr
    rw [he,harg (by unfold s;linarith) (by unfold s;linarith [h₀.2])] at hr
    exact hr.2.not_ge (by unfold s; linarith)
  unfold offset
  rw [hw]
  exact harg hp.le ht.le

theorem arc_span (j : P.Incidence) (h : P.DirectedSide j.centre j.first j.second) :
    0 < P.angularSpan j ∧
      ∀ s ∈ Icc (-P.angularSpan j) 0, ∃ y, j.first ∈ P.active y ∧ j.second ∈ P.active y ∧
        P.direction j.first y = rot (P.direction j.first j.centre) s := by
  obtain ⟨w,_,hw,t,ht,hdir,ha⟩ := P.arc_opp h
  have he := P.directed_unique hw (P.support_pair j h)
  have hspan := P.offset_on_arc h.distinct h.left h.right ht ha hdir
  rw [P.angularSpan_eq,← he,hspan,sub_right_comm,sub_self,zero_sub]
  exact ⟨neg_pos.mpr ht,by rw [neg_neg]; exact ha⟩

/-- A ray ending on a two-disc tie extends to a directed side by
following the common bisector counterclockwise. -/
theorem ray_edge {a d : Address ι} (had : a ≠ d) {w : ℂ}
    (ha : a ∈ P.active w) (hd : d ∈ P.active w) (hunique : ¬ P.vertex w) :
    ∃ z, P.DirectedSide z a d := by
  classical
  let u := P.direction a w
  obtain ⟨hu,hscore⟩ := P.active_score had ha hd
  obtain ⟨F,hF,hcell⟩ := P.finite_cell a
  let J := F.erase d
  let g := fun e t => P.score a d (rot u (-t)) - P.score a e (rot u (-t))
  have hne (e : Address ι) (he : e ∈ J) : a ≠ e ∧ d ≠ e := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp he
    exact ⟨fun h => hF (h ▸ h₂),Ne.symm h₁⟩
  have hc (e : Address ι) (_ : e ∈ J) : Continuous (g e) :=
    (((P.score_continuous a d).comp (rot_cont u)).sub
      ((P.score_continuous a e).comp (rot_cont u))).comp continuous_neg
  have h0 (e : Address ι) (he : e ∈ J) : 0 < g e 0 := by
    unfold g
    rw [neg_zero,rot_zero]
    have h := hne e he
    apply sub_pos.mpr
    apply lt_of_le_of_ne (hscore e h.1).1
    intro heq
    exact hunique ⟨a,d,e,had,h.1,h.2,ha,hd,(hscore e h.1).2.mpr heq⟩
  have hb : ∃ t < 0, ∃ j ∈ J, g j t < 0 := by
    obtain ⟨v,hv,hv'⟩ := P.score_negative had
    obtain ⟨j,hj,hj'⟩ := P.score_max hcell hF v hv
    have hp : ‖v/u‖ = 1 := by rw [norm_div,hu,hv,one_div,inv_one]
    have h₃ := Complex.norm_mul_exp_arg_mul_I (v/u)
    rw [hp,Complex.ofReal_one,one_mul] at h₃
    have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    let x := -(Complex.arg (v/u)+2*π)
    have hx : x < 0 := by unfold x; linarith [Complex.neg_pi_lt_arg (v/u),pi_pos]
    refine ⟨x,hx,j,Finset.mem_erase.mpr ⟨fun h => hv'.not_gt (h ▸ hj'),hj⟩,?_⟩
    unfold g x
    rw [neg_neg,rot,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_mul,
        Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,mul_one,h₃,div_mul_cancel₀ _ hn]
    exact sub_neg.mpr (hv'.trans hj')
  obtain ⟨t,ht,hbound,⟨e,he,heq⟩,hsl⟩ := first_switch J g hc (fun j hj => (h0 j hj).le)
    (fun j hj h => ((h0 j hj).ne' h).elim) hb
  have hmax {s : ℝ} (hs : s ∈ Icc t 0) (f : Address ι) (hf : f ∈ F) :
      P.score a f (rot u (-s)) ≤ P.score a d (rot u (-s)) := by
    by_cases heq : f = d
    · rw [heq]
    · exact sub_nonneg.mp (hbound s hs f (Finset.mem_erase.mpr ⟨heq,hf⟩))
  obtain ⟨z,hz,hz',hdir,hactive⟩ := P.score_active had hcell hF (rot u (-t))
    ((rot_norm u _).trans hu) (hmax ⟨le_rfl,ht.le⟩)
  obtain ⟨hs,hT⟩ := P.support_active had hz hz'
  have he' := hne e he
  have hze := (hactive e he'.1).mpr (sub_eq_zero.mp heq).symm
  refine ⟨z,had,hz,hz',⟨e,hze,he'.1,he'.2⟩,?_⟩
  intro f hf haf hdf
  apply (P.slope_order hs.toLocalSupport had haf hdf
    ((hT a).mpr hz) ((hT d).mpr hz') ((hT f).mpr hf)).mp
  apply lt_of_le_of_ne
  · rw [hdir]
    by_contra! hneg
    have hd' : HasDerivAt (g f)
        (-(P.slope a d (rot u (-t)) - P.slope a f (rot u (-t)))) t := by
      convert ((P.score_deriv a d u (-t)).sub (P.score_deriv a f u (-t))).comp t
        (hasDerivAt_id' t).neg using 1
      · rfl
      · ring
    have heq' : g f t = 0 := sub_eq_zero.mpr ((hactive f haf).mp hf).symm
    obtain ⟨s,hs',hgt⟩ := ((sign_right hd' (neg_neg_of_pos (sub_pos.mpr hneg))).and
      ((eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin |>.exists
    obtain ⟨y,hy,hy',hy'',_⟩ := P.score_active had hcell hF (rot u (-s))
      ((rot_norm u _).trans hu) (hmax ⟨hgt.le,hs'.2.le⟩)
    have hcmp := ((P.active_score had hy hy').2 f haf).1
    rw [hy''] at hcmp
    exact (hs'.1.trans_eq heq').not_ge (sub_nonneg.mpr hcmp)
  · exact fun heq => hdf (P.slope_injective hs.toLocalSupport had haf
      ((hT a).mpr hz) ((hT d).mpr hz') ((hT f).mpr hf) heq)

omit [Fintype ι] in
/-- All rays of a two-disc tie lie between the two directed support
endpoints. A point beyond either endpoint would cross a competitor
with a derivative of the prohibited sign. -/
theorem offset_bounds {a d : Address ι} {z w y : ℂ}
    (hz : P.DirectedSide z a d) (hw : P.DirectedSide w d a)
    (ha : a ∈ P.active y) (hd : d ∈ P.active y) :
    P.offset a d y ∈ Icc (P.offset a d z) (P.offset a d w) := by
  let x := P.position d - P.position a
  let u := P.direction a y
  have hx : x ≠ 0 := sub_ne_zero.mpr (P.position_ne hz.distinct.symm)
  have hu : ‖u‖ = 1 := (P.active_score hz.distinct ha hd).1
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu];norm_num)
  have h₀ := P.offset_range hz.distinct ha hd
  have hrot (z : ℂ) (ha' : a ∈ P.active z) (hd' : d ∈ P.active z) :
      rot (P.direction a z) (P.offset a d z - P.offset a d y) = u := by
    let v := P.direction a z
    have hv : ‖v‖ = 1 := (P.active_score hz.distinct ha' hd').1
    have hv' : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv];norm_num)
    have he := Complex.norm_mul_exp_arg_mul_I (x/v)
    have he' := Complex.norm_mul_exp_arg_mul_I (x/u)
    rw [norm_div,hv,div_one] at he
    rw [norm_div,hu,div_one] at he'
    have hn : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
    change Complex.exp (↑(Complex.arg (x/v) - Complex.arg (x/u)) * Complex.I) * v = u
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,← eq_div_iff hv']
    rw [← mul_div_mul_left _ _ hn,he,he']
    field_simp
  constructor
  · by_contra! h
    have h₁ := P.offset_range hz.distinct hz.left hz.right
    exact P.active_unique_forward hz ha hd (sub_pos.mpr h)
      (by linarith [h₁.2,h₀.1]) (hrot z hz.left hz.right)
  · by_contra! h
    have h₁ := P.offset_range hz.distinct hw.right hw.left
    let t := P.offset a d y - P.offset a d w
    have ht : 0 < t := sub_pos.mpr h
    have ht' : t < π := by unfold t; linarith [h₁.1,h₀.2]
    have hdir : rot (P.direction a w) (-t) = u := by
      rw [show -t = P.offset a d w - P.offset a d y by unfold t; ring]
      exact hrot w hw.right hw.left
    obtain ⟨e,he,hde,hae⟩ := hw.third
    have hu' := P.active_score hz.distinct hw.right hw.left
    let v := P.direction a w
    let g := fun s => P.score a d (rot v (-s)) - P.score a e (rot v (-s))
    have hzero : g 0 = 0 := by
      unfold g v
      rw [neg_zero,rot_zero,(hu'.2 e hae).2.mp he,sub_self]
    have hgg : g t < 0 := by
      apply negative_interval (r := fun s => -(P.slope a d (rot v (-s)) - P.slope a e (rot v (-s))))
        ht ((((P.score_continuous a d).comp (rot_cont v)).sub
          ((P.score_continuous a e).comp (rot_cont v))).comp continuous_neg) hzero
      intro s hs heq
      have hp := P.score_interpolation a d u ht ht' ⟨sub_nonneg.mpr hs.2,sub_le_self t hs.1⟩
        (P.intercept_bound hz.distinct) (P.active_score_bound hz.distinct ha hd)
        (by
          have hrot' : rot u t = v := by
            rw [← hdir,rot,rot,Complex.ofReal_neg,neg_mul,Complex.exp_neg,← mul_assoc,
              mul_inv_cancel₀ (Complex.exp_ne_zero _),one_mul]
          rw [hrot']
          exact P.active_score_bound hz.distinct hw.right hw.left)
      have hrot' : rot u (t-s) = rot v (-s) := by
        rw [← hdir]
        unfold rot v
        rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,Complex.ofReal_neg,neg_mul,Complex.exp_neg,
          Complex.ofReal_neg,neg_mul,Complex.exp_neg]
        have hne := Complex.exp_ne_zero ((t:ℂ)*Complex.I)
        field_simp
      rw [hrot'] at hp
      change P.score a d (rot v (-s)) - P.score a e (rot v (-s)) = 0 at heq
      have hsl := P.score_tie_orientation hae hz.distinct hde.symm
        ((rot_norm v (-s)).trans hu'.1) (by rw [← sub_eq_zero.mp heq];exact hp)
        (sub_eq_zero.mp heq).symm
      refine ⟨neg_neg_of_pos (sub_pos.mpr (hsl.mpr (by
        rw [turn_cyclic,turn_cyclic]
        exact hw.positive e he hde hae))),?_⟩
      convert ((P.score_deriv a d v (-s)).sub (P.score_deriv a e v (-s))).comp s
        (hasDerivAt_id' s).neg using 1
      · rfl
      · ring
    unfold g v at hgg
    rw [hdir] at hgg
    exact (sub_neg.mp hgg).not_ge ((P.active_score hz.distinct ha hd).2 e hae).1

theorem radial_cover (i : ι) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ j : P.Incidence, j.first.1 = i ∧ P.DirectedSide j.centre j.first j.second ∧
      Complex.arg (u / P.direction j.first j.centre) ∈ Icc (-P.angularSpan j) 0 := by
  let a : Address ι := (i,0)
  obtain ⟨r,⟨hr,hy,hy'⟩,_⟩ := P.ray_boundary a u hu
  let y := P.position a + (r:ℂ)*u
  have hdir : P.direction a y = u := by
    have hs : dist y (P.position a) = r := by
      rw [dist_eq_norm,show y - P.position a = _ from add_sub_cancel_left _ _,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one]
    unfold direction
    rw [hs,show y - P.position a = _ from add_sub_cancel_left _ _]
    change (r⁻¹:ℝ) • (r • u) = u
    exact inv_smul_smul₀ hr.ne' _
  obtain ⟨d,z,hd,hz⟩ : ∃ d z, d ∈ P.active y ∧ P.DirectedSide z a d := by
    by_cases h : P.vertex y
    · obtain ⟨d,hd,_⟩ := P.directed_next h hy
      exact ⟨d,y,hd.right,hd⟩
    · obtain ⟨d,had,hd⟩ := P.boundary_tie hy hy'
      obtain ⟨z,hz⟩ := P.ray_edge had hy hd h
      exact ⟨d,z,hd,hz⟩
  obtain ⟨g,hg,_⟩ := cell_rep (A := A) z
  have hside := P.directed_shift hz g
  obtain ⟨w,hw⟩ := P.boundary_corner (P.pivot_active (P.directed_vertex hside)) hside
  obtain ⟨f,k,hf,h₁,h₂,_⟩ := P.corner_to_face hg hw
  let j : P.Incidence := (f,k)
  have hj : P.DirectedSide j.centre j.first j.second := by
    unfold j Incidence.centre Incidence.first Incidence.second
    rw [hf,h₁,h₂]
    exact hside
  refine ⟨j,by change (f.corner k).1 = i; rw [h₁];rfl,hj,?_⟩
  have h₃ : j.first ∈ P.active (A.periodTranslation g+y) := by
    change f.corner k ∈ _
    rw [h₁]
    exact (P.active_shift _ _ _).mpr hy
  have h₄ : j.second ∈ P.active (A.periodTranslation g+y) := by
    change f.corner (k+1) ∈ _
    rw [h₂]
    exact (P.active_shift _ _ _).mpr hd
  have hdir' : P.direction j.first (A.periodTranslation g+y) = u := by
    change P.direction (f.corner k) _ = _
    rw [h₁,P.direction_shift,hdir]
  have hbound := P.offset_bounds hj (P.support_pair j hj) h₃ h₄
  have h₅ := P.offset_range hj.distinct h₃ h₄
  have h₆ := P.offset_range hj.distinct hj.left hj.right
  have h₇ : Complex.arg (u / P.direction j.first j.centre) =
      P.offset j.first j.second j.centre - P.offset j.first j.second (A.periodTranslation g+y) := by
    let x := P.position j.second - P.position j.first
    let v := P.direction j.first j.centre
    have hx : x ≠ 0 := sub_ne_zero.mpr (P.position_ne hj.distinct.symm)
    have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu];norm_num)
    have hv : v ≠ 0 := norm_ne_zero_iff.mp (by
      change ‖P.direction j.first j.centre‖ ≠ 0
      rw [(P.active_score hj.distinct hj.left hj.right).1];norm_num)
    have h := arg_ratio (div_ne_zero hx hu') (div_ne_zero hx hv)
      (by
        change P.offset j.first j.second j.centre - Complex.arg (x/u) ∈ Ioc (-π) π
        rw [← hdir']
        change P.offset j.first j.second j.centre - P.offset j.first j.second (A.periodTranslation g+y) ∈ _
        exact ⟨by linarith [h₅.2,h₆.1],by linarith [h₅.1,h₆.2]⟩)
    rw [show x/v/(x/u) = u/v by field_simp] at h
    unfold offset
    rw [hdir']
    exact h
  rw [h₇,P.angularSpan_eq]
  exact ⟨by linarith [hbound.2],sub_nonpos.mpr hbound.1⟩

theorem radial_strict (j : P.Incidence) (h : P.DirectedSide j.centre j.first j.second)
    {s : ℝ} (hs : s ∈ Ioo (-P.angularSpan j) 0) :
    ∃ z, j.first ∈ P.active z ∧ j.second ∈ P.active z ∧
      P.direction j.first z = rot (P.direction j.first j.centre) s ∧
      ∀ e ∈ P.active z, e = j.first ∨ e = j.second := by
  let a := j.first
  let d := j.second
  let u := P.direction a j.centre
  have h₀ := (P.active_score h.distinct h.left h.right).1
  have hbound := (P.arc_span j h).2
  obtain ⟨z,hz,hd,hdir⟩ := hbound s ⟨hs.1.le,hs.2.le⟩
  refine ⟨z,hz,hd,hdir,?_⟩
  intro e he
  by_contra! hn
  have hae : a ≠ e := Ne.symm hn.1
  have hde : d ≠ e := Ne.symm hn.2
  obtain ⟨hsup,htan⟩ := P.support_active h.distinct hz hd
  let g := fun t => P.score a d (rot u t) - P.score a e (rot u t)
  have hg (t : ℝ) (ht : t ∈ Icc (-P.angularSpan j) 0) : 0 ≤ g t := by
    obtain ⟨y,hy,hy',hy''⟩ := hbound t ht
    have hh := ((P.active_score h.distinct hy hy').2 e hae).1
    rw [hy''] at hh
    exact sub_nonneg.mpr hh
  have heq : g s = 0 := by
    have hx := ((P.active_score h.distinct hz hd).2 e hae).2.mp he
    rw [hdir] at hx
    exact sub_eq_zero.mpr hx.symm
  have hder : HasDerivAt g (P.slope a d (rot u s) - P.slope a e (rot u s)) s :=
    (P.score_deriv a d u s).sub (P.score_deriv a e u s)
  have hsl : P.slope a d (rot u s) - P.slope a e (rot u s) ≠ 0 := by
    intro hh
    change P.slope a d (rot (P.direction j.first j.centre) s) -
      P.slope a e (rot (P.direction j.first j.centre) s) = 0 at hh
    rw [← hdir] at hh
    exact hde (P.slope_injective hsup.toLocalSupport h.distinct hae
      ((htan _).mpr hz) ((htan _).mpr hd) ((htan _).mpr he) (sub_eq_zero.mp hh))
  rcases lt_or_gt_of_ne hsl with hl|hr
  · obtain ⟨t,ht,ht'⟩ := ((sign_right hder hl).and
      ((eventually_lt_nhds hs.2).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin |>.exists
    exact (ht.1.trans_eq heq).not_ge (hg t ⟨hs.1.le.trans ht'.le,ht.2.le⟩)
  · obtain ⟨t,ht,ht'⟩ := ((sign_left hder.neg (neg_lt_zero.mpr hr)).and
      ((eventually_gt_nhds hs.1).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin |>.exists
    have hx : -g s < -g t := ht.1
    rw [heq] at hx
    linarith [hg t ⟨ht.2.le,ht'.le.trans hs.2.le⟩]

theorem radial_strict_arg (j : P.Incidence) (h : P.DirectedSide j.centre j.first j.second)
    {u : ℂ} (hu : ‖u‖ = 1)
    (hs : Complex.arg (u / P.direction j.first j.centre) ∈ Ioo (-P.angularSpan j) 0) :
    ∃ z, j.first ∈ P.active z ∧ j.second ∈ P.active z ∧ P.direction j.first z = u ∧
      ∀ e ∈ P.active z, e = j.first ∨ e = j.second := by
  obtain ⟨z,hz,hd,hdir,huniq⟩ := P.radial_strict j h hs
  have hv := (P.active_score h.distinct h.left h.right).1
  have hv' : P.direction j.first j.centre ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have he := Complex.norm_mul_exp_arg_mul_I (u / P.direction j.first j.centre)
  rw [norm_div,hu,hv,one_div,inv_one,Complex.ofReal_one,one_mul] at he
  rw [rot,he,div_mul_cancel₀ _ hv'] at hdir
  exact ⟨z,hz,hd,hdir,huniq⟩

theorem boundary_unique {a : Address ι} {x y : ℂ}
    (hx : a ∈ P.active x) (hy : a ∈ P.active y)
    (h₁ : ∃ d, a ≠ d ∧ d ∈ P.active x) (h₂ : ∃ d, a ≠ d ∧ d ∈ P.active y)
    (he : P.direction a x = P.direction a y) : x = y := by
  obtain ⟨d,had,hd⟩ := h₁
  obtain ⟨e,hae,he'⟩ := h₂
  have h₁ := (P.support_of_tie had hx hd).1
  have h₂ := (P.support_of_tie hae hy he').1
  unfold clearance at h₁ h₂
  have hpos : 0 < dist x (P.position a) := by linarith [P.size_pos a]
  have hpos' : 0 < dist y (P.position a) := by linarith [P.size_pos a]
  obtain ⟨_,_,h⟩ := P.ray_boundary a (P.direction a x) (P.direction_norm hpos)
  have hn : x ∉ interior (P.cell a) := fun h => (P.interior_cell.mp h d had).ne
    ((P.active_eq hx).mp hd)
  have hn' : y ∉ interior (P.cell a) := fun h => (P.interior_cell.mp h e hae).ne
    ((P.active_eq hy).mp he')
  have hr := h (dist x (P.position a)) (by dsimp only; rw [P.direction_point hpos];exact ⟨hpos,hx,hn⟩)
  have hr' := h (dist y (P.position a)) (by dsimp only; rw [he,P.direction_point hpos'];exact ⟨hpos',hy,hn'⟩)
  rw [← P.direction_point hpos,← P.direction_point hpos',he,hr,hr']

theorem radial_disjoint (j k : P.Incidence)
    (hj : P.DirectedSide j.centre j.first j.second)
    (hk : P.DirectedSide k.centre k.first k.second)
    (h : j.first.1 = k.first.1) {u : ℂ} (hu : ‖u‖ = 1)
    (h₁ : Complex.arg (u / P.direction j.first j.centre) ∈ Ioo (-P.angularSpan j) 0)
    (h₂ : Complex.arg (u / P.direction k.first k.centre) ∈ Ioo (-P.angularSpan k) 0) :
    j = k := by
  obtain ⟨x,hx,hx',hdir,huniq⟩ := P.radial_strict_arg j hj hu h₁
  obtain ⟨y,hy,hy',hdir',_⟩ := P.radial_strict_arg k hk hu h₂
  let g := j.first.2 - k.first.2
  have hfirst : shift g k.first = j.first := Prod.ext h.symm (sub_add_cancel _ _)
  have hy₀ := (P.active_shift g k.first y).mpr hy
  have hy₁ := (P.active_shift g k.second y).mpr hy'
  have hne := (shift_inj g).ne hk.distinct
  rw [hfirst] at hy₀ hne
  have hdir₀ : P.direction j.first (A.periodTranslation g+y) = u := by
    rw [← hfirst,P.direction_shift,hdir']
  have heq := P.boundary_unique hx hy₀ ⟨_,hj.distinct,hx'⟩ ⟨_,hne,hy₁⟩
    (hdir.trans hdir₀.symm)
  have hsecond : shift g k.second = j.second :=
    (huniq _ (heq.symm ▸ hy₁)).resolve_left hne.symm
  have hs := P.directed_shift hk g
  rw [hfirst,hsecond] at hs
  have hc := P.directed_unique hs hj
  obtain ⟨hg,hc'⟩ := cell_rep_unique k.centre_mem j.centre_mem hc
  rw [hg,shift_zero] at hfirst hsecond
  have hcorner := k.corner
  rw [hc',hfirst,hsecond] at hcorner
  exact Incidence.ext hc'.symm hfirst.symm hsecond.symm (P.corner_unique j.corner hcorner)

theorem sector_measure {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z => z/u) volume volume := by
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu];norm_num)
  have h := normalFrame_measurePreserving (Ne.symm hne)
  have he : normalFrame 0 u = fun z => z/u := by
    funext z
    apply Complex.ext <;> simp [normalFrame,normalRotation,point,dist_zero_left,hu,Complex.div_re,
      Complex.div_im,Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.mul_im] <;> ring
  rwa [he] at h

theorem arg_null (u : ℂ) (t : ℝ) (h : u ≠ 0) : volume {x : ℂ | Complex.arg (x/u) = t} = 0 := by
  apply measure_mono_null _ (through_line_null 0 (Complex.exp ((t:ℂ)*Complex.I)*u))
  intro x hx
  refine ⟨‖x/u‖,?_⟩
  have he := Complex.norm_mul_exp_arg_mul_I (x/u)
  rw [show Complex.arg (x/u) = t from hx] at he
  rw [zero_add,sub_zero,← mul_assoc,he,div_mul_cancel₀ _ h]

theorem span_le (j : P.Incidence) (h : P.DirectedSide j.centre j.first j.second) :
    P.angularSpan j < π := by
  have h₁ := P.offset_range h.distinct h.left h.right
  have h₂ := P.offset_range h.distinct (P.support_pair j h).right (P.support_pair j h).left
  rw [P.angularSpan_eq]
  linarith [h₁.1,h₂.2]

open Classical in
theorem turn_sum (i : ι) :
    (∑ j : P.Incidence, if j.first.1 = i then P.cornerAngle j else 0) = 2*π := by
  classical
  rw [P.offset_sum]
  let I := Finset.univ.filter fun j : P.Incidence => j.first.1 = i ∧ P.DirectedSide j.centre j.first j.second
  let S := fun j : P.Incidence =>
    (fun z => z / P.direction j.first j.centre) ⁻¹' unitAngularSector (-P.angularSpan j) 0
  have hm (j : P.Incidence) (_ : j ∈ I) : MeasurableSet (S j) :=
    (unitAngularSector_measurable _ _).preimage (by fun_prop)
  have hvol (j : P.Incidence) (hj : j ∈ I) : volume (S j) = ENNReal.ofReal (P.angularSpan j / 2) := by
    have h := (Finset.mem_filter.mp hj).2.2
    unfold S
    rw [(sector_measure (P.active_score h.distinct h.left h.right).1).measure_preimage
      (unitAngularSector_measurable _ _).nullMeasurableSet,
      unitAngularSector_volume (by linarith [P.span_le j h]) pi_pos.le
        (neg_nonpos.mpr (P.arc_span j h).1.le),zero_sub,neg_neg]
  have hd : (I : Set P.Incidence).PairwiseDisjoint S := by
    intro j hj k hk hne
    change Disjoint (S j) (S k)
    rw [Set.disjoint_left]
    intro z hz hz'
    have h₁ := (Finset.mem_filter.mp hj).2
    have h₂ := (Finset.mem_filter.mp hk).2
    have hu := (P.active_score h₁.2.distinct h₁.2.left h₁.2.right).1
    have hp : 0 < ‖z‖ := by
      have hpos := hz.1.1
      rw [norm_div,hu,div_one] at hpos
      exact hpos
    let v := z / (‖z‖:ℂ)
    have hv : ‖v‖ = 1 := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne']
    have harg (w : ℂ) : Complex.arg (v/w) = Complex.arg (z/w) := by
      unfold v
      rw [div_right_comm,Complex.arg_div_ofReal _ hp]
    apply hne
    exact P.radial_disjoint j k h₁.2 h₂.2 (h₁.1.trans h₂.1.symm) hv
      (by rw [harg]; exact hz.2) (by rw [harg]; exact hz'.2)
  let T := ⋃ j ∈ I, S j
  let B := Metric.closedBall (0:ℂ) 1
  have hsub : T ⊆ B := by
    intro z hz
    obtain ⟨j,hj,hz⟩ := mem_iUnion₂.mp hz
    have h := (Finset.mem_filter.mp hj).2.2
    have hu := (P.active_score h.distinct h.left h.right).1
    have hle := hz.1.2
    rw [norm_div,hu,div_one] at hle
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hle
  have hcover : B ≤ᵐ[volume] T := by
    let Z := fun j : P.Incidence => {z : ℂ | Complex.arg (z / P.direction j.first j.centre) = 0} ∪
      {z : ℂ | Complex.arg (z / P.direction j.first j.centre) = -P.angularSpan j}
    have hn : volume (⋃ j ∈ I, Z j) = 0 := by
      apply le_antisymm ((measure_biUnion_finset_le I Z).trans (le_of_eq ?_)) bot_le
      apply Finset.sum_eq_zero
      intro j hj
      have h := (Finset.mem_filter.mp hj).2.2
      have hu := (P.active_score h.distinct h.left h.right).1
      exact measure_union_null (arg_null _ _ (norm_ne_zero_iff.mp (by rw [hu];norm_num)))
        (arg_null _ _ (norm_ne_zero_iff.mp (by rw [hu];norm_num)))
    have hnull : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ ⋃ j ∈ I, Z j := by rw [ae_iff];simpa only [not_not,Set.ofPred_mem_eq] using hn
    have hzero : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hnull,hzero] with z hz hz' hz''
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz'
    let v := z / (‖z‖:ℂ)
    have hv : ‖v‖ = 1 := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne']
    obtain ⟨j,hj,hj',harg⟩ := P.radial_cover i v hv
    have hmem : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hj'⟩
    have h : z ∉ Z j := fun h => hz (mem_iUnion₂.mpr ⟨j,hmem,h⟩)
    refine mem_iUnion₂.mpr ⟨j,hmem,?_,?_⟩
    · rw [norm_div,(P.active_score hj'.distinct hj'.left hj'.right).1,div_one]
      exact ⟨hp,by simpa [B,Metric.mem_closedBall] using hz''⟩
    · unfold v at harg
      rw [div_right_comm,Complex.arg_div_ofReal _ hp] at harg
      exact ⟨lt_of_le_of_ne harg.1 (fun he => h (Or.inr he.symm)),
        lt_of_le_of_ne harg.2 (fun he => h (Or.inl he))⟩
  have he : (∑ j ∈ I, volume (S j)) = volume B := by
    rw [← measure_biUnion_finset hd hm]
    exact le_antisymm (measure_mono hsub) (measure_mono_ae hcover)
  have hnn (j : P.Incidence) (hj : j ∈ I) : 0 ≤ P.angularSpan j / 2 :=
    div_nonneg (P.arc_span j (Finset.mem_filter.mp hj).2.2).1.le (by norm_num)
  rw [Finset.sum_congr rfl hvol,← ENNReal.ofReal_sum_of_nonneg hnn,← Finset.sum_div] at he
  unfold B at he
  rw [Achievability.metric_closedBall_area _ zero_le_one,one_pow,mul_one] at he
  have hsum := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (by rw [Finset.sum_div];exact Finset.sum_nonneg hnn),
    ENNReal.toReal_ofReal pi_pos.le] at hsum
  have hI : (∑ j : P.Incidence, if j.first.1 = i then P.angularSpan j else 0) =
      ∑ j ∈ I, P.angularSpan j := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.first.1 = i
    · by_cases h : P.DirectedSide j.centre j.first j.second
      · simp [hj,h]
      · simp [hj,h,P.internal_span j h]
    · simp [hj]
  rw [hI]
  linarith

end
end GlobalOptimality.SupportedPacking

