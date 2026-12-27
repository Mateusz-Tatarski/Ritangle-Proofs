module

public import Ritangle2020.GreenSlice
public import Ritangle2020.Index

@[expose] public section

/-! Count turns by the jumps of the floor of a lifted angle. -/
namespace Ritangle2020.Green
open Set Metric MeasureTheory Filter Winding
open scoped Topology
noncomputable section

/-- Correction for the jump at an upward or downward crossing. The value
at the crossing itself uses the upper of the two adjacent floor values. -/
private def pulse (t d x : ℝ) : ℤ :=
  if 0 < d then if t ≤ x then 1 else 0 else if t < x then -1 else 0

private theorem pulse_off {x t d : ℝ} (h : t ≠ x) :
    ∀ᶠ y in 𝓝 x, pulse t d y = pulse t d x := by
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [lt_mem_nhds h] with y hy
    simp [pulse,h,hy,h.le,hy.le]
  · filter_upwards [gt_mem_nhds h] with y hy
    simp [pulse,h.not_ge,h.not_gt,hy.not_ge,hy.not_gt]

private theorem pulse_near {f : ℝ → ℝ} {t : ℝ} (hd : deriv f t ≠ 0) :
    ∀ᶠ y in 𝓝 t, pulse t (deriv f t) y - pulse t (deriv f t) t =
      if f y < f t then -1 else 0 := by
  have hs := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.tendsto_slope
  rcases hd.lt_or_gt with h|h
  · filter_upwards [eventually_nhdsWithin_iff.mp (hs.eventually (gt_mem_nhds h))] with y hy
    rcases lt_trichotomy y t with h'|rfl|h'
    · have hneg : (f y - f t) / (y - t) < 0 := by simpa [slope_def_field] using hy h'.ne
      have hpos := sub_pos.mp ((div_neg_iff.mp hneg).resolve_right
        (fun h'' => (sub_neg.mpr h').not_gt h''.2)).1
      simp [pulse,h.not_gt,h'.not_gt,hpos.not_gt]
    · simp
    · have hneg : (f y - f t) / (y - t) < 0 := by simpa [slope_def_field] using hy h'.ne'
      have hneg' := sub_neg.mp ((div_neg_iff.mp hneg).resolve_left
        (fun h'' => (sub_pos.mpr h').not_gt h''.2)).1
      simp [pulse,h.not_gt,h',hneg']
  · filter_upwards [eventually_nhdsWithin_iff.mp (hs.eventually (lt_mem_nhds h))] with y hy
    rcases lt_trichotomy y t with h'|rfl|h'
    · have hpos : 0 < (f y - f t) / (y - t) := by simpa [slope_def_field] using hy h'.ne
      have hneg := sub_neg.mp ((div_pos_iff.mp hpos).resolve_left
        (fun h'' => (sub_neg.mpr h').not_gt h''.2)).1
      simp [pulse,h,h'.not_ge,hneg]
    · simp
    · have hpos : 0 < (f y - f t) / (y - t) := by simpa [slope_def_field] using hy h'.ne'
      have hpos' := sub_pos.mp ((div_pos_iff.mp hpos).resolve_right
        (fun h'' => (sub_pos.mpr h').not_gt h''.2)).1
      simp [pulse,h,h'.le,hpos'.not_gt]

private theorem floor_near {x : ℝ} (hx : Circle.exp (2*Real.pi*x) = 1) :
    ∀ᶠ y in 𝓝 x, ⌊y⌋ - ⌊x⌋ = if Real.sin (2*Real.pi*y) < 0 then -1 else 0 := by
  obtain ⟨n,hn⟩ := Circle.exp_eq_one.mp hx
  have he : x = (n:ℝ) := by nlinarith [Real.pi_pos]
  subst x
  filter_upwards [Ioo_mem_nhds (show (n:ℝ)-1/2 < n by linarith)
    (show (n:ℝ) < n+1/2 by linarith)] with y hy
  have hsin : Real.sin (2*Real.pi*y) = Real.sin (2*Real.pi*(y-n)) := by
    rw [mul_sub,mul_comm (2*Real.pi) (n:ℝ),Real.sin_sub_int_mul_two_pi]
  rw [hsin,Int.floor_intCast]
  rcases lt_or_ge y (n:ℝ) with h|h
  · have h' : ⌊y⌋ = n-1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith [hy.1],by push_cast; linarith⟩
    have hsin' := Real.sin_neg_of_neg_of_neg_pi_lt
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2*Real.pi) (sub_neg.mpr h))
      (by nlinarith [Real.pi_pos,hy.1])
    rw [h',ite_eq_left hsin']
    ring
  · have h' : ⌊y⌋ = n := Int.floor_eq_iff.mpr ⟨h,by linarith [hy.2]⟩
    have hsin' := Real.sin_nonneg_of_mem_Icc (x := 2*Real.pi*(y-n))
      ⟨mul_nonneg (by positivity) (sub_nonneg.mpr h),by nlinarith [Real.pi_pos,hy.2]⟩
    rw [h',ite_eq_right hsin'.not_gt,sub_self]

private theorem floor_off {x : ℝ} (hx : Circle.exp (2*Real.pi*x) ≠ 1) :
    ∀ᶠ y in 𝓝 x, ⌊y⌋ = ⌊x⌋ := by
  have h : (⌊x⌋:ℝ) < x := (Int.floor_le x).lt_of_ne (fun e =>
    hx (Circle.exp_eq_one.mpr ⟨⌊x⌋,by rw [← e,Int.floor_intCast]; ring⟩))
  filter_upwards [Ioo_mem_nhds h (Int.lt_floor_add_one x)] with y hy
  exact Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩

private theorem count_floor {l r : ℝ} (hlr : l < r) (f : ℝ → ℝ) (y : ℝ)
    (g : Icc l r → ℝ) (hg : Continuous g)
    (hsin : ∀ t : Icc l r, Real.sin (2*Real.pi*g t) < 0 ↔ f t < y)
    (T : Finset ℝ) (hT : ∀ t : Icc l r, t.val ∈ T ↔ Circle.exp (2*Real.pi*g t) = 1)
    (hreg : ∀ t ∈ T, t ∈ Ioo l r ∧ deriv f t ≠ 0 ∧ f t = y) :
    ⌊g ⟨r,right_mem_Icc.mpr hlr.le⟩⌋ - ⌊g ⟨l,left_mem_Icc.mpr hlr.le⟩⌋ =
      ∑ t ∈ T, if 0 < deriv f t then (1:ℤ) else -1 := by
  let _ : PreconnectedSpace (Icc l r) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let P := fun (t : ℝ) (u : Icc l r) => pulse t (deriv f t) u
  let F := fun u : Icc l r => ⌊g u⌋ - ∑ t ∈ T, P t u
  have hF : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hconst : ∀ᶠ z in 𝓝 x, ∀ t ∈ T.erase x.val, P t z = P t x := by
      apply (T.erase x.val).eventually_all.mpr
      intro t ht
      exact continuous_subtypeVal.continuousAt.tendsto.eventually
        (pulse_off (Finset.mem_erase.mp ht).1)
    by_cases hx : x.val ∈ T
    · have h₁ := hg.continuousAt.tendsto.eventually (floor_near ((hT x).mp hx))
      have h₂ := continuous_subtypeVal.continuousAt.tendsto.eventually (pulse_near (hreg _ hx).2.1)
      filter_upwards [hconst,h₁,h₂] with z hz hz₁ hz₂
      unfold F
      rw [← T.sum_erase_add (fun t => P t z) hx,← T.sum_erase_add (fun t => P t x) hx,
        Finset.sum_congr rfl hz]
      simp only [hsin z] at hz₁
      rw [(hreg _ hx).2.2] at hz₂
      change P x.val z - P x.val x = _ at hz₂
      omega
    · have h₁ := hg.continuousAt.tendsto.eventually (floor_off (mt (hT x).mpr hx))
      filter_upwards [hconst,h₁] with z hz hz₁
      rw [Finset.erase_eq_of_notMem hx] at hz
      unfold F
      rw [hz₁,Finset.sum_congr rfl hz]
  let x : Icc l r := ⟨l,left_mem_Icc.mpr hlr.le⟩
  let z : Icc l r := ⟨r,right_mem_Icc.mpr hlr.le⟩
  have he := hF.apply_eq_of_preconnectedSpace z x
  have h₀ : ∑ t ∈ T, P t x = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have h := (hreg t ht).1.1
    simp [P,pulse,x,h.not_ge,h.not_gt]
  have h₁ : ∑ t ∈ T, P t z = ∑ t ∈ T, if 0 < deriv f t then (1:ℤ) else -1 := by
    apply Finset.sum_congr rfl
    intro t ht
    have h := (hreg t ht).1.2
    simp [P,pulse,z,h,h.le]
  unfold F at he
  rw [h₀,h₁] at he
  change ⌊g z⌋ - ⌊g x⌋ = _
  omega

open Excursions unitInterval

variable (A : Arc)

def parameter (t : I) : Icc A.l A.r :=
  ⟨A.l + (A.r-A.l)*t,
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr A.lt.le) t.property.1),
    by linarith [mul_le_of_le_one_right (sub_nonneg.mpr A.lt.le) t.property.2]⟩

theorem parameter_continuous : Continuous (parameter A) := by
  unfold parameter
  fun_prop

theorem parameter_surjective : Function.Surjective (parameter A) := by
  intro t
  have hd := sub_pos.mpr A.lt
  refine ⟨⟨(t.val-A.l)/(A.r-A.l),div_nonneg (sub_nonneg.mpr t.property.1) hd.le,
    (div_le_one hd).mpr (sub_le_sub_right t.property.2 A.l)⟩,Subtype.ext ?_⟩
  change A.l + (A.r-A.l)*((t.val-A.l)/(A.r-A.l)) = t.val
  rw [mul_div_cancel₀ _ hd.ne']
  ring

def wind (p : Plane) : ℤ :=
  circleIndex (fun t => direction p (A.γ (parameter A t)))

private theorem angle_lift {p : Plane} (he : A.γ A.l = A.γ A.r) (hp : p ∉ A.trace) :
    ∃ g : Icc A.l A.r → ℝ, Continuous g ∧
      (∀ t, Circle.exp (2*Real.pi*g t) = direction p (A.γ t)) ∧
      wind A p = ⌊g ⟨A.r,right_mem_Icc.mpr A.lt.le⟩⌋ - ⌊g ⟨A.l,left_mem_Icc.mpr A.lt.le⟩⌋ := by
  let F := fun t : I => direction p (A.γ (parameter A t))
  have hF : Continuous F := (direction_continuous p).comp_continuous
    (A.cont.domRestrict.comp (parameter_continuous A))
    (fun t h => hp ⟨_,(parameter A t).property,h⟩)
  have hF' : F 0 = F 1 := by simp [F,parameter,he]
  have hL := lift_spec (cir.symm.continuous.comp hF)
  let b := fun t : Icc A.l A.r =>
    (⟨(t.val-A.l)/(A.r-A.l),div_nonneg (sub_nonneg.mpr t.property.1) (sub_nonneg.mpr A.lt.le),
      (div_le_one (sub_pos.mpr A.lt)).mpr (sub_le_sub_right t.property.2 A.l)⟩ : I)
  have hb : Continuous b := by unfold b; fun_prop
  have hbp (t : Icc A.l A.r) : parameter A (b t) = t := by
    apply Subtype.ext
    change A.l + (A.r-A.l)*((t.val-A.l)/(A.r-A.l)) = t.val
    rw [mul_div_cancel₀ _ (sub_pos.mpr A.lt).ne']
    ring
  let L := lift (cir.symm ∘ F)
  refine ⟨L ∘ b,hL.1.comp hb,fun t => ?_,?_⟩
  · change Circle.exp (2*Real.pi*L (b t)) = _
    rw [← cir_modOne,show modOne (L (b t)) = _ from hL.2 (b t),
      Function.comp_apply,cir.apply_symm_apply]
    exact congrArg (fun z : Icc A.l A.r => direction p (A.γ z)) (hbp t)
  · have h₀ : b ⟨A.l,left_mem_Icc.mpr A.lt.le⟩ = 0 := Subtype.ext (by simp [b])
    have h₁ : b ⟨A.r,right_mem_Icc.mpr A.lt.le⟩ = 1 :=
      Subtype.ext (by simp [b,(sub_pos.mpr A.lt).ne'])
    rw [Function.comp_apply,Function.comp_apply,h₀,h₁]
    have h := turn_eq (cir.symm.continuous.comp hF) (congrArg cir.symm hF') L hL.1 hL.2
    change (wind A p : ℝ) = L 1 - L 0 at h
    rw [eq_sub_iff_add_eq.mp h |>.symm, add_comm,Int.floor_add_intCast,add_sub_cancel_left]

private theorem direction_coe_of_ne {x p : Plane} (h : x ≠ p) :
    (direction p x : ℂ) = (asComplex x - asComplex p) / (‖asComplex x - asComplex p‖ : ℂ) := by
  simp [direction,h]

private theorem direction_ray {x p : Plane} (h : x ≠ p) :
    direction p x = 1 ↔ x 1 = p 1 ∧ p 0 < x 0 := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (asComplex_injective.ne h))
  constructor
  · intro he
    have hw : (asComplex x - asComplex p) / (‖asComplex x - asComplex p‖ : ℂ) = 1 := by
      simpa [direction,h] using congrArg (fun z : Circle => (z : ℂ)) he
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hn.ne'),one_mul] at hw
    have h₀ := congrArg Complex.re hw
    have h₁ := congrArg Complex.im hw
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im] at h₀ h₁
    change x 0 - p 0 = _ at h₀
    change x 1 - p 1 = _ at h₁
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h₁,h₀⟩
    have hw : asComplex x - asComplex p = ((x 0-p 0 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [asComplex,h₁]
    apply Circle.ext
    rw [direction_coe_of_ne h,Circle.coe_one]
    rw [hw,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr h₀)]
    exact div_self (Complex.ofReal_ne_zero.mpr (sub_pos.mpr h₀).ne')

private theorem direction_sin {x p : Plane} (h : x ≠ p) {g : ℝ}
    (he : Circle.exp g = direction p x) : Real.sin g < 0 ↔ x 1 < p 1 := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (asComplex_injective.ne h))
  have hi := congrArg (fun z : Circle => (z : ℂ).im) he
  simp only [Circle.coe_exp,Complex.exp_ofReal_mul_I,direction_coe_of_ne h] at hi
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
    Complex.I_re,mul_zero,mul_one,zero_add,add_zero,Complex.div_ofReal_im,Complex.sub_im] at hi
  change Real.sin g = (x 1 - p 1) / _ at hi
  rw [hi,div_lt_iff₀ hn, zero_mul, sub_neg]

def xCoord (t : ℝ) := A.γ t 0
def yCoord (t : ℝ) := A.γ t 1

theorem coordinate_lip (i : Fin 2) :
    ∃ K : NNReal, LipschitzOnWith K (fun t => A.γ t i) (Icc A.l A.r) := by
  obtain ⟨K,hK⟩ := A.lip
  exact ⟨K,LipschitzOnWith.of_dist_le_mul fun t ht u hu =>
    (PiLp.dist_apply_le _ _ i).trans (hK.dist_le_mul t ht u hu)⟩

theorem y_continuous : ContinuousOn (yCoord A) (Icc A.l A.r) :=
  (coordinate_lip A 1).choose_spec.continuousOn

theorem x_continuous : ContinuousOn (xCoord A) (Icc A.l A.r) :=
  (coordinate_lip A 0).choose_spec.continuousOn

/-- On every regular horizontal line, the winding number is the signed
count of crossings to the right of the point. -/
theorem wind_count (he : A.γ A.l = A.γ A.r) {p : Plane} (hp : p ∉ A.trace)
    (hy : regular A.l A.r (yCoord A) (p 1)) :
    (wind A p : ℝ) = ∑ t ∈ (regular_finite (y_continuous A) hy).toFinset,
      if p 0 < xCoord A t then orientation (deriv (yCoord A) t) else 0 := by
  obtain ⟨g,hg,hg',hk⟩ := angle_lift A he hp
  let T := (regular_finite (y_continuous A) hy).toFinset
  let R := T.filter (fun t => p 0 < xCoord A t)
  have ht (t : Icc A.l A.r) : A.γ t ≠ p := fun h => hp ⟨t,t.property,h⟩
  have hT (t : Icc A.l A.r) : t.val ∈ R ↔ Circle.exp (2*Real.pi*g t) = 1 := by
    rw [hg',direction_ray (ht t),Finset.mem_filter,(regular_finite (y_continuous A) hy).mem_toFinset]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨t.property,h.1⟩,h.2⟩⟩
  have hreg (t : ℝ) (ht : t ∈ R) : t ∈ Ioo A.l A.r ∧ deriv (yCoord A) t ≠ 0 ∧
      yCoord A t = p 1 := by
    obtain ⟨ht',eh⟩ := (regular_finite (y_continuous A) hy).mem_toFinset.mp (Finset.mem_filter.mp ht).1
    exact ⟨(hy t ht' eh).1,(hy t ht' eh).2,eh⟩
  have hsin (t : Icc A.l A.r) : Real.sin (2*Real.pi*g t) < 0 ↔ yCoord A t < p 1 :=
    direction_sin (ht t) (hg' t)
  rw [hk,count_floor A.lt (yCoord A) (p 1) g hg hsin R hT hreg, Int.cast_sum]
  change _ = ∑ t ∈ T, _
  rw [← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  unfold orientation
  split <;> simp

theorem wind_const (he : A.γ A.l = A.γ A.r) {p q : Plane}
    (hp : p ∉ A.trace) (hq : q ∈ connectedComponentIn A.traceᶜ p) :
    wind A p = wind A q := by
  have ho := A.compact.isClosed.isOpen_compl.connectedComponentIn (x := p)
  have hd := ho.isConnected_iff_isPathConnected.mp
    ⟨⟨p,mem_connectedComponentIn hp⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨α,hα⟩ := hd.joinedIn p (mem_connectedComponentIn hp) q hq
  let F := fun z : I × I => direction (α z.2) (A.γ (parameter A z.1))
  have hc : Continuous F := by
    have h : Continuous (fun t => A.γ (parameter A t)) :=
      A.cont.domRestrict.comp (parameter_continuous A)
    refine ((direction_continuous 0).comp_continuous
      ((h.comp continuous_fst).sub (α.continuous.comp continuous_snd)) ?_).congr
      (fun z => (direction_sub _ _).symm)
    intro z hz
    exact (connectedComponentIn_subset _ _ (hα z.2))
      ⟨_,(parameter A z.1).property,sub_eq_zero.mp hz⟩
  have hh := circleIndex_homotopy F hc (fun u => by simp [F,parameter,he]) 0 1
  simpa [F,wind] using hh

end
end Ritangle2020.Green
