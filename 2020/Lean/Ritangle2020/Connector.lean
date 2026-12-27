module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Ritangle2020.PathIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section

/-! Arclength parameters for Lipschitz curves and the invariance
of their line integrals. -/
namespace Ritangle2020.Curve
open Set Metric MeasureTheory Filter Wide
open scoped ENNReal Topology
noncomputable section

/-- A Lipschitz map of real intervals carries null sets to null sets. -/
private theorem image_null {f : ℝ → ℝ} {K : NNReal} {T D : Set ℝ}
    (h : LipschitzOnWith K f T) (hd : D ⊆ T) (hn : volume D = 0) :
    volume (f '' D) = 0 := by
  have hh := (h.mono hd).hausdorffMeasure_image_le (zero_le_one : (0:ℝ) ≤ 1)
  rw [hausdorffMeasure_real,hn,mul_zero] at hh
  exact le_antisymm hh bot_le

/-- Changes of parameter with zero instantaneous speed contribute zero even
when the new coordinate is not differentiable at that parameter. -/
private theorem moment_change {s x y X Y : ℝ → ℝ} {K : NNReal} {c : ℝ}
    (hc : 0 ≤ c) (hs : LipschitzOnWith K s (Icc 0 1))
    (hmono : StrictMonoOn s (Icc 0 1)) (h₀ : s 0 = 0) (h₁ : s 1 = c)
    (hx : ∀ t ∈ Icc 0 1, x t = X (s t)) (hy : ∀ t ∈ Icc 0 1, y t = Y (s t))
    (hx' : ∀ᵐ t ∂volume, t ∈ Icc 0 1 → deriv s t = 0 → deriv x t = 0)
    (hX : AbsolutelyContinuousOnInterval X 0 c) :
    (∫ t in (0:ℝ)..1, y t * deriv x t) = ∫ u in (0:ℝ)..c, Y u * deriv X u := by
  classical
  let D := {t ∈ Ioo (0:ℝ) 1 | DifferentiableAt ℝ s t}
  have hmD : MeasurableSet D := measurableSet_Ioo.inter (measurableSet_of_differentiableAt ℝ s)
  have hD : D ⊆ Icc (0:ℝ) 1 := fun _ ht => Ioo_subset_Icc_self ht.1
  have hdiff : ∀ t ∈ D, HasDerivWithinAt s (deriv s t) D t :=
    fun t ht => ht.2.hasDerivAt.hasDerivWithinAt
  have hdis : Ioo (0:ℝ) 1 =ᵐ[volume] D := by
    have hAC : AbsolutelyContinuousOnInterval s 0 1 := by
      rw [← uIcc_of_le zero_le_one] at hs
      exact hs.absolutelyContinuousOnInterval
    filter_upwards [hAC.ae_differentiableAt] with t ht
    exact ⟨fun h => ⟨h,ht (Icc_subset_uIcc (Ioo_subset_Icc_self h))⟩,fun h => h.1⟩
  have him : s '' Icc 0 1 = Icc 0 c := by
    rw [hs.continuousOn.image_Icc_of_monotoneOn zero_le_one hmono.monotoneOn,h₀,h₁]
  have hmap : MapsTo s (Icc 0 1) (Icc 0 c) := fun t ht => him ▸ mem_image_of_mem s ht
  have him' : Icc (0:ℝ) c =ᵐ[volume] s '' D := by
    rw [ae_eq_set]
    have hn : volume (Icc (0:ℝ) 1 \ D) = 0 := by
      apply measure_mono_null _ (measure_union_null (ae_eq_set.mp hdis).1
        (((finite_singleton (1:ℝ)).insert 0).measure_zero volume))
      rintro t ⟨ht,ht'⟩
      rcases ht.1.eq_or_lt with h|h
      · exact Or.inr (Or.inl h.symm)
      rcases ht.2.eq_or_lt with h'|h'
      · exact Or.inr (Or.inr h')
      exact Or.inl ⟨⟨h,h'⟩,ht'⟩
    refine ⟨measure_mono_null ?_ (image_null hs sdiff_subset hn),?_⟩
    · rintro z ⟨hz,hz'⟩
      rw [← him] at hz
      obtain ⟨t,ht,rfl⟩ := hz
      exact ⟨t,⟨ht,fun h => hz' (mem_image_of_mem s h)⟩,rfl⟩
    · rw [sdiff_eq_empty.mpr ((image_mono hD).trans him.subset),measure_empty]
  let N := {u ∈ Icc (0:ℝ) c | ¬ DifferentiableAt ℝ X u}
  have hmN : MeasurableSet N :=
    measurableSet_Icc.inter (measurableSet_of_differentiableAt ℝ X).compl
  have hn : volume N = 0 := by
    apply measure_mono_null _ (ae_iff.mp hX.ae_differentiableAt)
    exact fun u hu h => hu.2 (h (Icc_subset_uIcc hu.1))
  have hzero : ∀ᵐ t ∂volume, t ∈ D → ¬ DifferentiableAt ℝ X (s t) → deriv s t = 0 := by
    let B := D ∩ (s ⁻¹' N)
    have hb : MeasurableSet B := by
      let f := (Icc (0:ℝ) 1).piecewise s (fun _ => 0)
      have hf : Measurable f := hs.continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc
      have he : B = D ∩ (f ⁻¹' N) := by
        ext t
        by_cases ht : t ∈ D
        · simp [B,f,ht,hD ht]
        · simp [B,ht]
      rw [he]
      exact hmD.inter (hmN.preimage hf)
    have hh : volume (s '' B) = 0 :=
      measure_mono_null (by rintro _ ⟨t,ht,rfl⟩; exact ht.2) hn
    have h' := lintegral_image_eq_lintegral_abs_deriv_mul hb
      (fun t ht => (hdiff t ht.1).mono inter_subset_left)
      (hmono.injOn.mono (inter_subset_left.trans hD)) (fun _ => 1)
    simp only [mul_one,lintegral_const,one_mul,Measure.restrict_apply_univ,hh] at h'
    have hmeas : Measurable (fun t => ENNReal.ofReal |deriv s t|) :=
      (continuous_abs.measurable.comp (measurable_deriv s)).ennreal_ofReal
    have h'' := (ae_restrict_iff' hb).mp ((lintegral_eq_zero_iff hmeas).mp h'.symm)
    filter_upwards [h''] with t ht ht' h
    exact abs_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp (ht ⟨ht',hmap (hD ht'),h⟩))
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hc,← integral_Icc_eq_integral_Ioc,
    setIntegral_congr_set hdis,setIntegral_congr_set him',
    integral_image_eq_integral_abs_deriv_smul hmD hdiff (hmono.injOn.mono hD)]
  apply setIntegral_congr_ae hmD
  filter_upwards [hx',hzero] with t h₁' h₂' ht
  rw [hy t (hD ht)]
  have hpos : 0 ≤ deriv s t := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1.1 ht.1.2)]
    exact hmono.monotoneOn.derivWithin_nonneg
  rw [abs_of_nonneg hpos,smul_eq_mul]
  by_cases h : DifferentiableAt ℝ X (s t)
  · have hx'' : x =ᶠ[𝓝 t] (X ∘ s) :=
      Filter.Eventually.mono (Icc_mem_nhds ht.1.1 ht.1.2) (fun u hu => hx u hu)
    rw [hx''.deriv_eq,(h.hasDerivAt.comp t ht.2.hasDerivAt).deriv]
    ring
  · have he := h₂' ht h
    rw [h₁' (hD ht) he,he,mul_zero,zero_mul]

private theorem unit_speed {g : ℝ → Plane} {c : ℝ} (hc : 0 < c)
    (hg : LipschitzOnWith 1 g (Icc 0 c))
    (hsize : (μH[1] (g '' Icc 0 c)).toReal = c) :
    ∀ᵐ t ∂volume, t ∈ uIcc 0 c →
      (deriv (fun s => g s 0) t)^2 + (deriv (fun s => g s 1) t)^2 = 1 := by
  let x := fun t => g t 0
  let y := fun t => g t 1
  let v := fun t => Real.sqrt (deriv x t ^ 2 + deriv y t ^ 2)
  have hcoord (i : Fin 2) : AbsolutelyContinuousOnInterval (fun t => g t i) 0 c := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 1)
    rw [uIcc_of_le hc.le]
    exact LipschitzOnWith.of_dist_le_mul fun t ht u hu =>
      (PiLp.dist_apply_le _ _ i).trans (hg.dist_le_mul t ht u hu)
  have hint : IntervalIntegrable v volume 0 c := by
    apply ((hcoord 0).intervalIntegrable_deriv.abs.add (hcoord 1).intervalIntegrable_deriv.abs).mono_fun'
    · exact (show Measurable v by unfold v; fun_prop).aestronglyMeasurable
    · filter_upwards with t
      dsimp [v,x,y]
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [abs_mul_abs_self (deriv x t),abs_mul_abs_self (deriv y t),
        mul_nonneg (abs_nonneg (deriv x t)) (abs_nonneg (deriv y t))]
  have hneq (a : ℝ) : ∀ᵐ t ∂volume, t ≠ a := (countable_singleton a).ae_notMem volume
  have hbound : ∀ᵐ t ∂volume, t ∈ Icc 0 c → v t ≤ 1 := by
    filter_upwards [hg.ae_differentiableWithinAt_of_mem (μ := volume),hneq 0,
      hneq c] with t ht ht₀ ht₁ ht'
    have hm := Icc_mem_nhds (ht'.1.lt_of_ne ht₀.symm) (ht'.2.lt_of_ne ht₁)
    have hd := (ht ht').differentiableAt hm
    have h (i : Fin 2) : deriv (fun s => g s i) t = deriv g t i :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
    have h' := norm_deriv_le_of_lipschitzOn hm hg
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs] at h'
    unfold v x y
    rw [h,h]
    exact h'
  have hlower : c ≤ ∫ u in (0:ℝ)..c, v u := by
    let f := fun t => g (c*t)
    let x' := fun t => f t 0
    let y' := fun t => f t 1
    have hl : LipschitzOnWith ⟨c,hc.le⟩ f (Icc 0 1) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro t ht u hu
      have h (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : c*r ∈ Icc 0 c :=
        ⟨mul_nonneg hc.le hr.1,mul_le_of_le_one_right hc.le hr.2⟩
      refine (hg.dist_le_mul _ (h t ht) _ (h u hu)).trans ?_
      simp [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hc]
      exact le_rfl
    have hAC (i : Fin 2) : AbsolutelyContinuousOnInterval (fun t => f t i) 0 1 := by
      apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨c,hc.le⟩)
      rw [uIcc_of_le zero_le_one]
      exact LipschitzOnWith.of_dist_le_mul fun t ht u hu =>
        (PiLp.dist_apply_le _ _ i).trans (hl.dist_le_mul t ht u hu)
    have htrace : (fun t => Wide.point (x' t) (y' t)) '' Icc 0 1 = g '' Icc 0 c := by
      have he : (fun t => Wide.point (x' t) (y' t)) = f := by
        funext t
        ext i
        fin_cases i <;> rfl
      rw [he]
      ext z
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨c*t,⟨mul_nonneg hc.le ht.1,mul_le_of_le_one_right hc.le ht.2⟩,rfl⟩
      · rintro ⟨t,ht,rfl⟩
        exact ⟨t/c,⟨div_nonneg ht.1 hc.le,(div_le_one hc).mpr ht.2⟩,
          congrArg g (mul_div_cancel₀ _ hc.ne')⟩
    have h := hausdorff_le_armLength (hAC 0) (hAC 1)
    rw [htrace] at h
    have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [hsize,ENNReal.toReal_ofReal (show 0 ≤ armLength y' x' from
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _))] at h₁
    refine h₁.trans_eq ?_
    have he : armLength y' x' = ∫ t in (0:ℝ)..1, c * v (c*t) := by
      unfold armLength
      apply intervalIntegral.integral_congr
      intro t _
      change Real.sqrt (deriv (fun u => x (c*u)) t ^ 2 + deriv (fun u => y (c*u)) t ^ 2) = _
      rw [deriv_comp_mul_left,deriv_comp_mul_left,smul_eq_mul,smul_eq_mul,mul_pow,mul_pow,
        ← mul_add,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le]
    rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left v hc.ne',
      mul_zero,mul_one,smul_eq_mul,mul_inv_cancel_left₀ hc.ne']
  have hdiff : IntervalIntegrable (fun t => 1-v t) volume 0 c := intervalIntegrable_const.sub hint
  have hnon : 0 ≤ᵐ[volume.restrict (Ioc 0 c ∪ Ioc c 0)] (fun t => 1-v t) := by
    apply (ae_restrict_iff' (measurableSet_Ioc.union measurableSet_Ioc)).mpr
    filter_upwards [hbound] with t ht ht'
    rcases ht' with ht'|ht'
    · exact sub_nonneg.mpr (ht (Ioc_subset_Icc_self ht'))
    · exact (ht'.1.not_ge (ht'.2.trans hc.le)).elim
  have he := intervalIntegral.integral_mono_ae_restrict hc.le hint
    (intervalIntegrable_const (c := (1:ℝ))) ((ae_restrict_iff' measurableSet_Icc).mpr hbound)
  have he' : ∫ t in (0:ℝ)..c, 1-v t = 0 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint]
    simp at he ⊢
    exact sub_eq_zero.mpr (le_antisymm hlower he)
  have hz := (ae_restrict_iff' (measurableSet_Ioc.union measurableSet_Ioc)).mp
    ((intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnon hdiff).mp he')
  filter_upwards [hz,hneq 0] with t ht ht₀ ht'
  rw [uIcc_of_le hc.le] at ht'
  have hw : 1-v t = 0 := ht (Or.inl ⟨ht'.1.lt_of_ne ht₀.symm,ht'.2⟩)
  have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (deriv x t)) (sq_nonneg (deriv y t)))
  change v t ^ 2 = _ at hsq
  rw [← sub_eq_zero.mp hw] at hsq
  exact hsq.symm.trans (one_pow 2)

theorem arclength (P : Curve) (hp : InjOn P.f (Icc 0 1)) :
    ∃ g : ℝ → Plane, LipschitzOnWith 1 g (Icc 0 P.length) ∧
      g 0 = P.start ∧ g P.length = P.finish ∧
      (∀ᵐ t ∂volume, t ∈ uIcc 0 P.length →
        (deriv (fun s => g s 0) t)^2 + (deriv (fun s => g s 1) t)^2 = 1) ∧
      P.moment = ∫ t in (0:ℝ)..P.length, g t 1 * deriv (fun s => g s 0) t := by
  classical
  let v := fun t => Real.sqrt (deriv P.x t ^ 2 + deriv P.y t ^ 2)
  let s := fun u => ∫ t in (0:ℝ)..u, v t
  have h₀ : s 0 = 0 := by simp [s]
  have h₁ : s 1 = P.length := rfl
  have hint : IntervalIntegrable v volume 0 1 := arm_speed_integrable P.hy P.hx
  have hinc (u w : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) (h : u ≤ w) :
      dist (P.f w) (P.f u) ≤ s w - s u ∧ s w - s u ≤ 2*P.K*(w-u) := by
    have hs : uIcc u w ⊆ uIcc (0:ℝ) 1 := by
      rw [uIcc_of_le h,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hu.1 hw.2
    have hi := hint.mono_set hs
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hu))) hi
    change s u + (∫ t in u..w, v t) = s w at he
    rw [← eq_sub_of_add_eq' he]
    constructor
    · have hh := speed_bound_chord P.hx P.hy hu hw h
      rw [P.xy,P.xy] at hh
      exact hh
    · have hh := intervalIntegral.integral_mono_ae_restrict h hi
        (intervalIntegrable_const (c := 2*(P.K:ℝ))) (by
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            (countable_singleton (0:ℝ)).ae_notMem volume |>.filter_mono (ae_mono Measure.restrict_le_self),
            (countable_singleton (1:ℝ)).ae_notMem volume |>.filter_mono (ae_mono Measure.restrict_le_self)]
            with t ht ht₀ ht₁
          have hm := Icc_mem_nhds ((hu.1.trans ht.1).lt_of_ne (Ne.symm ht₀))
            ((ht.2.trans hw.2).lt_of_ne ht₁)
          have hx := norm_deriv_le_of_lipschitzOn hm (P.coord_lip 0)
          have hy := norm_deriv_le_of_lipschitzOn hm (P.coord_lip 1)
          rw [Real.norm_eq_abs] at hx hy
          unfold v
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          change |deriv P.x t| ≤ _ at hx
          change |deriv P.y t| ≤ _ at hy
          nlinarith [sq_abs (deriv P.x t),sq_abs (deriv P.y t),abs_nonneg (deriv P.x t),
            abs_nonneg (deriv P.y t)])
      simpa [mul_comm,mul_left_comm,mul_assoc] using hh

  have hmono : StrictMonoOn s (Icc 0 1) := by
    intro u hu w hw h
    exact sub_pos.mp ((dist_pos.mpr (fun e => h.ne' (hp hw hu e))).trans_le (hinc u w hu hw h.le).1)
  have hc : 0 < P.length := by
    rw [← h₁,← h₀]
    exact hmono (by simp) (by simp) zero_lt_one
  have hs : LipschitzOnWith (2*P.K) s (Icc 0 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu w hw
    wlog h : u ≤ w generalizing u w
    · rw [dist_comm,dist_comm u w]
      exact this w hw u hu (le_of_not_ge h)
    rw [dist_comm,dist_comm u w,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (hmono.monotoneOn hu hw h)),NNReal.coe_mul,NNReal.coe_ofNat]
    exact (hinc u w hu hw h).2
  have him : s '' Icc 0 1 = Icc 0 P.length := by
    rw [hs.continuousOn.image_Icc_of_monotoneOn zero_le_one hmono.monotoneOn,h₀,h₁]
  let g := fun u => P.f (Function.invFunOn s (Icc 0 1) u)
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : g (s t) = P.f t :=
    congrArg P.f (hmono.injOn.leftInvOn_invFunOn ht)
  have hg' : LipschitzOnWith 1 g (Icc 0 P.length) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [← him] at hx hy
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨w,hw,rfl⟩ := hy
    rw [hg u hu,hg w hw,NNReal.coe_one,one_mul,Real.dist_eq]
    rcases le_total u w with h|h
    · rw [dist_comm,abs_sub_comm]
      exact (hinc u w hu hw h).1.trans (le_abs_self _)
    · exact (hinc w u hw hu h).1.trans (le_abs_self _)
  have hsize : (μH[1] (g '' Icc 0 P.length)).toReal = P.length := by
    rw [← him,image_image, image_congr (show EqOn (fun x => g (s x)) P.f (Icc 0 1) from hg)]
    exact (P.length_eq hp).symm
  have hX : AbsolutelyContinuousOnInterval (fun t => g t 0) 0 P.length := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 1)
    rw [uIcc_of_le hc.le]
    exact LipschitzOnWith.of_dist_le_mul fun t ht u hu =>
      (PiLp.dist_apply_le _ _ 0).trans (hg'.dist_le_mul t ht u hu)
  refine ⟨g,hg',by rw [← h₀,hg 0 (by simp)]; rfl,by rw [← h₁,hg 1 (by simp)]; rfl,
    unit_speed hc hg' hsize,?_⟩
  apply moment_change hc.le hs hmono h₀ h₁
    (fun t ht => congrArg (fun z => z 0) (hg t ht).symm)
    (fun t ht => congrArg (fun z => z 1) (hg t ht).symm) _ hX
  filter_upwards [hint.ae_hasDerivAt_integral] with t ht ht' ht''
  have he : deriv s t = v t := (ht (Icc_subset_uIcc ht') 0 left_mem_uIcc).deriv
  have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (deriv P.x t)) (sq_nonneg (deriv P.y t)))
  change v t ^ 2 = _ at hsq
  rw [← he,ht''] at hsq
  change deriv P.x t = 0
  nlinarith [sq_nonneg (deriv P.y t)]

private theorem rotation_identity (b d u v dx dy : ℝ) (hbd : b^2+d^2 = 1) :
    let X := b*u + d*v
    let Z := b*v - d*u
    let dX := b*dx + d*dy
    let dZ := b*dy - d*dx
    v*dx - Z*dX = b*d/2 * (dX*X + X*dX - (dZ*Z + Z*dZ)) - d^2*(dX*Z + X*dZ) := by
  dsimp only
  linear_combination ((b*v-d*u)*(b*dx+d*dy) - (1 + b^2 + d^2) * v * dx) * hbd

private theorem chord_coordinates {c : ℝ} {x y : ℝ → ℝ} (hx : AbsolutelyContinuousOnInterval x 0 c)
    (hy : AbsolutelyContinuousOnInterval y 0 c)
    (hunit : ∀ᵐ t ∂volume, t ∈ uIcc 0 c → (deriv x t)^2 + (deriv y t)^2 = 1)
    {x₁ h₁ x₂ h₂ : ℝ} (hx₀ : x 0 = x₁) (hx₁ : x c = x₂) (hy₀ : y 0 = h₁)
    (hy₁ : y c = h₂) (hne : x₁ ≠ x₂ ∨ h₁ ≠ h₂) :
    ∃ X Z : ℝ → ℝ, AbsolutelyContinuousOnInterval X 0 c ∧
      AbsolutelyContinuousOnInterval Z 0 c ∧ X 0 = 0 ∧
      X c = Real.sqrt ((x₂-x₁)^2 + (h₂-h₁)^2) ∧ Z 0 = 0 ∧ Z c = 0 ∧
      (∀ᵐ t ∂volume, t ∈ uIcc 0 c → (deriv X t)^2 + (deriv Z t)^2 = 1) ∧
      (∫ t in (0:ℝ)..c, y t * deriv x t) =
        (x₂-x₁)*(h₁+h₂)/2 + ∫ t in (0:ℝ)..c, Z t * deriv X t := by
  let u := fun t => x t - x₁
  let v := fun t => y t - h₁
  let r := Real.sqrt ((x₂-x₁)^2 + (h₂-h₁)^2)
  have hr : 0 < r := by
    apply Real.sqrt_pos.mpr
    rcases hne with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h.symm)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h.symm))
  have hr' : r^2 = (x₂-x₁)^2 + (h₂-h₁)^2 := Real.sq_sqrt (by positivity)
  let b := (x₂-x₁)/r
  let d := (h₂-h₁)/r
  have hb : b*r = x₂-x₁ := div_mul_cancel₀ _ hr.ne'
  have hd : d*r = h₂-h₁ := div_mul_cancel₀ _ hr.ne'
  have hbd : b^2+d^2 = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hr.ne')
    rw [add_mul,← mul_pow,← mul_pow,hb,hd,one_mul,hr']
  let X := fun t => b*u t + d*v t
  let Z := fun t => b*v t - d*u t
  have hconst (k : ℝ) : AbsolutelyContinuousOnInterval (fun _ => k) 0 c :=
    (LipschitzWith.const k).lipschitzOnWith.absolutelyContinuousOnInterval
  have hu : AbsolutelyContinuousOnInterval u 0 c := hx.fun_sub (hconst _)
  have hv : AbsolutelyContinuousOnInterval v 0 c := hy.fun_sub (hconst _)
  have hX : AbsolutelyContinuousOnInterval X 0 c := (hu.const_mul b).fun_add (hv.const_mul d)
  have hZ : AbsolutelyContinuousOnInterval Z 0 c := (hv.const_mul b).fun_sub (hu.const_mul d)
  have hX₀ : X 0 = 0 := by simp [X,u,v,hx₀,hy₀]
  have hZ₀ : Z 0 = 0 := by simp [Z,u,v,hx₀,hy₀]
  have hX₁ : X c = r := by
    rw [show X c = b*(x₂-x₁)+d*(h₂-h₁) by simp [X,u,v,hx₁,hy₁],← hb,← hd]
    linear_combination r * hbd
  have hZ₁ : Z c = 0 := by
    rw [show Z c = b*(h₂-h₁)-d*(x₂-x₁) by simp [Z,u,v,hx₁,hy₁],← hb,← hd]
    ring
  have hder : ∀ᵐ t ∂volume, t ∈ uIcc 0 c →
      deriv X t = b * deriv x t + d * deriv y t ∧
      deriv Z t = b * deriv y t - d * deriv x t := by
    filter_upwards [hx.ae_differentiableAt,hy.ae_differentiableAt] with t hx' hy' ht
    have h₁' := ((hx' ht).hasDerivAt.sub_const x₁).const_mul b
    have h₂' := ((hy' ht).hasDerivAt.sub_const h₁).const_mul d
    have h₃' := ((hy' ht).hasDerivAt.sub_const h₁).const_mul b
    have h₄' := ((hx' ht).hasDerivAt.sub_const x₁).const_mul d
    exact ⟨(h₁'.add h₂').deriv,(h₃'.sub h₄').deriv⟩
  refine ⟨X,Z,hX,hZ,hX₀,hX₁,hZ₀,hZ₁,?_,?_⟩
  · filter_upwards [hder,hunit] with t ht ht' h
    rw [(ht h).1,(ht h).2]
    linear_combination (deriv x t ^ 2 + deriv y t ^ 2) * hbd + ht' h
  · let W := fun t => h₁*x t + b*d/2*(X t * X t - Z t * Z t) - d^2*(X t*Z t)
    have hW : AbsolutelyContinuousOnInterval W 0 c :=
      ((hx.const_mul h₁).fun_add (((hX.fun_mul hX).fun_sub (hZ.fun_mul hZ)).const_mul (b*d/2))).fun_sub
        ((hX.fun_mul hZ).const_mul (d^2))
    have hcalc : (∫ t in (0:ℝ)..c, y t * deriv x t - Z t * deriv X t) = W c - W 0 := by
      rw [← hW.integral_deriv_eq_sub]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hx.ae_differentiableAt,hX.ae_differentiableAt,hZ.ae_differentiableAt,hder]
        with t hx' hX' hZ' ht ht'
      have h := uIoc_subset_uIcc ht'
      have h₁' := (hx' h).hasDerivAt.const_mul h₁
      have h₂' := (hX' h).hasDerivAt
      have h₃' := (hZ' h).hasDerivAt
      have h' := ((h₁'.add (((h₂'.mul h₂').sub (h₃'.mul h₃')).const_mul (b*d/2))).sub
        ((h₂'.mul h₃').const_mul (d^2))).deriv
      change deriv W t = _ at h'
      rw [h']
      rw [(ht h).1,(ht h).2]
      have hrot := rotation_identity b d (x t - x₁) (y t - h₁) (deriv x t) (deriv y t) hbd
      dsimp only at hrot
      simp only [X,Z,u,v]
      linear_combination hrot
    rw [intervalIntegral.integral_sub (hx.intervalIntegrable_deriv.continuousOn_mul hy.continuousOn)
      (hX.intervalIntegrable_deriv.continuousOn_mul hZ.continuousOn)] at hcalc
    have hw : W c - W 0 = (x₂-x₁)*(h₁+h₂)/2 := by
      simp only [W,hX₀,hX₁,hZ₀,hZ₁,hx₀,hx₁]
      linear_combination ((h₂-h₁)/2) * hb + (b*r/2) * hd
    exact sub_eq_iff_eq_add.mp (hcalc.trans hw)

/-- Choose the chord direction as the first axis and its left normal as the
second, and parametrise the connector by integrated speed. -/
theorem connector (P : Curve) (hp : InjOn P.f (Icc 0 1)) {x₁ h₁ x₂ h₂ : ℝ}
    (hstart : P.start = Wide.point x₁ h₁) (hfinish : P.finish = Wide.point x₂ h₂) :
    ∃ X Z : ℝ → ℝ, AbsolutelyContinuousOnInterval X 0 P.length ∧
      AbsolutelyContinuousOnInterval Z 0 P.length ∧ X 0 = 0 ∧
      X P.length = Real.sqrt ((x₂-x₁)^2 + (h₂-h₁)^2) ∧
      Z 0 = 0 ∧ Z P.length = 0 ∧
      (∀ᵐ s ∂volume, s ∈ uIcc 0 P.length → (deriv X s)^2 + (deriv Z s)^2 = 1) ∧
      P.moment = (x₂-x₁)*(h₁+h₂)/2 + ∫ s in (0:ℝ)..P.length, Z s*deriv X s := by
  obtain ⟨g,hg,hg₀,hg₁,hunit,hm⟩ := P.arclength hp
  have hcoord (i : Fin 2) : AbsolutelyContinuousOnInterval (fun t => g t i) 0 P.length := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 1)
    rw [uIcc_of_le P.length_nonneg]
    exact LipschitzOnWith.of_dist_le_mul fun t ht u hu =>
      (PiLp.dist_apply_le _ _ i).trans (hg.dist_le_mul t ht u hu)
  have hne : x₁ ≠ x₂ ∨ h₁ ≠ h₂ := by
    by_contra h
    push Not at h
    have he : P.start = P.finish := by rw [hstart,hfinish,h.1,h.2]
    exact zero_ne_one (hp (by simp) (by simp) he)
  rw [hm]
  exact chord_coordinates (hcoord 0) (hcoord 1) hunit
    (congrArg (fun z => z 0) (hg₀.trans hstart)) (congrArg (fun z => z 0) (hg₁.trans hfinish))
    (congrArg (fun z => z 1) (hg₀.trans hstart)) (congrArg (fun z => z 1) (hg₁.trans hfinish)) hne

/-- A connector of length zero has the constant parametrisation on the
singleton interval. The unit-speed condition is vacuous there. -/
theorem connector_degenerate (P : Curve) (h : ∀ t, P.f t = P.start) :
    P.length = 0 ∧ P.moment = 0 ∧
    ∃ X Z : ℝ → ℝ, AbsolutelyContinuousOnInterval X 0 P.length ∧
      AbsolutelyContinuousOnInterval Z 0 P.length ∧ X 0 = 0 ∧ X P.length = 0 ∧
      Z 0 = 0 ∧ Z P.length = 0 ∧
      (∀ᵐ s ∂volume, s ∈ uIcc 0 P.length → (deriv X s)^2 + (deriv Z s)^2 = 1) ∧
      (∫ s in (0:ℝ)..P.length, Z s*deriv X s) = 0 := by
  have hx : P.x = fun _ => P.start 0 := funext (fun t => congrArg (fun z => z 0) (h t))
  have hy : P.y = fun _ => P.start 1 := funext (fun t => congrArg (fun z => z 1) (h t))
  have hc : P.length = 0 := by simp [length,armLength,hx,hy]
  have hAC : AbsolutelyContinuousOnInterval (fun _ => (0:ℝ)) 0 P.length :=
    (LipschitzWith.const (0:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨hc,by simp [moment,armMoment,hx,hy],_,_,hAC,hAC,rfl,rfl,rfl,rfl,?_,by simp [hc]⟩
  filter_upwards [(countable_singleton (0:ℝ)).ae_notMem volume] with t ht ht'
  rw [hc,uIcc_self] at ht'
  exact (ht ht').elim

end
end Ritangle2020.Curve
