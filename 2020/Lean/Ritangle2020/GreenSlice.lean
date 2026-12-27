module

public import Ritangle2020.Transverse
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section

/-! Change of variables for the signed crossings of a Lipschitz function. -/
namespace Ritangle2020.Green
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal NNReal Function
noncomputable section

variable {l r : ℝ} {f : ℝ → ℝ} {K : NNReal}

def regular (l r : ℝ) (f : ℝ → ℝ) (y : ℝ) : Prop :=
  ∀ t ∈ Icc l r, f t = y → t ∈ Ioo l r ∧ deriv f t ≠ 0

theorem ae_regular (hl : LipschitzOnWith K f (Icc l r)) :
    ∀ᵐ y ∂volume, regular l r f y := by
  let D := {t ∈ Icc l r | DifferentiableAt ℝ f t ∧ deriv f t = 0}
  let N := {t ∈ Icc l r | ¬ DifferentiableAt ℝ f t}
  have hd : volume (f '' D) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (deriv f t))
    · exact fun t ht => ht.2.1.hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt
    · intro t ht
      rw [ContinuousLinearMap.det_toSpanSingleton,ht.2.2]
  have hn : volume N = 0 := by
    have ha : ∀ᵐ t ∂volume.restrict (Ioo l r), DifferentiableAt ℝ f t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        (hl.mono Ioo_subset_Icc_self).ae_differentiableWithinAt measurableSet_Ioo] with t ht h
      exact h.differentiableAt (Ioo_mem_nhds ht.1 ht.2)
    have h₁ := (ae_iff.mp ha)
    rw [Measure.restrict_apply (show MeasurableSet {t | ¬ DifferentiableAt ℝ f t} from
      (measurableSet_of_differentiableAt ℝ f).compl)] at h₁
    apply measure_mono_null _ (measure_union_null h₁
      (((finite_singleton r).insert l).measure_zero volume))
    intro t ht
    rcases ht.1.1.eq_or_lt with h|h
    · exact Or.inr (Or.inl h.symm)
    rcases ht.1.2.eq_or_lt with h'|h'
    · exact Or.inr (Or.inr h')
    exact Or.inl ⟨ht.2,h,h'⟩
  have hn' : volume (f '' N) = 0 := by
    have hh := (hl.mono (show N ⊆ Icc l r from fun _ h => h.1)).hausdorffMeasure_image_le
      (zero_le_one : (0:ℝ) ≤ 1)
    rw [hausdorffMeasure_real,hn,mul_zero] at hh
    exact le_antisymm hh bot_le
  apply ae_iff.mpr
  apply measure_mono_null _ (measure_union_null (measure_union_null hd hn')
    (((finite_singleton (f r)).insert (f l)).measure_zero volume))
  intro y hy
  by_contra h
  apply hy
  intro t ht he
  refine ⟨⟨ht.1.lt_of_ne (fun e => h (Or.inr (Or.inl (he.symm.trans (congrArg f e.symm))))),
    ht.2.lt_of_ne (fun e => h (Or.inr (Or.inr (he.symm.trans (congrArg f e)))))⟩,?_⟩
  intro e
  by_cases hdiff : DifferentiableAt ℝ f t
  · exact h (Or.inl (Or.inl ⟨t,⟨ht,hdiff,e⟩,he⟩))
  · exact h (Or.inl (Or.inr ⟨t,⟨ht,hdiff⟩,he⟩))

theorem regular_finite (hc : ContinuousOn f (Icc l r)) {y : ℝ} (hy : regular l r f y) :
    {t ∈ Icc l r | f t = y}.Finite := by
  let T := {t ∈ Icc l r | f t = y}
  have ht : IsCompact T :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := y))) (fun _ ht => ht.1)
  have hlocal (t : T) : ∃ U : Set ℝ, IsOpen U ∧ t.val ∈ U ∧ T ∩ U ⊆ {t.val} := by
    have hd := (hy t t.property.1 t.property.2).2
    have hs := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.tendsto_slope
    have he : ∀ᶠ u in 𝓝 t.val, f u = f t → u = t.val := by
      filter_upwards [eventually_nhdsWithin_iff.mp (hs.eventually_ne hd)] with u hu eq
      by_contra h
      exact hu h (by simp [slope_def_field,eq])
    obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp he
    exact ⟨_,isOpen_ball,mem_ball_self hε,fun u hu => hb hu.2 (hu.1.2.trans t.property.2.symm)⟩
  choose U ho hu hs using hlocal
  obtain ⟨s,hs'⟩ := ht.elim_finite_subcover U ho (fun t h => mem_iUnion.mpr ⟨⟨t,h⟩,hu _⟩)
  refine (s.finite_toSet.image Subtype.val).subset ?_
  intro t h
  obtain ⟨u,hu',ht'⟩ := mem_iUnion₂.mp (hs' h)
  exact ⟨u,hu',(hs u ⟨h,ht'⟩).symm⟩

theorem partition_nonzero (f : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (hd : ∀ t ∈ s, deriv f t ≠ 0) :
    ∃ U : ℕ → Set ℝ, Pairwise (Disjoint on U) ∧ (∀ i, MeasurableSet (U i)) ∧
      (⋃ i, U i) = s ∧ ∀ i, InjOn f (U i) := by
  let f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (deriv f t)
  have h' : ∀ t ∈ s, HasFDerivWithinAt f (f' t) s t :=
    fun t ht => (differentiableAt_of_deriv_ne_zero (hd t ht)).hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt
  let δ := fun A : ℝ →L[ℝ] ℝ => if A 1 = 0 then (1:NNReal) else ‖A 1‖₊ / 2
  have hδ : ∀ A, δ A ≠ 0 := by
    intro A
    unfold δ
    split
    · exact one_ne_zero
    · exact div_ne_zero (nnNorm_ne_zero_iff.mpr (by assumption)) (by norm_num)
  obtain ⟨T,A,hT,hm,hcov,ha,hA⟩ := exists_partition_approximatesLinearOn_of_hasFDerivWithinAt
    f s f' h' δ hδ
  refine ⟨fun i => s ∩ T i,fun i j h => (hT h).mono inter_subset_right inter_subset_right,
    fun i => hs.inter (hm i),by rw [← inter_iUnion,inter_eq_self_of_subset_left hcov],?_⟩
  intro i x hx y hy he
  obtain ⟨z,hz,eq⟩ := hA ⟨x,hx.1⟩ i
  have h := ha i x hx y hy
  rw [he,sub_self,zero_sub,norm_neg,eq] at h
  simp only [f', δ, ContinuousLinearMap.toSpanSingleton_apply, one_smul, ite_eq_right (hd z hz),
    NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat, norm_smul] at h
  by_contra hne
  nlinarith [mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (norm_pos_iff.mpr (hd z hz))]

/-- The sign attached to a transverse passage through a level. -/
def orientation (d : ℝ) : ℝ := if 0 < d then 1 else -1

theorem abs_mul_orientation (d : ℝ) : |d| * orientation d = d := by
  unfold orientation
  split
  · rw [abs_of_pos (by assumption),mul_one]
  · rw [abs_of_nonpos (by linarith),mul_neg_one,neg_neg]

private theorem transfer_piece {s : Set ℝ} (hs : MeasurableSet s)
    (hdf : ∀ t ∈ s, deriv f t ≠ 0) (hi : InjOn f s)
    {g : ℝ → ℝ} (hg : ContinuousOn g s)
    (hint : IntegrableOn (fun t => g t * deriv f t) s) :
    ∃ u : ℝ → ℝ, Integrable u ∧ (∀ y ∉ f '' s, u y = 0) ∧
      (∀ t ∈ s, u (f t) = g t * orientation (deriv f t)) ∧
      (∫ y, u y) = ∫ t in s, g t * deriv f t ∧
      (∫ y, ‖u y‖) = ∫ t in s, ‖g t * deriv f t‖ := by
  let w := fun t : s => g t * orientation (deriv f t)
  let u := Function.extend (s.domRestrict f) w (fun _ => 0)
  have hder (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt f (deriv f t) s t :=
    (differentiableAt_of_deriv_ne_zero (hdf t ht)).hasDerivAt.hasDerivWithinAt
  have hc : ContinuousOn f s := fun t ht => (hder t ht).continuousWithinAt
  have hm : MeasurableSet (f '' s) := hs.image_of_continuousOn_injOn hc hi
  have hw : Measurable w := by
    have hd := (measurable_deriv f).comp (measurable_subtypeVal (p := fun x => x ∈ s))
    exact hg.domRestrict.measurable.mul
      (Measurable.ite (measurableSet_lt measurable_const hd) measurable_const measurable_const)
  have hu : Measurable u :=
    (hc.measurableEmbedding hs hi).measurable_extend hw measurable_const
  have h₀ (y : ℝ) (hy : y ∉ f '' s) : u y = 0 :=
    Function.extend_apply' _ _ y (fun ⟨x,hx⟩ => hy ⟨x,x.property,hx⟩)
  have h₁ (t : ℝ) (ht : t ∈ s) : u (f t) = g t * orientation (deriv f t) :=
    hi.injective.extend_apply w (fun _ => 0) ⟨t,ht⟩
  have he (t : ℝ) (ht : t ∈ s) : |deriv f t| • u (f t) = g t * deriv f t := by
    rw [h₁ t ht,smul_eq_mul, ← mul_assoc, mul_comm |deriv f t|,mul_assoc,abs_mul_orientation]
  have hu' : u = (f '' s).indicator u := by
    ext y
    by_cases hy : y ∈ f '' s
    · exact (indicator_of_mem hy u).symm
    · rw [indicator_of_notMem hy,h₀ y hy]
  refine ⟨u,?_,h₀,h₁,?_,?_⟩
  · rw [hu']
    apply IntegrableOn.integrable_indicator _ hm
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul hs hder hi]
    exact hint.congr_fun (fun t ht => (he t ht).symm) hs
  · rw [hu',integral_indicator hm,integral_image_eq_integral_abs_deriv_smul hs hder hi]
    apply setIntegral_congr_fun hs
    intro t ht
    exact he t ht
  · have he' : (fun y => ‖u y‖) = (f '' s).indicator (fun y => ‖u y‖) := by
      ext y
      by_cases hy : y ∈ f '' s
      · exact (indicator_of_mem hy (fun y => ‖u y‖)).symm
      · rw [indicator_of_notMem hy,h₀ y hy,norm_zero]
    rw [he',integral_indicator hm,integral_image_eq_integral_abs_deriv_smul hs hder hi]
    apply setIntegral_congr_fun hs
    intro t ht
    dsimp only
    rw [← he t ht,norm_smul,smul_eq_mul]
    simp [Real.norm_eq_abs]

/-- Integrate the signed crossings of the levels, with a continuous weight
on the original parameter interval. -/
theorem signed_slice (hl : LipschitzOnWith K f (Icc l r)) (hlr : l < r)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc l r)) :
    ∃ u : ℝ → ℝ, (∫ y, u y) = ∫ t in l..r, g t * deriv f t ∧
      ∀ y, ∀ hy : regular l r f y,
        u y = ∑ t ∈ (regular_finite hl.continuousOn hy).toFinset,
          g t * orientation (deriv f t) := by
  let s := {t ∈ Ioo l r | deriv f t ≠ 0}
  have hs : MeasurableSet s := measurableSet_Ioo.inter
    ((measurable_deriv f) (measurableSet_singleton 0)).compl
  obtain ⟨U,hd,hm,he,hi⟩ := partition_nonzero f hs (fun t ht => ht.2)
  have hsub (i : ℕ) : U i ⊆ s := he ▸ subset_iUnion U i
  have hss : s ⊆ Icc l r := fun _ ht => Ioo_subset_Icc_self ht.1
  have hint : IntegrableOn (fun t => g t * deriv f t) s := by
    have hd' : IntervalIntegrable (deriv f) volume l r := by
      have hh := hl
      rw [← uIcc_of_le hlr.le] at hh
      exact hh.absolutelyContinuousOnInterval.intervalIntegrable_deriv
    exact (IntegrableOn.continuousOn_mul hg
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hlr.le).mp hd') isCompact_Icc).mono_set hss
  choose v hv h₀ h₁ he₁ he₂ using fun i => transfer_piece (hm i)
    (fun t ht => (hsub i ht).2) (hi i) (hg.mono ((hsub i).trans hss)) (hint.mono_set (hsub i))
  refine ⟨fun y => ∑' i, v i y,?_,?_⟩
  · have hsum := hasSum_integral_iUnion hm hd
      (show IntegrableOn (fun t => ‖g t * deriv f t‖) (⋃ i, U i) by rw [he]; exact hint.norm)
    have hsum' : Summable (fun i => ∫ y, ‖v i y‖) := by
      simp_rw [he₂]
      exact hsum.summable
    rw [← integral_tsum_of_summable_integral_norm hv hsum']
    simp_rw [he₁]
    rw [← integral_iUnion hm hd (he.symm ▸ hint),he,intervalIntegral.integral_of_le hlr.le,
      integral_Ioc_eq_integral_Ioo]
    have h₁' : ∀ t ∈ Ioo l r, s.indicator (fun u => g u * deriv f u) t = g t * deriv f t := by
      intro t ht
      by_cases h : deriv f t = 0
      · rw [indicator_of_notMem (fun h' : t ∈ s => h'.2 h),h,mul_zero]
      · exact indicator_of_mem (show t ∈ s from ⟨ht,h⟩) _
    rw [← setIntegral_congr_fun measurableSet_Ioo h₁',setIntegral_indicator hs,
      inter_eq_self_of_subset_right (show s ⊆ Ioo l r from fun _ ht => ht.1)]
  · intro y hy
    let T := (regular_finite hl.continuousOn hy).toFinset
    have hmem (t : ℝ) (ht : t ∈ T) : t ∈ Icc l r ∧ f t = y :=
      (regular_finite hl.continuousOn hy).mem_toFinset.mp ht
    choose j hj using fun t (ht : t ∈ T) =>
      mem_iUnion.mp (show t ∈ ⋃ i, U i from he.symm ▸ hy t (hmem t ht).1 (hmem t ht).2)
    let I := T.attach.image (fun t => j t.val t.property)
    have hzero (i : ℕ) (hi' : i ∉ I) : v i y = 0 := by
      apply h₀
      rintro ⟨t,ht,rfl⟩
      have hT : t ∈ T := (regular_finite hl.continuousOn hy).mem_toFinset.mpr
        ⟨hss (hsub i ht),rfl⟩
      have eq : j t hT = i := by
        by_contra h
        exact disjoint_left.mp (hd h) (hj t hT) ht
      exact hi' (Finset.mem_image.mpr ⟨⟨t,hT⟩,Finset.mem_attach _ _,eq⟩)
    change ∑' i, v i y = ∑ t ∈ T, _
    rw [tsum_eq_sum hzero]
    symm
    refine Finset.sum_bij j (fun t ht => Finset.mem_image.mpr
      ⟨⟨t,ht⟩,Finset.mem_attach _ _,rfl⟩) ?_ ?_ ?_
    · intro t ht u hu e
      have h := hj u hu
      rw [← e] at h
      exact hi _ (hj t ht) h ((hmem t ht).2.trans (hmem u hu).2.symm)
    · intro i hi'
      obtain ⟨t,_,h⟩ := Finset.mem_image.mp hi'
      exact ⟨t.val,t.property,h⟩
    · intro t ht
      rw [← (hmem t ht).2]
      exact (h₁ _ _ (hj t ht)).symm
