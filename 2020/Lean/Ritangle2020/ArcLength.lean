module

public import Ritangle2020.Graph
public import Ritangle2020.Arm
public import Ritangle2020.WideConstruction
public import Mathlib.Analysis.Calculus.Monotone

@[expose] public section

/-! A lower bound on Hausdorff length for a simple absolutely continuous arc.
The length of an initial subarc is a monotone real function. Its increments
dominate the distance between the two corresponding points, by projection. -/
namespace Ritangle2020
open Set MeasureTheory Wide Real
open scoped ENNReal
noncomputable section

private theorem arc_dist {f : ℝ → Plane} (hf : ContinuousOn f (Icc 0 1))
    {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    ENNReal.ofReal (dist (f v) (f u)) ≤ μH[1] (f '' Icc u v) := by
  let x := f v - f u
  by_cases h : x = 0
  · rw [dist_eq_norm, show f v - f u = 0 from h, norm_zero, ENNReal.ofReal_zero]
    exact bot_le
  let g := fun p : Plane => inner ℝ x p / ‖x‖
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simp only [g,Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,← inner_sub_right,abs_div,
      abs_of_nonneg (norm_nonneg x)]
    rw [div_le_iff₀ (norm_pos_iff.mpr h), dist_eq_norm, mul_comm]
    exact abs_real_inner_le_norm _ _
  have hs : Icc u v ⊆ Icc 0 1 := Icc_subset_Icc hu hv
  have hc := ((isPreconnected_Icc.image f (hf.mono hs)).image g hg.continuous.continuousOn)
  have hsub := hc.Icc_subset
    (mem_image_of_mem g (mem_image_of_mem f (left_mem_Icc.mpr huv)))
    (mem_image_of_mem g (mem_image_of_mem f (right_mem_Icc.mpr huv)))
  have hg' := hg.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1) (f '' Icc u v)
  rw [hausdorffMeasure_real] at hg'
  have hle := (measure_mono hsub).trans hg'
  rw [Real.volume_Icc] at hle
  have hstep : g (f v) - g (f u) = dist (f v) (f u) := by
    unfold g
    rw [← sub_div, ← inner_sub_right,dist_eq_norm]
    change inner ℝ x x / ‖x‖ = ‖x‖
    rw [real_inner_self_eq_norm_sq, sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h)]
  simpa [hstep] using hle

private theorem arc_increments {f : ℝ → Plane} (hf : ContinuousOn f (Icc 0 1))
    (hi : InjOn f (Icc 0 1)) (hfin : μH[1] (f '' Icc 0 1) < ∞)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v) :
    dist (f v) (f u) ≤ (μH[1] (f '' Icc 0 v)).toReal - (μH[1] (f '' Icc 0 u)).toReal := by
  let m : Measure Plane := μH[1]
  let A := f '' Icc 0 u
  let B := f '' Icc u v
  have hA : Icc 0 u ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hu.2
  have hB : Icc u v ⊆ Icc 0 1 := Icc_subset_Icc hu.1 hv.2
  have hA' : m A ≠ ∞ := ((measure_mono (image_mono hA)).trans_lt hfin).ne
  have hB' : m B ≠ ∞ := ((measure_mono (image_mono hB)).trans_lt hfin).ne
  have hBm : MeasurableSet B := (isCompact_Icc.image_of_continuousOn (hf.mono hB)).measurableSet
  have hs : A ∩ B ⊆ {f u} := by
    rintro _ ⟨⟨a,ha,rfl⟩,b,hb,e⟩
    have he := hi (hB hb) (hA ha) e
    exact mem_singleton_iff.mpr (congrArg f (by linarith [ha.2,hb.1] : a = u))
  let _ := Measure.nullSingletonClass_hausdorff Plane (zero_lt_one : (0:ℝ) < 1)
  have h := measure_union_add_inter (μ := m) A hBm
  rw [measure_mono_null hs (measure_singleton _),add_zero] at h
  have hU : A ∪ B = f '' Icc 0 v := by
    rw [← image_union, Icc_union_Icc_eq_Icc hu.1 huv]
  rw [← hU,h,ENNReal.toReal_add hA' hB']
  have hb := (ENNReal.ofReal_le_iff_le_toReal hB').mp (arc_dist hf hu.1 hv.2 huv)
  change dist (f v) (f u) ≤ (m A).toReal + (m B).toReal - (m A).toReal
  linarith


private theorem pointwise_speed {x y l : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (hl : DifferentiableAt ℝ l t) (ht : t ∈ Ioo (0:ℝ) 1)
    (he : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, u ≤ v →
      dist (point (x v) (y v)) (point (x u) (y u)) ≤ l v - l u) :
    √((deriv x t)^2+(deriv y t)^2) ≤ deriv l t := by
  let a := deriv x t
  let b := deriv y t
  let d := √(a^2+b^2)
  let g := fun s => d*l s - (a*x s + b*y s)
  have hm : MonotoneOn g (Icc 0 1) := by
    intro u hu v hv huv
    have h := he u hu v hv huv
    have h' : a*(x v-x u) + b*(y v-y u) ≤ d*(l v-l u) := by
      have h₁ := real_inner_le_norm (point a b) (point (x v) (y v) - point (x u) (y u))
      rw [← dist_eq_norm] at h₁
      have hn : ‖point a b‖ = d := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [d, sq_abs]
      rw [hn] at h₁
      apply le_trans _ (h₁.trans (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)))
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    unfold g
    linarith
  have hg : 0 ≤ deriv g t := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hm.derivWithin_nonneg
  have hd := ((hl.hasDerivAt.const_mul d).sub
     ((hx.hasDerivAt.const_mul a).add (hy.hasDerivAt.const_mul b))).deriv
  change 0 ≤ deriv (fun s => d*l s - (a*x s + b*y s)) t at hg
  change deriv (fun s => d*l s - (a*x s + b*y s)) t = _ at hd
  rw [hd] at hg
  change d ≤ deriv l t
  have hsq : d^2 = a^2+b^2 := sq_sqrt (by positivity)
  have h₁ : d^2 ≤ d * deriv l t := by
    change 0 ≤ d*deriv l t-(a*a+b*b) at hg
    nlinarith
  rcases (sqrt_nonneg (a^2+b^2)).eq_or_lt with h|h
  · have hl' : MonotoneOn l (Icc 0 1) :=
      fun u hu v hv huv => sub_nonneg.mp ((dist_nonneg).trans (he u hu v hv huv))
    have hn : 0 ≤ deriv l t := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hl'.derivWithin_nonneg
    exact h.ge.trans hn
  · exact le_of_mul_le_mul_left (by rwa [← sq]) h

/-- A simple arc with absolutely continuous Cartesian coordinates has
integrated speed at most the one-dimensional Hausdorff measure of its image. -/
theorem armLength_le_hausdorff {x y : ℝ → ℝ}
    (hx : AbsolutelyContinuousOnInterval x 0 1)
    (hy : AbsolutelyContinuousOnInterval y 0 1)
    (hi : InjOn (fun t => point (x t) (y t)) (Icc 0 1))
    (hfin : μH[1] ((fun t => point (x t) (y t)) '' Icc 0 1) < ∞) :
    armLength y x ≤ (μH[1] ((fun t => point (x t) (y t)) '' Icc 0 1)).toReal := by
  let f := fun t => point (x t) (y t)
  have hf : ContinuousOn f (Icc 0 1) := by
    have x' := hx.continuousOn
    have y' := hy.continuousOn
    rw [uIcc_of_le zero_le_one] at x' y'
    apply (PiLp.continuous_toLp 2 _).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact x'
    · exact y'
  let l := fun t => (μH[1] (f '' Icc 0 (max 0 (min t 1)))).toReal
  have hm : Monotone l := by
    intro a b hab
    have h : max 0 (min a 1) ≤ max 0 (min b 1) := max_le_max_left _ (min_le_min_right _ hab)
    apply ENNReal.toReal_mono
    · exact ((measure_mono (image_mono (Icc_subset_Icc le_rfl
        (show max 0 (min b 1) ≤ 1 by simp)))).trans_lt hfin).ne
    · exact measure_mono (image_mono (Icc_subset_Icc le_rfl h))
  have he : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, u ≤ v →
      dist (f v) (f u) ≤ l v - l u := by
    intro u hu v hv huv
    simpa [l, min_eq_left hu.2, max_eq_right hu.1, min_eq_left hv.2, max_eq_right hv.1]
      using arc_increments hf hi hfin hu hv huv
  have h₁ := hm.monotoneOn (uIcc (0:ℝ) 1)
  have h₂ := h₁.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr (hm zero_le_one))] at h₂
  have h₃ : l 1 - l 0 ≤ (μH[1] (Set.image f (Icc 0 1))).toReal := by
    simp [l]
  refine le_trans ?_ (h₂.2.trans h₃)
  unfold armLength
  apply intervalIntegral.integral_mono_ae_restrict zero_le_one (arm_speed_integrable hy hx)
    h₁.intervalIntegrable_deriv
  rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hx.ae_differentiableAt, hy.ae_differentiableAt, hm.ae_differentiableAt]
    with t ht ht' hd h
  exact pointwise_speed (ht (Icc_subset_uIcc (Ioo_subset_Icc_self h)))
    (ht' (Icc_subset_uIcc (Ioo_subset_Icc_self h))) hd h he



/-- An arc contained in the internal cuts, possibly with its endpoints on the walls. -/
structure CutArc {a : ℝ} (D : Dissection a) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  hx : AbsolutelyContinuousOnInterval x 0 1
  hy : AbsolutelyContinuousOnInterval y 0 1
  simple : InjOn (fun t => point (x t) (y t)) (Icc 0 1)
  inside : ∀ t ∈ Ioo (0:ℝ) 1, point (x t) (y t) ∈ D.cuts ∩ interior (rectangle a)

namespace CutArc
variable {a : ℝ} {D : Dissection a}

def trace (γ : CutArc D) := (fun t => point (γ.x t) (γ.y t)) '' Icc 0 1
def core (γ : CutArc D) := (fun t => point (γ.x t) (γ.y t)) '' Ioo 0 1

theorem core_sub (γ : CutArc D) : γ.core ⊆ D.cuts ∩ interior (rectangle a) := by
  rintro _ ⟨t,ht,rfl⟩
  exact γ.inside t ht

theorem core_measurable (γ : CutArc D) : MeasurableSet γ.core := by
  let f := fun t => point (γ.x t) (γ.y t)
  have hf : ContinuousOn f (Icc 0 1) := by
    have x' := γ.hx.continuousOn
    have y' := γ.hy.continuousOn
    rw [uIcc_of_le zero_le_one] at x' y'
    apply (PiLp.continuous_toLp 2 _).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact x'
    · exact y'
  have h : γ.core = f '' Icc 0 1 \ {f 0,f 1} := by
    ext p
    constructor
    · rintro ⟨t,ht,rfl⟩
      have ht' := Ioo_subset_Icc_self ht
      refine ⟨⟨t,ht',rfl⟩, ?_⟩
      rintro (he|he)
      · exact ht.1.ne' (γ.simple ht' (by simp) he)
      · exact ht.2.ne (γ.simple ht' (by simp) he)
    · rintro ⟨⟨t,ht,rfl⟩,he⟩
      refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,rfl⟩
      · rintro rfl
        exact he (by simp)
      · rintro rfl
        exact he (by simp)
  rw [h]
  exact (isCompact_Icc.image_of_continuousOn hf).measurableSet.diff
    (((finite_singleton (f 1)).insert (f 0)).measurableSet)

theorem length_le (γ : CutArc D) : armLength γ.y γ.x ≤ (μH[1] γ.core).toReal := by
  let f := fun t => point (γ.x t) (γ.y t)
  let _ := Measure.nullSingletonClass_hausdorff Plane (zero_lt_one : (0:ℝ) < 1)
  have h : μH[1] (f '' Icc 0 1) ≤ μH[1] γ.core := by
    have hs : f '' Icc 0 1 ⊆ γ.core ∪ {f 0,f 1} := by
      rintro _ ⟨t,ht,rfl⟩
      rcases ht.1.eq_or_lt with he | he
      · right; simp [← he]
      rcases ht.2.eq_or_lt with he' | he'
      · right; simp [he']
      exact Or.inl ⟨t,⟨he,he'⟩,rfl⟩
    calc
      _ ≤ _ := measure_mono hs
      _ ≤ μH[1] γ.core + μH[1] {f 0,f 1} := measure_union_le _ _
      _ = _ := by rw [((finite_singleton (f 1)).insert (f 0)).measure_zero _, add_zero]
  have hfin := (measure_mono (γ.core_sub.trans inter_subset_left)).trans_lt D.finiteLength
  exact (armLength_le_hausdorff γ.hx γ.hy γ.simple (h.trans_lt hfin)).trans
    (ENNReal.toReal_mono hfin.ne h)

/-- Any finite family of simple arms with disjoint interiors fits within the
length budget of the dissection, with wall endpoints omitted. -/
theorem sum_length_le {ι : Type*} [Fintype ι] (γ : ι → CutArc D)
    (hd : Pairwise (fun i j => Disjoint (γ i).core (γ j).core)) :
    ∑ i, armLength (γ i).y (γ i).x ≤ D.length := by
  let S := D.cuts ∩ interior (rectangle a)
  have hS : μH[1] S < ∞ := (measure_mono inter_subset_left).trans_lt D.finiteLength
  have hfin (i : ι) : μH[1] (γ i).core ≠ ∞ :=
    ((measure_mono (γ i).core_sub).trans_lt hS).ne
  have h := measure_iUnion (μ := μH[1]) hd (fun i => (γ i).core_measurable)
  rw [tsum_fintype] at h
  have hsub : (⋃ i, (γ i).core) ⊆ S := iUnion_subset fun i => (γ i).core_sub
  calc
    _ ≤ ∑ i, (μH[1] (γ i).core).toReal := Finset.sum_le_sum fun i _ => (γ i).length_le
    _ = (μH[1] (⋃ i, (γ i).core)).toReal := by rw [h,ENNReal.toReal_sum (fun i _ => hfin i)]
    _ ≤ D.length := ENNReal.toReal_mono hS.ne (measure_mono hsub)

end CutArc
end
end Ritangle2020
