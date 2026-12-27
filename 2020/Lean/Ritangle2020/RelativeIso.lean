module

public import Ritangle2020.Arm
public import Ritangle2020.Problem
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! Directional estimates for the Hausdorff length of planar frontiers. -/
namespace Ritangle2020.RelativeIso
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology
noncomputable section

private def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

private theorem point_volume : MeasurePreserving (fun z : ℝ × ℝ => point z.1 z.2) volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private def rotate (v : Plane) (hv : ‖v‖ = 1) : Plane ≃ₗᵢ[ℝ] Plane := by
  have hs : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hv
    nlinarith [Real.sq_sqrt (show 0 ≤ v 0 ^ 2 + v 1 ^ 2 by positivity)]
  let r : Plane ≃ₗ[ℝ] Plane :=
    { toFun := fun x => point (v 0 * x 0 + v 1 * x 1) (v 0 * x 1 - v 1 * x 0)
      invFun := fun x => point (v 0 * x 0 - v 1 * x 1) (v 1 * x 0 + v 0 * x 1)
      map_add' := by intro x y; ext i; fin_cases i <;> simp [point] <;> ring
      map_smul' := by intro c x; ext i; fin_cases i <;> simp [point] <;> ring
      left_inv := by
        intro x
        ext i
        fin_cases i <;> simp [point] <;> nlinarith [congrArg (· * x 0) hs, congrArg (· * x 1) hs]
      right_inv := by
        intro x
        ext i
        fin_cases i <;> simp [point] <;> nlinarith [congrArg (· * x 0) hs, congrArg (· * x 1) hs] }
  refine ⟨r, fun x => ?_⟩
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [r, LinearEquiv.coe_mk, Real.norm_eq_abs, sq_abs]
  congr 1
  simp [point]
  nlinarith [congrArg (· * (x 0 ^ 2 + x 1 ^ 2)) hs]

private theorem rotate_v (v : Plane) (hv : ‖v‖ = 1) : rotate v hv v = point 1 0 := by
  have hs : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hv
    nlinarith [Real.sq_sqrt (show 0 ≤ v 0 ^ 2 + v 1 ^ 2 by positivity)]
  ext i
  fin_cases i
  · change v 0 * v 0 + v 1 * v 1 = 1
    simpa [sq] using hs
  · change v 0 * v 1 - v 1 * v 0 = 0
    ring

/-- Sweep the set S backwards along v for a time t. -/
def sweep (S : Set Plane) (v : Plane) (t : ℝ) :=
  {x : Plane | ∃ s ∈ Icc 0 t, x + s • v ∈ S}

private theorem sweep_piece (S : Set Plane) {v : Plane} (hv : ‖v‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    volume (sweep S v t) ≤ (ediam S + ENNReal.ofReal t) * ediam S := by
  let r := rotate v hv
  let T := sweep S v t
  let X := (fun x => (r x) 0) '' T
  let Y := (fun x => (r x) 1) '' T
  have hX : ediam X ≤ ediam S + ENNReal.ofReal t := by
    apply ediam_le
    rintro _ ⟨x, ⟨u, hu, hx⟩, rfl⟩ _ ⟨y, ⟨w, hw, hy⟩, rfl⟩
    have h := PiLp.dist_apply_le (r (x + u • v)) (r (y + w • v)) 0
    rw [r.isometry.dist_eq, map_add, map_add, map_smul, map_smul,
      show r v = point 1 0 from rotate_v v hv] at h
    simp [Real.dist_eq, point] at h
    have h' : |(r x) 0 - (r y) 0| ≤ dist (x + u • v) (y + w • v) + t := by
      rw [abs_le] at h ⊢
      constructor <;> linarith [hu.1, hu.2, hw.1, hw.2]
    rw [edist_dist, Real.dist_eq]
    apply (ENNReal.ofReal_le_ofReal h').trans
    rw [ENNReal.ofReal_add dist_nonneg ht, ← edist_dist]
    exact add_le_add_left (edist_le_ediam_of_mem hx hy) _
  have hY : ediam Y ≤ ediam S := by
    apply ediam_le
    rintro _ ⟨x, ⟨u, hu, hx⟩, rfl⟩ _ ⟨y, ⟨w, hw, hy⟩, rfl⟩
    have h := PiLp.dist_apply_le (r (x + u • v)) (r (y + w • v)) 1
    rw [r.isometry.dist_eq, map_add, map_add, map_smul, map_smul,
      show r v = point 1 0 from rotate_v v hv] at h
    simp [point] at h
    rw [edist_dist]
    exact (ENNReal.ofReal_le_ofReal h).trans
      ((edist_dist _ _).symm.le.trans (edist_le_ediam_of_mem hx hy))
  have hsub : (fun z : ℝ × ℝ => point z.1 z.2) ⁻¹' (r '' T) ⊆ X ×ˢ Y := by
    rintro ⟨a, b⟩ ⟨x, hx, he⟩
    exact ⟨⟨x, hx, by dsimp; rw [he]; rfl⟩, ⟨x, hx, by dsimp; rw [he]; rfl⟩⟩
  have hb : MeasurableEmbedding (fun z : ℝ × ℝ => point z.1 z.2) :=
    (MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).measurableEmbedding
  change volume T ≤ _
  rw [← r.symm.measurePreserving.measure_preimage_emb r.symm.toMeasurableEquiv.measurableEmbedding T,
    show r.symm ⁻¹' T = r '' T from (r.image_eq_preimage_symm T).symm,
    ← point_volume.measure_preimage_emb hb]
  apply (measure_mono hsub).trans
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact mul_le_mul' ((Real.volume_le_diam X).trans hX) ((Real.volume_le_diam Y).trans hY)

private theorem small_cover {S : Set Plane} {b δ : ℝ≥0∞} (hb : μH[1] S < b) (hd : 0 < δ) :
    ∃ f : ℕ → Set Plane, S ⊆ ⋃ n, f n ∧ (∀ n, ediam (f n) ≤ δ) ∧
      ∑' n, ediam (f n) < b := by
  rw [Measure.hausdorffMeasure_apply] at hb
  have h : (⨅ (t : ℕ → Set Plane) (_ : S ⊆ ⋃ n, t n)
      (_ : ∀ n, ediam (t n) ≤ δ),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (1:ℝ)) < b :=
    by
      refine lt_of_le_of_lt ?_ hb
      refine le_iSup_of_le δ ?_
      exact le_iSup_of_le hd le_rfl
  obtain ⟨f, h⟩ := iInf_lt_iff.mp h
  obtain ⟨hc, h⟩ := iInf_lt_iff.mp h
  obtain ⟨hr, h⟩ := iInf_lt_iff.mp h
  refine ⟨f, hc, hr, (tsum_le_tsum (fun n => ?_)).trans_lt h⟩
  by_cases hn : (f n).Nonempty
  · simp [iSup_pos hn]
  · simp [Set.not_nonempty_iff_eq_empty.mp hn]

private theorem sweep_bound_aux {S : Set Plane} {v : Plane} (hv : ‖v‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) {b δ : ℝ≥0∞} (hb : μH[1] S < b) (hd : 0 < δ) :
    volume (sweep S v t) ≤ (δ + ENNReal.ofReal t) * b := by
  obtain ⟨f, hf, hr, hsum⟩ := small_cover hb hd
  have hsub : sweep S v t ⊆ ⋃ n, sweep (f n) v t := by
    rintro x ⟨u, hu, hx⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hf hx)
    exact mem_iUnion.mpr ⟨n, u, hu, hn⟩
  apply (measure_mono hsub).trans
  apply (measure_iUnion_le _).trans
  apply le_trans (tsum_le_tsum fun n =>
    (sweep_piece (f n) hv ht).trans (mul_le_mul' (add_le_add_left (hr n) _) le_rfl))
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl hsum.le

/-- The backward swept area is bounded by time times Hausdorff length. -/
theorem sweep_bound (S : Set Plane) {v : Plane} (hv : ‖v‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (hS : μH[1] S < ∞) :
    volume (sweep S v t) ≤ ENNReal.ofReal t * μH[1] S := by
  let f := fun δ : ℝ≥0∞ => (δ + ENNReal.ofReal t) * (μH[1] S + δ)
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (ENNReal.ofReal t * μH[1] S)) := by
    have h : Tendsto (fun δ : ℝ≥0∞ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h₁ := h.add_const (ENNReal.ofReal t)
    have h₂ := h.const_add (μH[1] S)
    simpa [f] using ENNReal.Tendsto.mul h₁ (Or.inr (by simpa using hS.ne))
      h₂ (Or.inr (by simp))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact sweep_bound_aux hv ht (ENNReal.lt_add_right hS.ne (ne_of_gt hd)) hd

private theorem cross_frontier {E : Set Plane} (hE : IsOpen E) {x v : Plane}
    {t : ℝ} (ht : 0 ≤ t) (h : x ∈ E ↔ x + t • v ∉ E) :
    x ∈ sweep (frontier E) v t := by
  by_contra hn
  let T := (fun s : ℝ => x + s • v) '' Icc 0 t
  have hc : IsPreconnected T := isPreconnected_Icc.image _ (by fun_prop)
  have hsub : T ⊆ E ∪ (closure E)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases h' : x + s • v ∈ E
    · exact Or.inl h'
    · exact Or.inr fun he => hn ⟨s, hs, hE.frontier_eq.symm ▸ ⟨he, h'⟩⟩
  have hx : x ∈ T := ⟨0, ⟨le_rfl, ht⟩, by simp⟩
  have hy : x + t • v ∈ T := ⟨t, ⟨ht, le_rfl⟩, rfl⟩
  have hd : Disjoint E (closure E)ᶜ := disjoint_left.mpr (fun _ hz h' => h' (subset_closure hz))
  by_cases he : x ∈ E
  · exact h.mp he (hc.subset_left_of_subset_union hE isClosed_closure.isOpen_compl
      hd hsub ⟨x, hx, he⟩ hy)
  · exact he (hc.subset_left_of_subset_union hE isClosed_closure.isOpen_compl
      hd hsub ⟨_, hy, by_contra fun h' => he (h.mpr h')⟩ hx)

private theorem compact_sweep {S : Set Plane} (hS : IsCompact S) (v : Plane) (t : ℝ) :
    IsCompact (sweep S v t) := by
  convert (hS.prod (isCompact_Icc (a := 0) (b := t))).image
    (show Continuous (fun z : Plane × ℝ => z.1 - z.2 • v) by fun_prop) using 1
  ext x
  constructor
  · rintro ⟨s, hs, hx⟩
    exact ⟨(x + s • v, s), ⟨hx, hs⟩, add_sub_cancel_right x _⟩
  · rintro ⟨⟨y,s⟩, ⟨hy,hs⟩, rfl⟩
    exact ⟨s, hs, by simpa using hy⟩

/-- A nonnegative Lipschitz weight on a sweep can be charged to the original
set with an error given by its Lipschitz constant times the sweep time. -/
private theorem weighted_sweep {S : Set Plane} (hS : IsCompact S) (hl : μH[1] S < ∞)
    {v : Plane} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) {φ : Plane → ℝ}
    {K : NNReal} (hφ : LipschitzWith K φ) (hp : ∀ x, 0 ≤ φ x) :
    (∫ x in sweep S v t, φ x) ≤ t * (∫ x in S, φ x + K * t ∂μH[1]) := by
  let ψ := fun x => φ x + K * t
  let T := sweep S v t
  have hT := compact_sweep hS v t
  have hψ : Continuous ψ := hφ.continuous.add continuous_const
  have hφ' : IntegrableOn φ T volume := hφ.continuous.continuousOn.integrableOn_compact hT
  have : IsFiniteMeasure ((μH[1]).restrict S) := ⟨by simpa using hl⟩
  have hψ' : IntegrableOn ψ S μH[1] :=
    by
      have hi := hψ.continuousOn.integrableOn_compact (μ := (μH[1]).restrict S) hS
      simpa [IntegrableOn, Measure.restrict_restrict hS.isClosed.measurableSet] using hi
  have hnn : 0 ≤ᵐ[(μH[1]).restrict S] ψ := Eventually.of_forall fun x =>
    add_nonneg (hp x) (mul_nonneg K.coe_nonneg ht)
  have hnn' : 0 ≤ᵐ[volume.restrict T] φ := Eventually.of_forall hp
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ht (integral_nonneg_of_ae hnn))).mp
  rw [ENNReal.ofReal_mul ht, ofReal_integral_eq_lintegral_ofReal hφ' hnn',
    ofReal_integral_eq_lintegral_ofReal hψ' hnn,
    lintegral_eq_lintegral_meas_lt _ hnn' hφ.continuous.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ hnn hψ.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro b
  dsimp only
  rw [Measure.restrict_apply' hT.isClosed.measurableSet,
    Measure.restrict_apply' hS.isClosed.measurableSet]
  let B := {x | b < ψ x} ∩ S
  have hB : μH[1] B < ∞ := (measure_mono inter_subset_right).trans_lt hl
  apply le_trans (measure_mono (show {x | b < φ x} ∩ T ⊆ sweep B v t from ?_))
    (sweep_bound B hv ht hB)
  rintro x ⟨hx, u, hu, hu'⟩
  refine ⟨u, hu, ⟨?_, hu'⟩⟩
  have hd := hφ.dist_le_mul x (x + u • v)
  rw [Real.dist_eq, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
    hv, mul_one, Real.norm_eq_abs, abs_of_nonneg hu.1] at hd
  change b < φ x at hx
  exact hx.trans_le (by
    change φ x ≤ φ (x + u • v) + K * t
    linarith [(abs_le.mp hd).2, mul_le_mul_of_nonneg_left hu.2 K.coe_nonneg])

private theorem shift_bound {E : Set Plane} (hE : IsOpen E) (hC : IsCompact (closure E))
    (hl : μH[1] (frontier E) < ∞) {v : Plane} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    {φ : Plane → ℝ} {K : NNReal} (hφ : LipschitzWith K φ) (hp : ∀ x, 0 ≤ φ x) :
    (∫ x in E, φ (x + t • v) - φ x) ≤ t * (∫ x in frontier E, φ x + K * t ∂μH[1]) := by
  have hc : IsCompact (frontier E) :=
    hC.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let T := sweep (frontier E) (-v) t
  have hT := compact_sweep hc (-v) t
  have h₁ : IntegrableOn φ E volume :=
    (hφ.continuous.continuousOn.integrableOn_compact hC).mono_set subset_closure
  have h₂ : IntegrableOn (fun x => φ (x + t • v)) E volume :=
    (((hφ.continuous.comp (continuous_id.add continuous_const)).continuousOn).integrableOn_compact
      hC).mono_set subset_closure
  have h₃ : IntegrableOn φ T volume := hφ.continuous.continuousOn.integrableOn_compact hT
  have h₄ := h₂.integrable_indicator hE.measurableSet
  have hm := measurePreserving_add_right volume (-(t • v))
  have he := (MeasurableEquiv.addRight (-(t • v))).measurableEmbedding
  have h₅ := (hm.integrable_comp_emb he).mpr h₄
  rw [integral_sub h₂ h₁, ← integral_indicator hE.measurableSet, ← integral_indicator hE.measurableSet,
    ← hm.integral_comp he]
  change (∫ x, ((E.indicator (fun a => φ (a + t • v))) ∘ fun x => x + -(t • v)) x) - _ ≤ _
  rw [← integral_sub h₅ (h₁.integrable_indicator hE.measurableSet)]
  apply le_trans _ (weighted_sweep hc hl (by rwa [norm_neg]) ht hφ hp)
  rw [← integral_indicator hT.isClosed.measurableSet]
  apply integral_mono (h₅.sub (h₁.integrable_indicator hE.measurableSet))
    (h₃.integrable_indicator hT.isClosed.measurableSet)
  intro x
  dsimp [Function.comp_def]
  by_cases hx : x + -(t • v) ∈ E
  · rw [indicator_of_mem hx, neg_add_cancel_right]
    by_cases hx' : x ∈ E
    · rw [indicator_of_mem hx', sub_self]
      exact indicator_nonneg (fun y _ => hp y) _
    · have hxx : x ∈ T := cross_frontier hE ht (by simp [hx, hx', smul_neg])
      rw [indicator_of_notMem hx', indicator_of_mem hxx, sub_zero]
  · rw [indicator_of_notMem hx]
    exact (sub_nonpos.mpr (indicator_nonneg (fun y _ => hp y) _)).trans
      (indicator_nonneg (fun y _ => hp y) _)

/-- Cost of a nonnegative scalar weight times a constant unit vector. -/
theorem directional_bound {E : Set Plane} (hE : IsOpen E) (hC : IsCompact (closure E))
    (hl : μH[1] (frontier E) < ∞) {v : Plane} (hv : ‖v‖ = 1)
    {φ : Plane → ℝ} {K : NNReal} (hφ : LipschitzWith K φ) (hp : ∀ x, 0 ≤ φ x)
    {d : Plane → ℝ} (hd : ∀ᵐ x ∂volume.restrict E, HasDerivAt (fun t : ℝ => φ (x + t • v))
      (d x) 0) :
    (∫ x in E, d x) ≤ ∫ x in frontier E, φ x ∂μH[1] := by
  have : IsFiniteMeasure (volume.restrict E) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hC.measure_lt_top⟩
  have : IsFiniteMeasure ((μH[1]).restrict (frontier E)) := ⟨by simpa using hl⟩
  have hc : IsCompact (frontier E) :=
    hC.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hi : IntegrableOn φ (frontier E) μH[1] := by
    have h := hφ.continuous.continuousOn.integrableOn_compact
      (μ := (μH[1]).restrict (frontier E)) hc
    simpa [IntegrableOn, Measure.restrict_restrict isClosed_frontier.measurableSet] using h
  let g := fun (t : ℝ) (x : Plane) => (φ (x + t • v) - φ x) / t
  have hlim : Tendsto (fun t => ∫ x in E, g t x) (𝓝[>] 0) (𝓝 (∫ x in E, d x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (K : ℝ))
    · exact Eventually.of_forall fun t =>
        (((hφ.continuous.comp (continuous_id.add continuous_const)).sub
          hφ.continuous).div_const t).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      apply Eventually.of_forall
      intro x
      have ht' : 0 < t := ht
      have h := hφ.dist_le_mul (x + t • v) x
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
        Real.norm_eq_abs, abs_of_pos ht'] at h
      rw [Real.norm_eq_abs, show g t x = _ from rfl, abs_div, abs_of_pos ht']
      exact (div_le_iff₀ ht').mpr h
    · exact integrable_const _
    · filter_upwards [hd] with x hx
      simpa [g, div_eq_inv_mul] using hx.tendsto_slope_zero_right
  have hlim' : Tendsto (fun t => (∫ x in frontier E, φ x ∂μH[1]) +
      (μH[1]).real (frontier E) * ((K : ℝ) * t)) (𝓝[>] 0)
      (𝓝 (∫ x in frontier E, φ x ∂μH[1])) := by
    simpa using (((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (x := 𝓝 (0:ℝ)))).const_mul (K : ℝ)).const_mul
        ((μH[1]).real (frontier E))).const_add (∫ x in frontier E, φ x ∂μH[1])
  apply le_of_tendsto_of_tendsto hlim hlim'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have h := shift_bound hE hC hl hv ht'.le hφ hp
  rw [integral_add hi (integrable_const _), setIntegral_const, smul_eq_mul] at h
  dsimp only [g]
  rw [integral_div, div_le_iff₀ ht', mul_comm]
  exact h

def e (i : Fin 2) : Plane := EuclideanSpace.single i 1

private theorem e_norm (i : Fin 2) : ‖e i‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]

private theorem e_decomp (v : Plane) : v 0 • e 0 + v 1 • e 1 = v := by
  ext i; fin_cases i <;> simp [e, EuclideanSpace.single]

/-- Divergence, expressed in the coordinate basis. -/
def divergence (F : Plane → Plane) (x : Plane) : ℝ :=
  (fderiv ℝ F x (e 0)) 0 + (fderiv ℝ F x (e 1)) 1

private theorem divergence_add {F G : Plane → Plane} {x : Plane}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (F + G) x = divergence F x + divergence G x := by
  unfold divergence
  rw [fderiv_add hF hG]
  simp [PiLp.add_apply]
  ring

private theorem divergence_smul {φ : Plane → ℝ} {x : Plane}
    (hφ : DifferentiableAt ℝ φ x) (v : Plane) :
    divergence (fun z => φ z • v) x = fderiv ℝ φ x v := by
  unfold divergence
  rw [fderiv_smul_const hφ]
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
  conv_rhs => rw [← e_decomp v, map_add, map_smul, map_smul]
  simp [mul_comm]

private theorem divergence_integrable {F : Plane → Plane} {K : NNReal}
    (hF : LipschitzWith K F) {μ : Measure Plane} [IsFiniteMeasure μ] :
    Integrable (divergence F) μ := by
  apply (integrable_const (2 * (K : ℝ))).mono
  · exact (((PiLp.continuous_apply 2 _ 0).measurable.comp
      (measurable_fderiv_apply_const ℝ F (e 0))).add
      ((PiLp.continuous_apply 2 _ 1).measurable.comp
        (measurable_fderiv_apply_const ℝ F (e 1)))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    have h (i : Fin 2) : ‖(fderiv ℝ F x (e i)) i‖ ≤ (K : ℝ) := by
      have h₁ := PiLp.dist_apply_le (fderiv ℝ F x (e i)) 0 i
      rw [PiLp.zero_apply, dist_zero_right, dist_zero_right] at h₁
      apply h₁.trans
      apply (ContinuousLinearMap.le_opNorm _ _).trans
      rw [e_norm, mul_one]
      exact norm_fderiv_le_of_lipschitz ℝ hF
    rw [divergence, two_mul, Real.norm_of_nonneg (show 0 ≤ (K : ℝ) + K by positivity)]
    exact (norm_add_le _ _).trans (add_le_add (h 0) (h 1))

private theorem flux {E : Set Plane} (hE : IsOpen E) (hC : IsCompact (closure E))
    (hl : μH[1] (frontier E) < ∞) {v : Plane} (hv : ‖v‖ = 1)
    {φ : Plane → ℝ} {K : NNReal} (hφ : LipschitzWith K φ) (hp : ∀ x, 0 ≤ φ x) :
    (∫ x in E, divergence (fun z => φ z • v) x) ≤ ∫ x in frontier E, φ x ∂μH[1] := by
  apply directional_bound hE hC hl hv hφ hp
  filter_upwards [(hφ.ae_differentiableAt (μ := volume)).filter_mono
    (ae_mono Measure.restrict_le_self)] with x hx
  rw [divergence_smul hx]
  have hd := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  simp only [zero_add, one_smul] at hd
  have hf : HasFDerivAt φ (fderiv ℝ φ x) (x + (0:ℝ) • v) := by simpa using hx.hasFDerivAt
  exact hf.comp_hasDerivAt 0 hd

private theorem lip_scale {φ : Plane → ℝ} {K : NNReal} (hφ : LipschitzWith K φ) (v : Plane) :
    LipschitzWith (K * ‖v‖₊) (fun x => φ x • v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_right (hφ.dist_le_mul x y) (norm_nonneg v)

private theorem lip_sum {ι : Type*} {F : ι → Plane → Plane} {K : ι → NNReal}
    (s : Finset ι) (h : ∀ i, LipschitzWith (K i) (F i)) :
    LipschitzWith (∑ i ∈ s, K i) (fun x => ∑ i ∈ s, F i x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [NNReal.coe_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [← dist_eq_norm]; exact (h i).dist_le_mul x y

private theorem divergence_sum {ι : Type*} (s : Finset ι) {F : ι → Plane → Plane}
    {x : Plane} (h : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    divergence (fun z => ∑ i ∈ s, F i z) x = ∑ i ∈ s, divergence (F i) x := by
  unfold divergence
  rw [fderiv_fun_sum h]
  simp [Finset.sum_add_distrib]

private theorem flux_sum {E : Set Plane} (hE : IsOpen E) (hC : IsCompact (closure E))
    (hl : μH[1] (frontier E) < ∞) {ι : Type*} (s : Finset ι)
    {v : ι → Plane} (hv : ∀ i, ‖v i‖ = 1)
    {φ : ι → Plane → ℝ} {K : ι → NNReal}
    (hφ : ∀ i, LipschitzWith (K i) (φ i)) (hp : ∀ i x, 0 ≤ φ i x) :
    (∫ x in E, divergence (fun z => ∑ i ∈ s, φ i z • v i) x) ≤
      ∫ x in frontier E, ∑ i ∈ s, φ i x ∂μH[1] := by
  have : IsFiniteMeasure (volume.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hC.measure_lt_top⟩
  have : IsFiniteMeasure ((μH[1]).restrict (frontier E)) := ⟨by simpa using hl⟩
  have hc : IsCompact (frontier E) :=
    hC.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hi (i : ι) : IntegrableOn (φ i) (frontier E) μH[1] := by
    have h := (hφ i).continuous.continuousOn.integrableOn_compact
      (μ := (μH[1]).restrict (frontier E)) hc
    simpa [IntegrableOn, Measure.restrict_restrict isClosed_frontier.measurableSet] using h
  let F := fun i z => φ i z • v i
  have hF (i : ι) : LipschitzWith (K i * ‖v i‖₊) (F i) := lip_scale (hφ i) _
  have hd : ∀ᵐ x ∂volume.restrict E, ∀ i ∈ s, DifferentiableAt ℝ (F i) x :=
    (eventually_all_finset s).mpr (fun i _ =>
      ((hF i).ae_differentiableAt (μ := volume)).filter_mono (ae_mono Measure.restrict_le_self))
  have he : (∫ x in E, divergence (fun z => ∑ i ∈ s, F i z) x) =
      ∑ i ∈ s, ∫ x in E, divergence (F i) x := by
    rw [← integral_finsetSum _ (fun i _ => divergence_integrable (hF i))]
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    exact divergence_sum s hx
  rw [he, integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_le_sum fun i _ => flux hE hC hl (hv i) (hφ i) (hp i)

private theorem flux_add {E : Set Plane} {F G : Plane → Plane} {K L : NNReal}
    (hC : IsCompact (closure E)) (hF : LipschitzWith K F) (hG : LipschitzWith L G) :
    (∫ x in E, divergence (F + G) x) =
      (∫ x in E, divergence F x) + (∫ x in E, divergence G x) := by
  have : IsFiniteMeasure (volume.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hC.measure_lt_top⟩
  rw [← integral_add (divergence_integrable hF) (divergence_integrable hG)]
  apply integral_congr_ae
  filter_upwards [(hF.ae_differentiableAt (μ := volume)).filter_mono
    (ae_mono Measure.restrict_le_self), (hG.ae_differentiableAt (μ := volume)).filter_mono
    (ae_mono Measure.restrict_le_self)] with x hx hy
  exact divergence_add hx hy

private theorem flux_component {E : Set Plane} (hE : IsOpen E) (hC : IsCompact (closure E))
    (hl : μH[1] (frontier E) < ∞) {φ : Plane → ℝ} {K : NNReal}
    (hφ : LipschitzWith K φ) (i : Fin 2) :
    (∫ x in E, divergence (fun z => φ z • e i) x) ≤ ∫ x in frontier E, |φ x| ∂μH[1] := by
  let f := fun x => max (φ x) 0
  let g := fun x => max (-φ x) 0
  have hf : LipschitzWith K f := hφ.max_const _
  have hg : LipschitzWith K g := hφ.neg.max_const _
  have he : (fun z => φ z • e i) = (fun z => f z • e i) + (fun z => g z • (-e i)) := by
    ext x j
    simp [f, g, smul_eq_mul]
    rcases le_total 0 (φ x) with h|h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  have : IsFiniteMeasure ((μH[1]).restrict (frontier E)) := ⟨by simpa using hl⟩
  have hc : IsCompact (frontier E) :=
    hC.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hi (p : Plane → ℝ) (hp : Continuous p) : IntegrableOn p (frontier E) μH[1] := by
    have h := hp.continuousOn.integrableOn_compact
      (μ := (μH[1]).restrict (frontier E)) hc
    simpa [IntegrableOn, Measure.restrict_restrict isClosed_frontier.measurableSet] using h
  rw [he, flux_add hC (lip_scale hf _) (lip_scale hg _)]
  apply le_trans (add_le_add (flux hE hC hl (e_norm i) hf (fun _ => le_max_right _ _))
    (flux hE hC hl (by rw [norm_neg, e_norm]) hg (fun _ => le_max_right _ _)))
  rw [← integral_add (hi f hf.continuous) (hi g hg.continuous)]
  apply le_of_eq
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp [f, g]
  rcases le_total 0 (φ x) with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

private theorem lip_ratio {X : Type*} [PseudoMetricSpace X] {f g : X → ℝ} {K L : NNReal}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g) {r : ℝ} (hr : 0 < r)
    (hg' : ∀ x, r ≤ g x) (hb : ∀ x, |f x| ≤ g x) :
    LipschitzWith ((K + L) / r.toNNReal) (fun x => f x / g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx := hr.trans_le (hg' x)
  have hy := hr.trans_le (hg' y)
  rw [Real.dist_eq, NNReal.coe_div, NNReal.coe_add, Real.coe_toNNReal _ hr.le,
    div_mul_eq_mul_div, div_sub_div _ _ hx.ne' hy.ne', abs_div,
    abs_of_pos (mul_pos hx hy), div_le_div_iff₀ (mul_pos hx hy) hr]
  have h := abs_sub (f x * g y - f y * g y) (f y * g x - f y * g y)
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_pos hy] at h
  have hd := hf.dist_le_mul x y
  have hd' := hg.dist_le_mul x y
  rw [Real.dist_eq] at hd hd'
  have hm := add_le_add (mul_le_mul_of_nonneg_right hd hy.le)
    (mul_le_mul (hb y) hd' (abs_nonneg _) hy.le)
  have he : |f x * g y - f y * g x| ≤ ((K : ℝ) + L) * dist x y * g y := by
    rw [show f x * g y - f y * g x = (f x - f y) * g y - f y * (g x - g y) by ring]
    exact h.trans (hm.trans (by ring_nf; exact le_rfl))
  rw [mul_comm (g x) (f y)]
  apply (mul_le_mul_of_nonneg_right he hr.le).trans
  rw [mul_assoc _ (g y) r, mul_comm (g y)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg' x) hy.le) (by positivity)

private theorem lip_scalar_sum {ι : Type*} {F : ι → Plane → ℝ} {K : ι → NNReal}
    (s : Finset ι) (h : ∀ i, LipschitzWith (K i) (F i)) :
    LipschitzWith (∑ i ∈ s, K i) (fun x => ∑ i ∈ s, F i x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [NNReal.coe_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [← dist_eq_norm]; exact (h i).dist_le_mul x y

/-- Approximate a unit-ball-valued field by a convex combination of
finitely many vectors, with Lipschitz coefficients. -/
private theorem approximate {F : Plane → Plane} {K : NNReal} (hF : LipschitzWith K F)
    (hb : ∀ x, ‖F x‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset Plane) (w : Plane → Plane → ℝ) (L : NNReal),
      (∀ p, LipschitzWith L (w p)) ∧ (∀ p x, 0 ≤ w p x) ∧
      (∀ p ∈ s, ‖p‖ ≤ 1) ∧ (∀ x, ∑ p ∈ s, w p x = 1) ∧
      (∀ p ∈ s, ∀ x, ‖F x - p‖ > δ → w p x = 0) ∧
      ∀ x, ‖F x - ∑ p ∈ s, w p x • p‖ ≤ δ := by
  classical
  let B := closedBall (0:Plane) 1
  have hcov : B ⊆ ⋃ p ∈ B, ball p (δ / 2) := fun x hx =>
    mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (half_pos hδ)⟩
  obtain ⟨s', hs', hsfin, hsub⟩ :=
    (isCompact_closedBall (0:Plane) 1).elim_finite_subcover_image
      (fun _ _ => isOpen_ball) hcov
  let s := hsfin.toFinset
  let a := fun p x => max (δ - ‖F x - p‖) 0
  let b := fun x => ∑ p ∈ s, a p x
  let w := fun p x => a p x / b x
  have ha : ∀ p, LipschitzWith K (a p) := by
    intro p
    simpa [a] using ((LipschitzWith.const δ).sub (hF.sub (LipschitzWith.const p)).norm).max_const 0
  have hp (p x : Plane) : 0 ≤ a p x := le_max_right _ _
  have hb' : ∀ x, δ / 2 ≤ b x := by
    intro x
    obtain ⟨p,hp',hp''⟩ := mem_iUnion₂.mp (hsub (show F x ∈ B by simpa [B] using hb x))
    have h := mem_ball.mp hp''
    rw [dist_eq_norm] at h
    apply le_trans _ (Finset.single_le_sum (f := fun q => a q x)
      (fun q _ => hp q x) (show p ∈ s from hsfin.mem_toFinset.mpr hp'))
    exact le_trans (by linarith : δ / 2 ≤ δ - ‖F x - p‖) (le_max_left _ _)
  have hw : ∀ p x, 0 ≤ w p x := fun p x =>
    div_nonneg (hp p x) ((half_pos hδ).le.trans (hb' x))
  have hsum : ∀ x, ∑ p ∈ s, w p x = 1 := by
    intro x
    unfold w
    rw [← Finset.sum_div]
    exact div_self ((half_pos hδ).trans_le (hb' x)).ne'
  have ha' : ∀ p ∈ s, ∀ x, |a p x| ≤ b x := by
    intro p hp' x
    rw [abs_of_nonneg (hp p x)]
    exact Finset.single_le_sum (fun q _ => hp q x) hp'
  let w' := fun p => if p ∈ s then w p else fun _ => 0
  have he : ∀ p ∈ s, w' p = w p := fun p hp' => ite_eq_left hp'
  have hs : ∀ x, ∑ p ∈ s, w' p x = 1 := by
    intro x
    exact (Finset.sum_congr rfl fun p hp' => congrFun (he p hp') x).trans (hsum x)
  refine ⟨s, w', (K + ∑ _ ∈ s, K) / (δ / 2).toNNReal, ?_, ?_, ?_, hs, ?_, ?_⟩
  · intro p
    by_cases hp' : p ∈ s
    · rw [he p hp']
      exact lip_ratio (ha p) (lip_scalar_sum s ha) (half_pos hδ) hb' (ha' p hp')
    · simp [w', hp']
      exact LipschitzWith.of_dist_le_mul (by intros; simp; positivity)
  · intro p x
    by_cases hp' : p ∈ s
    · rw [he p hp']; exact hw p x
    · simp [w', hp']
  · intro p hp'
    have hh := hs' (hsfin.mem_toFinset.mp hp')
    simpa [B] using hh
  · intro p hp' x hd
    rw [he p hp']
    simp [w, a, max_eq_right (sub_nonpos.mpr hd.le)]
  · intro x
    have h : F x - ∑ p ∈ s, w' p x • p = ∑ p ∈ s, w' p x • (F x - p) := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
    rw [h]
    apply (norm_sum_le _ _).trans
    rw [← one_mul δ, ← hs x, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp'
    rw [he p hp', norm_smul_of_nonneg (hw p x)]
    by_cases hdist : ‖F x - p‖ ≤ δ
    · exact mul_le_mul_of_nonneg_left hdist (hw p x)
    · simp [w, a, max_eq_right (sub_nonpos.mpr (le_of_not_ge hdist))]

private theorem point_lip (i : Fin 2) : LipschitzWith 1 (fun x : Plane => x i) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using PiLp.dist_apply_le x y i

/-- The divergence theorem as an inequality for arbitrary bounded open
sets of finite Hausdorff boundary length. -/
private theorem divergence_weight {E : Set Plane} (hE : IsOpen E) (hC : IsCompact (closure E))
    (hl : μH[1] (frontier E) < ∞) {F : Plane → Plane} {K : NNReal}
    (hF : LipschitzWith K F) (hb : ∀ x, ‖F x‖ ≤ 1) :
    (∫ x in E, divergence F x) ≤ ∫ x in frontier E, ‖F x‖ ∂μH[1] := by
  have : IsFiniteMeasure ((μH[1]).restrict (frontier E)) := ⟨by simpa using hl⟩
  have hc : IsCompact (frontier E) :=
    hC.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hi (p : Plane → ℝ) (hp : Continuous p) : IntegrableOn p (frontier E) μH[1] := by
    have h := hp.continuousOn.integrableOn_compact
      (μ := (μH[1]).restrict (frontier E)) hc
    simpa [IntegrableOn, Measure.restrict_restrict isClosed_frontier.measurableSet] using h
  let C := (μH[1] (frontier E)).toReal
  let J := ∫ x in frontier E, ‖F x‖ ∂μH[1]
  have hlim : Tendsto (fun δ : ℝ => J + C * (δ + δ + δ)) (𝓝[>] 0) (𝓝 J) := by
    have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((h.add h).add h).const_mul C).const_add J
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨s,w,L,hw,hp,hs,hsum,hzero,he⟩ := approximate hF hb hδ
  let v := fun p : Plane => if p = 0 then e 0 else ‖p‖⁻¹ • p
  have hv (p : Plane) : ‖v p‖ = 1 := by
    by_cases h : p = 0
    · simp [v, h, e_norm]
    · simp [v, h, norm_smul, norm_ne_zero_iff.mpr h]
  let b := fun p x => ‖p‖ * w p x
  have hbp (p x : Plane) : 0 ≤ b p x := mul_nonneg (norm_nonneg _) (hp _ _)
  have hbl (p : Plane) : LipschitzWith (‖‖p‖‖₊ * L) (b p) :=
    (lipschitzWith_smul (‖p‖ : ℝ)).comp (hw p)
  let G := fun x => ∑ p ∈ s, w p x • p
  have hg : G = fun x => ∑ p ∈ s, b p x • v p := by
    ext x
    apply congrArg (fun z : Plane => z _)
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : p = 0
    · simp [h, b]
    · simp only [b, v, ite_eq_right h, mul_comm ‖p‖, mul_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
  have hG : LipschitzWith (∑ i ∈ s, L * ‖i‖₊) G := lip_sum s (fun p => lip_scale (hw p) p)
  let R := F - G
  have hR := hF.sub hG
  let r := fun i x => (R x) i
  have hr (i : Fin 2) : LipschitzWith (1 * (K + ∑ i ∈ s, L * ‖i‖₊)) (r i) :=
    (point_lip i).comp hR
  have hdecomp : F = G + ((fun x => r 0 x • e 0) + fun x => r 1 x • e 1) := by
    ext x i
    rw [Pi.add_apply, Pi.add_apply, ← show (R x) = r 0 x • e 0 + r 1 x • e 1 from
      (e_decomp (R x)).symm]
    simp [R]
  have hcost : (∫ x in E, divergence G x) ≤ ∫ x in frontier E, ∑ p ∈ s, b p x ∂μH[1] := by
    rw [hg]
    exact flux_sum hE hC hl s hv hbl hbp
  have hrem (i : Fin 2) : (∫ x in E, divergence (fun z => r i z • e i) x) ≤
      ∫ x in frontier E, |r i x| ∂μH[1] := flux_component hE hC hl (hr i) i
  have h₁ := lip_scale (hr 0) (e 0)
  have h₂ := lip_scale (hr 1) (e 1)
  rw [hdecomp]
  apply le_trans (flux_add hC hG (h₁.add h₂)).le
  apply le_trans (add_le_add_right (flux_add hC h₁ h₂).le _)
  apply le_trans (add_le_add hcost (add_le_add (hrem 0) (hrem 1)))
  have hi₁ := hi (fun x => |r 0 x|) (hr 0).continuous.abs
  have hi₂ := hi (fun x => |r 1 x|) (hr 1).continuous.abs
  have hi₃ := integrable_finsetSum s (fun p _ => hi (b p) (hbl p).continuous)
  rw [← integral_add hi₁ hi₂]
  apply le_trans (integral_add hi₃ (hi₁.add hi₂)).ge
  change _ ≤ J + C * (δ + δ + δ)
  have hi₄ := hi (fun x => ‖F x‖) hF.continuous.norm
  rw [show C * (δ + δ + δ) = ∫ _ in frontier E, δ + δ + δ ∂μH[1] by
    rw [setIntegral_const, smul_eq_mul]; rfl]
  apply le_trans _ (integral_add hi₄ (integrable_const _)).le
  apply integral_mono (hi₃.add (hi₁.add hi₂)) (hi₄.add (integrable_const _))
  intro x
  have hsum' : ∑ p ∈ s, b p x ≤ ‖F x‖ + δ := by
    rw [← one_mul (‖F x‖ + δ), ← hsum x, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp'
    unfold b
    rw [mul_comm ‖p‖]
    by_cases he' : ‖p‖ ≤ ‖F x‖ + δ
    · exact mul_le_mul_of_nonneg_left he' (hp p x)
    · have hd : ‖F x - p‖ > δ := by
        have h := norm_sub_norm_le p (F x)
        rw [norm_sub_rev] at h
        linarith
      rw [hzero p hp' x hd, zero_mul, zero_mul]
  have hrem' (i : Fin 2) : |r i x| ≤ δ := by
    have h := PiLp.dist_apply_le (R x) 0 i
    rw [PiLp.zero_apply, dist_zero_right, dist_zero_right, Real.norm_eq_abs] at h
    exact h.trans (he x)
  change (∑ p ∈ s, b p x) + (|r 0 x| + |r 1 x|) ≤ ‖F x‖ + (δ + δ + δ)
  linarith [hrem' 0, hrem' 1]

theorem divergence_bound {E : Set Plane} (hE : IsOpen E) (hC : IsCompact (closure E))
    (hl : μH[1] (frontier E) < ∞) {F : Plane → Plane} {K : NNReal}
    (hF : LipschitzWith K F) (hb : ∀ x, ‖F x‖ ≤ 1) :
    (∫ x in E, divergence F x) ≤ (μH[1] (frontier E)).toReal := by
  have : IsFiniteMeasure ((μH[1]).restrict (frontier E)) := ⟨by simpa using hl⟩
  have hc : IsCompact (frontier E) :=
    hC.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hi := hF.continuous.norm.continuousOn.integrableOn_compact
    (μ := (μH[1]).restrict (frontier E)) hc
  have hi' : IntegrableOn (fun x => ‖F x‖) (frontier E) μH[1] := by
    simpa [IntegrableOn, Measure.restrict_restrict isClosed_frontier.measurableSet] using hi
  apply (divergence_weight hE hC hl hF hb).trans
  apply (integral_mono hi' (integrable_const (1:ℝ)) hb).trans
  rw [setIntegral_const, smul_eq_mul, mul_one]
  rfl

private theorem plane_integral {f : Plane → ℝ} (hf : Integrable f volume) :
    ∫ y, (∫ x, f (point x y)) = (∫ z, f z) := by
  let E : ℝ × ℝ ≃ᵐ Plane := MeasurableEquiv.finTwoArrow.symm.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have h₁ : Integrable (f ∘ E) (volume.prod volume) :=
    (point_volume.integrable_comp_emb E.measurableEmbedding).mpr hf
  exact (integral_prod_symm (f ∘ E) h₁).symm.trans (point_volume.integral_comp E.measurableEmbedding f)

private theorem norm_point (a b : ℝ) : ‖point a b‖ = Real.sqrt (a^2 + b^2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [point, Real.norm_eq_abs, sq_abs]

private theorem dist_point (a b c d : ℝ) :
    dist (point a b) (point c d) = Real.sqrt ((a-c)^2 + (b-d)^2) := by
  rw [dist_eq_norm, show point a b - point c d = point (a-c) (b-d) from by
    ext i; fin_cases i <;> rfl, norm_point]

private theorem point_eq (z : Plane) : point (z 0) (z 1) = z := by
  ext i; fin_cases i <;> rfl

private theorem support_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, x ∉ Icc a b → f x = 0) :
    (∫ x, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  simpa using setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
    MeasurableSet.univ (subset_univ (Icc a b)) (fun x hx => hf x hx.2)

private def primitive (a : ℝ) (f : Plane → ℝ) (p : Plane) : ℝ :=
  ∫ x in a..p 0, f (point x (p 1))

private theorem primitive_lip {a b B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    {f : Plane → ℝ} (hf : LipschitzWith 1 f) (hb : ∀ p, |f p| ≤ B)
    (hz : ∀ p, p 0 ∉ Ioo a b → f p = 0) :
    LipschitzWith (B + (b - a)).toNNReal (primitive a f) := by
  have hc (y : ℝ) : Continuous (fun x => f (point x y)) :=
    hf.continuous.comp (show Continuous (fun x => point x y) by unfold point; fun_prop)
  have h₁ (x x' y : ℝ) :
      |primitive a f (point x y) - primitive a f (point x' y)| ≤ B * |x - x'| := by
    change |(∫ t in a..x, f (point t y)) - ∫ t in a..x', f (point t y)| ≤ _
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hc y).intervalIntegrable a x') ((hc y).intervalIntegrable x' x)
    rw [← he, add_sub_cancel_left]
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x') (b := x) (f := fun t => f (point t y))
      (fun t _ => by rw [Real.norm_eq_abs]; exact hb _)
  have h₂ (x y y' : ℝ) :
      |primitive a f (point x y) - primitive a f (point x y')| ≤ (b-a) * |y - y'| := by
    change |(∫ t in a..x, f (point t y)) - ∫ t in a..x, f (point t y')| ≤ _
    rw [← intervalIntegral.integral_sub ((hc y).intervalIntegrable _ _)
      ((hc y').intervalIntegrable _ _)]
    have he : (∫ t in a..x, f (point t y) - f (point t y')) =
        ∫ t in a..(max a (min x b)), f (point t y) - f (point t y') := by
      let g := fun t => f (point t y) - f (point t y')
      have hg : ∀ a b, IntervalIntegrable g volume a b := ((hc y).sub (hc y')).intervalIntegrable
      rcases le_total x a with h | h
      · rw [max_eq_left ((min_le_left x b).trans h), intervalIntegral.integral_same]
        rw [← intervalIntegral.integral_zero (a := a) (b := x)]
        apply intervalIntegral.integral_congr
        rw [uIcc_of_ge h]
        intro t ht
        exact sub_eq_zero.mpr ((hz _ (fun h' => ht.2.not_gt h'.1)).trans
          (hz _ (fun h' => ht.2.not_gt h'.1)).symm)
      · rw [max_eq_right (le_min h hab)]
        rcases le_total x b with h' | h'
        · rw [min_eq_left h']
        · rw [min_eq_right h', ← intervalIntegral.integral_add_adjacent_intervals
            (hg a b) (hg b x)]
          have hz' : ∫ t in b..x, f (point t y) - f (point t y') = 0 := by
            rw [← intervalIntegral.integral_zero (a := b) (b := x)]
            apply intervalIntegral.integral_congr
            rw [uIcc_of_le h']
            intro t ht
            exact sub_eq_zero.mpr ((hz _ (fun h'' => ht.1.not_gt h''.2)).trans
              (hz _ (fun h'' => ht.1.not_gt h''.2)).symm)
          rw [hz', add_zero]
    rw [he]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := max a (min x b)) (f := fun t => f (point t y) - f (point t y'))
      (C := |y-y'|) (fun t _ => by
        rw [← dist_eq_norm]
        simpa [dist_point, Real.sqrt_sq_eq_abs] using hf.dist_le_mul (point t y) (point t y'))
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ max a (min x b) - a from
      sub_nonneg.mpr (le_max_left _ _)), mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (max_le hab (min_le_right _ _)) _) (abs_nonneg _))
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq, Real.coe_toNNReal _ (by linarith), add_mul]
  apply (abs_sub_le _ (primitive a f (point (q 0) (p 1))) _).trans
  have h₀ : |p 0 - q 0| ≤ dist p q := by simpa [Real.dist_eq] using PiLp.dist_apply_le p q 0
  have h₃ : |p 1 - q 1| ≤ dist p q := by simpa [Real.dist_eq] using PiLp.dist_apply_le p q 1
  apply add_le_add
  · simpa [point_eq] using (h₁ (p 0) (q 0) (p 1)).trans (mul_le_mul_of_nonneg_left h₀ hB)
  · simpa [point_eq] using (h₂ (q 0) (p 1) (q 1)).trans
      (mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hab))

private theorem primitive_bounds {a b : ℝ} (_hab : a ≤ b)
    {f : Plane → ℝ} (hf : Continuous f) (hp : ∀ p, 0 ≤ f p)
    (hz : ∀ p, p 0 ∉ Ioo a b → f p = 0) (p : Plane) :
    0 ≤ primitive a f p ∧ primitive a f p ≤ primitive a f (point b (p 1)) := by
  let g := fun t => f (point t (p 1))
  have hc : Continuous g := hf.comp (by unfold point; fun_prop)
  have hmono : Monotone (fun t => ∫ x in a..t, g x) := by
    intro x y hxy
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable a x) (hc.intervalIntegrable x y)
    dsimp only
    rw [← h]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy (fun _ _ => hp _))
  change 0 ≤ (∫ x in a..p 0, g x) ∧ (∫ x in a..p 0, g x) ≤ (∫ x in a..b, g x)
  have hzero (x y : ℝ) (hxy : x ≤ y) (hn : ∀ t ∈ Icc x y, t ∉ Ioo a b) :
      (∫ t in x..y, g t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := x) (b := y)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hxy]
    exact fun t ht => hz _ (hn t ht)
  constructor
  · rcases le_total a (p 0) with h|h
    · exact intervalIntegral.integral_nonneg h (fun _ _ => hp _)
    · rw [intervalIntegral.integral_symm, hzero _ _ h (fun _ ht hn => ht.2.not_gt hn.1)]
      simp
  · rcases le_total (p 0) b with h|h
    · exact hmono h
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable a b) (hc.intervalIntegrable b (p 0)),
        hzero _ _ h (fun _ ht hn => ht.1.not_gt hn.2), add_zero]

private theorem primitive_deriv {a : ℝ} {f : Plane → ℝ} (hf : Continuous f) (p : Plane) :
    HasDerivAt (fun t : ℝ => primitive a f (p + t • e 0)) (f p) 0 := by
  have hc : Continuous (fun t => f (point t (p 1))) :=
    hf.comp (show Continuous (fun t => point t (p 1)) by unfold point; fun_prop)
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a (p 0))
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h' := h.comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add (p 0)) (by simp)
  simpa [primitive, e, EuclideanSpace.single, point_eq, Function.comp_def] using h'

private theorem lip_mul {X : Type*} [PseudoMetricSpace X] {f g : X → ℝ} {K L : NNReal}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (hf' : ∀ x, |f x| ≤ 1) (hg' : ∀ x, |g x| ≤ 1) :
    LipschitzWith (K + L) (fun x => f x * g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_add, add_mul]
  have h := abs_sub (f x * g x - f y * g x) (f y * g y - f y * g x)
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul,
    show (f x - f y) * g x - f y * (g y - g x) = f x * g x - f y * g y by ring] at h
  have h₁ := hf.dist_le_mul x y
  have h₂ := hg.dist_le_mul y x
  rw [Real.dist_eq] at h₁
  rw [Real.dist_eq, dist_comm] at h₂
  apply h.trans
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hg' x) |>.trans h₁)
    (mul_le_of_le_one_left (abs_nonneg _) (hf' y) |>.trans h₂)

private theorem lip_sqrt {g : ℝ → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    {k : ℝ} (hk : 0 < k) (hk' : k < 1) (hb : ∀ y, |g y| ≤ 1) :
    ∃ L, LipschitzWith L (fun y => Real.sqrt (1 - (k * g y)^2)) := by
  let r := Real.sqrt (1 - k^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hp (y : ℝ) : r ≤ Real.sqrt (1 - (k * g y)^2) := by
    apply Real.sqrt_le_sqrt
    have h := hb y
    nlinarith [mul_le_mul_of_nonneg_left (show (g y)^2 ≤ 1 by
      nlinarith [(abs_le.mp h).1, (abs_le.mp h).2]) (sq_nonneg k)]
  have h : LipschitzWith (K + K) (fun y => g y ^ 2) := by
    simpa [sq] using lip_mul hg hg hb hb
  have he : LipschitzWith (‖k^2‖₊ * (K + K)) (fun y => 1 - (k * g y)^2) := by
    simpa only [mul_pow, zero_add, Function.comp_def, Pi.sub_apply, smul_eq_mul] using (LipschitzWith.const 1).sub
      ((lipschitzWith_smul (k^2)).comp h)
  refine ⟨(‖k^2‖₊ * (K + K)) / r.toNNReal, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  let a := Real.sqrt (1 - (k * g x)^2)
  let b := Real.sqrt (1 - (k * g y)^2)
  have ha : 0 < a := hr.trans_le (hp x)
  have hb' : 0 < b := hr.trans_le (hp y)
  have h₁ : a^2 = 1 - (k * g x)^2 := Real.sq_sqrt (Real.sqrt_pos.mp ha).le
  have h₂ : b^2 = 1 - (k * g y)^2 := Real.sq_sqrt (Real.sqrt_pos.mp hb').le
  have hd := he.dist_le_mul x y
  rw [Real.dist_eq, ← h₁, ← h₂, sq_sub_sq, abs_mul, abs_of_pos (add_pos ha hb')] at hd
  rw [Real.dist_eq, NNReal.coe_div, Real.coe_toNNReal _ hr.le, div_mul_eq_mul_div,
    le_div_iff₀ hr]
  rw [mul_comm] at hd
  exact (mul_le_mul_of_nonneg_left ((hp x).trans (le_add_of_nonneg_right hb'.le))
    (abs_nonneg _)).trans hd

private theorem profile {Y : Set ℝ} (ho : IsOpen Y) (hne : Y.Nonempty)
    {a b : ℝ} (hab : a < b) (hY : Y ⊆ Ioo a b) :
    ∃ (H : ℝ) (g : ℝ → ℝ) (K : NNReal), 0 < H ∧ LipschitzWith K g ∧
      (∀ y, |g y| ≤ 1) ∧ (∀ y ∈ Y, HasDerivAt g H⁻¹ y) ∧
      (∫ y in Y, Real.sqrt (1 - (g y)^2)) = Real.pi * H / 2 := by
  let H := volume.real Y / 2
  have hfin : volume Y < ∞ := (measure_mono hY).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hH : 0 < H := half_pos (ENNReal.toReal_pos (ho.measure_pos volume hne).ne' hfin.ne)
  let f := Y.indicator (fun _ => (1:ℝ))
  have hf : Integrable f volume :=
    (integrableOn_const hfin.ne).integrable_indicator ho.measurableSet
  have hf' (t : ℝ) : 0 ≤ f t ∧ f t ≤ 1 := by
    by_cases h : t ∈ Y
    · simp [f, h]
    · simp [f, h]
  let p := fun y => ∫ t in a..y, f t
  have he : p b = 2 * H := by
    have hz : ∀ t, t ∉ Icc a b → f t = 0 := fun t ht =>
      indicator_of_notMem (fun h => ht (Ioo_subset_Icc_self (hY h))) _
    unfold p
    rw [← support_zero hab.le hz, integral_indicator_const _ ho.measurableSet]
    simp [H]
    ring
  have hm : Monotone p := by
    intro x y hxy
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (a := a) (b := x)) (hf.intervalIntegrable (a := x) (b := y))
    unfold p
    rw [← h]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy fun t _ => (hf' t).1)
  have hbp (y : ℝ) : 0 ≤ p y ∧ p y ≤ 2 * H := by
    have hz (x z : ℝ) (hxz : x ≤ z) (hn : ∀ t ∈ Icc x z, t ∉ Y) :
        (∫ t in x..z, f t) = 0 := by
      rw [← intervalIntegral.integral_zero (a := x) (b := z)]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hxz]
      exact fun t ht => indicator_of_notMem (hn t ht) _
    constructor
    · rcases le_total a y with h | h
      · exact intervalIntegral.integral_nonneg h (fun t _ => (hf' t).1)
      · unfold p
        rw [intervalIntegral.integral_symm, hz y a h (fun t ht hn => ht.2.not_gt (hY hn).1), neg_zero]
    · rw [← he]
      rcases le_total y b with h|h
      · exact hm h
      · unfold p
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable (a := a) (b := b)) (hf.intervalIntegrable (a := b) (b := y)),
          hz b y h (fun t ht hn => ht.1.not_gt (hY hn).2), add_zero]
  have hl : LipschitzWith 1 p := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    unfold p
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (a := a) (b := y)) (hf.intervalIntegrable (a := y) (b := x)), add_sub_cancel_left]
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := y) (b := x) (f := f) (C := 1)
      (fun t _ => by rw [Real.norm_of_nonneg (hf' t).1]; exact (hf' t).2)
  let g := fun y => H⁻¹ * p y - 1
  have hg : LipschitzWith (‖H⁻¹‖₊ * 1 + 0) g :=
    ((lipschitzWith_smul H⁻¹).comp hl).sub (LipschitzWith.const 1)
  have hb (y : ℝ) : |g y| ≤ 1 := by
    rw [abs_le]
    unfold g
    rw [inv_mul_eq_div]
    constructor
    · linarith [div_nonneg (hbp y).1 hH.le]
    · linarith [(div_le_iff₀ hH).mpr (hbp y).2]
  have hd : ∀ y ∈ Y, HasDerivAt g H⁻¹ y := by
    intro y hy
    have heq : f =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [ho.mem_nhds hy] with t ht
      exact indicator_of_mem ht _
    have hc : ContinuousAt f y := continuousAt_const.congr heq.symm
    have h := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (a := a) (b := y))
      (stronglyMeasurable_const.indicator ho.measurableSet).stronglyMeasurableAtFilter hc
    simpa [g, p, f, hy] using (h.const_mul H⁻¹).sub_const 1
  refine ⟨H, g, _, hH, hg, hb, hd, ?_⟩
  let w := fun y => Real.sqrt (1 - (g y)^2)
  have hw : Continuous w := by unfold w; have hc := hg.continuous; fun_prop
  have hA : AbsolutelyContinuousOnInterval (F ∘ g) a b :=
    (Fp_lipschitz 1).comp_absolutelyContinuousOnInterval hg.lipschitzOnWith.absolutelyContinuousOnInterval
  have hderiv : (∫ y in a..b, deriv (F ∘ g) y) =
      ∫ y in a..b, Y.indicator (fun y => H⁻¹ * w y) y := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hf.intervalIntegrable (a := a) (b := b)).ae_hasDerivAt_integral] with y hy ht
    have h := (hy (uIoc_subset_uIcc ht) a left_mem_uIcc).const_mul H⁻¹ |>.sub_const 1
    have h' := (F_deriv (g y)).comp y h
    rw [h'.deriv]
    by_cases hmem : y ∈ Y
    · simp [f, hmem, w, g, p, mul_comm]
    · simp [f, hmem]
  have hval : F (g b) - F (g a) = Real.pi / 2 := by
    have ha : g a = -1 := by simp [g, p]
    have hb' : g b = 1 := by unfold g; rw [he]; field_simp; ring
    have h₁ : F 1 = Real.pi / 4 := by
      rw [F_eq zero_le_one le_rfl, Real.arcsin_one]
      norm_num
      ring
    have h₂ : F (-1) = -F 1 := by
      unfold F Fp
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1)
        (fun u => Real.sqrt (1 - 1^2 * u^2))
      simp only [neg_sq, neg_zero, intervalIntegral.integral_symm 0 (-1)] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    rw [ha, hb', h₂, h₁]
    ring
  rw [hA.integral_deriv_eq_sub, Function.comp_apply, Function.comp_apply, hval,
    intervalIntegral.integral_of_le hab.le, setIntegral_indicator ho.measurableSet,
    inter_eq_self_of_subset_right (hY.trans Ioo_subset_Ioc_self), integral_const_mul] at hderiv
  change (∫ y in Y, w y) = _
  field_simp at hderiv
  linarith

private def Bound (E : Set Plane) (P : ℝ) :=
  ∀ {F : Plane → Plane} {K : NNReal}, LipschitzWith K F → (∀ x, ‖F x‖ ≤ 1) →
    (∫ x in E, divergence F x) ≤ P

private theorem flux_coords {E : Set Plane} (hE : IsOpen E) (_hC : IsCompact (closure E))
    {P : ℝ} (hl : Bound E P) {f g : Plane → ℝ} {K L : NNReal}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (hb : ∀ p, (f p)^2 + (g p)^2 ≤ 1)
    {d : Plane → ℝ} {c : ℝ}
    (hd : ∀ p ∈ E, HasDerivAt (fun t : ℝ => f (p + t • e 0)) (d p) 0)
    (hc : ∀ p ∈ E, HasDerivAt (fun t : ℝ => g (p + t • e 1)) c 0) :
    (∫ p in E, d p + c) ≤ P := by
  let F := (fun p => f p • e 0) + (fun p => g p • e 1)
  have hF := (lip_scale hf (e 0)).add (lip_scale hg (e 1))
  have hnorm : ∀ p, ‖F p‖ ≤ 1 := by
    intro p
    have he : F p = point (f p) (g p) := by
      ext i; fin_cases i <;> simp [F, e, point, EuclideanSpace.single]
    rw [he, norm_point, Real.sqrt_le_iff]
    exact ⟨zero_le_one, by simpa using hb p⟩
  apply le_trans _ (hl hF hnorm)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hE.measurableSet,
    (hf.ae_differentiableAt (μ := volume)).filter_mono (ae_mono Measure.restrict_le_self),
    (hg.ae_differentiableAt (μ := volume)).filter_mono (ae_mono Measure.restrict_le_self)]
    with p hp h₁ h₂
  have he {φ : Plane → ℝ} (hφ : DifferentiableAt ℝ φ p) (v : Plane) :
      HasDerivAt (fun t : ℝ => φ (p + t • v)) (fderiv ℝ φ p v) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    simp only [zero_add, one_smul] at h
    have h' : HasFDerivAt φ (fderiv ℝ φ p) (p + (0:ℝ) • v) := by simpa using hφ.hasFDerivAt
    exact h'.comp_hasDerivAt 0 h
  change _ = divergence F p
  rw [show F = _ from rfl, divergence_add (h₁.smul_const _) (h₂.smul_const _),
    divergence_smul h₁, divergence_smul h₂,
    (he h₁ (e 0)).unique (hd p hp), (he h₂ (e 1)).unique (hc p hp)]

private theorem horizontal_rate {E : Set Plane} (hE : IsOpen E) (hC : IsCompact (closure E))
    {P : ℝ} (hl : Bound E P) {a b : ℝ} (hab : a < b)
    {d : Plane → ℝ} (hd : LipschitzWith 1 d) (hp : ∀ p, 0 ≤ d p)
    (hd' : ∀ p, p ∉ E → d p = 0) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ p, |d p| ≤ B)
    (hsub : ∀ p ∈ E, p 0 ∈ Ioo a b)
    {g : ℝ → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    (hg' : ∀ y, |g y| ≤ 1) {c : ℝ} (hc : ∀ p ∈ E, HasDerivAt g c (p 1))
    {k : ℝ} (hk : 0 < k) (hk' : k < 1) {δ : ℝ} (hδ : 0 < δ) :
    let m := fun y => ∫ t in a..b, d (point t y)
    let w := fun y => Real.sqrt (1 - (k * g y)^2)
    (∫ p in E, 2 * w (p 1) * d p / (m (p 1) + δ) + k * c) ≤
      P := by
  intro m w
  have hz : ∀ p, p 0 ∉ Ioo a b → d p = 0 := fun p h => hd' p (fun h' => h (hsub p h'))
  have hP := primitive_lip hab.le hB hd hb hz
  let Q := primitive a d
  let M := fun p : Plane => m (p 1)
  have hM : LipschitzWith (B + (b-a)).toNNReal M := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hP.dist_le_mul (point b (x 1)) (point b (y 1))
    rw [dist_point, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, Real.sqrt_sq_eq_abs] at h
    apply h.trans
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using PiLp.dist_apply_le x y 1)
      (by positivity)
  have hPM (p : Plane) : 0 ≤ Q p ∧ Q p ≤ M p := primitive_bounds hab.le hd.continuous hp hz p
  let z := fun p => (2 * Q p - M p) / (M p + δ)
  have hnum : ∀ p, |2 * Q p - M p| ≤ M p + δ := by
    intro p
    rw [abs_le]
    constructor <;> linarith [(hPM p).1, (hPM p).2]
  have hden (p : Plane) : δ ≤ M p + δ := le_add_of_nonneg_left ((hPM p).1.trans (hPM p).2)
  have hlz := lip_ratio (((lipschitzWith_smul (2:ℝ)).comp hP).sub hM)
    (hM.add (LipschitzWith.const δ)) hδ hden hnum
  have hbz (p : Plane) : |z p| ≤ 1 := by
    rw [show z p = _ from rfl, abs_div, abs_of_pos (hδ.trans_le (hden p))]
    exact (div_le_one (hδ.trans_le (hden p))).mpr (hnum p)
  obtain ⟨L, hwl⟩ := lip_sqrt hg hk hk' hg'
  have hw (y : ℝ) : |w y| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    exact ⟨zero_le_one, by nlinarith [sq_nonneg (k * g y)]⟩
  let f := fun p : Plane => w (p 1) * z p
  let v := fun p : Plane => k * g (p 1)
  have hf : LipschitzWith _ f := lip_mul (hwl.comp (point_lip 1)) hlz (fun p => hw (p 1)) hbz
  have hv : LipschitzWith _ v := (lipschitzWith_smul k).comp (hg.comp (point_lip 1))
  apply flux_coords hE hC hl hf hv
  · intro p
    have h₁ : (z p)^2 ≤ 1 := by nlinarith [(abs_le.mp (hbz p)).1, (abs_le.mp (hbz p)).2]
    have h₂ : (k * g (p 1))^2 ≤ 1 := by
      have h := abs_le.mp (hg' (p 1))
      nlinarith [mul_le_mul_of_nonneg_left (show (g (p 1))^2 ≤ 1 by nlinarith [h.1,h.2])
        (sq_nonneg k)]
    change (w (p 1) * z p)^2 + (k * g (p 1))^2 ≤ 1
    rw [mul_pow, show (w (p 1))^2 = 1 - (k * g (p 1))^2 from Real.sq_sqrt (sub_nonneg.mpr h₂)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h₂)]
  · intro p _
    have h := (((primitive_deriv (a := a) hd.continuous p).const_mul 2).sub_const (M p)).div_const
      (M p + δ) |>.const_mul (w (p 1))
    simpa [f, z, M, Q, e, EuclideanSpace.single, ← mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using h
  · intro p hp'
    have h := (hc p hp').comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add (p 1)) (by simp)
    simpa [v, e, EuclideanSpace.single, Function.comp_def] using h.const_mul k

private theorem primitive_positive {a b : ℝ} (hab : a < b) {d : Plane → ℝ}
    (hd : Continuous d) (hp : ∀ p, 0 ≤ d p) {x y : ℝ}
    (hx : x ∈ Ioo a b) (hpos : 0 < d (point x y)) :
    0 < ∫ t in a..b, d (point t y) := by
  have hc : Continuous (fun t => d (point t y)) :=
    hd.comp (show Continuous (fun t => point t y) by unfold point; fun_prop)
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ => hp _)
    (hc.continuousOn.integrableOn_compact isCompact_Icc)).mpr (by
    have ho : IsOpen (Ioo a b ∩ {t | 0 < d (point t y)}) :=
      isOpen_Ioo.inter (isOpen_lt continuous_const hc)
    have hn := ho.measure_pos volume ⟨x, hx, hpos⟩
    apply hn.trans_le
    exact measure_mono (fun t ht => ⟨ne_of_gt (show 0 < d (point t y) from ht.2), Ioo_subset_Icc_self ht.1⟩))

private theorem horizontal_integral {E : Set Plane} (hE : IsOpen E)
    (hC : IsCompact (closure E)) {a b : ℝ} (hab : a < b)
    {d : Plane → ℝ} (hd : Continuous d) (_hp : ∀ p, 0 ≤ d p)
    (hd' : ∀ p, p ∉ E → d p = 0) (hsub : ∀ p ∈ E, p 0 ∈ Ioo a b)
    {w : ℝ → ℝ} (hw : Continuous w) {δ : ℝ} (hδ : 0 < δ)
    {m : ℝ → ℝ} (hm : Continuous m) (hm' : ∀ y, m y = ∫ t in a..b, d (point t y))
    (hm₀ : ∀ y, 0 ≤ m y) :
    (∫ p in E, 2 * w (p 1) * d p / (m (p 1) + δ)) =
      ∫ y in (fun p : Plane => p 1) '' E, 2 * w y * (m y / (m y + δ)) := by
  let f := fun p : Plane => 2 * w (p 1) * d p / (m (p 1) + δ)
  have hc : Continuous f := by
    unfold f
    have hc := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
    exact ((continuous_const.mul (hw.comp hc)).mul hd).div
      ((hm.comp hc).add continuous_const) (fun x => (add_pos_of_nonneg_of_pos (hm₀ _) hδ).ne')
  have hi : IntegrableOn f E volume :=
    (hc.continuousOn.integrableOn_compact hC).mono_set subset_closure
  have h := plane_integral (hi.integrable_indicator hE.measurableSet)
  rw [integral_indicator hE.measurableSet] at h
  rw [← h]
  let Y := (fun p : Plane => p 1) '' E
  have ho : IsOpen Y := PiLp.isOpenMap_apply 2 _ 1 E hE
  rw [← integral_indicator ho.measurableSet]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy : y ∈ Y
  · rw [indicator_of_mem hy]
    have he : (fun x => E.indicator f (point x y)) =
        fun x => 2 * w y * d (point x y) / (m y + δ) := by
      ext x
      by_cases hx : point x y ∈ E
      · rw [indicator_of_mem hx]; rfl
      · rw [indicator_of_notMem hx, hd' _ hx, mul_zero, zero_div]
    dsimp only
    rw [he, integral_div, integral_const_mul,
      support_zero hab.le (fun x hx => hd' _ (fun h' =>
        hx (Ioo_subset_Icc_self (hsub (point x y) h')))), ← hm', mul_div_assoc]
  · rw [indicator_of_notMem hy]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun x =>
      indicator_of_notMem (fun h => hy ⟨point x y,h,rfl⟩) _)

private theorem limit_horizontal {Y : Set ℝ} (ho : IsOpen Y) (hfin : volume Y < ∞)
    {m w : ℝ → ℝ} (hm : Continuous m) (hm' : ∀ y ∈ Y, 0 < m y)
    (hw : Continuous w) (hw' : ∀ y, |w y| ≤ 1) :
    Tendsto (fun δ : ℝ => ∫ y in Y, 2 * w y * (m y / (m y + δ))) (𝓝[>] 0)
      (𝓝 (∫ y in Y, 2 * w y)) := by
  have : IsFiniteMeasure (volume.restrict Y) := ⟨by simpa using hfin⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2:ℝ))
  · exact Eventually.of_forall fun δ =>
      ((continuous_const.mul hw).measurable.mul
        (hm.measurable.div (hm.add continuous_const).measurable)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    have hδ' : 0 < δ := hδ
    have h := hm' y hy
    have h₁ : 0 ≤ m y / (m y + δ) := div_nonneg h.le (by positivity)
    have h₂ : m y / (m y + δ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hδ'.le)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_le_mul (hw' y) h₂ h₁ zero_le_one]
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    have h : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h' := (tendsto_const_nhds (x := m y)).div (h.const_add (m y))
      (by rw [add_zero]; exact (hm' y hy).ne')
    simpa [div_self (hm' y hy).ne'] using h'.const_mul (2 * w y)

private theorem calibrated {E : Set Plane} (hE : IsOpen E) (hC : IsCompact (closure E))
    {P : ℝ} (hl : Bound E P) {a b : ℝ} (hab : a < b)
    (hsub : ∀ p ∈ E, ∀ i : Fin 2, p i ∈ Ioo a b)
    {H : ℝ} (hH : 0 < H) {g : ℝ → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    (hg' : ∀ y, |g y| ≤ 1) (hc : ∀ y ∈ (fun p : Plane => p 1) '' E, HasDerivAt g H⁻¹ y)
    (hJ : (∫ y in (fun p : Plane => p 1) '' E, Real.sqrt (1 - (g y)^2)) = Real.pi * H / 2)
    {k : ℝ} (hk : 0 < k) (hk' : k < 1) :
    k * (Real.pi * H + volume.real E / H) ≤ P := by
  let Y := (fun p : Plane => p 1) '' E
  have ho : IsOpen Y := PiLp.isOpenMap_apply 2 _ 1 E hE
  have hY : Y ⊆ Ioo a b := by rintro _ ⟨p,hp,rfl⟩; exact hsub p hp 1
  have hfin : volume Y < ∞ := (measure_mono hY).trans_lt
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  let d := fun p => infDist p Eᶜ
  have hd : LipschitzWith 1 d := lipschitz_infDist_pt _
  have hp : ∀ p, 0 ≤ d p := fun _ => infDist_nonneg
  have hd' : ∀ p, p ∉ E → d p = 0 := fun _ h => infDist_zero_of_mem h
  have hne : Eᶜ.Nonempty := ⟨point a a, fun h => (hsub (point a a) h 0).1.false⟩
  obtain ⟨x,hx,hmax⟩ := hC.exists_isMaxOn
    (show (closure E).Nonempty from by
      by_contra hn
      have h : E = ∅ := eq_empty_of_forall_notMem fun p hp' => hn ⟨p, subset_closure hp'⟩
      simp [h] at hJ
      linarith [mul_pos Real.pi_pos hH])
    hd.continuous.continuousOn
  have hb (p : Plane) : |d p| ≤ d x := by
    rw [abs_of_nonneg (hp p)]
    by_cases h : p ∈ E
    · exact hmax (subset_closure h)
    · rw [hd' p h]; exact hp _
  let m := fun y => ∫ t in a..b, d (point t y)
  let w := fun y => Real.sqrt (1 - (k * g y)^2)
  have hz : ∀ p, p 0 ∉ Ioo a b → d p = 0 := fun p h => hd' p (fun h' => h (hsub p h' 0))
  have hP := primitive_lip hab.le (hp x) hd hb hz
  have hm : Continuous m := by
    change Continuous (fun y => primitive a d (point b y))
    exact hP.continuous.comp (show Continuous (fun y => point b y) by unfold point; fun_prop)
  have hm' : ∀ y ∈ Y, 0 < m y := by
    rintro _ ⟨p,hp',rfl⟩
    apply primitive_positive hab hd.continuous hp (hsub p hp' 0)
    rw [point_eq]
    exact (hE.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hp')
  have hm₀ (y : ℝ) : 0 ≤ m y := intervalIntegral.integral_nonneg hab.le (fun _ _ => hp _)
  obtain ⟨L,hwl⟩ := lip_sqrt hg hk hk' hg'
  have hw : Continuous w := hwl.continuous
  have hw' (y : ℝ) : |w y| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    exact ⟨zero_le_one, by nlinarith [sq_nonneg (k * g y)]⟩
  have hlim := limit_horizontal ho hfin hm hm' hw hw'
  have hlim' := hlim.add_const (volume.real E * (k * H⁻¹))
  have hfinE : volume E < ∞ := (measure_mono subset_closure).trans_lt hC.measure_lt_top
  have : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hfinE⟩
  have hbound : (∫ y in Y, 2 * w y) + volume.real E * (k * H⁻¹) ≤
      P := by
    apply le_of_tendsto hlim'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : 0 < δ := hδ
    have h := horizontal_rate hE hC hl hab hd hp hd' (hp x) hb (fun p hp' => hsub p hp' 0)
      hg hg' (fun p hp' => hc _ ⟨p,hp',rfl⟩) hk hk' hδ'
    dsimp only at h
    have hi : IntegrableOn (fun p : Plane => 2 * w (p 1) * d p / (m (p 1) + δ)) E volume := by
      have ht := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
      have hf := (((continuous_const (y := (2 : ℝ))).mul (hw.comp ht)).mul hd.continuous).div
        ((hm.comp ht).add (continuous_const (y := δ))) (fun p => (add_pos_of_nonneg_of_pos (hm₀ (p 1)) hδ').ne')
      exact (hf.continuousOn.integrableOn_compact hC).mono_set subset_closure
    rw [integral_add hi (integrable_const _), setIntegral_const, smul_eq_mul,
      horizontal_integral hE hC hab hd.continuous hp hd' (fun p hp' => hsub p hp' 0)
        hw hδ' hm (fun _ => rfl) hm₀] at h
    exact h
  have hi : IntegrableOn (fun y => Real.sqrt (1 - (g y)^2)) Y volume := by
    have ht : Continuous (fun y => Real.sqrt (1 - (g y)^2)) := by
      have h := hg.continuous
      fun_prop
    exact (ht.continuousOn.integrableOn_compact isCompact_Icc).mono_set (hY.trans Ioo_subset_Icc_self)
  have hi' : IntegrableOn w Y volume :=
    (hw.continuousOn.integrableOn_compact isCompact_Icc).mono_set (hY.trans Ioo_subset_Icc_self)
  have h₂ : k * (Real.pi * H / 2) ≤ ∫ y in Y, w y := by
    rw [← hJ, ← integral_const_mul]
    apply integral_mono (hi.const_mul k) hi'
    intro y
    have hp' := abs_le.mp (hg' y)
    have h₁ : 0 ≤ 1 - (g y)^2 := by nlinarith [hp'.1, hp'.2]
    have h₂ : 0 ≤ 1 - (k * g y)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left (show (g y)^2 ≤ 1 by linarith) (sq_nonneg k)]
    change k * Real.sqrt (1 - (g y)^2) ≤ Real.sqrt (1 - (k * g y)^2)
    apply (Real.le_sqrt (by positivity) h₂).mpr
    rw [mul_pow, Real.sq_sqrt h₁]
    nlinarith
  rw [integral_const_mul] at hbound
  rw [div_eq_mul_inv]
  change k * (Real.pi * H / 2) ≤ ∫ y in Y, w y at h₂
  exact le_trans (by linarith only [h₂] : k * (Real.pi * H + volume.real E * H⁻¹) ≤
    2 * (∫ y in Y, w y) + volume.real E * (k * H⁻¹)) hbound

/-- The planar isoperimetric inequality, without connectedness, smoothness,
or assumptions on the topology of the boundary. -/
private theorem bound_iso {E : Set Plane} (hE : IsOpen E)
    (hC : IsCompact (closure E)) {P : ℝ} (hl : Bound E P) :
    4 * Real.pi * (volume E).toReal ≤ (P)^2 := by
  rcases E.eq_empty_or_nonempty with he | he
  · simpa [he] using sq_nonneg P
  obtain ⟨r, hr⟩ := hC.isBounded.subset_closedBall (0 : Plane)
  let R := |r| + 1
  have hR : 0 < R := by unfold R; positivity
  have hab : -R < R := by linarith
  have hsub (p : Plane) (hp : p ∈ E) (i : Fin 2) : p i ∈ Ioo (-R) R := by
    have h := (PiLp.dist_apply_le p 0 i).trans (mem_closedBall.mp (hr (subset_closure hp)))
    have h' : |p i| ≤ r := by simpa [Real.dist_eq] using h
    exact ⟨by unfold R; linarith [(abs_le.mp h').1, le_abs_self r],
      by unfold R; linarith [(abs_le.mp h').2, le_abs_self r]⟩
  let Y := (fun p : Plane => p 1) '' E
  have ho : IsOpen Y := PiLp.isOpenMap_apply 2 _ 1 E hE
  have hy : Y ⊆ Ioo (-R) R := by rintro _ ⟨p,hp,rfl⟩; exact hsub p hp 1
  obtain ⟨H, g, K, hH, hg, hg', hc, hJ⟩ := profile ho (he.image _) hab hy
  have hbound : Real.pi * H + volume.real E / H ≤ P := by
    have h : Tendsto (fun k : ℝ => k) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    have ht := h.mul_const (Real.pi * H + volume.real E / H)
    rw [one_mul] at ht
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)) |>.filter_mono
      nhdsWithin_le_nhds] with k hk hk'
    exact calibrated hE hC hl hab hsub hH hg hg' hc hJ hk' hk
  have hm := mul_le_mul_of_nonneg_left hbound hH.le
  rw [mul_add, mul_div_cancel₀ _ hH.ne'] at hm
  change 4 * Real.pi * volume.real E ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hm Real.pi_pos.le,
    sq_nonneg (P - 2 * Real.pi * H)]

theorem planar_isoperimetric {E : Set Plane} (hE : IsOpen E)
    (hC : IsCompact (closure E)) (hl : μH[1] (frontier E) < ∞) :
    4 * Real.pi * (volume E).toReal ≤ ((μH[1] (frontier E)).toReal)^2 :=
  bound_iso hE hC (fun hF hb => divergence_bound hE hC hl hF hb)

private def curtain (i : Fin 2) (c δ : ℝ) (x : Plane) : ℝ := min (|x i - c| / δ) 1

private theorem curtain_lip (i : Fin 2) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (δ⁻¹).toNNReal (curtain i c δ) := by
  have h := ((point_lip i).sub (LipschitzWith.const c)).norm
  have he : ‖δ⁻¹‖₊ = (δ⁻¹).toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)]
    exact Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)
  change LipschitzWith _ (fun x : Plane => min (|x i - c| / δ) 1)
  simpa only [div_eq_inv_mul, Real.norm_eq_abs, zero_add, add_zero, mul_one,
    Function.comp_def, Pi.sub_apply, smul_eq_mul, he] using ((lipschitzWith_smul δ⁻¹).comp h).min_const 1

private theorem curtain_bounds (i : Fin 2) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : Plane) :
    0 ≤ curtain i c δ x ∧ curtain i c δ x ≤ 1 :=
  ⟨le_min (div_nonneg (abs_nonneg _) hδ.le) zero_le_one, min_le_right _ _⟩

private theorem curtain_eventually {i : Fin 2} {c δ : ℝ} (hδ : 0 < δ)
    {x : Plane} (hx : δ < |x i - c|) :
    curtain i c δ =ᶠ[𝓝 x] (fun _ => 1) := by
  have hc : Continuous (fun z : Plane => |z i - c|) :=
    ((point_lip i).continuous.sub continuous_const).abs
  filter_upwards [hc.continuousAt (lt_mem_nhds hx)] with p hp
  exact min_eq_right ((one_le_div hδ).mpr (le_of_lt hp))

private theorem curtain_field_lip {F : Plane → Plane} {K : NNReal} (hF : LipschitzWith K F)
    (hb : ∀ x, ‖F x‖ ≤ 1) (i : Fin 2) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith ((δ⁻¹).toNNReal + K) (fun x => curtain i c δ x • F x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, NNReal.coe_add, add_mul, show
    curtain i c δ x • F x - curtain i c δ y • F y =
      (curtain i c δ x - curtain i c δ y) • F x + curtain i c δ y • (F x - F y) by
        rw [sub_smul, smul_sub]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, ← dist_eq_norm, ← dist_eq_norm, Real.norm_of_nonneg (curtain_bounds i c hδ y).1]
  exact add_le_add ((mul_le_of_le_one_right dist_nonneg (hb x)).trans
    ((curtain_lip i c hδ).dist_le_mul x y))
    ((mul_le_of_le_one_left dist_nonneg (curtain_bounds i c hδ y).2).trans (hF.dist_le_mul x y))

private theorem curtain_tangent {F : Plane → Plane} {K : NNReal} (hF : LipschitzWith K F)
    {i : Fin 2} {c : ℝ} (ht : ∀ x, x i = c → F x i = 0) (x : Plane) :
    |F x i| ≤ (K : ℝ) * |x i - c| := by
  let y := x - (x i - c) • e i
  have he : y i = c := by simp [y, e, EuclideanSpace.single]
  have hd := (PiLp.dist_apply_le (F x) (F y) i).trans (hF.dist_le_mul x y)
  rw [Real.dist_eq, ht y he, sub_zero, dist_eq_norm, show x - y = (x i - c) • e i from
    sub_sub_cancel x _, norm_smul, e_norm, mul_one, Real.norm_eq_abs] at hd
  exact hd

private theorem curtain_derivative {i : Fin 2} {c δ : ℝ} (_hδ : 0 < δ)
    {x : Plane} (hx : DifferentiableAt ℝ (curtain i c δ) x) (j : Fin 2) (hij : i ≠ j) :
    fderiv ℝ (curtain i c δ) x (e j) = 0 := by
  have hd := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const (e j))
  simp only [zero_add, one_smul] at hd
  have h' : HasFDerivAt (curtain i c δ) (fderiv ℝ (curtain i c δ) x) (x + (0:ℝ) • e j) :=
    by simpa using hx.hasFDerivAt
  have he := h'.comp_hasDerivAt 0 hd
  have h : (curtain i c δ ∘ fun t : ℝ => x + t • e j) = fun _ => curtain i c δ x := by
    ext t
    simp [curtain, e, EuclideanSpace.single, hij]
  change HasDerivAt (curtain i c δ ∘ fun t : ℝ => x + t • e j) _ 0 at he
  rw [h] at he
  exact he.unique (hasDerivAt_const _ _)

private theorem curtain_div {F : Plane → Plane} {K : NNReal} (hF : LipschitzWith K F)
    {i : Fin 2} {c : ℝ} (ht : ∀ x, x i = c → F x i = 0) {δ : ℝ} (hδ : 0 < δ)
    {x : Plane} (hx : DifferentiableAt ℝ F x) (hx' : DifferentiableAt ℝ (curtain i c δ) x) :
    ‖divergence (fun z => curtain i c δ z • F z) x‖ ≤ 3 * (K : ℝ) := by
  let g := curtain i c δ
  have hD (j : Fin 2) : ‖fderiv ℝ F x (e j) j‖ ≤ (K : ℝ) := by
    have h := PiLp.dist_apply_le (fderiv ℝ F x (e j)) 0 j
    rw [PiLp.zero_apply, dist_zero_right, dist_zero_right] at h
    apply h.trans
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [e_norm, mul_one]
    exact norm_fderiv_le_of_lipschitz ℝ hF
  have hE (j : Fin 2) : ‖fderiv ℝ g x (e j) * F x j‖ ≤ if i = j then (K : ℝ) else 0 := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      rcases lt_or_ge δ |x i - c| with hle | hle
      · rw [show fderiv ℝ g x = 0 by
          rw [(curtain_eventually hδ hle).fderiv_eq]; simp]
        simp
      · have h' := (ContinuousLinearMap.le_opNorm (fderiv ℝ g x) (e i)).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (curtain_lip i c hδ))
            (norm_nonneg _))
        rw [e_norm, mul_one, Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)] at h'
        rw [norm_mul, Real.norm_eq_abs (F x i)]
        apply (mul_le_mul h' ((curtain_tangent hF ht x).trans
          (mul_le_mul_of_nonneg_left hle K.coe_nonneg)) (abs_nonneg _) (inv_nonneg.mpr hδ.le)).trans
        rw [mul_comm (K : ℝ), inv_mul_cancel_left₀ hδ.ne']

    · rw [ite_eq_right h, curtain_derivative hδ hx' j h, zero_mul, norm_zero]
  have hG (j : Fin 2) : ‖g x * (fderiv ℝ F x (e j)) j + fderiv ℝ g x (e j) * F x j‖ ≤
      (K : ℝ) + (if i = j then (K : ℝ) else 0) := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, Real.norm_of_nonneg (curtain_bounds i c hδ x).1]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (curtain_bounds i c hδ x).2).trans
      (hD j)) (hE j)
  unfold divergence
  rw [fderiv_fun_smul hx' hx]
  apply (norm_add_le _ _).trans
  apply (add_le_add (hG 0) (hG 1)).trans
  fin_cases i <;> simp <;> linarith

private def Control (E W : Set Plane) (P : ℝ) :=
  ∀ {F : Plane → Plane} {K : NNReal}, LipschitzWith K F → (∀ x, ‖F x‖ ≤ 1) →
    (∀ x ∈ W, F x = 0) → (∫ x in E, divergence F x) ≤ P

private theorem remove_curtain {E W : Set Plane} {P : ℝ} (hE : IsOpen E)
    (hC : IsCompact (closure E)) {i : Fin 2} {c : ℝ} (hside : ∀ x ∈ E, x i ≠ c)
    (h : Control E (W ∪ {p | p i = c}) P)
    {F : Plane → Plane} {K : NNReal} (hF : LipschitzWith K F) (hb : ∀ x, ‖F x‖ ≤ 1)
    (hw : ∀ x ∈ W, F x = 0) (ht : ∀ x, x i = c → F x i = 0) :
    (∫ x in E, divergence F x) ≤ P := by
  have : IsFiniteMeasure (volume.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hC.measure_lt_top⟩
  let G := fun δ x => curtain i c δ x • F x
  have hlim : Tendsto (fun δ => ∫ x in E, divergence (G δ) x) (𝓝[>] 0)
      (𝓝 (∫ x in E, divergence F x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 3 * (K : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (divergence_integrable (curtain_field_lip hF hb i c hδ)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      filter_upwards [(hF.ae_differentiableAt (μ := volume)).filter_mono
        (ae_mono Measure.restrict_le_self), ((curtain_lip i c hδ).ae_differentiableAt
          (μ := volume)).filter_mono (ae_mono Measure.restrict_le_self)] with x hx hx'
      exact curtain_div hF ht hδ hx hx'
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem hE.measurableSet] with x hx
      apply tendsto_const_nhds.congr'
      have hx' : 0 < |x i - c| := abs_pos.mpr (sub_ne_zero.mpr (hside x hx))
      filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hx').filter_mono
        nhdsWithin_le_nhds] with δ hδ hδ'
      have he : G δ =ᶠ[𝓝 x] F := by
        filter_upwards [curtain_eventually hδ hδ'] with z hz
        change curtain i c δ z • F z = F z
        rw [hz, one_smul]
      unfold divergence
      rw [he.fderiv_eq]
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  apply h (curtain_field_lip hF hb i c hδ)
  · intro x
    rw [norm_smul_of_nonneg (curtain_bounds i c hδ x).1]
    exact (mul_le_of_le_one_right (curtain_bounds i c hδ x).1 (hb x)).trans
      (curtain_bounds i c hδ x).2
  · intro x hx
    rcases hx with hx|hx
    · simp [hw x hx]
    · change x i = c at hx
      simp [curtain, hx]

private theorem control_of_measure {E W : Set Plane} (hE : IsOpen E)
    (hC : IsCompact (closure E)) (hl : μH[1] (frontier E) < ∞) (_hW : MeasurableSet W) :
    Control E W (μH[1] (frontier E \ W)).toReal := by
  intro F K hF hb hw
  have : IsFiniteMeasure ((μH[1]).restrict (frontier E)) := ⟨by simpa using hl⟩
  have hc : IsCompact (frontier E) :=
    hC.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hi := hF.continuous.norm.continuousOn.integrableOn_compact
    (μ := (μH[1]).restrict (frontier E)) hc
  have hi' : IntegrableOn (fun x => ‖F x‖) (frontier E) μH[1] := by
    simpa [IntegrableOn, Measure.restrict_restrict isClosed_frontier.measurableSet] using hi
  apply (divergence_weight hE hC hl hF hb).trans
  have he : (∫ x in frontier E, ‖F x‖ ∂μH[1]) =
      ∫ x in frontier E \ W, ‖F x‖ ∂μH[1] := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      isClosed_frontier.measurableSet sdiff_subset
    intro x hx
    rw [hw x (by by_contra hn; exact hx.2 ⟨hx.1, hn⟩), norm_zero]
  rw [he]
  have : IsFiniteMeasure ((μH[1]).restrict (frontier E \ W)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono sdiff_subset).trans_lt hl⟩
  apply (integral_mono (hi'.mono_set sdiff_subset) (integrable_const (1:ℝ)) hb).trans
  rw [setIntegral_const, smul_eq_mul, mul_one]
  rfl

private def flip (i : Fin 2) : Plane ≃ₗᵢ[ℝ] Plane := by
  let f := fun x : Plane => x - (2 * x i) • e i
  have h (x : Plane) : f x i = -(x i) := by simp [f, e, EuclideanSpace.single]; ring
  have hinv : Function.Involutive f := by
    intro x
    change f x - (2 * f x i) • e i = _
    rw [h]
    unfold f
    rw [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  let r : Plane ≃ₗ[ℝ] Plane :=
    { toFun := f
      invFun := f
      left_inv := hinv
      right_inv := hinv
      map_add' := by intro x y; unfold f; simp [mul_add, add_smul]; abel
      map_smul' := by intro c x; unfold f; simp [smul_sub, smul_smul]; congr 1; ring }
  refine ⟨r, ?_⟩
  intro x
  change ‖f x‖ = ‖x‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : i = j
  · rw [← he, h, norm_neg]
  · simp [f, e, EuclideanSpace.single, Ne.symm he]

private theorem flip_coord (i j : Fin 2) (x : Plane) :
    flip i x j = if i = j then -x j else x j := by
  change (x - (2 * x i) • e i) j = _
  by_cases h : i = j
  · subst j
    simp [e, EuclideanSpace.single]
    ring
  · simp [e, EuclideanSpace.single, h, Ne.symm h]

private def mirror (i : Fin 2) (c : ℝ) (x : Plane) : Plane := flip i x + (2*c) • e i

private theorem mirror_coord (i j : Fin 2) (c : ℝ) (x : Plane) :
    mirror i c x j = if i = j then 2*c - x j else x j := by
  by_cases h : i = j
  · subst j
    simp [mirror, flip_coord, e, EuclideanSpace.single]
    ring
  · simp [mirror, flip_coord, e, EuclideanSpace.single, h, Ne.symm h]

private theorem mirror_involutive (i : Fin 2) (c : ℝ) : Function.Involutive (mirror i c) := by
  intro x
  ext j
  rw [mirror_coord, mirror_coord]
  split_ifs <;> ring

private theorem mirror_lip (i : Fin 2) (c : ℝ) : LipschitzWith 1 (mirror i c) := by
  exact (show Isometry (mirror i c) from fun x y => by
    rw [edist_dist, edist_dist, mirror, mirror, dist_add_right, (flip i).isometry.dist_eq]).lipschitzWith

private theorem mirror_volume (i : Fin 2) (c : ℝ) : MeasurePreserving (mirror i c) volume volume :=
  (measurePreserving_add_right volume ((2*c) • e i)).comp (flip i).measurePreserving

private theorem mirror_embedding (i : Fin 2) (c : ℝ) : MeasurableEmbedding (mirror i c) :=
  ((flip i).toMeasurableEquiv.trans (MeasurableEquiv.addRight ((2*c) • e i))).measurableEmbedding

private theorem mirror_div (i : Fin 2) (c : ℝ) {F : Plane → Plane} {x : Plane}
    (hx : DifferentiableAt ℝ F (mirror i c x)) :
    divergence (fun y => flip i (F (mirror i c y))) x = divergence F (mirror i c x) := by
  have hd : HasFDerivAt (mirror i c) (flip i).toContinuousLinearMap x :=
    (flip i).toContinuousLinearMap.hasFDerivAt.add_const _
  have h := (flip i).toContinuousLinearMap.hasFDerivAt.comp x (hx.hasFDerivAt.comp x hd)
  have he (j : Fin 2) : flip i (e j) = if i = j then -e j else e j := by
    ext k
    rw [flip_coord]
    by_cases h' : i = j
    · subst j
      by_cases hk : i = k
      · subst k; simp
      · simp [e, EuclideanSpace.single, hk, Ne.symm hk]
    · by_cases hk : i = k
      · subst k; simp [e, EuclideanSpace.single, h']
      · simp [h', hk]
  have hcomp (j : Fin 2) : flip i (fderiv ℝ F (mirror i c x) (flip i (e j))) j =
      fderiv ℝ F (mirror i c x) (e j) j := by
    rw [flip_coord, he]
    split_ifs <;> simp
  change HasFDerivAt (fun y => flip i (F (mirror i c y))) _ x at h
  unfold divergence
  rw [h.fderiv]
  exact congrArg₂ (· + ·) (hcomp 0) (hcomp 1)

private theorem mirror_integral {E : Set Plane} (hE : IsOpen E) {F : Plane → Plane} {K : NNReal}
    (hF : LipschitzWith K F) (i : Fin 2) (c : ℝ) :
    (∫ x in mirror i c ⁻¹' E, divergence F x) =
      ∫ x in E, divergence (fun y => flip i (F (mirror i c y))) x := by
  let r := mirror i c
  have hm : MeasurableSet (r ⁻¹' E) := (hE.preimage (mirror_lip i c).continuous).measurableSet
  rw [← integral_indicator hm, ← integral_indicator hE.measurableSet,
    ← (mirror_volume i c).integral_comp (mirror_embedding i c) ((r ⁻¹' E).indicator (divergence F))]
  apply integral_congr_ae
  filter_upwards [(mirror_volume i c).quasiMeasurePreserving.ae
    (hF.ae_differentiableAt (μ := volume))] with x hx
  have he : r (r x) = x := mirror_involutive i c x
  by_cases h : x ∈ E
  · rw [indicator_of_mem h, indicator_of_mem (show r x ∈ r ⁻¹' E from by change r (r x) ∈ E; rwa [he])]
    exact (mirror_div i c hx).symm
  · rw [indicator_of_notMem h, indicator_of_notMem (show r x ∉ r ⁻¹' E from fun h' => h (he ▸ h'))]

private theorem mirror_set {E : Set Plane} (hE : IsOpen E) (hC : IsCompact (closure E))
    {i : Fin 2} {c : ℝ} (hside : (∀ x ∈ E, x i < c) ∨ (∀ x ∈ E, c < x i)) :
    let E' := E ∪ mirror i c ⁻¹' E
    IsOpen E' ∧ IsCompact (closure E') ∧ volume.real E' = 2 * volume.real E := by
  intro E'
  have ho := hE.preimage (mirror_lip i c).continuous
  have hc : IsCompact (closure (mirror i c ⁻¹' E)) := by
    apply (hC.image (mirror_lip i c).continuous).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (hC.image (mirror_lip i c).continuous).isClosed
    exact fun x hx => ⟨mirror i c x, subset_closure hx, mirror_involutive i c x⟩
  have hd : Disjoint E (mirror i c ⁻¹' E) := by
    rw [disjoint_left]
    intro x hx hx'
    have he := mirror_coord i i c x
    rw [ite_eq_left rfl] at he
    rcases hside with h|h
    · linarith [h x hx, h _ hx']
    · linarith [h x hx, h _ hx']
  refine ⟨hE.union ho, by rw [show E' = _ from rfl, closure_union]; exact hC.union hc, ?_⟩
  unfold E' Measure.real
  rw [measure_union hd ho.measurableSet, (mirror_volume i c).measure_preimage_emb
    (mirror_embedding i c), ← two_mul, ENNReal.toReal_mul]
  simp

private theorem flux_smul {F : Plane → Plane} {K : NNReal} (hF : LipschitzWith K F)
    (a : ℝ) {E : Set Plane} :
    (∫ x in E, divergence (fun z => a • F z) x) =
      a * (∫ x in E, divergence F x) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(hF.ae_differentiableAt (μ := volume)).filter_mono (ae_mono Measure.restrict_le_self)]
    with x hx
  unfold divergence
  rw [fderiv_fun_const_smul hx]
  simp [mul_add]

private theorem control_double {E W : Set Plane} {P : ℝ}
    (hE : IsOpen E) (hC : IsCompact (closure E)) {i : Fin 2} {c : ℝ}
    (hside : (∀ x ∈ E, x i < c) ∨ (∀ x ∈ E, c < x i))
    (hW : ∀ x ∈ W, mirror i c x ∈ W) (h : Control E (W ∪ {p | p i = c}) P) :
    Control (E ∪ mirror i c ⁻¹' E) W (2 * P) := by
  intro F K hF hb hw
  let r := mirror i c
  let F' := fun x => flip i (F (r x))
  have hF' : LipschitzWith (1 * (K * 1)) F' :=
    (flip i).isometry.lipschitzWith.comp (hF.comp (mirror_lip i c))
  let G := fun x => (1/2:ℝ) • (F x + F' x)
  have hG : LipschitzWith (‖(1/2:ℝ)‖₊ * (K + 1 * (K * 1))) G :=
    (lipschitzWith_smul (1/2:ℝ)).comp (hF.add hF')
  have hg : ∀ x, ‖G x‖ ≤ 1 := by
    intro x
    rw [show G x = _ from rfl, norm_smul_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans
    have hh : ‖F' x‖ ≤ 1 := by
      unfold F'
      rw [(flip i).norm_map]
      exact hb _
    linarith [hb x]
  have hw' : ∀ x ∈ W, G x = 0 := by
    intro x hx
    simp [G, F', r, hw x hx, hw _ (hW x hx)]
  have ht : ∀ x, x i = c → G x i = 0 := by
    intro x hx
    have he : r x = x := by
      ext j
      rw [show r x j = _ from mirror_coord i j c x]
      by_cases h' : i = j
      · subst j
        rw [ite_eq_left rfl, hx]
        ring
      · rw [ite_eq_right h']
    simp [G, F', he, flip_coord]
  have hside' : ∀ x ∈ E, x i ≠ c := by
    intro x hx
    rcases hside with h | h
    · exact (h x hx).ne
    · exact (h x hx).ne'
  have hbound := remove_curtain hE hC hside' h hG hg hw' ht
  have hd : Disjoint E (r ⁻¹' E) := by
    rw [disjoint_left]
    intro x hx hx'
    have he := mirror_coord i i c x
    rw [ite_eq_left rfl] at he
    rcases hside with h | h
    · linarith [h x hx, h _ hx']
    · linarith [h x hx, h _ hx']
  have hh : IsCompact (closure (r ⁻¹' E)) := by
    apply (hC.image (mirror_lip i c).continuous).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (hC.image (mirror_lip i c).continuous).isClosed
    exact fun x hx => ⟨r x, subset_closure hx, mirror_involutive i c x⟩
  have : IsFiniteMeasure (volume.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hC.measure_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (r ⁻¹' E)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hh.measure_lt_top⟩
  rw [setIntegral_union hd (hE.preimage (mirror_lip i c).continuous).measurableSet
    (divergence_integrable hF) (divergence_integrable hF), mirror_integral hE hF]
  change (∫ x in E, divergence (fun z => (1/2:ℝ) • (F + F') z) x) ≤ P at hbound
  have hFG : LipschitzWith (K + 1 * (K * 1)) (F + F') := hF.add hF'
  rw [flux_smul hFG, flux_add hC hF hF'] at hbound
  change (∫ x in E, divergence F x) + (∫ x in E, divergence F' x) ≤ _
  linarith

private theorem reflect_iso (I : Finset (Fin 2)) (c : Fin 2 → ℝ) {E : Set Plane} {P : ℝ}
    (hE : IsOpen E) (hC : IsCompact (closure E))
    (hside : ∀ i ∈ I, (∀ p ∈ E, p i < c i) ∨ (∀ p ∈ E, c i < p i))
    (h : Control E (⋃ i ∈ I, {p : Plane | p i = c i}) P) :
    4 * Real.pi * (volume E).toReal ≤ 2^I.card * P^2 := by
  induction I using Finset.induction_on generalizing E P with
  | empty =>
    have hb : Bound E P := fun hF hp => h hF hp (by simp)
    simpa using bound_iso hE hC hb
  | @insert i I hi ih =>
    let W := ⋃ j ∈ I, {p : Plane | p j = c j}
    let r := mirror i (c i)
    have hW : ∀ x ∈ W, r x ∈ W := by
      intro x hx
      obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp hx
      have hn : i ≠ j := fun he => hi (he.symm ▸ hj)
      exact mem_iUnion₂.mpr ⟨j,hj,by
        change mirror i (c i) x j = c j
        rw [mirror_coord, ite_eq_right hn]
        exact hx'⟩
    have h' : Control E (W ∪ {p : Plane | p i = c i}) P := by
      have hset : W ∪ {p : Plane | p i = c i} = ⋃ j ∈ insert i I, {p : Plane | p j = c j} := by
        ext x
        simp [W, or_comm]
      rw [hset]
      intro F K hf hp hw
      exact h hf hp hw
    have hs := hside i (Finset.mem_insert_self _ _)
    obtain ⟨ho,hc,hv⟩ := mirror_set hE hC hs
    have ht : Control (E ∪ r ⁻¹' E) W (2 * P) := control_double hE hC hs hW h'
    have hs' : ∀ j ∈ I, (∀ p ∈ E ∪ r ⁻¹' E, p j < c j) ∨
        (∀ p ∈ E ∪ r ⁻¹' E, c j < p j) := by
      intro j hj
      have hn : i ≠ j := fun he => hi (he.symm ▸ hj)
      have he (p : Plane) : r p j = p j := by
        unfold r
        rw [mirror_coord, ite_eq_right hn]
      rcases hside j (Finset.mem_insert_of_mem hj) with h₁ | h₁
      · left
        rintro p (hp|hp)
        · exact h₁ p hp
        · rw [← he p]
          exact h₁ _ hp
      · right
        rintro p (hp|hp)
        · exact h₁ p hp
        · rw [← he p]
          exact h₁ _ hp
    have hh := ih ho hc hs' ht
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    change 4 * Real.pi * volume.real _ ≤ _ at hh ⊢
    rw [hv] at hh
    linarith only [hh]

/-- The sharp relative isoperimetric inequality in the presence of any
selected coordinate walls. The domain must be strictly on one side of each.
The count of selected walls gives the number of reflection doublings. -/
theorem free_walls {E : Set Plane} (hE : IsOpen E) (hC : IsCompact (closure E))
    (hl : μH[1] (frontier E) < ∞) (I : Finset (Fin 2)) (c : Fin 2 → ℝ)
    (hside : ∀ i ∈ I, (∀ p ∈ E, p i < c i) ∨ (∀ p ∈ E, c i < p i)) :
    4 * Real.pi * (volume E).toReal ≤
      2^I.card * (μH[1] (frontier E \ ⋃ i ∈ I, {p : Plane | p i = c i})).toReal ^ 2 :=
  reflect_iso I c hE hC hside (control_of_measure hE hC hl
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      (isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const).measurableSet))

end
end Ritangle2020.RelativeIso
