module

public import Ritangle2020.Corner
public import Ritangle2020.Arm
public import Ritangle2020.WideConstruction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section

/-! Area of the four-disc intersection in Section 2.1. -/
namespace Ritangle2020
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section

def cornerT : ℝ := sin (π/12)

theorem cornerB_sq : cornerB^2 = 1/2 := by
  unfold cornerB
  rw [div_pow, sq_sqrt (by norm_num)]
  norm_num

theorem cornerB_bounds : 0 < cornerB ∧ cornerB < 1 := by
  have hp : 0 < cornerB := by unfold cornerB; positivity
  exact ⟨hp, by nlinarith [cornerB_sq]⟩

theorem cornerT_eq : cornerT = cornerB * (√3-1) / 2 := by
  unfold cornerT cornerB
  rw [show π/12 = π/4 - π/6 by ring, sin_sub, sin_pi_div_four, cos_pi_div_six,
    cos_pi_div_four, sin_pi_div_six]
  have h := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  field_simp
  rw [h]

theorem cornerT_bounds : 0 < cornerT ∧ cornerT < 1 - cornerB := by
  have ht : 0 < cornerT := by
    rw [cornerT_eq]
    have h : 1 < √3 := by linarith [sqrt_three_bounds.1]
    exact div_pos (mul_pos cornerB_bounds.1 (sub_pos.mpr h)) (by norm_num)
  have hf : cornerT + cornerB = cos (π/12) := by
    rw [cornerT_eq, show π/12 = π/4 - π/6 by ring, cos_sub, sin_pi_div_four,
      cos_pi_div_six, cos_pi_div_four, sin_pi_div_six]
    unfold cornerB
    have h := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    field_simp
    rw [h]
    ring
  have hk := sin_sq_add_cos_sq (π/12)
  rw [← hf] at hk
  unfold cornerT at ht hk ⊢
  exact ⟨ht, by nlinarith⟩

theorem cornerT_circle : (cornerT + cornerB)^2 + cornerT^2 = 1 := by
  rw [cornerT_eq]
  have h := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  nlinarith [cornerB_sq, congrArg (fun x => cornerB^2 * x) h]

theorem cornerT_cos : cornerT + cornerB = cos (π/12) := by
  rw [cornerT_eq, show π/12 = π/4 - π/6 by ring, cos_sub, sin_pi_div_four,
    cos_pi_div_six, cos_pi_div_four, sin_pi_div_six]
  unfold cornerB
  have h := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  field_simp
  rw [h]
  ring

def cornerUpper (y : ℝ) := √(1-y^2) - cornerB
def cornerLower (y : ℝ) := √(1-(y+cornerB)^2)

theorem width_first {y : ℝ} (hy : y ∈ Icc 0 cornerT) :
    y ≤ cornerUpper y ∧ cornerUpper y ≤ cornerLower y := by
  have hb := cornerB_bounds.1
  have ht := cornerT_bounds.1
  have h : y+cornerB ≤ √(1-y^2) := le_sqrt_of_sq_le (by nlinarith [cornerT_circle, hy.1, hy.2])
  have hu : y ≤ cornerUpper y := by unfold cornerUpper; linarith
  refine ⟨hu, le_sqrt_of_sq_le ?_⟩
  have hs : √(1-y^2)^2 = 1-y^2 := sq_sqrt (by nlinarith [hy.1,hy.2,cornerT_bounds.2])
  unfold cornerUpper
  nlinarith

theorem width_second {y : ℝ} (hy : y ∈ Icc cornerT (1-cornerB)) :
    cornerLower y ≤ y ∧ cornerLower y ≤ cornerUpper y := by
  have hb := cornerB_bounds.1
  have ht := cornerT_bounds.1
  have h : √(1-(y+cornerB)^2) ≤ y := sqrt_le_iff.mpr ⟨ht.le.trans hy.1,
    by nlinarith [cornerT_circle, hy.1]⟩
  refine ⟨h, ?_⟩
  have hs : √(1-(y+cornerB)^2)^2 = 1-(y+cornerB)^2 :=
    sq_sqrt (by nlinarith [hy.1,hy.2])
  have h' : √(1-(y+cornerB)^2)+cornerB ≤ √(1-y^2) :=
    le_sqrt_of_sq_le (by nlinarith)
  unfold cornerLower cornerUpper
  linarith

def cornerWidth (y : ℝ) := min (cornerUpper |y|) (cornerLower |y|)

theorem cornerWidth_continuous : Continuous cornerWidth := by
  unfold cornerWidth cornerUpper cornerLower
  fun_prop

theorem cornerWidth_nonneg {y : ℝ} (hy : y ∈ Icc (-(1-cornerB)) (1-cornerB)) :
    0 ≤ cornerWidth y := by
  by_cases h : |y| ≤ cornerT
  · rw [cornerWidth, min_eq_left (width_first ⟨abs_nonneg y, h⟩).2]
    exact (abs_nonneg y).trans (width_first ⟨abs_nonneg y, h⟩).1
  · rw [cornerWidth, min_eq_right (width_second ⟨le_of_not_ge h, abs_le.mpr hy⟩).2]
    exact sqrt_nonneg _

private theorem w_slice (y x : ℝ) (hy : y ∈ Icc (-(1-cornerB)) (1-cornerB)) :
    Wide.point x y ∈ cornerW ↔ x ∈ Icc (-cornerWidth y) (cornerWidth y) := by
  have hb := cornerB_bounds.1
  have hy' : |y| ≤ 1-cornerB := abs_le.mpr hy
  have h1 : 0 ≤ 1 - y^2 := by nlinarith [hy.1, hy.2]
  have h2 : 0 ≤ 1 - (|y|+cornerB)^2 := by nlinarith [abs_nonneg y]
  change (|x|+cornerB)^2 + y^2 ≤ 1 ∧ x^2 + (|y|+cornerB)^2 ≤ 1 ↔ _
  rw [mem_Icc, ← abs_le, cornerWidth, le_min_iff, cornerUpper, cornerLower, sq_abs, le_sub_iff_add_le]
  rw [le_sqrt (by positivity) h1, le_sqrt (abs_nonneg x) h2, sq_abs]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem w_slice_empty (y : ℝ) (hy : y ∉ Icc (-(1-cornerB)) (1-cornerB)) :
    {x | Wide.point x y ∈ cornerW} = ∅ := by
  have he : 1-cornerB < |y| := lt_of_not_ge (fun h => hy (abs_le.mp h))
  ext x
  refine ⟨fun hx => ?_, fun hx => hx.elim⟩
  change (|x|+cornerB)^2 + y^2 ≤ 1 ∧ x^2 + (|y|+cornerB)^2 ≤ 1 at hx
  exfalso
  nlinarith [hx.2]

private theorem w_slice_volume (y : ℝ) :
    volume {x | Wide.point x y ∈ cornerW} =
      (Icc (-(1-cornerB)) (1-cornerB)).indicator
        (fun y => ENNReal.ofReal (2*cornerWidth y)) y := by
  by_cases hy : y ∈ Icc (-(1-cornerB)) (1-cornerB)
  · rw [indicator_of_mem hy, show {x | Wide.point x y ∈ cornerW} =
      Icc (-cornerWidth y) (cornerWidth y) from Set.ext fun x => w_slice y x hy,
      Real.volume_Icc, show cornerWidth y - -cornerWidth y = 2*cornerWidth y by ring]
  · rw [indicator_of_notMem hy, w_slice_empty y hy, measure_empty]

theorem cornerW_volume_integral :
    volume cornerW = ENNReal.ofReal (∫ y in -(1-cornerB)..1-cornerB, 2*cornerWidth y) := by
  have he : MeasurePreserving (fun z : ℝ × ℝ => Wide.point z.2 z.1) volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp
      (((volume_preserving_finTwoArrow ℝ).symm _).comp Measure.measurePreserving_swap)
  rw [← he.measure_preimage cornerW_closed.measurableSet.nullMeasurableSet]
  have hm := he.measurable cornerW_closed.measurableSet
  change (volume.prod volume) ((fun z : ℝ × ℝ => Wide.point z.2 z.1) ⁻¹' cornerW) = _
  rw [Measure.prod_apply hm]
  simp_rw [show ∀ y : ℝ, volume ((Prod.mk y) ⁻¹' ((fun z : ℝ × ℝ => Wide.point z.2 z.1) ⁻¹' cornerW)) =
    volume {x | Wide.point x y ∈ cornerW} from fun _ => rfl, w_slice_volume]
  rw [lintegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith [cornerB_bounds.2]),
    ← integral_Icc_eq_integral_Ioc]
  have hi : IntegrableOn (fun y => 2*cornerWidth y) (Icc (-(1-cornerB)) (1-cornerB)) volume :=
    (continuous_const.mul cornerWidth_continuous).continuousOn.integrableOn_Icc
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Icc
    (fun y hy => mul_nonneg (by norm_num) (cornerWidth_nonneg hy)))).symm

private theorem integral_first :
    (∫ y in (0:ℝ)..cornerT, cornerWidth y) = F cornerT - cornerB*cornerT := by
  have hi : EqOn cornerWidth cornerUpper (uIcc 0 cornerT) := by
    intro y hy
    rw [uIcc_of_le cornerT_bounds.1.le] at hy
    rw [cornerWidth, abs_of_nonneg hy.1, min_eq_left (width_first hy).2]
  rw [intervalIntegral.integral_congr hi]
  unfold cornerUpper
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    intervalIntegrable_const, intervalIntegral.integral_const]
  simp [F, Fp, mul_comm]

private theorem integral_second :
    (∫ y in cornerT..1-cornerB, cornerWidth y) = F 1 - F (cornerT+cornerB) := by
  have hi : EqOn cornerWidth cornerLower (uIcc cornerT (1-cornerB)) := by
    intro y hy
    rw [uIcc_of_le cornerT_bounds.2.le] at hy
    rw [cornerWidth, abs_of_nonneg (cornerT_bounds.1.le.trans hy.1), min_eq_right (width_second hy).2]
  rw [intervalIntegral.integral_congr hi]
  unfold cornerLower
  rw [intervalIntegral.integral_comp_add_right (fun y : ℝ => √(1-y^2)) cornerB,
    sub_add_cancel]
  simp only [F, Fp, one_pow, one_mul]
  have hc : Continuous (fun y : ℝ => √(1-y^2)) := by fun_prop
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (cornerT+cornerB))
    (hc.intervalIntegrable (μ := volume) (cornerT+cornerB) 1)]

private theorem F_diff :
    F (cornerT + cornerB) - F cornerT = π/4 - π/12 := by
  have ht := cornerT_bounds
  have hb := cornerB_bounds
  have ha : arcsin cornerT = π/12 := by
    unfold cornerT
    rw [arcsin_sin] <;> linarith [pi_pos]
  have ha' : arcsin (cornerT+cornerB) = π/2 - π/12 := by
    rw [cornerT_cos, ← sin_pi_div_two_sub, arcsin_sin] <;> linarith [pi_pos]
  have h1 : √(1-cornerT^2) = cornerT+cornerB := by
    rw [show 1-cornerT^2 = (cornerT+cornerB)^2 by linarith [cornerT_circle], sqrt_sq
      (by linarith : 0 ≤ cornerT+cornerB)]
  have h2 : √(1-(cornerT+cornerB)^2) = cornerT := by
    rw [show 1-(cornerT+cornerB)^2 = cornerT^2 by linarith [cornerT_circle], sqrt_sq ht.1.le]
  rw [F_eq (by linarith : 0 ≤ cornerT+cornerB) (by linarith), F_eq ht.1.le (by linarith),
    h1, h2, ha, ha']
  ring

theorem cornerWidth_integral :
    (∫ y in (0:ℝ)..1-cornerB, cornerWidth y) = k^2/4 := by
  have hf : F 1 = π/4 := by
    rw [F_eq (by norm_num) le_rfl, arcsin_one]
    norm_num
    ring
  have hb : 4*cornerB*cornerT = √3 - 1 := by
    rw [cornerT_eq]
    linear_combination (2*(√3-1)) * cornerB_sq
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (cornerWidth_continuous.intervalIntegrable (μ := volume) 0 cornerT)
      (cornerWidth_continuous.intervalIntegrable (μ := volume) cornerT (1-cornerB)),
    integral_first, integral_second, hf, k, sq_sqrt (by linarith [pi_gt_three, sqrt_three_bounds.2])]
  linarith [F_diff]

theorem cornerW_area : volume cornerW = ENNReal.ofReal (k^2) := by
  have he : (∫ y in -(1-cornerB)..0, cornerWidth y) =
      (∫ y in (0:ℝ)..1-cornerB, cornerWidth y) := by
    simpa [cornerWidth] using (intervalIntegral.integral_comp_neg cornerWidth
      (a := 0) (b := 1-cornerB)).symm
  rw [cornerW_volume_integral, intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals
      (cornerWidth_continuous.intervalIntegrable (μ := volume) (-(1-cornerB)) 0)
      (cornerWidth_continuous.intervalIntegrable (μ := volume) 0 (1-cornerB)), he,
    cornerWidth_integral]
  congr 1
  ring

theorem cornerW_interior_area : volume (interior cornerW) = ENNReal.ofReal (k^2) := by
  have h := cornerW_convex.addHaar_frontier (volume : Measure Plane)
  rw [frontier, cornerW_closed.closure_eq, measure_sdiff interior_subset
    isOpen_interior.nullMeasurableSet (cornerW_compact.measure_lt_top (μ := volume) |>.ne |> fun hn => ne_top_of_le_ne_top hn (measure_mono interior_subset))] at h
  exact (le_antisymm (measure_mono interior_subset) (tsub_eq_zero_iff_le.mp h)).trans cornerW_area

/-- The outward normal multiplied by speed, for a positively oriented curve. -/
def cornerNormal (x y : ℝ → ℝ) (s : ℝ) : Plane :=
  Wide.point (deriv y s) (-deriv x s)

def cornerArcAC {x y : ℝ → ℝ} (hx : AbsolutelyContinuousOnInterval x 0 1)
    (hy : AbsolutelyContinuousOnInterval y 0 1) : CornerArc where
  normal := cornerNormal x y
  start := 0
  finish := 1
  order := zero_le_one
  integrable := by
    rw [intervalIntegrable_iff]
    apply Integrable.of_eval_piLp
    intro i
    fin_cases i
    · exact hy.intervalIntegrable_deriv.def'
    · exact hx.intervalIntegrable_deriv.neg.def'

theorem cornerArcAC_length {x y : ℝ → ℝ} (hx : AbsolutelyContinuousOnInterval x 0 1)
    (hy : AbsolutelyContinuousOnInterval y 0 1) :
    (cornerArcAC hx hy).length = armLength y x := by
  unfold CornerArc.length armLength
  apply intervalIntegral.integral_congr
  intro t _
  have h := EuclideanSpace.real_norm_sq_eq (cornerNormal x y t)
  rw [Fin.sum_univ_two] at h
  simp [cornerNormal] at h
  change ‖cornerNormal x y t‖ = √(deriv x t^2 + deriv y t^2)
  rw [add_comm, ← h, sqrt_sq (norm_nonneg _)]
  rfl

/-- Marked crosscut with absolutely continuous coordinates, split at a junction.
The remaining geometric input is the reflected Wulff inequality. -/
theorem corner_bound_ac {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    (hx₁ : AbsolutelyContinuousOnInterval x₁ 0 1)
    (hy₁ : AbsolutelyContinuousOnInterval y₁ 0 1)
    (hx₂ : AbsolutelyContinuousOnInterval x₂ 0 1)
    (hy₂ : AbsolutelyContinuousOnInterval y₂ 0 1)
    (hbottom : y₁ 0 = 0) (hleft : x₂ 1 = 0)
    (hjoin : x₁ 1 = x₂ 0) {A : ℝ} (hA : 0 ≤ A)
    (hw : ReflectedBound (cornerArcAC hx₁ hy₁) (cornerArcAC hx₂ hy₂) A) :
    cornerB * (x₁ 1 + y₁ 1) + k * √A ≤ armLength y₁ x₁ + armLength y₂ x₂ := by
  rw [← cornerArcAC_length hx₁ hy₁, ← cornerArcAC_length hx₂ hy₂]
  apply corner_path_bound _ _ _ _ _ hA _ _ hw
  · change (∫ t in (0:ℝ)..1, deriv y₁ t) = y₁ 1
    rw [hy₁.integral_deriv_eq_sub, hbottom, sub_zero]
  · change (∫ t in (0:ℝ)..1, -deriv x₂ t) = x₁ 1
    rw [intervalIntegral.integral_neg, hx₂.integral_deriv_eq_sub, hleft, hjoin, zero_sub, neg_neg]

/-- The reflection of a normal, with either coordinate sign changed. -/
def reflectedNormal (i j : Bool) (n : Plane) : Plane :=
  Wide.point (if i then -n 0 else n 0) (if j then -n 1 else n 1)

theorem reflectedNormal_support (i j : Bool) (n : Plane) :
    cornerSupport (reflectedNormal i j n) = cornerSupport n := by
  apply corner_support_reflect
  · cases i <;> simp [reflectedNormal]
  · cases j <;> simp [reflectedNormal]

/-- Reflection preserves the contribution of a parametrised arc to weighted perimeter. -/
def CornerArc.reflectedWeight (a : CornerArc) (i j : Bool) : ℝ :=
  ∫ s in a.start..a.finish, cornerSupport (reflectedNormal i j (a.normal s))

theorem CornerArc.reflectedWeight_eq (a : CornerArc) (i j : Bool) :
    a.reflectedWeight i j = a.weight := by
  simp only [reflectedWeight, weight, reflectedNormal_support]

/-- The four reflected copies of the two parts of the corner path. -/
def reflectedPerimeter (a b : CornerArc) : ℝ :=
  ∑ i : Bool, ∑ j : Bool, (a.reflectedWeight i j + b.reflectedWeight i j)

theorem reflectedPerimeter_eq (a b : CornerArc) :
    reflectedPerimeter a b = 4 * (a.weight + b.weight) := by
  simp only [reflectedPerimeter, CornerArc.reflectedWeight_eq, Fintype.sum_bool]
  ring

/-- The Wulff inequality for the reflected region implies the precise
normalisation required by the marked corner estimate. Here the perimeter
is the sum over reflected arcs after cancellation of the wall segments. -/
theorem reflectedBound_of_wulff (a b : CornerArc) (A : ℝ)
    (hw : 2 * √((volume (interior cornerW)).toReal * (4*A)) ≤ reflectedPerimeter a b) :
    ReflectedBound a b A := by
  rw [cornerW_interior_area, ENNReal.toReal_ofReal (sq_nonneg _), reflectedPerimeter_eq] at hw
  exact hw

end
end Ritangle2020
