module

public import Ritangle2020.Problem
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section
namespace Ritangle2020.Wide
open MeasureTheory Set Real
open scoped ENNReal NNReal

/-- The common horizontal offset of the four circular arcs. -/
def c : ℝ := Real.pi / 6 + Real.sqrt 3 / 4
def f (y : ℝ) : ℝ := 1/2 + c - Real.sqrt (1 - (min y (1-y))^2)

lemma f_continuous : Continuous f := by unfold f; fun_prop

lemma f_bounds {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : 0 < f y ∧ f y < 1 := by
  have ht : 0 ≤ min y (1-y) := le_min hy.1 (by linarith [hy.2])
  have hu : min y (1-y) ≤ 1/2 := by
    rcases le_total y (1/2) with h|h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have ha := Real.sqrt_le_sqrt (show 1 - (min y (1-y))^2 ≤ 1 by nlinarith)
  have hb := Real.sqrt_le_sqrt (show 3/4 ≤ 1 - (min y (1-y))^2 by nlinarith)
  rw [Real.sqrt_one] at ha
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3), show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]] at hb
  have h3 : 1 < Real.sqrt 3 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  unfold f c
  constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]

lemma asin_half : Real.arcsin (1/2) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]

lemma integral_half :
    (∫ y in (0:ℝ)..1/2, Real.sqrt (1-y^2)) = c / 2 := by
  let F := fun y : ℝ => (y * Real.sqrt (1-y^2) + Real.arcsin y) / 2
  have h : ∀ y ∈ uIcc (0:ℝ) (1/2), HasDerivAt F (Real.sqrt (1-y^2)) y := by
    intro y hy
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hy
    have hp : 0 < 1-y^2 := by nlinarith [hy.1,hy.2]
    have hs := ((hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_id' y).pow 2)).sqrt hp.ne'
    have hd := (((hasDerivAt_id' y).mul hs).add
      (Real.hasDerivAt_arcsin (by linarith [hy.1] : y ≠ -1) (by linarith [hy.2]))).div_const 2
    convert hd using 1
    dsimp
    have hs' := Real.sq_sqrt hp.le
    have hne := (Real.sqrt_pos.2 hp).ne'
    field_simp
    nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [F, c, Real.arcsin_zero, asin_half, zero_mul, add_zero, zero_div, sub_zero]
  rw [show 1 - (1/2:ℝ)^2 = 3/4 by norm_num,
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3), show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
  ring

lemma f_integral_half : (∫ y in (0:ℝ)..1/2, f y) = 1/4 := by
  have h : EqOn f (fun y => 1/2+c - Real.sqrt (1-y^2)) (uIcc (0:ℝ) (1/2)) := by
    intro y hy
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hy
    unfold f
    rw [min_eq_left (by linarith [hy.2] : y ≤ 1-y)]
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_sub (intervalIntegrable_const) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_half, intervalIntegral.integral_const]
  simp
  ring

lemma f_integral_other : (∫ y in (1/2:ℝ)..1, f y) = 1/4 := by
  have h : EqOn f (fun y => f (1-y)) (uIcc (1/2:ℝ) 1) := by
    intro y _
    dsimp [f]
    rw [show 1 - (1-y) = y by ring, min_comm]
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_comp_sub_left f 1,
    show (1:ℝ)-1/2=1/2 by norm_num, sub_self, f_integral_half]

lemma f_integral : (∫ y in (0:ℝ)..1, f y) = 1/2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (f_continuous.intervalIntegrable (μ := volume) (0:ℝ) (1/2))
      (f_continuous.intervalIntegrable (μ := volume) (1/2) 1),
    f_integral_half, f_integral_other]
  norm_num

/-- A variable-width strip in Cartesian coordinates. -/
def strip (a b : ℝ) (l r : ℝ → ℝ) : Set Plane :=
  {p | p 1 ∈ Ioo a b ∧ p 0 ∈ Ioo (l (p 1)) (r (p 1))}

lemma strip_open {a b : ℝ} {l r : ℝ → ℝ} (hl : Continuous l) (hr : Continuous r) :
    IsOpen (strip a b l r) := by
  have h0 : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 _ 1
  exact (isOpen_Ioo.preimage h1).inter
    ((isOpen_lt (hl.comp h1) h0).inter (isOpen_lt h0 (hr.comp h1)))

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

@[simp] lemma point_zero (x y : ℝ) : point x y 0 = x := rfl
@[simp] lemma point_one (x y : ℝ) : point x y 1 = y := rfl

lemma point_continuous {X : Type*} [TopologicalSpace X] {x y : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun t => point (x t) (y t)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hx
  · exact hy

lemma strip_connected {a b : ℝ} {l r : ℝ → ℝ} (hab : a < b) (hl : Continuous l)
    (hr : Continuous r) (hlr : ∀ y ∈ Ioo a b, l y < r y) :
    IsConnected (strip a b l r) := by
  let g := fun z : ℝ × ℝ => point (l z.1 + z.2 * (r z.1 - l z.1)) z.1
  have hg : Continuous g :=
    point_continuous ((hl.comp continuous_fst).add
      (continuous_snd.mul ((hr.comp continuous_fst).sub (hl.comp continuous_fst)))) continuous_fst
  have he : g '' (Ioo a b ×ˢ Ioo 0 1) = strip a b l r := by
    ext p
    constructor
    · rintro ⟨⟨y,t⟩, ⟨hy, h₀,h₁⟩,rfl⟩
      have hd := sub_pos.mpr (hlr y hy)
      exact ⟨hy, by dsimp [g]; constructor <;> nlinarith⟩
    · rintro ⟨hy,hx,hx'⟩
      have hd := sub_pos.mpr (hlr (p 1) hy)
      refine ⟨(p 1,(p 0-l (p 1))/(r (p 1)-l (p 1))), ⟨hy,div_pos (sub_pos.mpr hx) hd,
        (div_lt_one hd).mpr (by linarith)⟩, ?_⟩
      ext i
      fin_cases i
      · simp [g, div_mul_cancel₀ _ hd.ne']
      · rfl
  rw [← he]
  exact ((isConnected_Ioo hab).prod (isConnected_Ioo zero_lt_one)).image g hg.continuousOn

lemma strip_volume {a b : ℝ} {l r : ℝ → ℝ} (hab : a < b) (hl : Continuous l)
    (hr : Continuous r) (hlr : ∀ y ∈ Ioo a b, l y < r y) :
    volume (strip a b l r) = ENNReal.ofReal (∫ y in a..b, (r y - l y)) := by
  have he : MeasurePreserving (fun z : ℝ × ℝ => point z.2 z.1) volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp
      (((volume_preserving_finTwoArrow ℝ).symm _).comp Measure.measurePreserving_swap)
  rw [← he.measure_preimage (strip_open hl hr).measurableSet.nullMeasurableSet]
  change (volume.prod volume) (regionBetween l r (Ioo a b)) = _
  rw [volume_regionBetween_eq_integral
    (hl.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hr.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo (fun y hy => (hlr y hy).le), intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo]
  rfl




def right (y : ℝ) := 2 - f y

lemma right_continuous : Continuous right := continuous_const.sub f_continuous

lemma bounds {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    0 < f y ∧ f y < right y ∧ right y < 2 := by
  have h := f_bounds (Ioo_subset_Icc_self hy)
  unfold right
  exact ⟨h.1, by linarith [h.2], by linarith [h.1]⟩

def pieces : Fin 4 → Set Plane :=
  ![strip 0 1 (fun _ => 0) f, strip 0 1 right (fun _ => 2),
    strip 0 (1/2) f right, strip (1/2) 1 f right]

lemma pieces_open (i : Fin 4) : IsOpen (pieces i) := by
  fin_cases i
  · exact strip_open continuous_const f_continuous
  · exact strip_open right_continuous continuous_const
  · exact strip_open f_continuous right_continuous
  · exact strip_open f_continuous right_continuous

lemma pieces_connected (i : Fin 4) : IsConnected (pieces i) := by
  fin_cases i
  · exact strip_connected zero_lt_one continuous_const f_continuous (fun _ hy => (bounds hy).1)
  · exact strip_connected zero_lt_one right_continuous continuous_const (fun _ hy => (bounds hy).2.2)
  · exact strip_connected (by norm_num) f_continuous right_continuous
      (fun _ hy => (bounds ⟨hy.1, by linarith [hy.2]⟩).2.1)
  · exact strip_connected (by norm_num) f_continuous right_continuous
      (fun _ hy => (bounds ⟨by linarith [hy.1], hy.2⟩).2.1)

lemma pieces_area (i : Fin 4) : volume (pieces i) = ENNReal.ofReal (2 / 4 : ℝ) := by
  fin_cases i
  · change volume (strip 0 1 (fun _ => 0) f) = _
    rw [strip_volume zero_lt_one continuous_const f_continuous (fun _ hy => (bounds hy).1)]
    simp only [sub_zero, f_integral]
    norm_num
  · change volume (strip 0 1 right (fun _ => 2)) = _
    rw [strip_volume zero_lt_one right_continuous continuous_const (fun _ hy => (bounds hy).2.2)]
    simp only [right, sub_sub_cancel, f_integral]
    norm_num
  · change volume (strip 0 (1/2) f right) = _
    rw [strip_volume (by norm_num) f_continuous right_continuous
      (fun _ hy => (bounds ⟨hy.1, by linarith [hy.2]⟩).2.1)]
    congr 1
    simp only [right, sub_sub]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun y => f y + f y) from f_continuous.add f_continuous).intervalIntegrable _ _),
      intervalIntegral.integral_add (f_continuous.intervalIntegrable _ _) (f_continuous.intervalIntegrable _ _),
      intervalIntegral.integral_const, f_integral_half]
    norm_num
  · change volume (strip (1/2) 1 f right) = _
    rw [strip_volume (by norm_num) f_continuous right_continuous
      (fun _ hy => (bounds ⟨by linarith [hy.1], hy.2⟩).2.1)]
    congr 1
    simp only [right, sub_sub]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun y => f y + f y) from f_continuous.add f_continuous).intervalIntegrable _ _),
      intervalIntegral.integral_add (f_continuous.intervalIntegrable _ _) (f_continuous.intervalIntegrable _ _),
      intervalIntegral.integral_const, f_integral_other]
    norm_num

lemma pieces_disjoint : Pairwise (fun i j => Disjoint (pieces i) (pieces j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro p hi hj
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals simp [pieces, strip, right] at hi hj
  all_goals have hb := (f_bounds (y := p 1) ⟨by linarith [hi.1.1], by linarith [hi.1.2]⟩).2
  all_goals linarith [hi.1.1, hi.1.2, hi.2.1, hi.2.2, hj.1.1, hj.1.2, hj.2.1, hj.2.2]

def wallCurve (g : ℝ → ℝ) : Set Plane := {p | p 1 ∈ Icc 0 1 ∧ p 0 = g (p 1)}
def connector : Set Plane := {p | p 1 = 1/2 ∧ p 0 ∈ Icc (f (1/2)) (right (1/2))}
def cuts : Set Plane := wallCurve f ∪ wallCurve right ∪ connector

lemma cuts_closed : IsClosed cuts := by
  have h0 : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 _ 1
  have hr : ∀ g : ℝ → ℝ, Continuous g → IsClosed (wallCurve g) :=
    fun _ hg => (isClosed_Icc.preimage h1).inter (isClosed_eq h0 (hg.comp h1))
  exact ((hr _ f_continuous).union (hr _ right_continuous)).union
    ((isClosed_eq h1 continuous_const).inter (isClosed_Icc.preimage h0))

lemma cuts_contained : cuts ⊆ rectangle 2 := by
  intro p hp
  rcases hp with (⟨hy,hx⟩|⟨hy,hx⟩)|⟨hy,hx⟩
  · have h := f_bounds hy
    exact ⟨by linarith [h.1], by linarith [h.2], hy.1,hy.2⟩
  · have h := f_bounds hy
    unfold right at hx
    exact ⟨by linarith [h.2], by linarith [h.1], hy.1,hy.2⟩
  · have h := f_bounds (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)
    unfold right at hx
    exact ⟨by linarith [h.1,hx.1], by linarith [h.1,hx.2], by linarith, by linarith⟩

lemma interior_eq : interior (rectangle 2) = strip 0 1 (fun _ => 0) (fun _ => 2) := by
  apply Subset.antisymm
  · intro p hp
    have h0 : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 _ 1
    have hm : ∀ i : Fin 2, ∀ r : ℝ, (∀ q ∈ rectangle 2, q i ∈ Icc 0 r) → p i ∈ Ioo 0 r := by
      intro i r hi
      have hc : Continuous (fun z : ℝ => p + point (if i = 0 then z else 0) (if i = 1 then z else 0)) :=
        continuous_const.add (point_continuous (by split_ifs <;> fun_prop) (by split_ifs <;> fun_prop))
      have hn := hc.continuousAt (x := 0)
      have he : p + point (if i = 0 then 0 else 0) (if i = 1 then 0 else 0) = p := by
        ext j; fin_cases j <;> simp
      have hh := hn (show interior (rectangle 2) ∈ nhds (p + point (if i = 0 then 0 else 0)
        (if i = 1 then 0 else 0)) by rw [he]; exact isOpen_interior.mem_nhds hp)
      obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hh
      have hq (z : ℝ) (hz : |z| < ε) : p i + z ∈ Icc 0 r := by
        have hq' := hi _ (interior_subset (hε' (show z ∈ Metric.ball 0 ε by simpa [Metric.mem_ball] using hz)))
        fin_cases i <;> simpa using hq'
      have hL := hq (-ε/2) (by rw [abs_of_neg (by linarith)]; linarith)
      have hR := hq (ε/2) (by rw [abs_of_pos (by linarith)]; linarith)
      exact ⟨by linarith [hL.1], by linarith [hR.2]⟩
    exact ⟨hm 1 1 (fun _ h => h.2.2),hm 0 2 (fun _ h => ⟨h.1,h.2.1⟩)⟩
  · exact interior_maximal (fun _ h => ⟨h.2.1.le,h.2.2.le,h.1.1.le,h.1.2.le⟩)
      (strip_open continuous_const continuous_const)

lemma pieces_cover : (⋃ i, pieces i) = interior (rectangle 2) \ cuts := by
  rw [interior_eq]
  ext p
  simp only [Set.mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_zero, pieces, Matrix.cons_val_zero,
    Matrix.cons_val_succ, strip, cuts, wallCurve, connector, Set.mem_sdiff, Set.mem_union,
    Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo]
  have h : 0 < p 1 ∧ p 1 < 1 → 0 < f (p 1) ∧ f (p 1) < right (p 1) ∧ right (p 1) < 2 :=
    fun hy => bounds hy
  constructor
  · intro hp
    rcases hp with hp|hp|hp|hp|hp
    · have hb := h hp.1
      grind
    · have hb := h hp.1
      grind
    · have hb := h ⟨hp.1.1, by linarith [hp.1.2]⟩
      grind
    · have hb := h ⟨by linarith [hp.1.1], hp.1.2⟩
      grind
    · contradiction
  · intro hp
    have hb := h hp.1.1
    by_cases hy : p 1 = 1/2
    · rw [hy] at hb hp ⊢
      grind
    · grind


/-- The angle of either arc goes from zero to π/6. The two signs select which
wall and which end of the rectangle the arc is attached to. -/
def arc (u v : ℝ) (t : ℝ) :=
  point (1 + u * (c - 1/2 - Real.cos t)) (1/2 + v * (Real.sin t - 1/2))

def angles := Icc (0:ℝ) (Real.pi/6)

lemma arc_dist {u v : ℝ} (hu : u^2 = 1) (hv : v^2 = 1) (x y : ℝ) :
    dist (arc u v x) (arc u v y) = 2 * |Real.sin ((x-y)/2)| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [arc, point, PiLp.toLp_apply, Matrix.cons_val_zero,
    Real.dist_eq, sq_abs]
  change Real.sqrt ((_ : ℝ)^2 + ((1/2+v*(Real.sin x-1/2)) - (1/2+v*(Real.sin y-1/2)))^2) = _
  have h : (1 + u * (c - 1/2 - Real.cos x) - (1 + u * (c - 1/2 - Real.cos y)))^2 +
      (1/2+v*(Real.sin x-1/2) - (1/2+v*(Real.sin y-1/2)))^2 =
      2-2*Real.cos (x-y) := by
    rw [Real.cos_sub]
    linear_combination (Real.sin_sq_add_cos_sq x) + (Real.sin_sq_add_cos_sq y) +
      (Real.cos x - Real.cos y)^2 * hu + (Real.sin x - Real.sin y)^2 * hv
  have hhalf : 2 - 2 * Real.cos (x - y) = (2 * Real.sin ((x - y) / 2)) ^ 2 := by
    rw [mul_pow, Real.sin_sq_eq_half_sub, show 2 * ((x - y) / 2) = x - y by ring]
    ring
  rw [h, hhalf, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]

lemma arc_le {u v : ℝ} (hu : u^2 = 1) (hv : v^2 = 1) :
    μH[1] (arc u v '' angles) ≤ ENNReal.ofReal (Real.pi/6) := by
  have hl : LipschitzOnWith 1 (arc u v) angles := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    rw [arc_dist hu hv, Real.dist_eq, NNReal.coe_one, one_mul]
    have h := Real.abs_sin_le_abs (x := (x-y)/2)
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith
  simpa [angles, hausdorffMeasure_real, Real.volume_Icc] using
    hl.hausdorffMeasure_image_le (zero_le_one : (0:ℝ) ≤ 1)

lemma wall_le (u : ℝ) (hu : u^2 = 1) :
    μH[1] (wallCurve (fun y => 1 + u * (f y - 1))) ≤
      ENNReal.ofReal (Real.pi/6) + ENNReal.ofReal (Real.pi/6) := by
  have hsub : wallCurve (fun y => 1 + u * (f y - 1)) ⊆
      arc u 1 '' angles ∪ arc u (-1) '' angles := by
    rintro p ⟨hy,hx⟩
    let t := min (p 1) (1-p 1)
    have ht0 : 0 ≤ t := le_min hy.1 (by linarith [hy.2])
    have ht1 : t ≤ 1/2 := by
      rcases le_total (p 1) (1/2) with h|h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    have ht : Real.arcsin t ∈ angles := by
      rw [angles, ← asin_half]
      exact ⟨by simpa using Real.arcsin_le_arcsin ht0,Real.arcsin_le_arcsin ht1⟩
    have hs := Real.sin_arcsin (show -1 ≤ t by linarith) (show t ≤ 1 by linarith)
    have hc := Real.cos_arcsin t
    rcases le_total (p 1) (1-p 1) with h|h
    · left
      refine ⟨Real.arcsin t, ht, ?_⟩
      ext i; fin_cases i
      · change 1 + u * (c - 1/2 - Real.cos (Real.arcsin t)) = p 0
        rw [hx,hc]; dsimp [f,t]; ring
      · dsimp only [arc, point_one]; rw [hs]; simp [t,min_eq_left h]
    · right
      refine ⟨Real.arcsin t,ht,?_⟩
      ext i; fin_cases i
      · change 1 + u * (c - 1/2 - Real.cos (Real.arcsin t)) = p 0
        rw [hx,hc]; dsimp [f,t]; ring
      · dsimp only [arc, point_one]; rw [hs]; simp [t,min_eq_right h]; ring
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (arc_le hu (by norm_num)) (arc_le hu (by norm_num))))






lemma connector_length :
    μH[1] connector = ENNReal.ofReal (right (1/2) - f (1/2)) := by
  have h := (bounds (show (1/2 : ℝ) ∈ Ioo 0 1 by norm_num)).2.1
  have he : connector = (fun x => point x (1/2)) '' Icc (f (1/2)) (right (1/2)) := by
    ext p
    constructor
    · rintro ⟨hy,hx⟩
      refine ⟨p 0,hx,?_⟩
      ext i; fin_cases i
      · rfl
      · exact hy.symm
    · rintro ⟨x,hx,rfl⟩
      exact ⟨rfl,hx⟩
  have hi : Isometry (fun x => point x (1/2)) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    change Real.sqrt (dist x y ^ 2 + dist (1/2:ℝ) (1/2) ^ 2) = _
    simp [Real.sqrt_sq dist_nonneg]
  rw [he, hi.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real,
    Real.volume_Icc]

lemma cuts_upper :
    μH[1] cuts ≤ ENNReal.ofReal (1 + Real.pi/3 + Real.sqrt 3 / 2) := by
  have ha := wall_le 1 (by norm_num)
  have hb := wall_le (-1) (by norm_num)
  have h1 : (fun y => 1 + (1:ℝ) * (f y - 1)) = f := by ext y; ring
  have h2 : (fun y => 1 + (-1:ℝ) * (f y - 1)) = right := by ext y; unfold right; ring
  rw [h1] at ha
  rw [h2] at hb
  unfold cuts
  refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) le_rfl).trans
    ((add_le_add (add_le_add ha hb) le_rfl).trans ?_))
  have hn : 0 ≤ Real.pi / 6 := by positivity
  have hc := (bounds (show (1/2:ℝ) ∈ Ioo 0 1 by norm_num)).2.1
  rw [connector_length, ← ENNReal.ofReal_add hn hn, ← ENNReal.ofReal_add (add_nonneg hn hn)
    (add_nonneg hn hn), ← ENNReal.ofReal_add (add_nonneg (add_nonneg hn hn) (add_nonneg hn hn))
    (sub_nonneg.mpr hc.le)]
  apply ENNReal.ofReal_le_ofReal
  unfold right f c
  rw [show (1:ℝ)-1/2=1/2 by norm_num, min_self, show 1 - (1/2:ℝ)^2 = 3/4 by norm_num,
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3), show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
  linarith

/-- The four regions and five cuts in the proposed dissection. -/
def construction : Dissection 2 where
  width := by norm_num
  cuts := cuts
  closed := cuts_closed
  contained := cuts_contained
  finiteLength := cuts_upper.trans_lt ENNReal.ofReal_lt_top
  pieces := pieces
  isOpen := pieces_open
  connected := pieces_connected
  disjoint := pieces_disjoint
  cover := pieces_cover
  equalArea := pieces_area

theorem construction_upper : construction.length ≤ 1 + Real.pi/3 + Real.sqrt 3 / 2 := by
  unfold Dissection.length
  have h : μH[1] (construction.cuts ∩ interior (rectangle 2)) ≤
      ENNReal.ofReal (1 + Real.pi/3 + Real.sqrt 3 / 2) :=
    (measure_mono inter_subset_left).trans cuts_upper
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))






/-- On a sufficiently short interval the inverse angle map has arbitrarily small
excess over unit Lipschitz constant, by the cubic lower bound on the sine. -/
lemma arc_lower_local {u v : ℝ} (hu : u^2 = 1) (hv : v^2 = 1)
    {a b e : ℝ} (_hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ Real.pi/6) (he : 0 < e) (he' : e < 1) (hsmall : b-a ≤ e) :
    ENNReal.ofReal ((1-e) * (b-a)) ≤ μH[1] (arc u v '' Icc a b) := by
  have hdist : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      (1-e)*|x-y| ≤ dist (arc u v x) (arc u v y) := by
    intro x hx y hy
    have hxy : |x-y| ≤ e := abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩
    have hxy0 := abs_nonneg (x-y)
    have hs := Real.sin_ge_sub_cube (show 0 ≤ |x-y|/2 by positivity)
    have hsq : |x-y|^2 ≤ e := by nlinarith
    have ht : |x-y|^3 ≤ |x-y| * e := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left hsq hxy0
    rw [arc_dist hu hv]
    have hsin : Real.sin (|x-y|/2) ≤ |Real.sin ((x-y)/2)| := by
      rcases le_total 0 (x-y) with h | h
      · rw [abs_of_nonneg h]; exact le_abs_self _
      · rw [abs_of_nonpos h, neg_div, Real.sin_neg]; exact neg_le_abs _
    linarith [mul_nonneg hxy0 he.le]
  let g := fun p : Plane => (1-e) * Real.arcsin (v*(p 1-1/2)+1/2)
  have hg : ∀ x ∈ Icc a b, g (arc u v x) = (1-e)*x := by
    intro x hx
    unfold g
    change (1-e)*Real.arcsin (v*(1/2+v*(Real.sin x-1/2)-1/2)+1/2) = _
    rw [show v*(1/2+v*(Real.sin x-1/2)-1/2)+1/2 = Real.sin x by
      linear_combination (Real.sin x - 1/2) * hv]
    rw [Real.arcsin_sin] <;> linarith [Real.pi_pos,hx.1,hx.2]
  have hl : LipschitzOnWith 1 g (arc u v '' Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hg _ hx, hg _ hy, NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (sub_pos.mpr he')]
    exact hdist x hx y hy
  have hi : g '' (arc u v '' Icc a b) = Icc ((1-e)*a) ((1-e)*b) := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rw [hg _ hx]
      exact ⟨mul_le_mul_of_nonneg_left hx.1 (by linarith),mul_le_mul_of_nonneg_left hx.2 (by linarith)⟩
    · intro hz
      have h : 0 < 1-e := by linarith
      have hx : z / (1-e) ∈ Icc a b := ⟨(le_div_iff₀' h).mpr hz.1,(div_le_iff₀' h).mpr hz.2⟩
      exact ⟨_,⟨_,hx,rfl⟩, (hg _ hx).trans (mul_div_cancel₀ _ h.ne')⟩
  have hm := hl.hausdorffMeasure_image_le (zero_le_one : (0:ℝ) ≤ 1)
  rw [hi, hausdorffMeasure_real, Real.volume_Icc, ← mul_sub] at hm
  simpa using hm






lemma arc_continuous (u v : ℝ) : Continuous (arc u v) :=
  point_continuous (by fun_prop) (by fun_prop)

lemma arc_inj {u v : ℝ} (hv : v^2 = 1) : InjOn (arc u v) angles := by
  intro x hx y hy hxy
  have ha : 0 ≤ x := hx.1
  have hb : x ≤ Real.pi/6 := hx.2
  have hc : 0 ≤ y := hy.1
  have hd : y ≤ Real.pi/6 := hy.2
  have he : 1/2+v*(Real.sin x-1/2) = 1/2+v*(Real.sin y-1/2) :=
    congrArg (fun p : Plane => p 1) hxy
  have hf : Real.sin x = Real.sin y := by
    have hv' : v ≠ 0 := by intro h; rw [h] at hv; norm_num at hv
    exact sub_left_injective (mul_left_cancel₀ hv' (add_left_cancel he))
  exact Real.strictMonoOn_sin.injOn (by constructor <;> linarith [Real.pi_pos])
    (by constructor <;> linarith [Real.pi_pos]) hf

lemma arc_lower_partition {u v : ℝ} (hu : u^2 = 1) (hv : v^2 = 1)
    {e : ℝ} (he : 0 < e) (he' : e < 1) (n : ℕ)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ Real.pi/6) (hb'' : b ≤ n * e) :
    ENNReal.ofReal ((1-e)*b) ≤ μH[1] (arc u v '' Icc 0 b) := by
  induction n generalizing b with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hb''
    rw [le_antisymm hb'' hb, mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  | succ n ih =>
    by_cases h : b ≤ e
    · simpa only [sub_zero] using arc_lower_local hu hv hb le_rfl hb' he he' (by simpa using h)
    let a := b-e
    have ha : 0 ≤ a := by unfold a; linarith
    have hab : a ≤ b := by unfold a; linarith
    have ha' : a ≤ n * e := by rw [Nat.cast_succ] at hb''; unfold a; linarith
    have h1 := ih ha (hab.trans hb') ha'
    have h2 := arc_lower_local hu hv hab ha hb' he he' (by unfold a; linarith)
    have hm : μH[1] (arc u v '' Icc 0 a ∩ arc u v '' Icc a b) = 0 := by
      have hs : arc u v '' Icc 0 a ∩ arc u v '' Icc a b ⊆ {arc u v a} := by
        rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,hxy⟩⟩
        have heq := arc_inj hv (x₁ := y) (x₂ := x) ⟨ha.trans hy.1,hy.2.trans hb'⟩
          ⟨hx.1,hx.2.trans (hab.trans hb')⟩ hxy
        rw [show x = a by linarith [hx.2,hy.1]]
        exact mem_singleton _
      let := MeasureTheory.Measure.nullSingletonClass_hausdorff Plane (zero_lt_one : (0:ℝ) < 1)
      exact measure_mono_null hs (measure_singleton _)
    have hsum := measure_union_add_inter (μ := μH[1]) (arc u v '' Icc 0 a)
      ((isCompact_Icc (a := a) (b := b)).image (arc_continuous u v)).measurableSet
    rw [hm,add_zero,← image_union,Icc_union_Icc_eq_Icc ha hab] at hsum
    rw [hsum, show (1-e)*b = (1-e)*a + (1-e)*(b-a) by ring,
      ENNReal.ofReal_add (mul_nonneg (by linarith) ha) (mul_nonneg (by linarith) (sub_nonneg.mpr hab))]
    exact add_le_add h1 h2

lemma arc_length {u v : ℝ} (hu : u^2 = 1) (hv : v^2 = 1) :
    μH[1] (arc u v '' angles) = ENNReal.ofReal (Real.pi/6) := by
  apply le_antisymm (arc_le hu hv)
  have hm : μH[1] (arc u v '' angles) ≠ ∞ :=
    ((arc_le hu hv).trans_lt ENNReal.ofReal_lt_top).ne
  apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hm).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  by_contra! h
  let e := (Real.pi/6 - (μH[1] (arc u v '' angles)).toReal) / (2*(Real.pi/6))
  have he : 0 < e := div_pos (sub_pos.mpr h) (by positivity)
  have he' : e < 1 := by
    unfold e
    apply (div_lt_iff₀ (by positivity : 0 < 2*(Real.pi/6))).mpr
    linarith [ENNReal.toReal_nonneg (a := μH[1] (arc u v '' angles)), Real.pi_pos]
  obtain ⟨n,hn⟩ := exists_nat_gt ((Real.pi/6)/e)
  have h1 := arc_lower_partition hu hv he he' n (by positivity : 0 ≤ Real.pi/6) le_rfl
    ((div_lt_iff₀ he).mp hn).le
  have h2 := ENNReal.toReal_mono hm h1
  rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by positivity))] at h2
  change (1-e)*(Real.pi/6) ≤ (μH[1] (arc u v '' angles)).toReal at h2
  have h3 : e * (2*(Real.pi/6)) = Real.pi/6 - (μH[1] (arc u v '' angles)).toReal :=
    div_mul_cancel₀ _ (by positivity)
  linarith




lemma wall_point {u : ℝ} {t : ℝ} (ht : t ∈ angles) :
    arc u 1 t ∈ wallCurve (fun y => 1 + u * (f y - 1)) ∧
    arc u (-1) t ∈ wallCurve (fun y => 1 + u * (f y - 1)) := by
  have h1 := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ t by linarith [ht.1, Real.pi_pos]) (by linarith [Real.pi_pos]) ht.2
  rw [Real.sin_pi_div_six] at h2
  have h3 : √(1-Real.sin t ^ 2) = Real.cos t := by
    rw [show 1-Real.sin t ^ 2 = Real.cos t ^ 2 by linarith [Real.sin_sq_add_cos_sq t],
      Real.sqrt_sq (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2, Real.pi_pos]))]
  constructor
  · change (1/2 + 1*(Real.sin t - 1/2)) ∈ Icc 0 1 ∧
      1 + u * (c - 1/2 - Real.cos t) = 1 + u * (f (1/2 + 1*(Real.sin t - 1/2)) - 1)
    rw [show 1/2 + 1*(Real.sin t - 1/2) = Real.sin t by ring]
    refine ⟨⟨h1, by linarith⟩, ?_⟩
    unfold f
    rw [min_eq_left (by linarith),h3]
    ring
  · change (1/2 + (-1)*(Real.sin t - 1/2)) ∈ Icc 0 1 ∧
      1 + u * (c - 1/2 - Real.cos t) = 1 + u * (f (1/2 + (-1)*(Real.sin t - 1/2)) - 1)
    rw [show 1/2 + (-1)*(Real.sin t - 1/2) = 1-Real.sin t by ring]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    unfold f
    rw [show 1-(1-Real.sin t) = Real.sin t by ring, min_eq_right (by linarith),h3]
    ring

lemma wall_length (u : ℝ) (hu : u^2 = 1) :
    μH[1] (wallCurve (fun y => 1 + u * (f y - 1))) =
      ENNReal.ofReal (Real.pi/6) + ENNReal.ofReal (Real.pi/6) := by
  apply le_antisymm (wall_le u hu)
  have hsub : arc u 1 '' angles ∪ arc u (-1) '' angles ⊆ wallCurve (fun y => 1 + u * (f y - 1)) := by
    rintro p (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact (wall_point hx).1
    · exact (wall_point hx).2
  have hs : arc u 1 '' angles ∩ arc u (-1) '' angles ⊆ {point (1 + u*(f (1/2)-1)) (1/2)} := by
    rintro p ⟨⟨x,hx,rfl⟩,⟨y,hy,hxy⟩⟩
    have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ x by linarith [hx.1, Real.pi_pos]) (by linarith [Real.pi_pos]) hx.2
    have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ y by linarith [hy.1, Real.pi_pos]) (by linarith [Real.pi_pos]) hy.2
    rw [Real.sin_pi_div_six] at h1 h2
    have he : 1/2 + (-1)*(Real.sin y - 1/2) = 1/2 + 1*(Real.sin x - 1/2) :=
      congrArg (fun p : Plane => p 1) hxy
    have hv : arc u 1 x 1 = 1/2 := by
      change 1/2 + 1*(Real.sin x - 1/2) = 1/2
      linarith
    have hm := (wall_point (u := u) hx).1.2
    rw [hv] at hm
    apply mem_singleton_iff.mpr
    ext i; fin_cases i
    · exact hm
    · exact hv
  let := MeasureTheory.Measure.nullSingletonClass_hausdorff Plane (zero_lt_one : (0:ℝ) < 1)
  have hsum := measure_union_add_inter (μ := μH[1]) (arc u 1 '' angles)
    ((show IsCompact angles from isCompact_Icc).image (arc_continuous u (-1))).measurableSet
  rw [measure_mono_null hs (measure_singleton _), add_zero, arc_length hu (by norm_num : (1:ℝ)^2 = 1),
    arc_length hu (by norm_num : (-1:ℝ)^2 = 1)] at hsum
  exact hsum.ge.trans (measure_mono hsub)




lemma cuts_exact : μH[1] cuts = ENNReal.ofReal (1 + Real.pi/3 + Real.sqrt 3 / 2) := by
  have ha := wall_length 1 (by norm_num)
  have hb := wall_length (-1) (by norm_num)
  have h1 : (fun y => 1 + (1:ℝ) * (f y - 1)) = f := by ext y; ring
  have h2 : (fun y => 1 + (-1:ℝ) * (f y - 1)) = right := by ext y; unfold right; ring
  rw [h1] at ha
  rw [h2] at hb
  have h0 : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 _ 1
  have hwall : IsClosed (wallCurve right) :=
    (isClosed_Icc.preimage h1).inter (isClosed_eq h0 (right_continuous.comp h1))
  have hcon : IsClosed connector :=
    (isClosed_eq h1 continuous_const).inter (isClosed_Icc.preimage h0)
  have hd : Disjoint (wallCurve f) (wallCurve right) := by
    rw [Set.disjoint_left]
    rintro p ⟨hy,hx⟩ ⟨_,hx'⟩
    have h := (f_bounds hy).2
    unfold right at hx'
    linarith
  have hs : (wallCurve f ∪ wallCurve right) ∩ connector ⊆
      {point (f (1/2)) (1/2)} ∪ {point (right (1/2)) (1/2)} := by
    rintro p ⟨(⟨_,hx⟩|⟨_,hx⟩),⟨hy,_⟩⟩
    · left
      rw [hy] at hx
      apply mem_singleton_iff.mpr
      ext i; fin_cases i
      · exact hx
      · exact hy
    · right
      rw [hy] at hx
      apply mem_singleton_iff.mpr
      ext i; fin_cases i
      · exact hx
      · exact hy
  let := MeasureTheory.Measure.nullSingletonClass_hausdorff Plane (zero_lt_one : (0:ℝ) < 1)
  have hm := measure_union_add_inter (μ := μH[1]) (wallCurve f ∪ wallCurve right)
    hcon.measurableSet
  rw [measure_mono_null hs (measure_union_null (measure_singleton _) (measure_singleton _)),
    add_zero, measure_union hd hwall.measurableSet, ha,hb,connector_length] at hm
  unfold cuts
  rw [hm]
  have hn : 0 ≤ Real.pi / 6 := by positivity
  have hc := (bounds (show (1/2:ℝ) ∈ Ioo 0 1 by norm_num)).2.1
  rw [← ENNReal.ofReal_add hn hn, ← ENNReal.ofReal_add (add_nonneg hn hn)
    (add_nonneg hn hn), ← ENNReal.ofReal_add (add_nonneg (add_nonneg hn hn) (add_nonneg hn hn))
    (sub_nonneg.mpr hc.le)]
  congr 1
  unfold right f c
  rw [show (1:ℝ)-1/2=1/2 by norm_num, min_self, show 1 - (1/2:ℝ)^2 = 3/4 by norm_num,
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3), show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
  ring

theorem construction_length : construction.length = 1 + Real.pi/3 + Real.sqrt 3 / 2 := by
  have hs : cuts \ interior (rectangle 2) ⊆
      ({point (f 0) 0} ∪ {point (f 1) 1}) ∪ ({point (right 0) 0} ∪ {point (right 1) 1}) := by
    rw [interior_eq]
    rintro p ⟨(⟨hy,hx⟩|⟨hy,hx⟩)|⟨hy,hx⟩,hn⟩
    · have h := f_bounds hy
      rcases eq_or_lt_of_le hy.1 with he|he
      · left; left
        apply mem_singleton_iff.mpr
        ext i; fin_cases i
        · exact hx.trans (congrArg f he.symm)
        · exact he.symm
      rcases eq_or_lt_of_le hy.2 with he'|he'
      · left; right
        apply mem_singleton_iff.mpr
        ext i; fin_cases i
        · exact hx.trans (congrArg f he')
        · exact he'
      exact (hn ⟨⟨he,he'⟩, by constructor <;> linarith [h.1,h.2]⟩).elim
    · have h := f_bounds hy
      rcases eq_or_lt_of_le hy.1 with he|he
      · right; left
        apply mem_singleton_iff.mpr
        ext i; fin_cases i
        · exact hx.trans (congrArg right he.symm)
        · exact he.symm
      rcases eq_or_lt_of_le hy.2 with he'|he'
      · right; right
        apply mem_singleton_iff.mpr
        ext i; fin_cases i
        · exact hx.trans (congrArg right he')
        · exact he'
      unfold right at hx
      exact (hn ⟨⟨he,he'⟩, by constructor <;> linarith [h.1,h.2]⟩).elim
    · have h := f_bounds (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)
      unfold right at hx
      exact (hn ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith [h.1,hx.1,hx.2]⟩).elim
  let := MeasureTheory.Measure.nullSingletonClass_hausdorff Plane (zero_lt_one : (0:ℝ) < 1)
  have hm := measure_mono_null (μ := μH[1]) hs (measure_union_null
    (measure_union_null (measure_singleton _) (measure_singleton _))
    (measure_union_null (measure_singleton _) (measure_singleton _)))
  have he : μH[1] (cuts ∩ interior (rectangle 2)) = μH[1] cuts := by
    apply le_antisymm (measure_mono inter_subset_left)
    have hd := measure_union_le (μ := μH[1]) (cuts \ interior (rectangle 2)) (cuts ∩ interior (rectangle 2))
    rw [sdiff_union_inter, hm, zero_add] at hd
    exact hd
  change (μH[1] (cuts ∩ interior (rectangle 2))).toReal = _
  rw [he, cuts_exact, ENNReal.toReal_ofReal (by positivity)]

end Ritangle2020.Wide

