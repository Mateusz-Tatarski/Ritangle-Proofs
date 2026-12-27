module

public import Ritangle2020.CornerArea

@[expose] public section

/-! The proposed square construction. -/
namespace Ritangle2020.Square
open MeasureTheory Set Real
open scoped ENNReal NNReal
noncomputable section

def d : ℝ := cornerT / k
def e : ℝ := (1-cornerB) / k
def g (y : ℝ) := max 0 (cornerWidth (k*y) / k)
def r (y : ℝ) := 1 - g (1-y)

lemma kp : 0 < k := by linarith [k_bounds.1]
lemma bp : 0 < cornerB := by unfold cornerB; positivity
lemma bsq : cornerB ^ 2 = 1/2 := by
  unfold cornerB
  rw [div_pow, sq_sqrt (by norm_num)]
  norm_num

lemma ds : 0 < d ∧ d < 1/2 := by
  unfold d
  refine ⟨div_pos cornerT_bounds.1 kp, (div_lt_iff₀ kp).mpr ?_⟩
  have h : k^2 = 1 + π/3 - √3 := by unfold k; rw [sq_sqrt (by linarith [pi_gt_three,sqrt_three_bounds.2])]
  have h2 : 4 * cornerT ^ 2 = 2 - √3 := by
    rw [cornerT_eq, div_pow,mul_pow,bsq]
    linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  nlinarith [cornerT_bounds.1,kp,pi_gt_three]

lemma es : d < e ∧ e < 1 := by
  unfold d e
  refine ⟨(div_lt_div_iff_of_pos_right kp).mpr cornerT_bounds.2, (div_lt_iff₀ kp).mpr ?_⟩
  have h : 0.7 < cornerB := by nlinarith [bsq,bp]
  linarith [k_bounds.1]

lemma g_cont : Continuous g := by
  unfold g cornerWidth cornerUpper cornerLower
  fun_prop

lemma r_cont : Continuous r := continuous_const.sub (g_cont.comp (continuous_const.sub continuous_id))

lemma g_nonneg (y : ℝ) : 0 ≤ g y := le_max_left _ _

lemma g_lt_one {y : ℝ} (_hy : 0 ≤ y) : g y < 1 := by
  unfold g
  apply max_lt zero_lt_one
  rw [div_lt_iff₀ kp,one_mul]
  have h : 0.7 < cornerB := by nlinarith [bsq,bp]
  have h1 : cornerWidth (k*y) ≤ 1 - cornerB :=
    (min_le_left _ _).trans (sub_le_sub_right (by
      conv_rhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by nlinarith)) _)
  linarith [k_bounds.1]

lemma g_pos_iff {y : ℝ} (hy : 0 ≤ y) : 0 < g y ↔ y < e := by
  simp only [g, lt_max_iff, lt_self_iff_false, false_or, div_pos_iff_of_pos_right kp, e,
    lt_div_iff₀ kp, cornerWidth, lt_min_iff, abs_of_nonneg (mul_nonneg kp.le hy),
    cornerUpper, cornerLower]
  rw [sub_pos, Real.sqrt_pos, Real.lt_sqrt bp.le]
  constructor
  · intro h
    nlinarith [h.2,bp,show 0 ≤ k*y from mul_nonneg kp.le hy]
  · intro h
    have h1 : 0 ≤ k*y := mul_nonneg kp.le hy
    constructor <;> nlinarith [bp]

lemma g_le_diag {y : ℝ} (hy : 0 ≤ y) : g y ≤ y ↔ d ≤ y := by
  rw [g,max_le_iff,and_iff_right hy,div_le_iff₀ kp,d,div_le_iff₀ kp,mul_comm y k,
    cornerWidth,abs_of_nonneg (mul_nonneg kp.le hy)]
  constructor
  · intro h
    by_contra! h'
    have h1 := mul_nonneg kp.le hy
    have hs := cornerT_circle
    have h2 : k*y + cornerB < √(1-(k*y)^2) := by
      rw [Real.lt_sqrt (by linarith [bp])]
      nlinarith [bp,cornerT_bounds.1]
    have h3 : k*y < √(1-(k*y+cornerB)^2) := by
      rw [Real.lt_sqrt h1]
      nlinarith [bp,cornerT_bounds.1]
    exact (not_lt_of_ge h) (lt_min (by unfold cornerUpper; linarith) h3)
  · intro h
    have h1 := mul_nonneg kp.le hy
    apply (min_le_right _ _).trans
    unfold cornerLower
    rw [Real.sqrt_le_iff]
    exact ⟨h1, by nlinarith [cornerT_circle,bp,cornerT_bounds.1]⟩

lemma g_lt_diag {y : ℝ} (hy : 0 ≤ y) : g y < y ↔ d < y := by
  rw [g,max_lt_iff,div_lt_iff₀ kp,d,div_lt_iff₀ kp,mul_comm y k,
    cornerWidth,abs_of_nonneg (mul_nonneg kp.le hy)]
  constructor
  · rintro ⟨h1,h⟩
    by_contra! h'
    have h2 : k*y + cornerB ≤ √(1-(k*y)^2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [cornerT_circle,bp,cornerT_bounds.1,mul_nonneg kp.le hy]
    have h3 : k*y ≤ √(1-(k*y+cornerB)^2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [cornerT_circle,bp,cornerT_bounds.1,mul_nonneg kp.le hy]
    exact (not_le_of_gt h) (le_min (by unfold cornerUpper; linarith) h3)
  · intro h
    have h1 : 0 < k*y := by linarith [cornerT_bounds.1]
    refine ⟨(mul_pos_iff_of_pos_left kp).mp h1,lt_of_le_of_lt (min_le_right _ _) ?_⟩
    unfold cornerLower
    rw [Real.sqrt_lt' h1]
    nlinarith [cornerT_circle,bp,cornerT_bounds.1]




lemma g_small {y : ℝ} : g y ≤ e := by
  unfold g e
  have h : 0 < 1 - cornerB := by linarith [cornerB_bounds.2]
  apply max_le (div_pos h kp).le
  apply (div_le_div_iff_of_pos_right kp).mpr
  apply (min_le_left _ _).trans
  unfold cornerUpper
  apply sub_le_sub_right
  conv_rhs => rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by nlinarith)

lemma g_small' {y : ℝ} (hy : y ≤ d) (hy' : 0 ≤ y) : g y < r y := by
  have hk : e < 0.53 := by
    rw [e, div_lt_iff₀ kp]
    have hh : 0.707 < cornerB := by nlinarith [bp,bsq]
    linarith [k_bounds.1]
  have ht : d < 0.47 := by
    rw [d, div_lt_iff₀ kp, cornerT_eq]
    have hh : cornerB < 0.708 := by nlinarith [bsq]
    nlinarith [k_bounds.1, sqrt_three_bounds.2,bp]
  have h : g (1-y) = 0 := le_antisymm (le_of_not_gt (fun hp =>
    (not_lt_of_ge (show e ≤ 1-y by linarith)) ((g_pos_iff (by linarith)).mp hp))) (g_nonneg _)
  rw [r,h,sub_zero]
  exact g_lt_one hy'

lemma g_sep {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : g y < r y := by
  by_cases h : y ≤ d
  · exact g_small' h hy.1
  by_cases h' : 1-y ≤ d
  · have hd := g_small' h' (by linarith [hy.2])
    rw [r,show 1-(1-y) = y by ring] at hd
    unfold r
    linarith
  have h₁ := (g_lt_diag hy.1).mpr (lt_of_not_ge h)
  have h₂ := (g_lt_diag (by linarith [hy.2] : 0 ≤ 1-y)).mpr (lt_of_not_ge h')
  unfold r
  linarith

lemma g_int : (∫ y in (0:ℝ)..1, g y) = 1/4 := by
  have he : 0 < e := ds.1.trans es.1
  have h1 : EqOn g (fun y => cornerWidth (k*y) / k) (uIcc (0:ℝ) e) := by
    intro y hy
    rw [uIcc_of_le he.le] at hy
    unfold g
    have hy' : k*y ∈ Icc (-(1-cornerB)) (1-cornerB) := by
      have hg : 0 ≤ k*y := mul_nonneg kp.le hy.1
      have ha := (le_div_iff₀ kp).mp hy.2
      exact ⟨by linarith [cornerB_bounds.2], by linarith⟩
    rw [max_eq_right (div_nonneg (cornerWidth_nonneg hy') kp.le)]
  have h2 : EqOn g (fun _ => 0) (uIcc e 1) := by
    intro y hy
    rw [uIcc_of_le es.2.le] at hy
    exact le_antisymm (le_of_not_gt (fun h => (not_lt_of_ge hy.1)
      ((g_pos_iff (he.le.trans hy.1)).mp h))) (g_nonneg _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (g_cont.intervalIntegrable _ _)
      (g_cont.intervalIntegrable _ _), intervalIntegral.integral_congr h1,
      intervalIntegral.integral_congr h2, intervalIntegral.integral_const, smul_zero, add_zero,
      intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left _ kp.ne',
      mul_zero, e, mul_div_cancel₀ _ kp.ne', cornerWidth_integral]
  simp only [smul_eq_mul]
  field_simp
  exact div_self kp.ne'

def low := Wide.strip 0 e (fun _ => 0) g
def high := Wide.strip (1-e) 1 r (fun _ => 1)
def bot := Wide.strip 0 (1-d) (fun y => max y (g y)) r
def top := Wide.strip d 1 g (fun y => min y (r y))

lemma low_width {y : ℝ} (hy : y ∈ Ioo (0:ℝ) e) : 0 < g y :=
  (g_pos_iff hy.1.le).mpr hy.2
lemma high_width {y : ℝ} (hy : y ∈ Ioo (1-e) 1) : r y < 1 := by
  have h := low_width (y := 1-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  unfold r
  linarith

lemma bot_width {y : ℝ} (hy : y ∈ Ioo (0:ℝ) (1-d)) : max y (g y) < r y := by
  have h := (g_lt_diag (show 0 ≤ 1-y by linarith [ds.1,hy.2])).mpr (by linarith [hy.2])
  exact max_lt (by unfold r; linarith) (g_sep ⟨hy.1.le, by linarith [ds.1,hy.2]⟩)

lemma top_width {y : ℝ} (hy : y ∈ Ioo d (1:ℝ)) : g y < min y (r y) := by
  have h := ds.1.le.trans hy.1.le
  exact lt_min ((g_lt_diag h).mpr hy.1) (g_sep ⟨h,hy.2.le⟩)

def pieces : Fin 4 → Set Plane := ![low, high, bot, top]

lemma pieces_open (i : Fin 4) : IsOpen (pieces i) := by
  fin_cases i
  · exact Wide.strip_open continuous_const g_cont
  · exact Wide.strip_open r_cont continuous_const
  · exact Wide.strip_open (l := fun y => max y (g y)) (continuous_id.max g_cont) r_cont
  · exact Wide.strip_open g_cont (r := fun y => min y (r y)) (continuous_id.min r_cont)

lemma pieces_connected (i : Fin 4) : IsConnected (pieces i) := by
  fin_cases i
  · exact Wide.strip_connected (ds.1.trans es.1) continuous_const g_cont (fun _ hy => low_width hy)
  · exact Wide.strip_connected (by linarith [ds.1,es.1]) r_cont continuous_const (fun _ hy => high_width hy)
  · exact Wide.strip_connected (by linarith [ds.2]) (l := fun y => max y (g y)) (continuous_id.max g_cont) r_cont (fun _ hy => bot_width hy)
  · exact Wide.strip_connected (by linarith [ds.2]) g_cont (r := fun y => min y (r y)) (continuous_id.min r_cont) (fun _ hy => top_width hy)




lemma g_int_e : (∫ y in (0:ℝ)..e, g y) = 1/4 := by
  have h2 : EqOn g (fun _ => 0) (uIcc e 1) := by
    intro y hy
    rw [uIcc_of_le es.2.le] at hy
    exact le_antisymm (le_of_not_gt (fun h => (not_lt_of_ge hy.1)
      ((g_pos_iff ((ds.1.trans es.1).le.trans hy.1)).mp h))) (g_nonneg _)
  have h := g_int
  rw [← intervalIntegral.integral_add_adjacent_intervals (g_cont.intervalIntegrable _ _)
    (g_cont.intervalIntegrable _ _), intervalIntegral.integral_congr h2,
    intervalIntegral.integral_const, smul_zero, add_zero] at h
  exact h

lemma middle_integral :
    (∫ y in (0:ℝ)..1-d, (r y - max y (g y))) = 1/4 := by
  have h1 : EqOn (fun y => max y (g y)) g (uIcc (0:ℝ) d) := by
    intro y hy
    rw [uIcc_of_le ds.1.le] at hy
    exact max_eq_right (by
      rcases lt_or_eq_of_le hy.2 with h|h
      · exact le_of_not_ge (fun he => (not_le_of_gt h) ((g_le_diag hy.1).mp he))
      · rw [h]
        exact le_of_not_gt (fun he => lt_irrefl d ((g_lt_diag ds.1.le).mp he)))
  have h2 : EqOn (fun y => max y (g y)) id (uIcc d (1-d)) := by
    intro y hy
    rw [uIcc_of_le (by linarith [ds.2] : d ≤ 1-d)] at hy
    exact max_eq_left ((g_le_diag (ds.1.le.trans hy.1)).mpr hy.1)
  have him : Continuous (fun y => max y (g y)) := continuous_id.max g_cont
  rw [intervalIntegral.integral_sub (r_cont.intervalIntegrable _ _) (him.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (him.intervalIntegrable 0 d)
      (him.intervalIntegrable d (1-d)), intervalIntegral.integral_congr h1,
    intervalIntegral.integral_congr h2]
  have hx : (∫ x in d..1-d, id x) = ((1-d)^2 - d^2)/2 := by
    have h : ∀ x ∈ uIcc d (1-d), HasDerivAt (fun y : ℝ => y^2/2) (id x) x := by
      intro x _
      convert ((hasDerivAt_id' x).pow 2).div_const 2 using 1
      dsimp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (continuous_id.intervalIntegrable _ _)]
    ring
  rw [hx]
  unfold r
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun y => g (1-y)) from g_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_comp_sub_left g 1,
    show 1-(1-d) = d by ring, sub_zero]
  have h := g_int
  rw [← intervalIntegral.integral_add_adjacent_intervals (g_cont.intervalIntegrable 0 d)
    (g_cont.intervalIntegrable d 1)] at h
  simp only [smul_eq_mul]
  linarith

lemma pieces_area (i : Fin 4) : volume (pieces i) = ENNReal.ofReal (1 / 4 : ℝ) := by
  fin_cases i
  · change volume low = _
    rw [low, Wide.strip_volume (ds.1.trans es.1) continuous_const g_cont (fun _ hy => low_width hy)]
    simp only [sub_zero,g_int_e]
  · change volume high = _
    rw [high, Wide.strip_volume (by linarith [ds.1,es.1]) r_cont continuous_const (fun _ hy => high_width hy)]
    simp only [r,sub_sub_cancel,intervalIntegral.integral_comp_sub_left g 1,sub_self,
      show 1-(1-e) = e by ring,g_int_e]
  · change volume bot = _
    rw [bot, Wide.strip_volume (by linarith [ds.2]) (l := fun y => max y (g y)) (continuous_id.max g_cont) r_cont
      (fun _ hy => bot_width hy), middle_integral]
  · change volume top = _
    rw [top, Wide.strip_volume (by linarith [ds.2]) g_cont (r := fun y => min y (r y)) (continuous_id.min r_cont)
      (fun _ hy => top_width hy)]
    have h : EqOn (fun y => min y (r y) - g y) (fun y => r (1-y) - max (1-y) (g (1-y))) (uIcc d 1) := by
      intro y _
      dsimp [r]
      rw [show 1-(1-y) = y by ring]
      rcases le_total y (1-g (1-y)) with h|h
      · rw [min_eq_left h, max_eq_left (by linarith)]
        ring
      · rw [min_eq_right h, max_eq_right (by linarith)]
        ring
    rw [intervalIntegral.integral_congr h,
      intervalIntegral.integral_comp_sub_left (fun y => r y - max y (g y)) 1, sub_self,middle_integral]

lemma pieces_disjoint : Pairwise (fun i j => Disjoint (pieces i) (pieces j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro p hi hj
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals simp [pieces, low, high, bot, top, Wide.strip, max_lt_iff, lt_min_iff] at hi hj
  all_goals have hg : g (p 1) < r (p 1) := g_sep ⟨by linarith [hi.1.1,ds.1,es.2],
    by linarith [hi.1.2, ds.1,es.2]⟩
  all_goals grind


def lowCut := {p : Plane | p 1 ∈ Icc 0 e ∧ p 0 = g (p 1)}
def highCut := {p : Plane | p 1 ∈ Icc (1-e) 1 ∧ p 0 = r (p 1)}
def diagonal := {p : Plane | p 1 ∈ Icc d (1-d) ∧ p 0 = p 1}
def cuts := lowCut ∪ highCut ∪ diagonal

lemma cuts_closed : IsClosed cuts := by
  have h0 : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 _ 1
  exact (((isClosed_Icc.preimage h1).inter (isClosed_eq h0 (g_cont.comp h1))).union
      ((isClosed_Icc.preimage h1).inter (isClosed_eq h0 (r_cont.comp h1)))).union
      ((isClosed_Icc.preimage h1).inter (isClosed_eq h0 h1))

lemma cuts_contained : cuts ⊆ rectangle 1 := by
  intro p hp
  rcases hp with (⟨hy,hx⟩|⟨hy,hx⟩)|⟨hy,hx⟩
  · unfold rectangle; simp only [mem_ofPred_eq,hx]
    exact ⟨g_nonneg _, (g_lt_one hy.1).le,hy.1,hy.2.trans es.2.le⟩
  · unfold rectangle; simp only [mem_ofPred_eq,hx,r]
    exact ⟨by linarith [g_lt_one (show 0 ≤ 1-p 1 by linarith [hy.2])],
      by linarith [g_nonneg (1-p 1)],by linarith [hy.1,es.2],hy.2⟩
  · exact ⟨by linarith [ds.1,hy.1],by linarith [ds.1,hy.2],by linarith [ds.1,hy.1],
      by linarith [ds.1,hy.2]⟩

lemma interior_eq : interior (rectangle 1) = Wide.strip 0 1 (fun _ => 0) (fun _ => 1) := by
  apply Subset.antisymm
  · intro p hp
    have hh : ∀ i : Fin 2, p i ∈ Ioo 0 1 := by
      intro i
      have hc : Continuous (fun z : ℝ => p + Wide.point z z) :=
        continuous_const.add (Wide.point_continuous continuous_id continuous_id)
      have hn := hc.continuousAt (x := 0)
      have he : p + Wide.point 0 0 = p := by ext j; fin_cases j <;> simp
      have hb := hn (show interior (rectangle 1) ∈ nhds (p + Wide.point 0 0) by
        rw [he]; exact isOpen_interior.mem_nhds hp)
      obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hb
      have hq (z : ℝ) (hz : |z| < ε) : p i + z ∈ Icc 0 1 := by
        have hq' := interior_subset (hε' (show z ∈ Metric.ball 0 ε by simpa [Metric.mem_ball] using hz))
        fin_cases i
        · exact ⟨hq'.1,hq'.2.1⟩
        · exact hq'.2.2
      have hL := hq (-ε/2) (by rw [abs_of_neg (by linarith)]; linarith)
      have hR := hq (ε/2) (by rw [abs_of_pos (by linarith)]; linarith)
      exact ⟨by linarith [hL.1], by linarith [hR.2]⟩
    exact ⟨hh 1,hh 0⟩
  · exact interior_maximal (fun _ h => ⟨h.2.1.le,h.2.2.le,h.1.1.le,h.1.2.le⟩)
      (Wide.strip_open continuous_const continuous_const)

lemma pieces_cover : (⋃ i, pieces i) = interior (rectangle 1) \ cuts := by
  rw [interior_eq]
  ext p
  simp only [Set.mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_zero, pieces, Matrix.cons_val_zero,
    Matrix.cons_val_succ, low, high, bot, top, Wide.strip, cuts, lowCut, highCut, diagonal,
    Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo, max_lt_iff,lt_min_iff]
  have h : 0 < p 1 ∧ p 1 < 1 → 0 ≤ g (p 1) ∧ g (p 1) < r (p 1) ∧ r (p 1) ≤ 1 ∧
      (0 < g (p 1) ↔ p 1 < e) ∧ (r (p 1) < 1 ↔ 1-e < p 1) ∧
      (g (p 1) < p 1 ↔ d < p 1) ∧ (p 1 < r (p 1) ↔ p 1 < 1-d) := by
    intro hy
    have h1 := (g_pos_iff (show 0 ≤ 1-p 1 by linarith [hy.2]))
    have h2 := (g_lt_diag (show 0 ≤ 1-p 1 by linarith [hy.2]))
    refine ⟨g_nonneg _,g_sep ⟨hy.1.le,hy.2.le⟩,by unfold r; linarith [g_nonneg (1-p 1)],
      g_pos_iff hy.1.le,?_,g_lt_diag hy.1.le,?_⟩
    · unfold r; constructor
      · intro h; linarith [h1.mp (by linarith)]
      · intro h; linarith [h1.mpr (by linarith)]
    · unfold r; constructor
      · intro h; linarith [h2.mp (by linarith)]
      · intro h; linarith [h2.mpr (by linarith)]
  constructor
  · rintro (hp|hp|hp|hp|hp)
    · have hh := h ⟨hp.1.1,by linarith [hp.1.2,es.2]⟩
      have hh' := (g_le_diag hp.1.1.le)
      have h' := ds.1
      have h'' := es.2
      grind
    · have hh := h ⟨by linarith [hp.1.1,es.2],hp.1.2⟩
      have hh' := (g_le_diag (show 0 ≤ 1-p 1 by linarith [hp.1.2]))
      have h' := ds.1
      have h'' := es.2
      unfold r at *
      grind
    · have hh := h ⟨hp.1.1,by linarith [hp.1.2,ds.1]⟩
      grind
    · have hh := h ⟨by linarith [hp.1.1,ds.1],hp.1.2⟩
      grind
    · contradiction
  · intro hp
    have hh := h hp.1.1
    have hm := g_le_diag hp.1.1.1.le
    have hm' := g_le_diag (show 0 ≤ 1-p 1 by linarith [hp.1.1.2])
    unfold r at *
    grind






/-- The two arcs at a corner, with the reflected pair obtained by changing the
sign and origin of both coordinates. -/
def curve (a u : ℝ) (swap : Bool) (t : ℝ) : Plane :=
  let x := a + u * ((Real.cos t - cornerB) / k)
  let y := a + u * (Real.sin t / k)
  if swap then Wide.point y x else Wide.point x y

def interval := Icc (0:ℝ) (Real.pi/12)
def arcs (a u : ℝ) := curve a u false '' interval ∪ curve a u true '' interval

lemma point_dist_sq (x y z w : ℝ) : dist (Wide.point x y) (Wide.point z w) ^ 2 = (x-z)^2 + (y-w)^2 := by
  rw [EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.sq_sqrt (by positivity)]
  change dist x z ^ 2 + dist y w ^ 2 = _
  rw [Real.dist_eq,Real.dist_eq,sq_abs,sq_abs]

lemma curve_dist (a u : ℝ) (hu : u^2 = 1) (swap : Bool) (x y : ℝ) :
    dist (curve a u swap x) (curve a u swap y) =
      dist (Wide.arc 1 1 x) (Wide.arc 1 1 y) / k := by
  rw [← sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg kp.le), div_pow]
  cases swap <;> simp only [curve, Wide.arc, Bool.false_eq_true, ↓reduceIte, point_dist_sq]
  all_goals
    field_simp [kp.ne']
    ring_nf
    rw [hu]
    ring

lemma curve_continuous (a u : ℝ) (swap : Bool) : Continuous (curve a u swap) := by
  cases swap <;> exact Wide.point_continuous (by fun_prop) (by fun_prop)

lemma curve_upper (a u : ℝ) (hu : u^2 = 1) (swap : Bool) :
    μH[1] (curve a u swap '' interval) ≤ ENNReal.ofReal ((Real.pi/12) / k) := by
  have hl : LipschitzOnWith (NNReal.mk (1/k) (div_nonneg zero_le_one kp.le)) (curve a u swap) interval := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    rw [curve_dist a u hu, Wide.arc_dist (by norm_num) (by norm_num), Real.dist_eq]
    have h := Real.abs_sin_le_abs (x := (x-y)/2)
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    change 2 * |Real.sin ((x-y)/2)| / k ≤ 1 / k * |x-y|
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (by linarith) kp.le
  have hm := hl.hausdorffMeasure_image_le (zero_le_one : (0:ℝ) ≤ 1)
  rw [hausdorffMeasure_real, interval, Real.volume_Icc, sub_zero, ENNReal.rpow_one] at hm
  have hco : ENNReal.ofReal (1/k) = ↑(NNReal.mk (1/k) (div_nonneg zero_le_one kp.le)) := by
    unfold ENNReal.ofReal
    rw [Real.toNNReal_of_nonneg (div_nonneg zero_le_one kp.le)]
  rw [← hco] at hm
  rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one kp.le), div_mul_eq_mul_div, one_mul] at hm
  exact hm

lemma curve_cover (y : ℝ) (hy : y ∈ Icc 0 e) :
    Wide.point (g y) y ∈ arcs 0 1 := by
  have hy' : k*y ∈ Icc 0 (1-cornerB) := by
    have h := (le_div_iff₀ kp).mp hy.2
    exact ⟨mul_nonneg kp.le hy.1, by linarith⟩
  have hw := cornerWidth_nonneg (y := k*y)
    ⟨by linarith [hy'.1,cornerB_bounds.2],hy'.2⟩
  have hg : g y = cornerWidth (k*y) / k := max_eq_right (div_nonneg hw kp.le)
  rw [hg,cornerWidth, abs_of_nonneg hy'.1]
  rcases le_total (k*y) cornerT with h|h
  · left
    rw [min_eq_left (width_first ⟨hy'.1,h⟩).2]
    have ht : Real.arcsin (k*y) ∈ interval := by
      refine ⟨by simpa using Real.arcsin_le_arcsin hy'.1, ?_⟩
      have ht' := Real.arcsin_le_arcsin h
      unfold cornerT at ht'
      rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at ht'
      exact ht'
    refine ⟨Real.arcsin (k*y),ht,?_⟩
    have hs := Real.sin_arcsin (by linarith [hy'.1] : -1 ≤ k*y) (by linarith [hy'.2,bp])
    simp [curve, Real.cos_arcsin, hs, cornerUpper, mul_div_cancel_left₀ _ kp.ne']
  · right
    rw [min_eq_right (width_second ⟨h,hy'.2⟩).2]
    have ht : Real.arccos (k*y+cornerB) ∈ interval := by
      refine ⟨Real.arccos_nonneg _, ?_⟩
      have ht' := Real.arccos_le_arccos (show cornerT + cornerB ≤ k*y+cornerB by linarith)
      rw [cornerT_cos, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at ht'
      exact ht'
    refine ⟨Real.arccos (k*y+cornerB),ht,?_⟩
    have hc := Real.cos_arccos (by linarith [hy'.1,bp] : -1 ≤ k*y+cornerB) (by linarith [hy'.2])
    simp [curve, Real.sin_arccos, hc, cornerLower, mul_div_cancel_left₀ _ kp.ne']


lemma cuts_subset : cuts ⊆ arcs 0 1 ∪ arcs 1 (-1) ∪ diagonal := by
  rintro p ((⟨hy,hx⟩ | ⟨hy,hx⟩) | hp)
  · left; left
    have h : p = Wide.point (g (p 1)) (p 1) := by ext i; fin_cases i; exact hx; rfl
    rw [h]
    exact curve_cover _ hy
  · left; right
    have h : (1-p 1) ∈ Icc 0 e := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hr := curve_cover _ h
    rcases hr with ⟨x,hx',he⟩|⟨x,hx',he⟩
    · left
      refine ⟨x,hx',?_⟩
      have h0 := congrArg (fun p : Plane => p 0) he
      have h1 := congrArg (fun p : Plane => p 1) he
      simp [curve] at h0 h1
      ext i; fin_cases i
      · simp [curve,hx,r,← h0]; ring
      · simp [curve,h1]
    · right
      refine ⟨x,hx',?_⟩
      have h0 := congrArg (fun p : Plane => p 0) he
      have h1 := congrArg (fun p : Plane => p 1) he
      simp [curve] at h0 h1
      ext i; fin_cases i
      · simp [curve,hx,r,← h0]; ring
      · simp [curve,h1]
  · exact Or.inr hp

lemma diagonal_length : μH[1] diagonal = ENNReal.ofReal (√2 * (1-2*d)) := by
  have he : diagonal = (fun x => Wide.point x x) '' Icc d (1-d) := by
    ext p
    constructor
    · rintro ⟨hy,hx⟩
      refine ⟨p 1,hy,?_⟩
      ext i; fin_cases i
      · exact hx.symm
      · rfl
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,rfl⟩
  have hi : Isometry (fun x => Wide.point (x / √2) (x / √2)) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    change Real.sqrt (dist (x/√2) (y/√2) ^ 2 + dist (x/√2) (y/√2) ^ 2) = _
    rw [Real.dist_eq, ← sub_div, sq_abs, div_pow, Real.sq_sqrt (by norm_num),
      show (x-y)^2/2 + (x-y)^2/2 = (x-y)^2 by ring, Real.sqrt_sq_eq_abs, Real.dist_eq]
  have h : (fun x => Wide.point x x) '' Icc d (1-d) =
      (fun x => Wide.point (x / √2) (x / √2)) '' Icc (√2*d) (√2*(1-d)) := by
    ext p
    have ht : 0 < √2 := by positivity
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨√2*x,⟨mul_le_mul_of_nonneg_left hx.1 ht.le,mul_le_mul_of_nonneg_left hx.2 ht.le⟩,?_⟩
      simp [mul_div_cancel_left₀ _ ht.ne']
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x/√2,⟨(le_div_iff₀' ht).mpr hx.1,(div_le_iff₀' ht).mpr hx.2⟩,rfl⟩
  rw [he,h,hi.hausdorffMeasure_image (Or.inl zero_le_one),hausdorffMeasure_real,Real.volume_Icc]
  congr 1
  ring

lemma length_identity :
    4 * ((Real.pi/12) / k) + √2 * (1-2*d) = squareLength := by
  have hk : k^2 = 1 + π/3 - √3 := by unfold k; rw [sq_sqrt (by linarith [pi_gt_three,sqrt_three_bounds.2])]
  have h : √2 * cornerT = (√3 - 1)/2 := by
    rw [cornerT_eq,cornerB]
    field_simp
  unfold squareLength d
  apply (mul_right_cancel₀ kp.ne')
  field_simp [kp.ne']
  linarith

lemma cuts_upper : μH[1] cuts ≤ ENNReal.ofReal squareLength := by
  have hs : 0 ≤ (π/12)/k := div_nonneg (by positivity) kp.le
  have ht : 0 ≤ √2 * (1-2*d) := mul_nonneg (by positivity) (by linarith [ds.2])
  have h1 := (measure_union_le (μ := μH[1]) (curve 0 1 false '' interval) (curve 0 1 true '' interval)).trans
    (add_le_add (curve_upper 0 1 (by norm_num) false) (curve_upper 0 1 (by norm_num) true))
  have h2 := (measure_union_le (μ := μH[1]) (curve 1 (-1) false '' interval) (curve 1 (-1) true '' interval)).trans
    (add_le_add (curve_upper 1 (-1) (by norm_num) false) (curve_upper 1 (-1) (by norm_num) true))
  refine (measure_mono cuts_subset).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) le_rfl).trans ?_))
  rw [diagonal_length, ← ENNReal.ofReal_add hs hs, ← ENNReal.ofReal_add (add_nonneg hs hs)
    (add_nonneg hs hs), ← ENNReal.ofReal_add (add_nonneg (add_nonneg hs hs) (add_nonneg hs hs))
    ht, ← length_identity]
  apply ENNReal.ofReal_le_ofReal
  linarith

def construction : Dissection 1 where
  width := le_rfl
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

theorem construction_upper : construction.length ≤ squareLength := by
  unfold Dissection.length
  have h : μH[1] (construction.cuts ∩ interior (rectangle 1)) ≤
      ENNReal.ofReal squareLength := (measure_mono inter_subset_left).trans cuts_upper
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by linarith [square_bounds.1]))










lemma curve_length (a u : ℝ) (hu : u^2 = 1) (swap : Bool) :
    μH[1] (curve a u swap '' interval) = ENNReal.ofReal ((Real.pi/12) / k) := by
  apply le_antisymm (curve_upper a u hu swap)
  let φ := fun p : Plane => Wide.arc 1 1
    (Real.arcsin (k * (u * (p (if swap then 0 else 1) - a))))
  have hφ : ∀ t ∈ interval, φ (curve a u swap t) = Wide.arc 1 1 t := by
    intro t ht
    unfold φ
    have he : (curve a u swap t) (if swap then 0 else 1) = a + u * (Real.sin t / k) := by
      cases swap <;> rfl
    rw [he, add_sub_cancel_left, ← mul_assoc u, ← sq, hu, one_mul, mul_div_cancel₀ _ kp.ne',
      Real.arcsin_sin] <;> linarith [ht.1, ht.2,Real.pi_pos]
  have hl : LipschitzOnWith (NNReal.mk k kp.le) φ (curve a u swap '' interval) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hφ _ hx,hφ _ hy,curve_dist _ _ hu,NNReal.coe_mk,mul_div_cancel₀ _ kp.ne']
  have hi : φ '' (curve a u swap '' interval) = Wide.arc 1 1 '' interval := by
    rw [image_image]
    exact image_congr (fun x hx => hφ x hx)
  have hm := hl.hausdorffMeasure_image_le (zero_le_one : (0:ℝ) ≤ 1)
  rw [hi, ENNReal.rpow_one] at hm
  have hco : ENNReal.ofReal k = ↑(NNReal.mk k kp.le) := by
    unfold ENNReal.ofReal
    rw [Real.toNNReal_of_nonneg kp.le]
  rw [← hco] at hm
  have htop := ((curve_upper a u hu swap).trans_lt ENNReal.ofReal_lt_top).ne
  apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top htop).mp
  rw [ENNReal.toReal_ofReal (div_nonneg (by positivity) kp.le),div_le_iff₀ kp,mul_comm]
  by_contra! h
  let e := (π/12 - k * (μH[1] (curve a u swap '' interval)).toReal) / (2*(π/12))
  have he : 0 < e := div_pos (sub_pos.mpr h) (by positivity)
  have he' : e < 1 := by
    unfold e
    apply (div_lt_iff₀ (by positivity : 0 < 2*(π/12))).mpr
    linarith [mul_nonneg kp.le (ENNReal.toReal_nonneg (a := μH[1] (curve a u swap '' interval))), Real.pi_pos]
  obtain ⟨n,hn⟩ := exists_nat_gt ((π/12)/e)
  have h1 := Wide.arc_lower_partition (by norm_num : (1:ℝ)^2=1) (by norm_num : (1:ℝ)^2=1) he he' n
    (by positivity : 0 ≤ π/12) (by linarith [Real.pi_pos]) ((div_lt_iff₀ he).mp hn).le
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) (h1.trans hm)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by positivity)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal kp.le] at h2
  have h3 : e * (2*(π/12)) = π/12 - k * (μH[1] (curve a u swap '' interval)).toReal :=
    div_mul_cancel₀ _ (by positivity)
  linarith


lemma curve_bounds {t : ℝ} (ht : t ∈ interval) :
    0 ≤ Real.sin t / k ∧ Real.sin t / k ≤ d ∧ d ≤ (Real.cos t - cornerB) / k ∧
      (Real.cos t - cornerB) / k ≤ e := by
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
  have hs' := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ t by linarith [ht.1,pi_pos]) (by linarith [pi_pos]) ht.2
  have hc : cornerT + cornerB ≤ Real.cos t := by
    rw [cornerT_cos]
    exact Real.strictAntiOn_cos.antitoneOn ⟨ht.1,by linarith [ht.2,pi_pos]⟩
      ⟨by linarith [pi_pos],by linarith [pi_pos]⟩ ht.2
  exact ⟨div_nonneg hs kp.le, (div_le_div_iff_of_pos_right kp).mpr hs',
    (div_le_div_iff_of_pos_right kp).mpr (by linarith),
    (div_le_div_iff_of_pos_right kp).mpr (by linarith [Real.cos_le_one t])⟩

lemma curve_graph {t : ℝ} (ht : t ∈ interval) :
    g (Real.sin t / k) = (Real.cos t - cornerB)/k ∧
    g ((Real.cos t - cornerB)/k) = Real.sin t/k := by
  have hb := curve_bounds ht
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
  have ht' := (div_le_div_iff_of_pos_right kp).mp hb.2.1
  have hc := (div_le_div_iff_of_pos_right kp).mp hb.2.2.1
  have hc' := (div_le_div_iff_of_pos_right kp).mp hb.2.2.2
  have hcos : 0 ≤ Real.cos t := by linarith [cornerT_bounds.1,bp]
  have hh : 0 ≤ Real.cos t - cornerB := by linarith [cornerT_bounds.1]
  unfold g cornerWidth
  rw [mul_div_cancel₀ _ kp.ne', mul_div_cancel₀ _ kp.ne', abs_of_nonneg hs, abs_of_nonneg hh,
    min_eq_left (width_first ⟨hs,ht'⟩).2, min_eq_right (width_second ⟨hc,hc'⟩).2]
  unfold cornerUpper cornerLower
  rw [show 1 - Real.sin t ^ 2 = Real.cos t ^ 2 by linarith [Real.sin_sq_add_cos_sq t],
    Real.sqrt_sq hcos, sub_add_cancel,
    show 1 - Real.cos t ^ 2 = Real.sin t ^ 2 by linarith [Real.sin_sq_add_cos_sq t],Real.sqrt_sq hs,
    max_eq_right (div_nonneg hh kp.le),max_eq_right (div_nonneg hs kp.le)]
  exact ⟨rfl,rfl⟩


/-- Open parameter intervals avoid all the shared endpoints. -/
def core (a u : ℝ) (s : Bool) := curve a u s '' Ioo 0 (π/12)

lemma core_mass (a u : ℝ) (hu : u^2 = 1) (s : Bool) :
    μH[1] (core a u s) = ENNReal.ofReal ((π/12)/k) := by
  have h := curve_length a u hu s
  have hs : curve a u s '' interval ⊆ core a u s ∪
      ({curve a u s 0} ∪ {curve a u s (π/12)}) := by
    rintro _ ⟨t,ht,rfl⟩
    rcases lt_or_eq_of_le ht.1 with h1|h1
    · rcases lt_or_eq_of_le ht.2 with h2|h2
      · exact Or.inl ⟨t,⟨h1,h2⟩,rfl⟩
      · exact Or.inr (Or.inr (congrArg _ h2))
    · exact Or.inr (Or.inl (congrArg _ h1.symm))
  let := MeasureTheory.Measure.nullSingletonClass_hausdorff Plane (zero_lt_one : (0:ℝ) < 1)
  have hm := (measure_mono (μ := μH[1]) hs).trans (measure_union_le _ _)
  rw [measure_union_null (measure_singleton _) (measure_singleton _),add_zero,h] at hm
  exact le_antisymm ((measure_mono (image_mono Ioo_subset_Icc_self)).trans h.le) hm

lemma core_measurable (a u : ℝ) (hu : u^2 = 1) (s : Bool) : MeasurableSet (core a u s) := by
  have h : InjOn (curve a u s) interval := by
    intro x hx y hy hxy
    have hs := congrArg (fun p : Plane => p (if s then 0 else 1)) hxy
    have he : ∀ t, (curve a u s t) (if s then 0 else 1) = a + u * (Real.sin t / k) := by
      intro t; cases s <;> rfl
    dsimp at hs
    rw [he, he] at hs
    have hu' : u ≠ 0 := by intro h; rw [h] at hu; norm_num at hu
    have h1 := mul_left_cancel₀ hu' (add_left_cancel hs)
    have h2 := (div_left_inj₀ kp.ne').mp h1
    exact Real.strictMonoOn_sin.injOn (by constructor <;> linarith [hx.1,hx.2,pi_pos])
      (by constructor <;> linarith [hy.1,hy.2,pi_pos]) h2
  have hi : core a u s = (curve a u s '' interval) \ ({curve a u s 0} ∪ {curve a u s (π/12)}) := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,Ioo_subset_Icc_self hx,rfl⟩, fun hp => by
        rcases hp with h0|h0
        · exact hx.1.ne' (h (Ioo_subset_Icc_self hx) ⟨le_rfl,by positivity⟩ h0)
        · exact hx.2.ne (h (Ioo_subset_Icc_self hx) ⟨by positivity,le_rfl⟩ h0)⟩
    · rintro ⟨⟨x,hx,rfl⟩,hne⟩
      exact ⟨x,⟨lt_of_le_of_ne hx.1 (fun he => hne (Or.inl (congrArg _ he.symm))),
        lt_of_le_of_ne hx.2 (fun he => hne (Or.inr (congrArg _ he)))⟩,rfl⟩
  rw [hi]
  exact ((show IsCompact interval from isCompact_Icc).image (curve_continuous a u s)).measurableSet.diff
    ((measurableSet_singleton _).union (measurableSet_singleton _))




lemma core_coords {t : ℝ} (ht : t ∈ Ioo (0:ℝ) (π/12)) :
    0 < sin t/k ∧ sin t/k < d ∧ d < (cos t - cornerB)/k ∧ (cos t - cornerB)/k < e := by
  have hs := Real.strictMonoOn_sin (show 0 ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith [pi_pos])
    ⟨by linarith [pi_pos,ht.1],by linarith [pi_pos,ht.2]⟩ ht.1
  rw [sin_zero] at hs
  have hs' := Real.strictMonoOn_sin (show t ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith [pi_pos,ht.1,ht.2])
    ⟨by linarith [pi_pos],by linarith [pi_pos]⟩ ht.2
  have hc := Real.strictAntiOn_cos (show t ∈ Icc 0 π from ⟨ht.1.le, by linarith [pi_pos,ht.2]⟩)
    ⟨by linarith [pi_pos],by linarith [pi_pos]⟩ ht.2
  rw [← cornerT_cos] at hc
  have hc' := Real.strictAntiOn_cos (show 0 ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    ⟨ht.1.le,by linarith [pi_pos,ht.2]⟩ ht.1
  rw [cos_zero] at hc'
  exact ⟨div_pos hs kp, (div_lt_div_iff_of_pos_right kp).mpr hs',
    (div_lt_div_iff_of_pos_right kp).mpr (by linarith),
    (div_lt_div_iff_of_pos_right kp).mpr (by linarith)⟩

lemma core_left (s : Bool) : core 0 1 s ⊆ lowCut ∩ interior (rectangle 1) := by
  rw [interior_eq]
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨ha,hb,hc,hd⟩ := core_coords ht
  have he := curve_graph (Ioo_subset_Icc_self ht)
  cases s <;> simp [curve,lowCut,Wide.strip,he.1,he.2]
  all_goals grind [es,ds]

lemma core_right (s : Bool) : core 1 (-1) s ⊆ highCut ∩ interior (rectangle 1) := by
  rw [interior_eq]
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨ha,hb,hc,hd⟩ := core_coords ht
  have he := curve_graph (Ioo_subset_Icc_self ht)
  cases s <;> simp [curve,highCut,Wide.strip,r,sub_eq_add_neg,he.1]
  all_goals grind [es,ds]

lemma cores_disjoint (a u : ℝ) (hu : u ≠ 0) : Disjoint (core a u false) (core a u true) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
  have h : a + u * ((cos y - cornerB)/k) = a + u * (sin x / k) :=
    congrArg (fun p : Plane => p 1) hxy
  have he := mul_left_cancel₀ hu (add_left_cancel h)
  linarith [(core_coords hy).2.2.1,(core_coords hx).2.1]

lemma low_high : Disjoint lowCut highCut := by
  rw [Set.disjoint_left]
  rintro p ⟨h,h'⟩ ⟨ha,ha'⟩
  have h1 := g_sep (y := p 1) ⟨h.1,ha.2⟩
  linarith

lemma diagonal_inside : diagonal ⊆ cuts ∩ interior (rectangle 1) := by
  rw [interior_eq]
  rintro p ⟨h,h'⟩
  refine ⟨Or.inr ⟨h,h'⟩,⟨⟨by linarith [h.1,ds.1], by linarith [h.2,ds.1]⟩,
    ⟨by linarith [h.1,ds.1], by linarith [h.2,ds.1]⟩⟩⟩

lemma diagonal_separate (s : Bool) :
    Disjoint (core 0 1 s) diagonal ∧ Disjoint (core 1 (-1) s) diagonal := by
  constructor <;> rw [Set.disjoint_left] <;> rintro _ ⟨x,hx,rfl⟩ ⟨_,he⟩
  all_goals cases s <;> simp [curve] at he <;> linarith [(core_coords hx).2.2.1,(core_coords hx).2.1]




theorem construction_length : construction.length = squareLength := by
  let l := core 0 1 false ∪ core 0 1 true
  let h := core 1 (-1) false ∪ core 1 (-1) true
  have ls : l ⊆ lowCut ∩ interior (rectangle 1) := union_subset (core_left false) (core_left true)
  have hs : h ⊆ highCut ∩ interior (rectangle 1) := union_subset (core_right false) (core_right true)
  have hd : Disjoint l h := by
    rw [Set.disjoint_left]
    intro p hp hq
    exact Set.disjoint_left.mp low_high (ls hp).1 (hs hq).1
  have hdiag : Disjoint (l ∪ h) diagonal :=
    Disjoint.union_left ((diagonal_separate false).1.union_left (diagonal_separate true).1)
      ((diagonal_separate false).2.union_left (diagonal_separate true).2)
  have hm : MeasurableSet diagonal := by
    have h0 : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 _ 1
    exact ((isClosed_Icc.preimage h1).inter (isClosed_eq h0 h1)).measurableSet
  have hsub : l ∪ h ∪ diagonal ⊆ cuts ∩ interior (rectangle 1) := by
    rintro p ((hp|hp)|hp)
    · exact ⟨Or.inl (Or.inl (ls hp).1), (ls hp).2⟩
    · exact ⟨Or.inl (Or.inr (hs hp).1), (hs hp).2⟩
    · exact diagonal_inside hp
  have he := measure_mono (μ := μH[1]) hsub
  rw [measure_union hdiag hm,measure_union hd ((core_measurable 1 (-1) (by norm_num) false).union
    (core_measurable 1 (-1) (by norm_num) true)), diagonal_length] at he
  unfold l h at he
  rw [measure_union (cores_disjoint 0 1 (by norm_num)) (core_measurable 0 1 (by norm_num) true),
    measure_union (cores_disjoint 1 (-1) (by norm_num)) (core_measurable 1 (-1) (by norm_num) true),
    core_mass 0 1 (by norm_num) false, core_mass 0 1 (by norm_num) true,
    core_mass 1 (-1) (by norm_num) false, core_mass 1 (-1) (by norm_num) true] at he
  have hs0 : 0 ≤ (π/12)/k := div_nonneg (by positivity) kp.le
  have ht : 0 ≤ √2 * (1-2*d) := mul_nonneg (by positivity) (by linarith [ds.2])
  rw [← ENNReal.ofReal_add hs0 hs0, ← ENNReal.ofReal_add (add_nonneg hs0 hs0)
    (add_nonneg hs0 hs0), ← ENNReal.ofReal_add (add_nonneg (add_nonneg hs0 hs0) (add_nonneg hs0 hs0))
    ht, show (π/12/k + π/12/k) + (π/12/k + π/12/k) = 4*(π/12/k) by ring, length_identity] at he
  apply le_antisymm construction_upper
  have htop := ((measure_mono (μ := μH[1]) (inter_subset_left (s := cuts)
    (t := interior (rectangle 1)))).trans_lt construction.finiteLength).ne
  exact (ENNReal.toReal_ofReal (by linarith [square_bounds.1] : 0 ≤ squareLength)).symm.trans_le
    (ENNReal.toReal_mono htop he)

end
end Ritangle2020.Square



