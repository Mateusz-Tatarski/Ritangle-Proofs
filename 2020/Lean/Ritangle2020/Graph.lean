module

public import Ritangle2020.Problem
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Compact sets at the start of the graph reduction

The initial cover in Lemma 3.1 is obtained by increasing each diameter
by a geometrically decreasing amount. No regularity of the cuts is used.
-/

namespace Ritangle2020
open Set MeasureTheory Metric
open scoped ENNReal
noncomputable section

private theorem small_diameters {S : Set Plane} (hs : μH[1] S < ∞)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : ℕ → Set Plane, S ⊆ ⋃ n, f n ∧
      (∀ n, ediam (f n) ≤ ENNReal.ofReal δ) ∧
      ∑' n, ediam (f n) < μH[1] S + 1 := by
  have hh : μH[1] S < μH[1] S + 1 := ENNReal.lt_add_right hs.ne one_ne_zero
  conv_lhs at hh => rw [Measure.hausdorffMeasure_apply]
  have h : (⨅ (t : ℕ → Set Plane) (_ : S ⊆ ⋃ n, t n)
      (_ : ∀ n, ediam (t n) ≤ ENNReal.ofReal δ),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (1:ℝ)) < μH[1] S + 1 :=
    by
      refine lt_of_le_of_lt ?_ hh
      refine le_iSup_of_le (ENNReal.ofReal δ) ?_
      exact le_iSup_of_le (ENNReal.ofReal_pos.mpr hδ) le_rfl
  obtain ⟨f, h⟩ := iInf_lt_iff.mp h
  obtain ⟨hc, h⟩ := iInf_lt_iff.mp h
  obtain ⟨hd, h⟩ := iInf_lt_iff.mp h
  refine ⟨f, hc, hd, ?_⟩
  refine lt_of_le_of_lt (tsum_le_tsum (fun n => ?_)) h
  by_cases hn : (f n).Nonempty
  · simp [iSup_pos hn]
  · simp [Set.not_nonempty_iff_eq_empty.mp hn]

/-- Every nonempty compact set of finite length has arbitrarily fine finite
covers by open balls centred on the set, with uniformly bounded sum of radii. -/
theorem finite_ball_cover {S : Set Plane} (hs : IsCompact S) (hne : S.Nonempty)
    (hlen : μH[1] S < ∞) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t : Finset ℕ) (c : ℕ → Plane) (r : ℕ → ℝ),
      (∀ n, c n ∈ S) ∧ (∀ n, 0 < r n ∧ r n ≤ 2*δ) ∧
      S ⊆ ⋃ n ∈ t, ball (c n) (r n) ∧
      ∑ n ∈ t, r n ≤ (μH[1] S).toReal + 1 + δ := by
  obtain ⟨f,hf,hd,hsum⟩ := small_diameters hlen hδ
  classical
  let c (n : ℕ) : Plane :=
    if h : (S ∩ f n).Nonempty then h.some else hne.some
  have hc : ∀ n, c n ∈ S := by
    intro n
    unfold c
    split
    · next h => exact h.some_mem.1
    · exact hne.some_mem
  let e := fun n : ℕ => δ/2 * (1/2:ℝ)^n
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  let r := fun n => (ediam (f n)).toReal + e n
  have hr : ∀ n, 0 < r n ∧ r n ≤ 2*δ := by
    intro n
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hd n)
    rw [ENNReal.toReal_ofReal hδ.le] at hm
    have hv : e n ≤ δ/2 := by
      dsimp [e]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    dsimp [r]
    exact ⟨add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (he n), by linarith⟩
  have hcover : S ⊆ ⋃ n, ball (c n) (r n) := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hf hx)
    have hn' : (S ∩ f n).Nonempty := ⟨x, hx, hn⟩
    have hp : c n ∈ f n := by
      rw [show c n = hn'.some by simp [c, hn']]
      exact hn'.some_mem.2
    have hdist := ENNReal.toReal_mono ((hd n).trans_lt ENNReal.ofReal_lt_top).ne
      (edist_le_ediam_of_mem hn hp)
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hdist
    exact mem_iUnion.mpr ⟨n, mem_ball.mpr (lt_add_of_le_of_pos hdist (he n))⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover _ (fun _ => isOpen_ball) hcover
  refine ⟨t,c,r,hc,hr,ht,?_⟩
  have hfin : μH[1] S + 1 < ∞ := ENNReal.add_lt_top.mpr ⟨hlen, ENNReal.one_lt_top⟩
  have hdiam := ENNReal.toReal_mono hfin.ne ((sum_le_tsum t).trans hsum.le)
  rw [ENNReal.toReal_add hlen.ne ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_sum (fun n _ => ((hd n).trans_lt ENNReal.ofReal_lt_top).ne)] at hdiam
  have hE := (summable_geometric_two.mul_left (δ/2)).sum_le_tsum t (fun n _ => (he n).le)
  rw [tsum_mul_left, tsum_geometric_two] at hE
  dsimp [r]
  rw [Finset.sum_add_distrib]
  change ∑ n ∈ t, e n ≤ δ/2 * 2 at hE
  linarith

private def corner (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

private theorem rectangle_closed (a : ℝ) : IsClosed (rectangle a) := by
  have x : Continuous (fun p : Plane => p 0) := by fun_prop
  have y : Continuous (fun p : Plane => p 1) := by fun_prop
  exact (isClosed_le continuous_const x).inter ((isClosed_le x continuous_const).inter
    ((isClosed_le continuous_const y).inter (isClosed_le y continuous_const)))

private theorem rectangle_compact (a : ℝ) (ha : 1 ≤ a) : IsCompact (rectangle a) := by
  apply (isCompact_closedBall (0:Plane) (a+1)).of_isClosed_subset (rectangle_closed a)
  intro p hp
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp.1, abs_of_nonneg hp.2.2.1, Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith [hp.1,hp.2.1,hp.2.2.1,hp.2.2.2]⟩

private theorem on_horizontal {a : ℝ} (ha : 1 ≤ a) {p : Plane}
    (h₀ : 0 ≤ p 0) (h₁ : p 0 ≤ a) :
    p ∈ segment ℝ (corner 0 (p 1)) (corner a (p 1)) := by
  rw [segment_eq_image]
  have h : 0 < a := by linarith
  refine ⟨p 0 / a, ⟨div_nonneg h₀ h.le, (div_le_one h).mpr h₁⟩, ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [corner, div_mul_cancel₀ _ h.ne']; ring

private theorem on_vertical {p : Plane} (h₀ : 0 ≤ p 1) (h₁ : p 1 ≤ 1) :
    p ∈ segment ℝ (corner (p 0) 0) (corner (p 0) 1) := by
  rw [segment_eq_image]
  refine ⟨p 1, ⟨h₀,h₁⟩, ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [corner]; ring

private theorem wall_cover (a : ℝ) (ha : 1 ≤ a) :
    frontier (rectangle a) ⊆
      (segment ℝ (corner 0 0) (corner a 0) ∪ segment ℝ (corner 0 1) (corner a 1)) ∪
      (segment ℝ (corner 0 0) (corner 0 1) ∪ segment ℝ (corner a 0) (corner a 1)) := by
  intro p hp
  have h := frontier_subset_closure hp
  rw [(rectangle_closed a).closure_eq] at h
  have x : Continuous (fun p : Plane => p 0) := by fun_prop
  have y : Continuous (fun p : Plane => p 1) := by fun_prop
  by_cases h₀ : p 0 = 0
  · right; left
    simpa only [h₀] using on_vertical h.2.2.1 h.2.2.2
  by_cases h₁ : p 0 = a
  · right; right
    simpa only [h₁] using on_vertical h.2.2.1 h.2.2.2
  by_cases h₂ : p 1 = 0
  · left; left
    simpa only [h₂] using on_horizontal ha h.1 h.2.1
  by_cases h₃ : p 1 = 1
  · left; right
    simpa only [h₃] using on_horizontal ha h.1 h.2.1
  have ho : IsOpen {q : Plane | 0 < q 0 ∧ q 0 < a ∧ 0 < q 1 ∧ q 1 < 1} :=
    (isOpen_lt (continuous_const (y := (0:ℝ))) x).inter ((isOpen_lt x (continuous_const (y := a))).inter
      ((isOpen_lt (continuous_const (y := (0:ℝ))) y).inter (isOpen_lt y (continuous_const (y := (1:ℝ))))))
  exfalso
  apply hp.2
  refine interior_maximal ?_ ho ?_
  · exact fun q hq => ⟨hq.1.le,hq.2.1.le,hq.2.2.1.le,hq.2.2.2.le⟩
  exact ⟨lt_of_le_of_ne h.1 (Ne.symm h₀), lt_of_le_of_ne h.2.1 h₁,
    lt_of_le_of_ne h.2.2.1 (Ne.symm h₂), lt_of_le_of_ne h.2.2.2 h₃⟩

private theorem finite_union {S T : Set Plane} (hS : μH[1] S < ∞) (hT : μH[1] T < ∞) :
    μH[1] (S ∪ T) < ∞ :=
  (measure_union_le S T).trans_lt (ENNReal.add_lt_top.mpr ⟨hS,hT⟩)

theorem walls_finite_length (a : ℝ) (ha : 1 ≤ a) : μH[1] (frontier (rectangle a)) < ∞ := by
  have h (p q : Plane) : μH[1] (segment ℝ p q) < ∞ := by
    rw [hausdorffMeasure_segment]
    exact edist_lt_top p q
  exact (measure_mono (wall_cover a ha)).trans_lt
    (finite_union (finite_union (h _ _) (h _ _)) (finite_union (h _ _) (h _ _)))

/-- The closed set used for the graph extraction, including the free walls. -/
def Dissection.supportSet {a : ℝ} (D : Dissection a) : Set Plane :=
  D.cuts ∪ frontier (rectangle a)

theorem Dissection.support_compact {a : ℝ} (D : Dissection a) : IsCompact D.supportSet := by
  apply (rectangle_compact a D.width).of_isClosed_subset (D.closed.union isClosed_frontier)
  exact union_subset D.contained (frontier_subset_closure.trans (rectangle_closed a).closure_eq.subset)

theorem Dissection.support_length {a : ℝ} (D : Dissection a) : μH[1] D.supportSet < ∞ :=
  finite_union D.finiteLength (walls_finite_length a D.width)

/-- A set of finite length has zero area in the Euclidean plane. -/
theorem finite_length_zero_area {S : Set Plane} (hs : μH[1] S < ∞) : volume S = 0 := by
  let f : Plane → ℝ × ℝ := fun x => (x 0, x 1)
  have hf : MeasurePreserving f volume volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp
      (PiLp.volume_preserving_ofLp (Fin 2))
  have hl : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Prod.dist_eq, NNReal.coe_one, one_mul, max_le_iff]
    exact ⟨PiLp.dist_apply_le x y 0, PiLp.dist_apply_le x y 1⟩
  have hzero := (Measure.hausdorffMeasure_zero_or_top (by norm_num : (1:ℝ) < 2) S).resolve_right hs.ne
  have harea := hl.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2) S
  rw [hausdorffMeasure_prod_real, hzero, mul_zero] at harea
  have hnull : volume (f '' S) = 0 := le_antisymm harea bot_le
  apply le_antisymm _ bot_le
  calc
    volume S ≤ volume (f ⁻¹' (f '' S)) := measure_mono (subset_preimage_image _ _)
    _ = volume (f '' S) := hf.measure_preimage (NullMeasurableSet.of_null hnull)
    _ = 0 := hnull

theorem Dissection.support_area_zero {a : ℝ} (D : Dissection a) : volume D.supportSet = 0 :=
  finite_length_zero_area D.support_length

theorem Dissection.piece_outside_support {a : ℝ} (D : Dissection a) (i : Fin 4) :
    D.pieces i ⊆ D.supportSetᶜ := by
  intro p hp
  have h : p ∈ interior (rectangle a) \ D.cuts :=
    D.cover ▸ mem_iUnion.mpr ⟨i,hp⟩
  exact fun hz => hz.elim h.2 (fun hw => hw.2 h.1)

/-- Four distinct marks can be chosen away from the cuts and walls. -/
theorem Dissection.exists_marks {a : ℝ} (D : Dissection a) :
    ∃ p : Fin 4 → Plane, Function.Injective p ∧ ∀ i, p i ∈ D.pieces i ∧ p i ∉ D.supportSet := by
  have hn (i : Fin 4) : (D.pieces i).Nonempty := by
    apply ne_empty_iff_nonempty.mp
    intro he
    have h := D.equalArea i
    rw [he, measure_empty] at h
    exact (ENNReal.ofReal_pos.mpr (by linarith [D.width] : 0 < a/4)).ne h
  refine ⟨fun i => (hn i).some, ?_, fun i => ⟨(hn i).some_mem,
    D.piece_outside_support i (hn i).some_mem⟩⟩
  intro i j hij
  by_contra h
  change (hn i).some = (hn j).some at hij
  exact Set.disjoint_left.mp (D.disjoint h) (hn i).some_mem (hij.symm ▸ (hn j).some_mem)

/-- The small balls can be chosen to avoid any finite family of marks. -/
theorem Dissection.cover_avoiding_marks {a : ℝ} (D : Dissection a) (p : Fin 4 → Plane)
    (hp : ∀ i, p i ∉ D.supportSet) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ (t : Finset ℕ) (c : ℕ → Plane) (r : ℕ → ℝ),
      (∀ n, c n ∈ D.supportSet) ∧ (∀ n, 0 < r n ∧ r n ≤ 2*δ) ∧
      D.supportSet ⊆ ⋃ n ∈ t, ball (c n) (r n) ∧
      (∑ n ∈ t, r n ≤ (μH[1] D.supportSet).toReal + 2) ∧
      (∀ i n, p i ∉ closedBall (c n) (r n)) := by
  have hn : D.supportSet.Nonempty := by
    refine ⟨0, Or.inr ⟨subset_closure ?_, ?_⟩⟩
    · exact ⟨le_rfl, by simpa using (show 0 ≤ a by linarith [D.width]), le_rfl, zero_le_one⟩
    · intro h
      obtain ⟨e,he,he'⟩ := Metric.isOpen_iff.mp isOpen_interior _ h
      let q := corner (-e/2) 0
      have hq : q ∈ ball (0:Plane) e := by
        rw [mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [q, corner, Real.sqrt_sq_eq_abs, abs_of_pos he, abs_of_pos (show 0 < e/2 by linarith)]
        linarith
      have hq' := (interior_subset (he' hq) : q ∈ rectangle a)
      have hq0 : 0 ≤ -e/2 := hq'.1
      linarith
  choose ε hε hs using fun i => Metric.isOpen_iff.mp D.support_compact.isClosed.isOpen_compl
    (p i) (hp i)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ ε Finset.univ_nonempty
  let b := min δ (ε i / 4)
  have hb : 0 < b := lt_min hδ (by linarith [hε i])
  obtain ⟨t,c,r,hc,hr,ht,hR⟩ := finite_ball_cover D.support_compact hn D.support_length hb
  have hbd : b ≤ δ := min_le_left _ _
  refine ⟨t,c,r,hc,fun n => ⟨(hr n).1, by linarith [(hr n).2]⟩, ht, by linarith, ?_⟩
  intro j n hm
  have hdist := mem_closedBall.mp hm
  have hv : b ≤ ε i / 4 := min_le_right _ _
  have hl : dist (c n) (p j) < ε j := by
    rw [dist_comm]
    linarith [hi j (Finset.mem_univ j), (hr n).2]
  exact hs j (mem_ball.mpr hl) (hc n)

/-- The four given pieces are precisely the components of the open rectangle
minus the cuts. -/
theorem Dissection.piece_component {a : ℝ} (D : Dissection a) (i : Fin 4)
    {p : Plane} (hp : p ∈ D.pieces i) :
    connectedComponentIn (interior (rectangle a) \ D.cuts) p = D.pieces i := by
  have hpiece : D.pieces i ⊆ interior (rectangle a) \ D.cuts := by
    rw [← D.cover]
    exact subset_iUnion D.pieces i
  refine Subset.antisymm ?_ ((D.connected i).isPreconnected.subset_connectedComponentIn hp hpiece)
  let U := ⋃ j : {j : Fin 4 // j ≠ i}, D.pieces j
  have ho : IsOpen U := isOpen_iUnion (fun j => D.isOpen j)
  have hdis : Disjoint (D.pieces i) U := by
    rw [disjoint_iUnion_right]
    exact fun j => D.disjoint (Ne.symm j.property)
  refine IsPreconnected.subset_left_of_subset_union (D.isOpen i) ho hdis ?_
    ⟨p, mem_connectedComponentIn (hpiece hp), hp⟩ isPreconnected_connectedComponentIn
  intro x hx
  have h := connectedComponentIn_subset _ _ hx
  rw [← D.cover] at h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  by_cases e : j = i
  · exact Or.inl (e ▸ hj)
  · exact Or.inr (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)

/-- Faces of a reduced cut set, indexed by the points off the cuts. -/
def innerFaces (a : ℝ) (G : Set Plane) : Set (Set Plane) :=
  (fun p => connectedComponentIn (interior (rectangle a) \ G) p) ''
    (interior (rectangle a) \ G)

private theorem Dissection.piece_subset_reduced {a : ℝ} (D : Dissection a)
    {G : Set Plane} (hG : G ⊆ D.supportSet) (i : Fin 4) :
    D.pieces i ⊆ interior (rectangle a) \ G := by
  intro x hx
  have h : x ∈ interior (rectangle a) \ D.cuts := D.cover ▸ mem_iUnion.mpr ⟨i,hx⟩
  exact ⟨h.1,fun hg => D.piece_outside_support i hx (hG hg)⟩

/-- Every open face of a reduction contains one of the original marks. -/
theorem Dissection.reduced_faces {a : ℝ} (D : Dissection a)
    {G : Set Plane} (hG : G ⊆ D.supportSet) (hc : IsClosed G)
    {p : Fin 4 → Plane} (hp : ∀ i, p i ∈ D.pieces i) :
    innerFaces a G = range (fun i => connectedComponentIn (interior (rectangle a) \ G) (p i)) := by
  let U := interior (rectangle a) \ G
  ext E
  constructor
  · rintro ⟨x,hx,rfl⟩
    let B := connectedComponentIn U x
    have ho : IsOpen B := (isOpen_interior.sdiff hc).connectedComponentIn
    have hb : B.Nonempty := ⟨x,mem_connectedComponentIn hx⟩
    have hp' : 0 < volume B := ho.measure_pos volume hb
    have hn : ¬B ⊆ D.supportSet := fun h => hp'.ne' (measure_mono_null h D.support_area_zero)
    obtain ⟨y,hy,hys⟩ := not_subset.mp hn
    have hy' : y ∈ interior (rectangle a) \ D.cuts :=
      ⟨(connectedComponentIn_subset U x hy).1,fun h => hys (Or.inl h)⟩
    rw [← D.cover] at hy'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy'
    have hyi : D.pieces i ⊆ connectedComponentIn U y :=
      (D.connected i).isPreconnected.subset_connectedComponentIn hi (D.piece_subset_reduced hG i)
    have eq : connectedComponentIn U x = connectedComponentIn U y := connectedComponentIn_eq hy
    exact ⟨i, (connectedComponentIn_eq (hyi (hp i))).symm.trans eq.symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨p i,D.piece_subset_reduced hG i (hp i),rfl⟩

theorem Dissection.reduced_faces_card {a : ℝ} (D : Dissection a)
    {G : Set Plane} (hG : G ⊆ D.supportSet) (hc : IsClosed G) :
    (innerFaces a G).Finite ∧ (innerFaces a G).ncard ≤ 4 := by
  obtain ⟨p,_,hp⟩ := D.exists_marks
  rw [D.reduced_faces hG hc (fun i => (hp i).1)]
  refine ⟨finite_range _, ?_⟩
  have h := Set.ncard_image_le (s := (univ : Set (Fin 4)))
    (f := fun i => connectedComponentIn (interior (rectangle a) \ G) (p i))
  simpa using h

/-- Separation of the four marks suffices to preserve each region up to a null set. -/
theorem Dissection.reduced_agreement {a : ℝ} (D : Dissection a)
    {G : Set Plane} (hG : G ⊆ D.supportSet)
    {p : Fin 4 → Plane} (hp : ∀ i, p i ∈ D.pieces i)
    (hsep : Function.Injective (fun i => connectedComponentIn (interior (rectangle a) \ G) (p i)))
    (i : Fin 4) :
    let E := connectedComponentIn (interior (rectangle a) \ G) (p i)
    D.pieces i ⊆ E ∧ E \ D.pieces i ⊆ D.supportSet ∧ volume E = ENNReal.ofReal (a/4) := by
  let U := interior (rectangle a) \ G
  let E := connectedComponentIn U (p i)
  have hsub : D.pieces i ⊆ E :=
    (D.connected i).isPreconnected.subset_connectedComponentIn (hp i) (D.piece_subset_reduced hG i)
  have hdif : E \ D.pieces i ⊆ D.supportSet := by
    intro x hx
    by_contra h
    have hx' : x ∈ interior (rectangle a) \ D.cuts :=
      ⟨(connectedComponentIn_subset U (p i) hx.1).1,fun h' => h (Or.inl h')⟩
    rw [← D.cover] at hx'
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx'
    have hji : D.pieces j ⊆ connectedComponentIn U x :=
      (D.connected j).isPreconnected.subset_connectedComponentIn hj (D.piece_subset_reduced hG j)
    have heq : i = j := hsep ((connectedComponentIn_eq hx.1).trans (connectedComponentIn_eq (hji (hp j))))
    exact hx.2 (heq.symm ▸ hj)
  refine ⟨hsub,hdif,?_⟩
  rw [← D.equalArea i]
  refine le_antisymm ?_ (measure_mono hsub)
  calc
    volume E = volume (E \ D.supportSet) := (measure_sdiff_null D.support_area_zero).symm
    _ ≤ volume (D.pieces i) := measure_mono (fun x hx => by
      by_contra h
      exact hx.2 (hdif ⟨hx.1,h⟩))

/-- A compact separator for each pair of marks suffices. In particular, each
separator may be the image of a closed loop. Their union with the walls
has exactly the prescribed faces up to sets of area zero. -/
theorem Dissection.union_of_separators {a : ℝ} (D : Dissection a)
    {p : Fin 4 → Plane} (hp : ∀ i, p i ∈ D.pieces i)
    (T : Fin 4 → Fin 4 → Set Plane)
    (ht : ∀ i j, IsCompact (T i j)) (hs : ∀ i j, T i j ⊆ D.supportSet)
    (hsep : ∀ i j, i ≠ j → p j ∉ connectedComponentIn (T i j)ᶜ (p i)) :
    let G := frontier (rectangle a) ∪ ⋃ i, ⋃ j, T i j
    IsCompact G ∧ G ⊆ D.supportSet ∧ (innerFaces a G).ncard = 4 ∧
      ∀ i, let E := connectedComponentIn (interior (rectangle a) \ G) (p i)
           D.pieces i ⊆ E ∧ E \ D.pieces i ⊆ D.supportSet ∧
             volume E = ENNReal.ofReal (a / 4) := by
  let G := frontier (rectangle a) ∪ ⋃ i, ⋃ j, T i j
  have hgc : IsCompact G :=
    ((rectangle_compact a D.width).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (rectangle_closed a).closure_eq.subset)).union
        (isCompact_iUnion fun i => isCompact_iUnion (ht i))
  have hg : G ⊆ D.supportSet := union_subset subset_union_right
    (iUnion_subset fun i => iUnion_subset (hs i))
  let U := interior (rectangle a) \ G
  have hi : Function.Injective (fun i => connectedComponentIn U (p i)) := by
    intro i j he
    by_contra hij
    have hi' := mem_connectedComponentIn (D.piece_subset_reduced hg i (hp i))
    have hj' := mem_connectedComponentIn (D.piece_subset_reduced hg j (hp j))
    have hm : connectedComponentIn U (p i) ⊆ (T i j)ᶜ := by
      intro x hx hx'
      apply (connectedComponentIn_subset U (p i) hx).2
      exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j,hx'⟩⟩)
    change connectedComponentIn U (p i) = connectedComponentIn U (p j) at he
    exact hsep i j hij (isPreconnected_connectedComponentIn.subset_connectedComponentIn hi' hm
      (he.symm ▸ hj'))
  refine ⟨hgc,hg,?_,D.reduced_agreement hg hp hi⟩
  rw [D.reduced_faces hg hgc.isClosed hp, Set.ncard_range_of_injective hi, Nat.card_fin]

open scoped unitInterval

/-- Separation by a compact curve is equivalent to meeting every path
between the two marks. -/
theorem curve_separates_iff {p q : Plane} (γ : BoundedContinuousFunction unitInterval Plane) :
    q ∉ connectedComponentIn (range γ)ᶜ p ↔
      ∀ α : Path p q, ∃ s t : unitInterval, γ s = α t := by
  constructor
  · intro h α
    by_contra hm
    have hsub : range α ⊆ (range γ)ᶜ := by
      rintro x ⟨t,rfl⟩ ⟨s,hs⟩
      exact hm ⟨s,t,hs⟩
    have hc := (isConnected_range α.continuous).isPreconnected.subset_connectedComponentIn
      (show p ∈ range α from ⟨0,α.source⟩) hsub
    exact h (hc ⟨1,α.target⟩)
  · intro h hq
    have hp := connectedComponentIn_subset _ _ hq
    have hpc : p ∈ connectedComponentIn (range γ)ᶜ p := by
      by_contra h'
      have he : p ∉ (range γ)ᶜ := fun hp' => h' (mem_connectedComponentIn hp')
      exact (connectedComponentIn_eq_empty he ▸ hq : q ∈ (∅ : Set Plane))
    have ho : IsOpen (connectedComponentIn (range γ)ᶜ p) :=
      (isCompact_range γ.continuous).isClosed.isOpen_compl.connectedComponentIn
    have hd := ho.isConnected_iff_isPathConnected.mp
      ⟨⟨p,hpc⟩,isPreconnected_connectedComponentIn⟩
    obtain ⟨α,hα⟩ := hd.joinedIn p hpc q hq
    obtain ⟨s,t,he⟩ := h α
    exact connectedComponentIn_subset _ _ (hα t) ⟨s,he⟩

private theorem closed_meeting_path {p q : Plane} (α : Path p q) :
    IsClosed {γ : BoundedContinuousFunction unitInterval Plane | ∃ s t : unitInterval, γ s = α t} := by
  let B := {z : (BoundedContinuousFunction unitInterval Plane) × unitInterval | z.1 z.2 ∈ range α}
  have hb : IsClosed B :=
    (isCompact_range α.continuous).isClosed.preimage
      (show Continuous (fun z : (BoundedContinuousFunction unitInterval Plane) × unitInterval => z.1 z.2) by fun_prop)
  have he : {γ : BoundedContinuousFunction unitInterval Plane | ∃ s t : unitInterval, γ s = α t} = Prod.fst '' B := by
    ext γ
    constructor
    · rintro ⟨s,t,ht⟩
      exact ⟨(γ,s), ⟨t,ht.symm⟩, rfl⟩
    · rintro ⟨⟨γ,s⟩,⟨t,ht⟩,rfl⟩
      exact ⟨s,t,ht.symm⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace B hb

/-- The separating-loop condition is closed under uniform convergence. -/
theorem closed_separation (p q : Plane) :
    IsClosed {γ : BoundedContinuousFunction unitInterval Plane | q ∉ connectedComponentIn (range γ)ᶜ p} := by
  simp_rw [curve_separates_iff, Set.ofPred_forall]
  exact isClosed_iInter closed_meeting_path

def separatingLoops (S : Set Plane) (p q : Plane) (K : NNReal) :
    Set (BoundedContinuousFunction unitInterval Plane) :=
  {γ | LipschitzWith K γ ∧ (∀ t, γ t ∈ S) ∧ γ 0 = γ 1 ∧ q ∉ connectedComponentIn (range γ)ᶜ p}

/-- Arzelà–Ascoli for separating loops with a common Lipschitz bound. -/
theorem compact_separatingLoops {S : Set Plane} (hs : IsCompact S)
    (p q : Plane) (K : NNReal) : IsCompact (separatingLoops S p q K) := by
  apply BoundedContinuousFunction.arzela_ascoli₂ S hs
  · have hl : IsClosed {γ : BoundedContinuousFunction unitInterval Plane | LipschitzWith K γ} :=
      (isClosed_setOfPred_lipschitzWith (α := unitInterval) (β := Plane) K).preimage
        (BoundedContinuousFunction.continuous_coe (α := unitInterval) (β := Plane))
    have hm : IsClosed {γ : BoundedContinuousFunction unitInterval Plane | ∀ t, γ t ∈ S} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun t => hs.isClosed.preimage (by fun_prop)
    exact hl.inter (hm.inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter (closed_separation p q)))
  · exact fun _ x hf => hf.2.1 x
  · refine Metric.equicontinuous_of_continuity_modulus (fun x => K*x) ?_ _
      (fun x y f => f.property.1.dist_le_mul x y)
    simpa using (show Continuous (fun x : ℝ => (K:ℝ)*x) by fun_prop).tendsto 0

/-- Any uniformly Lipschitz sequence of separating loops approaching
a compact set yields a separating loop in that set. -/
theorem limit_separatingLoop {S : Set Plane} (hs : IsCompact S)
    (p q : Plane) (K : NNReal)
    (γ : ℕ → BoundedContinuousFunction unitInterval Plane)
    (hL : ∀ n, LipschitzWith K (γ n))
    (hloop : ∀ n, γ n 0 = γ n 1)
    (hsep : ∀ n, q ∉ connectedComponentIn (range (γ n))ᶜ p)
    (δ : ℕ → ℝ) (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hδ' : ∀ n, δ n ≤ 1)
    (hnear : ∀ n t, ∃ x ∈ S, dist (γ n t) x ≤ δ n) :
    (separatingLoops S p q K).Nonempty := by
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (0:Plane)).mp hs.isBounded
  have hB : ∀ n, γ n ∈ separatingLoops (closedBall 0 (r+1)) p q K := by
    intro n
    refine ⟨hL n, fun t => ?_, hloop n, hsep n⟩
    obtain ⟨x,hx,hxt⟩ := hnear n t
    apply mem_closedBall.mpr
    linarith [dist_triangle (γ n t) x 0, mem_closedBall.mp (hr hx), hδ' n]
  obtain ⟨L,hL',φ,hφ,hlim⟩ := (compact_separatingLoops
    (isCompact_closedBall (0:Plane) (r+1)) p q K).tendsto_subseq hB
  refine ⟨L, hL'.1, ?_, hL'.2.2⟩
  intro t
  rw [← hs.isClosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn,hδn⟩ := ((Metric.tendsto_nhds.mp hlim (ε/2) (by linarith)).and
    ((hδ.comp hφ.tendsto_atTop).eventually_lt_const (show 0 < ε/2 by linarith))).exists
  obtain ⟨x,hx,hxt⟩ := hnear (φ n) t
  refine ⟨x,hx,?_⟩
  have ht := BoundedContinuousFunction.dist_coe_le_dist (f := γ (φ n)) (g := L) t
  change dist (γ (φ n)) L < ε/2 at hn
  change δ (φ n) < ε/2 at hδn
  linarith [dist_triangle_left (L t) x (γ (φ n) t)]

/-- Existence of a separating loop of minimal Lipschitz constant on the
unit interval, conditional on there being a Lipschitz separating loop. -/
theorem min_separatingLoop {S : Set Plane} (hs : IsCompact S)
    (p q : Plane) {K : NNReal} (h : (separatingLoops S p q K).Nonempty) :
    ∃ k : NNReal, (separatingLoops S p q k).Nonempty ∧
      ∀ b : NNReal, (separatingLoops S p q b).Nonempty → k ≤ b := by
  let T := {z : NNReal × BoundedContinuousFunction unitInterval Plane |
    ∀ s t, dist (z.2 s) (z.2 t) ≤ (z.1 : ℝ) * dist s t}
  have ht : IsClosed T := by
    unfold T
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro s
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_le (by fun_prop) (by fun_prop)
  let D := (Icc 0 K ×ˢ separatingLoops S p q K) ∩ T
  have hD : IsCompact D := (isCompact_Icc.prod (compact_separatingLoops hs p q K)).inter_right ht
  obtain ⟨γ,hγ⟩ := h
  have hd : D.Nonempty := ⟨(K,γ), ⟨right_mem_Icc.mpr bot_le,hγ⟩, hγ.1.dist_le_mul⟩
  obtain ⟨z,hz,hmin⟩ := hD.exists_isMinOn hd continuous_fst.continuousOn
  refine ⟨z.1,⟨z.2,LipschitzWith.of_dist_le_mul hz.2,hz.1.2.2⟩,?_⟩
  rintro b ⟨β,hβ⟩
  rcases le_total b K with hb | hb
  · exact hmin (show (b,β) ∈ D from
      ⟨⟨⟨bot_le,hb⟩,hβ.1.weaken hb,hβ.2⟩, hβ.1.dist_le_mul⟩)
  · exact hz.1.1.2.trans hb

/-- A connected set has length at least its extent in either coordinate. -/
theorem projection_length {T : Set Plane} (ht : IsPreconnected T)
    {p q : Plane} (hp : p ∈ T) (hq : q ∈ T) (i : Fin 2) :
    ENNReal.ofReal (q i - p i) ≤ μH[1] T := by
  let f := fun x : Plane => x i
  have h : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_one, one_mul] using PiLp.dist_apply_le x y i
  have hi := (ht.image f h.continuous.continuousOn).Icc_subset
    (mem_image_of_mem f hp) (mem_image_of_mem f hq)
  have hj := h.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1) T
  rw [hausdorffMeasure_real] at hj
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hj
  rw [← Real.volume_Icc]
  exact (measure_mono hi).trans hj

/-- Project a crosscut contained in the cuts, counting only its interior.
There is no cost for either of its endpoints on the walls. -/
theorem Dissection.crosscut_projection {a : ℝ} (D : Dissection a)
    {T : Set Plane} (ht : IsPreconnected T)
    {p q : Plane} (hp : p ∈ T) (hq : q ∈ T)
    (hsub : T \ {p,q} ⊆ D.cuts ∩ interior (rectangle a)) (i : Fin 2) :
    q i - p i ≤ D.length := by
  let _ := Measure.nullSingletonClass_hausdorff Plane (by norm_num : (0:ℝ) < 1)
  have hzero : μH[1] ({p,q} : Set Plane) = 0 := ((finite_singleton q).insert p).measure_zero _
  have hlen := (measure_mono (inter_subset_left (s := D.cuts)
    (t := interior (rectangle a))) (μ := μH[1])).trans_lt D.finiteLength
  apply (ENNReal.ofReal_le_iff_le_toReal hlen.ne).mp
  have h := projection_length ht hp hq i
  rw [← measure_sdiff_null (s := T) hzero] at h
  exact h.trans (measure_mono hsub)

/-- The two subloops are obtained by following the same loop from different
starting points. The argument of the original loop wraps at one. -/
private def wrapUnit (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2) : unitInterval :=
  if h : x ≤ 1 then ⟨x,hx,h⟩ else ⟨x-1, by linarith, by linarith⟩

private theorem wrapped_dist {γ : unitInterval → Plane} {K : NNReal}
    (hK : LipschitzWith K γ) (hloop : γ 0 = γ 1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 2) (hy' : y ≤ 2) (hxy : x ≤ y) :
    dist (γ (wrapUnit x hx hx')) (γ (wrapUnit y hy hy')) ≤ (K:ℝ)*(y-x) := by
  unfold wrapUnit
  split_ifs with x₁ y₁ y₁
  · apply (hK.dist_le_mul _ _).trans
    simp only [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)]
    exact le_of_eq (by ring)
  · let x' : unitInterval := ⟨x,hx,x₁⟩
    let y' : unitInterval := ⟨y-1,by linarith,by linarith⟩
    change dist (γ x') (γ y') ≤ _
    have ha := hK.dist_le_mul x' 1
    have hb := hK.dist_le_mul 0 y'
    rw [hloop] at hb
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (show (x':ℝ)-(↑(1:unitInterval):ℝ) ≤ 0 by exact sub_nonpos.mpr x₁)] at ha
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (show (↑(0:unitInterval):ℝ)-(y':ℝ) ≤ 0 by exact sub_nonpos.mpr y'.property.1)] at hb
    change dist (γ x') (γ 1) ≤ (K:ℝ) * -(x-1) at ha
    change dist (γ 1) (γ y') ≤ (K:ℝ) * -(0-(y-1)) at hb
    linarith [dist_triangle (γ x') (γ 1) (γ y')]
  · exact (x₁ (hxy.trans y₁)).elim
  · apply (hK.dist_le_mul _ _).trans
    simp only [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (show x-1-(y-1) ≤ 0 by linarith)]
    exact le_of_eq (by ring)

private def subloop (γ : unitInterval → Plane) (b d : ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ 2) (t : unitInterval) : Plane :=
  γ (wrapUnit (b+d*t) (add_nonneg hb (mul_nonneg hd t.property.1))
    ((add_le_add_right (mul_le_of_le_one_right hd t.property.2) b).trans hbd))

private theorem subloop_lipschitz {γ : unitInterval → Plane} {K : NNReal}
    (hK : LipschitzWith K γ) (hloop : γ 0 = γ 1)
    {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ 2) :
    LipschitzWith (K * NNReal.mk d hd) (subloop γ b d hb hd hbd) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h : ∀ u v : unitInterval, (u:ℝ) ≤ v →
      dist (subloop γ b d hb hd hbd u) (subloop γ b d hb hd hbd v) ≤
        (K * NNReal.mk d hd : NNReal) * dist u v := by
    intro u v huv
    unfold subloop
    refine (wrapped_dist hK hloop _ _ _ _ (add_le_add_right (mul_le_mul_of_nonneg_left huv hd) b)).trans ?_
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv), NNReal.coe_mul]
    change (K:ℝ)*(b+d*v-(b+d*u)) ≤ (K:ℝ)*d*(-((u:ℝ)-v))
    exact le_of_eq (by ring)
  rcases le_total (s:ℝ) t with hs | ht
  · exact h s t hs
  · rw [dist_comm, dist_comm s t]
    exact h t s ht

private theorem subloop_start (γ : unitInterval → Plane) (b : unitInterval) (d : ℝ)
    (hd : 0 ≤ d) (hbd : (b:ℝ)+d ≤ 2) :
    subloop γ b d b.property.1 hd hbd 0 = γ b := by
  unfold subloop wrapUnit
  rw [dite_eq_left (by change (b:ℝ)+d*0 ≤ 1; simpa using b.property.2)]
  congr 1
  apply Subtype.ext
  change (b:ℝ)+d*0 = b
  ring

private theorem subloop_end (γ : unitInterval → Plane) (hloop : γ 0 = γ 1)
    (b t : unitInterval) (d : ℝ) (hd : 0 ≤ d) (hbd : (b:ℝ)+d ≤ 2)
    (he : (b:ℝ)+d = t ∨ (b:ℝ)+d = t+1) :
    subloop γ b d b.property.1 hd hbd 1 = γ t := by
  unfold subloop wrapUnit
  split_ifs with h
  · change (b:ℝ)+d*1 ≤ 1 at h
    rcases he with he | he
    · congr 1
      exact Subtype.ext (by change (b:ℝ)+d*1 = t; linarith)
    · have ht : t = 0 := Subtype.ext (by change (t:ℝ) = 0; linarith [t.property.1])
      rw [ht,hloop]
      congr 1
      exact Subtype.ext (by change (b:ℝ)+d*1 = 1; linarith [t.property.1])
  · change ¬(b:ℝ)+d*1 ≤ 1 at h
    congr 1
    exact Subtype.ext (by change (b:ℝ)+d*1-1 = t; rcases he with he | he <;> linarith [t.property.2])

/-- A repetition in a loop splits it into two shorter loops. The two
Lipschitz bounds are the old bound multiplied by the fractions of the
parameter interval used by each loop. -/
theorem split_repeated_loop {γ : unitInterval → Plane} {K : NNReal}
    (hK : LipschitzWith K γ) (hloop : γ 0 = γ 1)
    (s t : unitInterval) (hst : (s:ℝ) < t) (hne : (s:ℝ) ≠ 0 ∨ (t:ℝ) ≠ 1)
    (he : γ s = γ t) :
    ∃ γ₁ γ₂ : unitInterval → Plane, ∃ k₁ k₂ : NNReal,
      LipschitzWith k₁ γ₁ ∧ LipschitzWith k₂ γ₂ ∧
      k₁ + k₂ = K ∧ (0 < K → k₁ < K ∧ k₂ < K) ∧
      γ₁ 0 = γ₁ 1 ∧ γ₂ 0 = γ₂ 1 ∧
      range γ₁ ⊆ range γ ∧ range γ₂ ⊆ range γ ∧
      (∀ u : unitInterval, ∃ v : unitInterval, (v:ℝ) = s + ((t:ℝ)-s) * u ∧ γ₁ u = γ v) ∧
      (∀ u : unitInterval, ∃ v : unitInterval, ((v:ℝ) = t + (1-(t:ℝ)+s) * u ∨
        (v:ℝ)+1 = t + (1-(t:ℝ)+s) * u) ∧ γ₂ u = γ v) := by
  have ha : (t:ℝ)-s > 0 := sub_pos.mpr hst
  have hb : 1-(t:ℝ)+s > 0 := by
    rcases hne with h | h
    · linarith [lt_of_le_of_ne s.property.1 h.symm,t.property.2]
    · linarith [s.property.1,lt_of_le_of_ne t.property.2 h]
  have hab : (s:ℝ)+((t:ℝ)-s) ≤ 2 := by linarith [t.property.2]
  have hba : (t:ℝ)+(1-(t:ℝ)+s) ≤ 2 := by linarith [s.property.2]
  refine ⟨subloop γ s _ s.property.1 ha.le hab, subloop γ t _ t.property.1 hb.le hba,
    _,_, subloop_lipschitz hK hloop _ _ _, subloop_lipschitz hK hloop _ _ _, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply NNReal.eq
    change (K:ℝ)*((t:ℝ)-s)+(K:ℝ)*(1-(t:ℝ)+s) = K
    ring
  · intro hk
    have hk' := NNReal.coe_pos.mpr hk
    constructor <;> apply NNReal.coe_lt_coe.mp
    · change (K:ℝ)*((t:ℝ)-s) < K
      nlinarith
    · change (K:ℝ)*(1-(t:ℝ)+s) < K
      nlinarith
  · rw [subloop_start, subloop_end γ hloop s t _ ha.le hab (Or.inl (by ring))]
    exact he
  · rw [subloop_start, subloop_end γ hloop t s _ hb.le hba (Or.inr (by ring))]
    exact he.symm
  · exact range_subset_iff.mpr fun u => ⟨_,rfl⟩
  · exact range_subset_iff.mpr fun u => ⟨_,rfl⟩
  · intro u
    unfold subloop wrapUnit
    rw [dite_eq_left (by
      exact (add_le_add_right (mul_le_of_le_one_right ha.le u.property.2) (s:ℝ)).trans
        (by linarith [t.property.2]))]
    exact ⟨_,rfl,rfl⟩
  · intro u
    unfold subloop wrapUnit
    split
    · exact ⟨_,Or.inl rfl,rfl⟩
    · refine ⟨_,Or.inr ?_,rfl⟩
      change (t:ℝ)+(1-(t:ℝ)+s)*u-1+1 = _
      ring

/-- The simplicity argument for a minimizing loop whose index is nonzero.
The index is a function on parametrised loops with the splitting law
explicitly given by `hadd`. -/
theorem simple_of_minimal_index_loop {S : Set Plane}
    (index : (unitInterval → Plane) → ℤ)
    (hadd : ∀ (γ γ₁ γ₂ : unitInterval → Plane) (s t : unitInterval),
      (s:ℝ) < t → γ 0 = γ 1 → γ s = γ t →
      (∀ u : unitInterval, ∃ v : unitInterval, (v:ℝ) = s + ((t:ℝ)-s) * u ∧ γ₁ u = γ v) →
      (∀ u : unitInterval, ∃ v : unitInterval, ((v:ℝ) = t + (1-(t:ℝ)+s) * u ∨
        (v:ℝ)+1 = t + (1-(t:ℝ)+s) * u) ∧ γ₂ u = γ v) →
      index γ = index γ₁ + index γ₂)
    {K : NNReal} (hpos : 0 < K) {γ : unitInterval → Plane}
    (hK : LipschitzWith K γ) (hloop : γ 0 = γ 1) (hsub : range γ ⊆ S)
    (hidx : index γ ≠ 0)
    (hmin : ∀ (β : unitInterval → Plane) (b : NNReal), LipschitzWith b β →
      β 0 = β 1 → range β ⊆ S → index β ≠ 0 → K ≤ b)
    (s t : unitInterval) (hst : (s:ℝ) < t) (he : γ s = γ t) :
    s = 0 ∧ t = 1 := by
  by_contra hn
  have hn' : (s:ℝ) ≠ 0 ∨ (t:ℝ) ≠ 1 := by
    by_contra h
    exact hn ⟨Subtype.ext (not_not.mp (fun h' => h (Or.inl h'))),
      Subtype.ext (not_not.mp (fun h' => h (Or.inr h')))⟩
  obtain ⟨γ₁,γ₂,k₁,k₂,hK₁,hK₂,_,hk,hl₁,hl₂,hs₁,hs₂,hu₁,hu₂⟩ :=
    split_repeated_loop hK hloop s t hst hn' he
  apply hidx
  rw [hadd γ γ₁ γ₂ s t hst hloop he hu₁ hu₂]
  have h₁ : index γ₁ = 0 := by
    by_contra h
    exact (hk hpos).1.not_ge (hmin γ₁ k₁ hK₁ hl₁ (hs₁.trans hsub) h)
  have h₂ : index γ₂ = 0 := by
    by_contra h
    exact (hk hpos).2.not_ge (hmin γ₂ k₂ hK₂ hl₂ (hs₂.trans hsub) h)
  rw [h₁,h₂,add_zero]

end
end Ritangle2020
