module

public import Ritangle2020.Forest
public import Ritangle2020.RelativeIso
public import Ritangle2020.Cases

@[expose] public section

/-! A short reduced graph must give every face positive length on the walls. -/
namespace Ritangle2020.ReducedGraph
open Set MeasureTheory Real Metric Excursions
open scoped ENNReal
noncomputable section

variable {a : ℝ} {D : Dissection a} (R : ReducedGraph D)

def perimeter (E : Set Plane) (a : ℝ) : ℝ :=
  (μH[1] (frontier E ∩ interior (rectangle a))).toReal

def vertical (E : Set Plane) (a : ℝ) : ℝ :=
  (μH[1] (frontier E ∩ verticalWalls a)).toReal

def spans (E : Set Plane) (a : ℝ) (i : Fin 2) : Prop :=
  Ioo 0 (axisLength a i) ⊆ (fun x : Plane => x i) '' E

theorem face_mem (i : Fin 4) : R.faces i ∈ innerFaces a R.G := by
  rw [D.reduced_faces R.support R.compact.isClosed R.marked]
  exact mem_range_self i

theorem face_sub (i : Fin 4) : R.faces i ⊆ interior (rectangle a) :=
  (connectedComponentIn_subset _ _).trans sdiff_subset

theorem face_frontier_finite (i : Fin 4) : μH[1] (frontier (R.faces i)) < ∞ :=
  (measure_mono ((D.face_frontier_subset R.compact.isClosed R.walls (R.face_mem i)).trans
    R.support)).trans_lt D.support_length

theorem face_frontier_rect (i : Fin 4) : frontier (R.faces i) ⊆ rectangle a :=
  (D.face_frontier_subset R.compact.isClosed R.walls (R.face_mem i)).trans R.asDissection.contained

theorem face_compact (i : Fin 4) : IsCompact (closure (R.faces i)) := by
  have hc : IsCompact (rectangle a) := by
    have h : IsCompact {x : Fin 2 → ℝ | ∀ j, x j ∈ Icc 0 (axisLength a j)} :=
      isCompact_pi_infinite (fun _ => isCompact_Icc)
    convert h.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)) using 1
    ext x
    constructor
    · intro hx
      refine ⟨x.ofLp, ?_, rfl⟩
      intro j
      fin_cases j
      · exact ⟨hx.1, hx.2.1⟩
      · exact hx.2.2
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hy 0).1, (hy 0).2, (hy 1).1, (hy 1).2⟩
  exact hc.of_isClosed_subset isClosed_closure
    ((closure_mono ((R.face_sub i).trans interior_subset)).trans hc.isClosed.closure_subset)

private theorem sum_faces (f : Set Plane → ℝ) :
    ∑ E ∈ (D.reduced_faces_card R.support R.compact.isClosed).1.toFinset, f E =
      ∑ i, f (R.faces i) := by
  symm
  refine Finset.sum_bij (fun i _ => R.faces i) (fun i _ => ?_) ?_ ?_ (fun _ _ => rfl)
  · exact (D.reduced_faces_card R.support R.compact.isClosed).1.mem_toFinset.mpr (R.face_mem i)
  · intro i _ j _ he
    by_contra h
    obtain ⟨x,hx⟩ := R.faces_nonempty i
    exact disjoint_left.mp (R.faces_disjoint h) hx (he ▸ hx)
  · intro E hE
    have h := (D.reduced_faces_card R.support R.compact.isClosed).1.mem_toFinset.mp hE
    rw [D.reduced_faces R.support R.compact.isClosed R.marked] at h
    obtain ⟨i,hi⟩ := h
    exact ⟨i,Finset.mem_univ _,hi⟩

theorem perimeter_sum :
    ∑ i, perimeter (R.faces i) a = 2 * (μH[1] (R.G ∩ interior (rectangle a))).toReal := by
  rw [← R.sum_faces (fun E => perimeter E a),R.length]
  exact R.face_perimeters

theorem vertical_sum : ∑ i, vertical (R.faces i) a = 2 := by
  rw [← R.sum_faces (fun E => vertical E a)]
  exact R.vertical_perimeters

private theorem width_pos (a : ℝ) (ha : 1 ≤ a) (i : Fin 2) : 0 < axisLength a i := by
  unfold axisLength
  split <;> linarith

private theorem point_bounds (i : Fin 4) (x : Plane) (hx : x ∈ frontier (R.faces i))
    (j : Fin 2) : 0 ≤ x j ∧ x j ≤ axisLength a j := by
  have h := R.face_frontier_rect i hx
  fin_cases j
  · exact ⟨h.1,h.2.1⟩
  · exact h.2.2

private theorem strict_bounds (i : Fin 4) (x : Plane) (hx : x ∈ R.faces i)
    (j : Fin 2) : 0 < x j ∧ x j < axisLength a j := by
  have h := interior_subset (R.face_sub i hx)
  have hn (x : Plane) (hx : x ∈ R.faces i) : x ∉ frontier (rectangle a) :=
    fun h' => h'.2 (R.face_sub i hx)
  have hn' := hn x hx
  rw [frontier_coords] at hn'
  have h' : ¬ (x 0 = 0 ∨ x 0 = a ∨ x 1 = 0 ∨ x 1 = 1) := fun e => hn' ⟨h,e⟩
  fin_cases j
  · exact ⟨h.1.lt_of_ne (fun e => h' (Or.inl e.symm)),h.2.1.lt_of_ne (fun e => h' (Or.inr (Or.inl e)))⟩
  · exact ⟨h.2.2.1.lt_of_ne (fun e => h' (Or.inr (Or.inr (Or.inl e.symm)))),
      h.2.2.2.lt_of_ne (fun e => h' (Or.inr (Or.inr (Or.inr e))))⟩

/-- A nonspanning face misses at least one of the two opposite walls. -/
private theorem missed_wall (i : Fin 4) (j : Fin 2) (hn : ¬ spans (R.faces i) a j) :
    ∃ b : ℝ, (b = 0 ∨ b = axisLength a j) ∧
      (∀ x ∈ frontier (R.faces i), x j ≠ b) := by
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hn
  have h := (show IsPreconnected (R.faces i) from isPreconnected_connectedComponentIn).image
    (fun x => x j) (PiLp.continuous_apply 2 _ j).continuousOn
  by_cases h₁ : ∃ x ∈ R.faces i, x j ≤ v
  · obtain ⟨x,hx,hx'⟩ := h₁
    have hs : R.faces i ⊆ {y : Plane | y j ≤ v} := fun y hy =>
      le_of_not_gt fun e => hv' (h.Icc_subset (mem_image_of_mem _ hx)
        (mem_image_of_mem _ hy) ⟨hx',e.le⟩)
    have hs' := closure_minimal hs (isClosed_le (PiLp.continuous_apply 2 _ j) continuous_const)
    exact ⟨_,Or.inr rfl,fun _ hz => ((show _ ≤ v from hs' hz.1).trans_lt hv.2).ne⟩
  · have hs : R.faces i ⊆ {y : Plane | v ≤ y j} := fun y hy =>
      le_of_not_gt fun e => h₁ ⟨y,hy,e.le⟩
    have hs' := closure_minimal hs (isClosed_le continuous_const (PiLp.continuous_apply 2 _ j))
    exact ⟨_,Or.inl rfl,fun _ hz => (hv.1.trans_le (show v ≤ _ from hs' hz.1)).ne'⟩

private theorem no_wall_bound (i : Fin 4)
    (hz : μH[1] (frontier (R.faces i) ∩ frontier (rectangle a)) = 0) :
    √(π*a) ≤ perimeter (R.faces i) a := by
  have he : μH[1] (frontier (R.faces i)) = μH[1] (frontier (R.faces i) ∩ interior (rectangle a)) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    have hsub : frontier (R.faces i) ⊆
        (frontier (R.faces i) ∩ frontier (rectangle a)) ∪
        (frontier (R.faces i) ∩ interior (rectangle a)) := by
      intro x hx
      by_cases h : x ∈ interior (rectangle a)
      · exact Or.inr ⟨hx,h⟩
      · exact Or.inl ⟨hx,subset_closure (R.face_frontier_rect i hx),h⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hz,zero_add]))
  have h := RelativeIso.planar_isoperimetric (R.faces_open i) (R.face_compact i)
    (R.face_frontier_finite i)
  rw [he,show volume (R.faces i) = ENNReal.ofReal (a/4) from (R.agreement i).2.2,
    ENNReal.toReal_ofReal (by linarith [D.width])] at h
  exact Real.sqrt_le_iff.mpr ⟨ENNReal.toReal_nonneg,by unfold perimeter; linarith⟩

private theorem vertical_set (i : Fin 4) :
    frontier (R.faces i) ∩ {x | x 0 = 0 ∨ x 0 = axisLength a 0} =
      frontier (R.faces i) ∩ verticalWalls a := by
  ext x
  exact ⟨fun h => ⟨h.1,h.2,(R.face_frontier_rect i h.1).2.2⟩,fun h => ⟨h.1,h.2.1⟩⟩

private theorem vertical_bound (i : Fin 4) (h : spans (R.faces i) a 1) :
    2 ≤ perimeter (R.faces i) a + vertical (R.faces i) a := by
  have hs := face_span_bound (R.faces_open i) (R.face_sub i) (i := 0) (j := 1) (by decide) h
  have hf : μH[1] (frontier (R.faces i) ∩ verticalWalls a) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left (R.face_frontier_finite i).ne
  have hf' : μH[1] (frontier (R.faces i) ∩ interior (rectangle a)) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left (R.face_frontier_finite i).ne
  rw [R.vertical_set i,show axisLength a 1 = 1 from rfl,ENNReal.ofReal_one,mul_one] at hs
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,hf'⟩) hs
  rw [ENNReal.toReal_add hf hf',ENNReal.toReal_ofNat] at h'
  rw [add_comm] at h'
  exact h'

private theorem horizontal_bound (i : Fin 4) (hv : ¬ spans (R.faces i) a 1)
    (h : spans (R.faces i) a 0) : a ≤ perimeter (R.faces i) a := by
  obtain ⟨b,hb,hb'⟩ := R.missed_wall i 1 hv
  have hz : μH[1] (frontier (R.faces i) ∩ {x | x 1 = b}) = 0 := by
    rw [show frontier (R.faces i) ∩ {x | x 1 = b} = ∅ from
      eq_empty_iff_forall_notMem.mpr (fun _ hx => hb' _ hx.1 hx.2),measure_empty]
  have hs := span_one_wall (R.faces_open i) (R.face_sub i) (i := 1) (j := 0)
    (by decide) h (by rcases hb with rfl|rfl; exact Or.inl hz; exact Or.inr hz)
  exact (ENNReal.ofReal_le_iff_le_toReal
    (measure_ne_top_of_subset inter_subset_left (R.face_frontier_finite i).ne)).mp hs

private theorem free_bound (i : Fin 4)
    (I : Finset (Fin 2)) (c : Fin 2 → ℝ) (hc : ∀ j ∈ I, c j = 0 ∨ c j = axisLength a j)
    (P : Set Plane) (hsub : frontier (R.faces i) \ ⋃ j ∈ I, {p : Plane | p j = c j} ⊆ P)
    (hf : μH[1] P ≠ ∞) :
    π * a ≤ 2^I.card * (μH[1] P).toReal ^ 2 := by
  have hside (j : Fin 2) (hj : j ∈ I) :
      (∀ x ∈ R.faces i, x j < c j) ∨ (∀ x ∈ R.faces i, c j < x j) := by
    rcases hc j hj with h|h
    · exact Or.inr (fun x hx => h.symm ▸ (R.strict_bounds i x hx j).1)
    · exact Or.inl (fun x hx => h.symm ▸ (R.strict_bounds i x hx j).2)
  have h := RelativeIso.free_walls (R.faces_open i) (R.face_compact i) (R.face_frontier_finite i) I c hside
  rw [show volume (R.faces i) = ENNReal.ofReal (a/4) from (R.agreement i).2.2,
    ENNReal.toReal_ofReal (by linarith [D.width])] at h
  rw [show π*a = 4*π*(a/4) by ring]
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hf (measure_mono hsub)) 2) (by positivity))

private theorem neither_span (i : Fin 4)
    (h₀ : ¬ spans (R.faces i) a 0) (h₁ : ¬ spans (R.faces i) a 1) :
    √(π*a)/2 ≤ perimeter (R.faces i) a := by
  obtain ⟨b₀,hb₀,hb₀'⟩ := R.missed_wall i 0 h₀
  obtain ⟨b₁,hb₁,hb₁'⟩ := R.missed_wall i 1 h₁
  let c := fun j : Fin 2 => if j = 0 then (if b₀ = 0 then a else 0)
    else if b₁ = 0 then 1 else 0
  have hc : ∀ j ∈ (Finset.univ : Finset (Fin 2)), c j = 0 ∨ c j = axisLength a j := by
    intro j _
    fin_cases j <;> simp only [c,axisLength] <;> split_ifs <;> simp
  have hsub : frontier (R.faces i) \ ⋃ j ∈ Finset.univ, {x : Plane | x j = c j} ⊆
      frontier (R.faces i) ∩ interior (rectangle a) := by
    rintro x ⟨hx,hx'⟩
    refine ⟨hx,?_⟩
    by_contra hn
    have h := (frontier_coords _ _).mp ⟨subset_closure (R.face_frontier_rect i hx),hn⟩
    have h₀' : x 0 ≠ c 0 := fun h => hx' (mem_iUnion₂.mpr ⟨0,Finset.mem_univ _,h⟩)
    have h₁' : x 1 ≠ c 1 := fun h => hx' (mem_iUnion₂.mpr ⟨1,Finset.mem_univ _,h⟩)
    have h₀'' := hb₀' x hx
    have h₁'' := hb₁' x hx
    simp [c,axisLength] at hb₀ hb₁ h₀' h₁'
    have ha : 1 ≤ a := D.width
    grind
  have h := R.free_bound i _ c hc _ hsub
    (measure_ne_top_of_subset inter_subset_left (R.face_frontier_finite i).ne)
  norm_num at h
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply Real.sqrt_le_iff.mpr
  exact ⟨mul_nonneg ENNReal.toReal_nonneg (by norm_num),by unfold perimeter; nlinarith⟩

private theorem nonsquared (i : Fin 4)
    (h₁ : ¬ spans (R.faces i) a 1) :
    √(π*a/2) ≤ perimeter (R.faces i) a + vertical (R.faces i) a := by
  obtain ⟨b,hb,hb'⟩ := R.missed_wall i 1 h₁
  let c := fun _ : Fin 2 => if b = 0 then (1:ℝ) else 0
  have hc : ∀ j ∈ ({1} : Finset (Fin 2)), c j = 0 ∨ c j = axisLength a j := by
    intro j hj
    rw [Finset.mem_singleton.mp hj]
    simp [c,axisLength]
    tauto
  let W := frontier (R.faces i) ∩ verticalWalls a
  let U := frontier (R.faces i) ∩ interior (rectangle a)
  have hsub : frontier (R.faces i) \ ⋃ j ∈ ({1} : Finset (Fin 2)), {x : Plane | x j = c j} ⊆
      W ∪ U := by
    rintro x ⟨hx,hx'⟩
    by_cases h : x ∈ interior (rectangle a)
    · exact Or.inr ⟨hx,h⟩
    have hw := (frontier_coords _ _).mp ⟨subset_closure (R.face_frontier_rect i hx),h⟩
    have h₁' : x 1 ≠ c 1 := fun e => hx' (mem_iUnion₂.mpr ⟨1,by simp,e⟩)
    have h₁'' := hb' x hx
    simp [c,axisLength] at hb h₁'
    exact Or.inl ⟨hx,by have h := hw.2; grind,(R.face_frontier_rect i hx).2.2⟩
  have hW : μH[1] W ≠ ∞ := measure_ne_top_of_subset inter_subset_left (R.face_frontier_finite i).ne
  have hU : μH[1] U ≠ ∞ := measure_ne_top_of_subset inter_subset_left (R.face_frontier_finite i).ne
  have hf : μH[1] (W ∪ U) ≠ ∞ :=
    measure_ne_top_of_subset (union_subset inter_subset_left inter_subset_left) (R.face_frontier_finite i).ne
  have h := R.free_bound i _ c hc _ hsub hf
  norm_num at h
  have h' : √(π*a/2) ≤ (μH[1] (W ∪ U)).toReal :=
    Real.sqrt_le_iff.mpr ⟨ENNReal.toReal_nonneg,by linarith⟩
  have h'' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW,hU⟩)
    (measure_union_le W U (μ := μH[1]))
  rw [ENNReal.toReal_add hW hU,add_comm] at h''
  exact h'.trans h''

private theorem vertical_zero (i : Fin 4)
    (hz : μH[1] (frontier (R.faces i) ∩ frontier (rectangle a)) = 0) :
    vertical (R.faces i) a = 0 := by
  have hsub : verticalWalls a ⊆ frontier (rectangle a) := by
    rintro x ⟨hx,hy⟩
    apply (frontier_coords a x).mpr
    refine ⟨⟨?_,?_,hy.1,hy.2⟩,hx.imp id Or.inl⟩
    · rcases hx with h|h <;> linarith [D.width]
    · rcases hx with h|h <;> linarith [D.width]
  unfold vertical
  rw [measure_mono_null (inter_subset_inter_right _ hsub) hz,ENNReal.toReal_zero]

private theorem any_vertical_bound (i j : Fin 4) (hij : j ≠ i)
    (hz : μH[1] (frontier (R.faces i) ∩ frontier (rectangle a)) = 0)
    (hj : spans (R.faces j) a 1) (h : √(π*a/2) ≤ 2) :
    √(π*a) + 2 * √(π*a/2) ≤ 2 * (μH[1] (R.G ∩ interior (rectangle a))).toReal := by
  let T := (Finset.univ.erase i).erase j
  let f := fun k => perimeter (R.faces k) a + vertical (R.faces k) a
  have hi : i ∈ Finset.univ := Finset.mem_univ _
  have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩
  have hcard : T.card = 2 := by
    rw [show T = _ from rfl,Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi]
    simp
  have hall : 2 * √(π*a/2) ≤ ∑ k ∈ T, f k := by
    have h' : ∀ k ∈ T, √(π*a/2) ≤ f k := by
      intro k _
      by_cases h₁ : spans (R.faces k) a 1
      · exact h.trans (R.vertical_bound k h₁)
      exact R.nonsquared k h₁
    have h'' := Finset.sum_le_sum h'
    rw [Finset.sum_const,hcard,nsmul_eq_mul] at h''
    exact h''
  have htot : ∑ k, f k =
      2 * (μH[1] (R.G ∩ interior (rectangle a))).toReal + 2 := by
    unfold f
    rw [Finset.sum_add_distrib,R.perimeter_sum,R.vertical_sum]
  have hi' : √(π*a) ≤ f i := by
    unfold f
    rw [R.vertical_zero i hz,add_zero]
    exact R.no_wall_bound i hz
  have hj'' : 2 ≤ f j := R.vertical_bound j hj
  rw [← Finset.sum_erase_add _ _ hi,← Finset.sum_erase_add _ _ hj'] at htot
  change (∑ k ∈ T, f k) + f j + f i = _ at htot
  linarith

private theorem no_vertical_bound (i : Fin 4)
    (hz : μH[1] (frontier (R.faces i) ∩ frontier (rectangle a)) = 0)
    (hn : ∀ j, j ≠ i → ¬ spans (R.faces j) a 1)
    (h : √(π*a)/2 ≤ a) :
    √(π*a) + 3 * (√(π*a)/2) ≤ 2 * (μH[1] (R.G ∩ interior (rectangle a))).toReal := by
  have hi : i ∈ Finset.univ := Finset.mem_univ _
  have h' : ∀ j ∈ Finset.univ.erase i, √(π*a)/2 ≤ perimeter (R.faces j) a := by
    intro j hj
    have hv := hn j (Finset.mem_erase.mp hj).1
    by_cases hh : spans (R.faces j) a 0
    · exact h.trans (R.horizontal_bound j hv hh)
    exact R.neither_span j hh hv
  have hsum := Finset.sum_le_sum h'
  rw [Finset.sum_const,Finset.card_erase_of_mem hi,nsmul_eq_mul] at hsum
  norm_num at hsum
  have htot := R.perimeter_sum
  linarith [R.no_wall_bound i hz]

private theorem wall_contact_of_bounds
    (hc : √(π*a/2) ≤ 2) (hl : √(π*a)/2 ≤ a)
    (h₁ : 2 * (μH[1] (R.G ∩ interior (rectangle a))).toReal < √(π*a) + 2 * √(π*a/2))
    (h₂ : 2 * (μH[1] (R.G ∩ interior (rectangle a))).toReal < √(π*a) + 3 * (√(π*a)/2)) :
    R.WallContact := by
  intro E hE
  rw [D.reduced_faces R.support R.compact.isClosed R.marked] at hE
  obtain ⟨i,rfl⟩ := hE
  apply pos_of_ne_zero
  intro hz
  by_cases h : ∃ j, j ≠ i ∧ spans (R.faces j) a 1
  · obtain ⟨j,hij,hj⟩ := h
    exact h₁.not_ge (R.any_vertical_bound i j hij hz hj hc)
  · push Not at h
    exact h₂.not_ge (R.no_vertical_bound i hz h hl)

theorem square_wall_contact {D : Dissection 1}
    (R : ReducedGraph D) (h : (μH[1] (R.G ∩ interior (rectangle 1))).toReal ≤ squareLength) :
    R.WallContact := by
  apply R.wall_contact_of_bounds
  · rw [mul_one]
    linarith [sqrt_half_pi_bounds.2]
  · rw [mul_one]
    linarith [sqrt_pi_bounds.2]
  · rw [mul_one]
    linarith [square_bounds.2,sqrt_pi_bounds.1,sqrt_half_pi_bounds.1]
  · rw [mul_one]
    by_contra! hn
    exact (square_interior_excluded (L := squareLength) (p := √π) (q := √π/2) (r := √π/2)
      (s := 2*squareLength - 2*√π) (by ring) le_rfl le_rfl le_rfl (by linarith)).false

theorem wide_wall_contact {D : Dissection 2}
    (R : ReducedGraph D) (h : (μH[1] (R.G ∩ interior (rectangle 2))).toReal ≤ wideLength) :
    R.WallContact := by
  apply R.wall_contact_of_bounds
  · rw [mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    linarith [sqrt_pi_bounds.2]
  · rw [mul_comm π]
    linarith [sqrt_two_pi_bounds.2]
  · rw [mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_comm π]
    linarith [wide_bounds.2,sqrt_two_pi_bounds.1,sqrt_pi_bounds.1]
  · rw [mul_comm π]
    by_contra! hn
    exact (wide_interior_excluded (L := wideLength) (p := √(2*π))
      (q := 2*wideLength - √(2*π) - 2*√(π/2)) (r := √(π/2)) (s := √(π/2))
      (by ring) le_rfl (Or.inl ⟨by linarith [sqrt_two_pi_bounds.1,sqrt_half_pi_bounds.2],
        le_rfl,le_rfl⟩)).false

end
end Ritangle2020.ReducedGraph
