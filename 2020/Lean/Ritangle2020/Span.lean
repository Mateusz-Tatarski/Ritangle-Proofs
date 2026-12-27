module

public import Ritangle2020.Problem
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Projection bounds for an open subset of the rectangle. -/
namespace Ritangle2020
open Set MeasureTheory
open scoped ENNReal
noncomputable section

/-- Extent of the rectangle along coordinate i. -/
def axisLength (a : ℝ) (i : Fin 2) : ℝ := if i = 0 then a else 1

namespace Span
variable {a : ℝ} {E : Set Plane} {i j : Fin 2}

private theorem rectangle_compact (a : ℝ) : IsCompact (rectangle a) := by
  have h : IsCompact {x : Fin 2 → ℝ | ∀ i, x i ∈ Icc 0 (axisLength a i)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  convert h.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)) using 1
  ext x
  constructor
  · intro hx
    refine ⟨x.ofLp, ?_, rfl⟩
    intro i
    fin_cases i
    · exact ⟨hx.1, hx.2.1⟩
    · exact hx.2.2
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(hy 0).1, (hy 0).2, (hy 1).1, (hy 1).2⟩

private theorem coords {x : Plane} (hx : x ∈ rectangle a) (i : Fin 2) :
    x i ∈ Icc 0 (axisLength a i) := by
  fin_cases i
  · exact ⟨hx.1, hx.2.1⟩
  · exact hx.2.2

private theorem coord_pair (hij : i ≠ j) (k : Fin 2) : k = i ∨ k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private theorem in_interior {x : Plane} (hij : i ≠ j)
    (hi : x i ∈ Ioo 0 (axisLength a i)) (hj : x j ∈ Ioo 0 (axisLength a j)) :
    x ∈ interior (rectangle a) := by
  let S := {y : Plane | ∀ k : Fin 2, y k ∈ Ioo 0 (axisLength a k)}
  have ho : IsOpen S := by
    rw [show S = ⋂ k : Fin 2, (fun y : Plane => y k) ⁻¹' Ioo 0 (axisLength a k) from
      by ext y; simp [S]]
    exact isOpen_iInter_of_finite (fun k => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ k))
  have hs : S ⊆ rectangle a :=
    fun _ h => ⟨(h 0).1.le, (h 0).2.le, (h 1).1.le, (h 1).2.le⟩
  apply interior_maximal hs ho
  intro k
  rcases coord_pair hij k with rfl | rfl
  · exact hi
  · exact hj

/-- Extreme points of the slices in the direction given by the sign of s.
The restriction on the j-coordinate discards the perpendicular walls. -/
private def extremes (a : ℝ) (E : Set Plane) (i j : Fin 2) (s : ℝ) : Set Plane :=
  (frontier E ∩ {x | x j ∈ Ioo 0 (axisLength a j)}) ∩
    ⋂ t ∈ Ioi (0 : ℝ), (fun x => x + EuclideanSpace.single i (s * t)) ⁻¹' Eᶜ

private theorem measurable_extremes (hE : IsOpen E) (s : ℝ) :
    MeasurableSet (extremes a E i j s) :=
  (isClosed_frontier.measurableSet.inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ j)).measurableSet).inter
    (isClosed_biInter (fun _ _ => hE.isClosed_compl.preimage
      (continuous_id.add continuous_const))).measurableSet

private theorem extreme_cover (hE : IsOpen E) (hsub : E ⊆ interior (rectangle a))
    (hij : i ≠ j) (hspan : Ioo 0 (axisLength a j) ⊆ (fun x : Plane => x j) '' E)
    {s : ℝ} (hs : s ≠ 0) :
    Ioo 0 (axisLength a j) ⊆ (fun x : Plane => x j) '' extremes a E i j s := by
  intro u hu
  obtain ⟨y, hy, hyj⟩ := hspan hu
  let F := E ∩ {x | x j = u}
  have hF : IsCompact (closure F) := by
    apply (rectangle_compact a).of_isClosed_subset isClosed_closure
    exact (closure_mono (inter_subset_left.trans (hsub.trans interior_subset))).trans
      (rectangle_compact a).isClosed.closure_subset
  have hj : closure F ⊆ {x | x j = u} := by
    apply closure_minimal inter_subset_right
    exact isClosed_eq (PiLp.continuous_apply 2 _ j) continuous_const
  obtain ⟨x, hx, hmax⟩ := hF.exists_isMaxOn ⟨y, subset_closure ⟨hy, hyj⟩⟩
    ((continuous_const (y := s)).mul (PiLp.continuous_apply 2 _ i)).continuousOn
  have hxj : x j = u := hj hx
  have hstop : ∀ t : ℝ, 0 < t → x + EuclideanSpace.single i (s * t) ∉ E := by
    intro t ht he
    have hmem : x + EuclideanSpace.single i (s * t) ∈ F :=
      ⟨he, by simp [EuclideanSpace.single, hij.symm, hxj]⟩
    have hle := hmax (subset_closure hmem)
    simp [EuclideanSpace.single] at hle
    nlinarith [mul_pos (sq_pos_of_ne_zero hs) ht]
  have hnot : x ∉ E := by
    intro he
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hE.mem_nhds he)
    have hp : 0 < ε / |s| := div_pos hε (abs_pos.mpr hs)
    apply hstop (ε / |s| / 2) (half_pos hp)
    apply hb
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    simp only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
    rw [abs_mul, abs_of_pos (half_pos hp), ← mul_div_assoc, mul_div_cancel₀ _ (abs_ne_zero.mpr hs)]
    exact half_lt_self hε
  refine ⟨x, ⟨⟨?_, by simpa only [mem_ofPred_eq, hxj] using hu⟩, ?_⟩, hxj⟩
  · rw [hE.frontier_eq]
    exact ⟨closure_mono inter_subset_left hx, hnot⟩
  · exact mem_iInter₂.mpr hstop

private theorem extreme_order (hij : i ≠ j) {s : ℝ} (hs : s ≠ 0)
    {x y : Plane} (hx : x ∈ extremes a E i j s) (hy : y ∈ E) (hyj : y j = x j) :
    (y i - x i) / s ≤ 0 := by
  by_contra! ht
  have hn := mem_iInter₂.mp hx.2 ((y i - x i) / s) ht
  apply hn
  change x + EuclideanSpace.single i (s * ((y i - x i) / s)) ∈ E
  rw [mul_div_cancel₀ _ hs]
  have he : x + EuclideanSpace.single i (y i - x i) = y := by
    ext k
    rcases coord_pair hij k with rfl | rfl
    · simp [EuclideanSpace.single]
    · simpa [EuclideanSpace.single, hij.symm] using hyj.symm
  rwa [he]

private theorem extremes_disjoint (hE : IsOpen E) (hij : i ≠ j)
    (hspan : Ioo 0 (axisLength a j) ⊆ (fun x : Plane => x j) '' E) :
    Disjoint (extremes a E i j (-1)) (extremes a E i j 1) := by
  rw [disjoint_left]
  intro x hl hr
  obtain ⟨y, hy, hyj⟩ := hspan hl.1.2
  have hlo := extreme_order hij (by norm_num) hl hy hyj
  have hhi := extreme_order hij one_ne_zero hr hy hyj
  simp only [div_neg, div_one] at hlo hhi
  have he : x = y := by
    ext k
    rcases coord_pair hij k with rfl | rfl
    · linarith
    · exact hyj.symm
  exact (hE.frontier_eq ▸ hl.1.1 : x ∈ closure E \ E).2 (he.symm ▸ hy)

private theorem extreme_length (hE : IsOpen E) (hsub : E ⊆ interior (rectangle a))
    (hij : i ≠ j) (hspan : Ioo 0 (axisLength a j) ⊆ (fun x : Plane => x j) '' E)
    {s : ℝ} (hs : s ≠ 0) :
    ENNReal.ofReal (axisLength a j) ≤ μH[1] (extremes a E i j s) := by
  have hl : LipschitzWith 1 (fun x : Plane => x j) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa using PiLp.dist_apply_le x y j
  have hm := (measure_mono (μ := μH[1]) (extreme_cover hE hsub hij hspan hs)).trans
    (hl.hausdorffMeasure_image_le zero_le_one _)
  simpa [hausdorffMeasure_real, Real.volume_Ioo] using hm

private theorem extreme_location (hsub : E ⊆ interior (rectangle a)) (hij : i ≠ j)
    {x : Plane} {s : ℝ} (hx : x ∈ extremes a E i j s) :
    x i = 0 ∨ x i = axisLength a i ∨ x ∈ interior (rectangle a) := by
  have hrect := (closure_mono (hsub.trans interior_subset)).trans
    (rectangle_compact a).isClosed.closure_subset (frontier_subset_closure hx.1.1)
  have hi := coords hrect i
  rcases hi.1.eq_or_lt with h | h
  · exact Or.inl h.symm
  rcases hi.2.eq_or_lt with h' | h'
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr (in_interior hij ⟨h, h'⟩ hx.1.2))

private theorem strict_coords (hE : IsOpen E) (hsub : E ⊆ interior (rectangle a))
    {y : Plane} (hy : y ∈ E) (i : Fin 2) : y i ∈ Ioo 0 (axisLength a i) := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hE.mem_nhds hy)
  have h (t : ℝ) (ht : |t| < ε) : y i + t ∈ Icc 0 (axisLength a i) := by
    have hmem : y + EuclideanSpace.single i t ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simpa [EuclideanSpace.single, PiLp.norm_single] using ht
    simpa [EuclideanSpace.single] using coords (interior_subset (hsub (hb hmem))) i
  have hlo := (h (-ε / 2) (by rw [abs_of_neg (by linarith)]; linarith)).1
  have hhi := (h (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)).2
  exact ⟨by linarith, by linarith⟩

private theorem extreme_side (hE : IsOpen E) (hsub : E ⊆ interior (rectangle a))
    (hij : i ≠ j) (hspan : Ioo 0 (axisLength a j) ⊆ (fun x : Plane => x j) '' E)
    {s : ℝ} (hs : s ≠ 0) {x : Plane} (hx : x ∈ extremes a E i j s) :
    x ∈ interior (rectangle a) ∨ (x i = 0 ∧ s < 0) ∨ (x i = axisLength a i ∧ 0 < s) := by
  obtain ⟨y, hy, hyj⟩ := hspan hx.1.2
  have hyi := strict_coords hE hsub hy i
  have hle := extreme_order hij hs hx hy hyj
  rcases extreme_location hsub hij hx with h0 | h1 | h
  · right; left
    refine ⟨h0, lt_of_not_ge fun h => ?_⟩
    exact hle.not_gt (div_pos (by linarith [hyi.1]) (lt_of_le_of_ne h hs.symm))
  · right; right
    refine ⟨h1, lt_of_not_ge fun h => ?_⟩
    exact hle.not_gt (div_pos_of_neg_of_neg (by linarith [hyi.2]) (lt_of_le_of_ne h hs))
  · exact Or.inl h

private theorem one_wall (hE : IsOpen E) (hsub : E ⊆ interior (rectangle a))
    (hij : i ≠ j) (hspan : Ioo 0 (axisLength a j) ⊆ (fun x : Plane => x j) '' E)
    {s b : ℝ} (hs : s ≠ 0) (hb : (s < 0 → b = 0) ∧ (0 < s → b = axisLength a i))
    (hwall : μH[1] (frontier E ∩ {x | x i = b}) = 0) :
    ENNReal.ofReal (axisLength a j) ≤ μH[1] (frontier E ∩ interior (rectangle a)) := by
  have hcover : extremes a E i j s ⊆
      (frontier E ∩ {x | x i = b}) ∪ (frontier E ∩ interior (rectangle a)) := by
    intro x hx
    rcases extreme_side hE hsub hij hspan hs hx with h | ⟨h, hs'⟩ | ⟨h, hs'⟩
    · exact Or.inr ⟨hx.1.1, h⟩
    · exact Or.inl ⟨hx.1.1, h.trans (hb.1 hs').symm⟩
    · exact Or.inl ⟨hx.1.1, h.trans (hb.2 hs').symm⟩
  have hm := (extreme_length hE hsub hij hspan hs).trans
    ((measure_mono hcover).trans (measure_union_le _ _))
  rwa [hwall, zero_add] at hm

end Span
open Ritangle2020.Span

/-- The two disjoint sets of extreme slice points each project onto the
whole open interval. Only the two walls parallel to the spanning axis
can contain these points outside the open rectangle. -/
theorem face_span_bound {a : ℝ} {E : Set Plane} (hE : IsOpen E)
    (hsub : E ⊆ interior (rectangle a)) {i j : Fin 2} (hij : i ≠ j)
    (hspan : Ioo 0 (axisLength a j) ⊆ (fun x : Plane => x j) '' E) :
    2 * ENNReal.ofReal (axisLength a j) ≤
      μH[1] (frontier E ∩ {x | x i = 0 ∨ x i = axisLength a i}) +
      μH[1] (frontier E ∩ interior (rectangle a)) := by
  have hcover : extremes a E i j (-1) ∪ extremes a E i j 1 ⊆
      (frontier E ∩ {x | x i = 0 ∨ x i = axisLength a i}) ∪
      (frontier E ∩ interior (rectangle a)) := by
    have h (s : ℝ) {x : Plane} (hx : x ∈ extremes a E i j s) :
        x ∈ (frontier E ∩ {x | x i = 0 ∨ x i = axisLength a i}) ∪
          (frontier E ∩ interior (rectangle a)) := by
      rcases extreme_location hsub hij hx with h₀ | h₁ | h₂
      · exact Or.inl ⟨hx.1.1, Or.inl h₀⟩
      · exact Or.inl ⟨hx.1.1, Or.inr h₁⟩
      · exact Or.inr ⟨hx.1.1, h₂⟩
    exact union_subset (fun _ hx => h _ hx) (fun _ hx => h _ hx)
  rw [two_mul]
  apply le_trans (add_le_add (extreme_length hE hsub hij hspan (neg_ne_zero.mpr one_ne_zero))
    (extreme_length hE hsub hij hspan one_ne_zero))
  rw [← measure_union (extremes_disjoint hE hij hspan) (measurable_extremes hE 1)]
  exact (measure_mono hcover).trans (measure_union_le _ _)

/-- If one of the walls has zero contact length, the extreme points
on that side give the full span as a lower bound on internal length. -/
theorem span_one_wall {a : ℝ} {E : Set Plane} (hE : IsOpen E)
    (hsub : E ⊆ interior (rectangle a)) {i j : Fin 2} (hij : i ≠ j)
    (hspan : Ioo 0 (axisLength a j) ⊆ (fun x : Plane => x j) '' E)
    (hwall : μH[1] (frontier E ∩ {x | x i = 0}) = 0 ∨
      μH[1] (frontier E ∩ {x | x i = axisLength a i}) = 0) :
    ENNReal.ofReal (axisLength a j) ≤ μH[1] (frontier E ∩ interior (rectangle a)) := by
  rcases hwall with h | h
  · exact one_wall hE hsub hij hspan (s := -1) (by norm_num) (by simp) h
  · exact one_wall hE hsub hij hspan (s := 1) (by norm_num) (by simp) h

end
end Ritangle2020
