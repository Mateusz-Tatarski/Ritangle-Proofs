module

public import Ritangle2020.Graph

@[expose] public section

/-! Combining the compactness and area-preservation arguments of Lemma 3.1. -/
namespace Ritangle2020
open MeasureTheory Set
open scoped ENNReal

/-- The input needed from the approximating disc covers. -/
structure ApproximatingLoops (S : Set Plane) (p q : Plane) where
  K : NNReal
  γ : ℕ → BoundedContinuousFunction unitInterval Plane
  lip : ∀ n, LipschitzWith K (γ n)
  loop : ∀ n, γ n 0 = γ n 1
  sep : ∀ n, q ∉ connectedComponentIn (range (γ n))ᶜ p
  δ : ℕ → ℝ
  small : Filter.Tendsto δ Filter.atTop (nhds 0)
  bound : ∀ n, δ n ≤ 1
  near : ∀ n t, ∃ x ∈ S, dist (γ n t) x ≤ δ n

theorem inner_component {a : ℝ} {G : Set Plane} (hw : frontier (rectangle a) ⊆ G)
    {p : Plane} (hp : p ∈ interior (rectangle a) \ G) :
    connectedComponentIn Gᶜ p = connectedComponentIn (interior (rectangle a) \ G) p := by
  have hd : Gᶜ ⊆ interior (rectangle a) ∪ (closure (rectangle a))ᶜ := by
    intro x hx
    by_contra h
    exact hx (hw ⟨by by_contra hn; exact h (Or.inr hn),fun hn => h (Or.inl hn)⟩)
  have hi := IsPreconnected.subset_left_of_subset_union
    isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left (interior_subset.trans subset_closure))
    ((connectedComponentIn_subset _ _).trans hd)
    ⟨p,mem_connectedComponentIn hp.2,hp.1⟩ isPreconnected_connectedComponentIn
  exact Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hp.2)
      (fun x hx => ⟨hi hx,connectedComponentIn_subset _ _ hx⟩))
    (connectedComponentIn_mono _ (sdiff_subset_compl _ _))

theorem inner_component_bounded {a : ℝ} (ha : 1 ≤ a) {G : Set Plane}
    (hw : frontier (rectangle a) ⊆ G) {p : Plane} (hp : p ∈ interior (rectangle a) \ G) :
    Bornology.IsBounded (connectedComponentIn Gᶜ p) := by
  rw [inner_component hw hp]
  apply (Metric.isBounded_closedBall (x := (0:Plane)) (r := a+1)).subset
  intro x hx
  have h := interior_subset (connectedComponentIn_subset _ _ hx).1
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h.1, abs_of_nonneg h.2.2.1,
    Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith [h.1,h.2.1,h.2.2.1,h.2.2.2]⟩

/-- Including the four walls makes each original piece a bounded component
of the complement in the whole plane. -/
theorem Dissection.support_component {a : ℝ} (D : Dissection a) (i : Fin 4)
    {p : Plane} (hp : p ∈ D.pieces i) :
    connectedComponentIn D.supportSetᶜ p = D.pieces i := by
  have hi : p ∈ interior (rectangle a) \ D.cuts := by
    rw [← D.cover]
    exact mem_iUnion.mpr ⟨i,hp⟩
  have h : p ∈ interior (rectangle a) \ D.supportSet := ⟨hi.1,D.piece_outside_support i hp⟩
  rw [inner_component (G := D.supportSet) subset_union_right h,← D.piece_component i hp]
  congr 1
  ext x
  exact ⟨fun h => ⟨h.1,fun he => h.2 (Or.inl he)⟩,
    fun h => ⟨h.1,fun he => he.elim h.2 (fun he' => he'.2 h.1)⟩⟩

/-- The part of the graph reduction up to the compact union of loops. -/
theorem Dissection.separators {a : ℝ} (D : Dissection a)
    (h : ∀ p q : Plane, p ∉ D.supportSet → q ∉ D.supportSet →
      q ∉ connectedComponentIn D.supportSetᶜ p →
      Nonempty (ApproximatingLoops D.supportSet p q)) :
    ∃ (G : Set Plane) (p : Fin 4 → Plane), IsCompact G ∧ G ⊆ D.supportSet ∧
      frontier (rectangle a) ⊆ G ∧ (innerFaces a G).ncard = 4 ∧
      (μH[1] (G ∩ interior (rectangle a))).toReal ≤ D.length ∧
      ∀ i, let E := connectedComponentIn (interior (rectangle a) \ G) (p i)
           D.pieces i ⊆ E ∧ E \ D.pieces i ⊆ D.supportSet ∧
             volume E = ENNReal.ofReal (a/4) := by
  obtain ⟨p,_,hp⟩ := D.exists_marks
  have hsep : ∀ i j, i ≠ j → p j ∉ connectedComponentIn D.supportSetᶜ (p i) := by
    intro i j hij hj
    rw [D.support_component i (hp i).1] at hj
    exact Set.disjoint_left.mp (D.disjoint hij) hj (hp j).1
  have hs : ∀ i j, ∃ S : Set Plane, IsCompact S ∧ S ⊆ D.supportSet ∧
      (i ≠ j → p j ∉ connectedComponentIn Sᶜ (p i)) := by
    intro i j
    by_cases e : i = j
    · exact ⟨∅, isCompact_empty,empty_subset _,fun he => False.elim (he e)⟩
    obtain ⟨w⟩ := h (p i) (p j) (hp i).2 (hp j).2 (hsep i j e)
    obtain ⟨γ,hγ⟩ := limit_separatingLoop D.support_compact (p i) (p j) w.K w.γ
      w.lip w.loop w.sep w.δ w.small w.bound w.near
    exact ⟨range γ, isCompact_range γ.continuous, range_subset_iff.mpr hγ.2.1, fun _ => hγ.2.2.2⟩
  choose T ht hsub hsep' using hs
  obtain ⟨hc,hc',hn,ha⟩ := D.union_of_separators (fun i => (hp i).1) T ht hsub hsep'
  refine ⟨_,p,hc,hc',subset_union_left,hn,?_,ha⟩
  apply ENNReal.toReal_mono ((measure_mono inter_subset_left).trans_lt D.finiteLength).ne
  apply measure_mono
  rintro x ⟨hx,hi⟩
  refine ⟨(hc' hx).resolve_right (fun hz => hz.2 hi),hi⟩

end Ritangle2020
