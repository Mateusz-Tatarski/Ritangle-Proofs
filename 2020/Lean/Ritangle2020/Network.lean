module

public import Ritangle2020.Cycles
public import Ritangle2020.Index

@[expose] public section

/-! From simple separating loops to a finite embedded graph with the
prescribed face areas and an additive length formula. -/
namespace Ritangle2020
open Set MeasureTheory Excursions
open scoped unitInterval ENNReal

variable {a : ℝ}

private theorem loop_param {S : Set Plane} {p q : Plane} (w : Winding.SimpleLoop S p q) :
    ∃ γ : ℝ → Plane, (∃ K : NNReal, LipschitzOnWith K γ (Icc 0 1)) ∧
      InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧ γ '' Icc 0 1 = range w.γ := by
  let γ := fun t : ℝ => w.γ (projIcc 0 1 zero_le_one t)
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : projIcc 0 1 zero_le_one t = ⟨t,ht⟩ :=
    projIcc_of_mem _ ht
  refine ⟨γ,⟨w.K,?_⟩,?_,?_,?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    simp only [γ,h u hu,h v hv]
    exact w.lip.dist_le_mul ⟨u,hu⟩ ⟨v,hv⟩
  · intro u hu v hv he
    let s : unitInterval := ⟨u,Ico_subset_Icc_self hu⟩
    let t : unitInterval := ⟨v,Ico_subset_Icc_self hv⟩
    have e : w.γ s = w.γ t := by simpa [γ,h u s.property,h v t.property] using he
    rcases lt_trichotomy u v with huv|huv|huv
    · exact (hv.2.ne (congrArg Subtype.val (w.simple s t huv e).2)).elim
    · exact huv
    · exact (hu.2.ne (congrArg Subtype.val (w.simple t s huv e.symm).2)).elim
  · simpa [γ] using w.loop
  · apply Subset.antisymm
    · rintro _ ⟨t,_,rfl⟩
      exact mem_range_self _
    · rintro _ ⟨t,rfl⟩
      exact ⟨t,t.property,by simp [γ,h t t.property]⟩

/-- Pairwise separating loops suffice for the graph reduction. The face
containing each mark agrees with its original piece up to a null set. -/
theorem Dissection.cyclic_graph_of_separators (D : Dissection a) (sep : ExcursionSeparation D)
    (p : Fin 4 → Plane) (hp : ∀ i, p i ∈ D.pieces i)
    (h : ∀ i j, i ≠ j → Nonempty (Winding.SimpleLoop D.supportSet (p i) (p j))) :
    ∃ G : Set Plane, IsCompact G ∧ G ⊆ D.supportSet ∧
      frontier (rectangle a) ⊆ G ∧ (innerFaces a G).ncard = 4 ∧
      (μH[1] (G ∩ interior (rectangle a))).toReal ≤ D.length ∧
      CyclicGraph G ∧
      ∀ i, let E := connectedComponentIn (interior (rectangle a) \ G) (p i)
           D.pieces i ⊆ E ∧ E \ D.pieces i ⊆ D.supportSet ∧
             volume E = ENNReal.ofReal (a/4) := by
  let ι := {z : Fin 4 × Fin 4 // z.1 ≠ z.2}
  let w (z : ι) := (h z.val.1 z.val.2 z.property).some
  choose γ hlip hi he hr using fun z => loop_param (w z)
  let T (i j : Fin 4) := if e : i ≠ j then range (w ⟨(i,j),e⟩).γ else ∅
  have ht : ∀ i j, IsCompact (T i j) := by
    intro i j
    unfold T
    split
    · exact isCompact_range (w _).γ.continuous
    · exact isCompact_empty
  have hs : ∀ i j, T i j ⊆ D.supportSet := by
    intro i j
    unfold T
    split
    · exact (w _).sub
    · exact empty_subset _
  have hsep : ∀ i j, i ≠ j → p j ∉ connectedComponentIn (T i j)ᶜ (p i) := by
    intro i j e
    simp only [T,dite_eq_left e]
    exact (w _).separates
  have eq : (⋃ i, ⋃ j, T i j) = ⋃ z, γ z '' Icc 0 1 := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i,j,hx⟩ := mem_iUnion₂.mp hx
      unfold T at hx
      split at hx
      · exact mem_iUnion.mpr ⟨⟨(i,j),by assumption⟩,by rw [hr]; exact hx⟩
      · exact hx.elim
    · intro x hx
      obtain ⟨⟨⟨i,j⟩,e⟩,hx⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨i,j,by simp only [T,dite_eq_left e]; rw [← hr]; exact hx⟩
  obtain ⟨hc,hg,hn,ha⟩ := D.union_of_separators hp T ht hs hsep
  refine ⟨_,hc,hg,subset_union_left,hn,?_,?_,ha⟩
  · apply ENNReal.toReal_mono ((measure_mono inter_subset_left).trans_lt D.finiteLength).ne
    apply measure_mono
    rintro x ⟨hx,hx'⟩
    exact ⟨(hg hx).resolve_right (fun hz => hz.2 hx'),hx'⟩
  · rw [eq]
    apply (graph_of_loops D sep γ hlip hi he (fun z => by rw [hr]; exact (w z).sub)).cyclic
    rintro x (hx|hx)
    · obtain ⟨B,hb,hB⟩ := wall_cycle D.width
      exact ⟨B,hb,hB.symm ▸ hx,hB.symm ▸ subset_union_left⟩
    · obtain ⟨z,hz⟩ := mem_iUnion.mp hx
      let B : Arc := ⟨γ z,0,1,zero_lt_one,(hlip z).choose_spec.continuousOn,
        hlip z,hi z,fun _ ht e => ht.1.ne'
          (hi z (Ioo_subset_Ico_self ht) (by simp) (e.trans (he z).symm))⟩
      exact ⟨B,he z,hz,(subset_iUnion (fun i => γ i '' Icc 0 1) z).trans subset_union_right⟩

theorem Dissection.graph_of_separators (D : Dissection a) (sep : ExcursionSeparation D)
    (p : Fin 4 → Plane) (hp : ∀ i, p i ∈ D.pieces i)
    (h : ∀ i j, i ≠ j → Nonempty (Winding.SimpleLoop D.supportSet (p i) (p j))) :
    ∃ G : Set Plane, IsCompact G ∧ G ⊆ D.supportSet ∧
      frontier (rectangle a) ⊆ G ∧ (innerFaces a G).ncard = 4 ∧
      (μH[1] (G ∩ interior (rectangle a))).toReal ≤ D.length ∧
      EmbeddedGraph G ∧
      ∀ i, let E := connectedComponentIn (interior (rectangle a) \ G) (p i)
           D.pieces i ⊆ E ∧ E \ D.pieces i ⊆ D.supportSet ∧
             volume E = ENNReal.ofReal (a/4) := by
  obtain ⟨G,hc,hg,hw,hn,hl,he,ha⟩ := D.cyclic_graph_of_separators sep p hp h
  exact ⟨G,hc,hg,hw,hn,hl,he.embedded,ha⟩

/-- The edges of an embedded graph intersect only at endpoints, which
have zero Hausdorff length. The sum counts only the portions in the
open rectangle, so that boundary edges contribute zero. -/
theorem Excursions.EmbeddedGraph.length_sum {G : Set Plane} (hg : EmbeddedGraph G)
    (hf : μH[1] (G ∩ interior (rectangle a)) < ∞) :
    ∃ E : Finset Arc, G = ⋃ A ∈ E, A.trace ∧
      (E : Set Arc).Pairwise (fun A B => Disjoint A.core B.trace) ∧
      (μH[1] (G ∩ interior (rectangle a))).toReal =
        ∑ A ∈ E, (μH[1] (A.trace ∩ interior (rectangle a))).toReal := by
  classical
  let _ := Measure.nullSingletonClass_hausdorff Plane (by norm_num : (0:ℝ) < 1)
  obtain ⟨E,hE,he,hpair⟩ := hg
  let F := fun A : Arc => A.trace ∩ interior (rectangle a)
  refine ⟨hE.toFinset,by simpa using he,by simpa using hpair,?_⟩
  have eq : G ∩ interior (rectangle a) = ⋃ A ∈ hE.toFinset, F A := by
    rw [he]
    ext x
    simp [F]
    grind
  rw [eq, measure_biUnion_finset₀, ENNReal.toReal_sum]
  · intro A hA
    apply measure_ne_top_of_subset _ hf.ne
    exact inter_subset_inter_left _ (he.symm ▸
      subset_iUnion₂ (s := fun B _ => B.trace) A (hE.mem_toFinset.mp hA))
  · intro A hA B hB hne
    have hd := hpair (hE.mem_toFinset.mp hA) (hE.mem_toFinset.mp hB) hne
    apply measure_mono_null (t := A.ends) _
      (((finite_singleton (A.γ A.r)).insert (A.γ A.l)).measure_zero _)
    rintro x ⟨⟨hx,_⟩,⟨hy,_⟩⟩
    rw [Arc.trace_eq] at hx
    exact hx.resolve_left (fun hz => disjoint_left.mp hd hz hy)
  · exact fun A _ => (A.compact.isClosed.measurableSet.inter
      isOpen_interior.measurableSet).nullMeasurableSet

/-- An embedded subgraph of the support has finite total interior length
bounded by the length of the original dissection. -/
theorem Dissection.graph_length_sum (D : Dissection a) {G : Set Plane}
    (hs : G ⊆ D.supportSet) (hg : EmbeddedGraph G) :
    ∃ E : Finset Arc, G = ⋃ A ∈ E, A.trace ∧
      (E : Set Arc).Pairwise (fun A B => Disjoint A.core B.trace) ∧
      (μH[1] (G ∩ interior (rectangle a))).toReal =
        ∑ A ∈ E, (μH[1] (A.trace ∩ interior (rectangle a))).toReal ∧
      ∑ A ∈ E, (μH[1] (A.trace ∩ interior (rectangle a))).toReal ≤ D.length := by
  have sub : G ∩ interior (rectangle a) ⊆ D.cuts ∩ interior (rectangle a) := by
    rintro x ⟨hx,hx'⟩
    exact ⟨(hs hx).resolve_right (fun hz => hz.2 hx'),hx'⟩
  have hf := (measure_mono (inter_subset_left (s := D.cuts)
    (t := interior (rectangle a))) (μ := μH[1])).trans_lt D.finiteLength
  obtain ⟨E,he,hd,hlen⟩ := hg.length_sum ((measure_mono sub).trans_lt hf)
  exact ⟨E,he,hd,hlen,hlen.ge.trans (ENNReal.toReal_mono hf.ne (measure_mono sub))⟩

end Ritangle2020
