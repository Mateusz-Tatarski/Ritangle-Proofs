module

public import Ritangle2020.FaceLift
public import Ritangle2020.FaceIncidence
public import Ritangle2020.Obstruction
public import Ritangle2020.ArcLift

@[expose] public section

/-! The upper bound on face incidence uses the fact that adding one arc
can create only one independent obstruction to a real angle lift. -/
namespace Ritangle2020
open Set MeasureTheory Excursions
open scoped ENNReal

variable {a : ℝ} {G H : Set Plane}

theorem phase_lift_of_component (hc : IsClosed H) {p q : Plane}
    (hp : p ∉ H) (h : q ∈ connectedComponentIn Hᶜ p) :
    ∃ f : Plane → ℝ, ContinuousOn f H ∧ ∀ x ∈ H, Circle.exp (f x) = phase p q x := by
  have ho : IsOpen (connectedComponentIn Hᶜ p) := hc.isOpen_compl.connectedComponentIn
  have hb := mem_connectedComponentIn (show p ∈ Hᶜ from hp)
  have hpath := ho.isConnected_iff_isPathConnected.mp ⟨⟨p,hb⟩,isPreconnected_connectedComponentIn⟩
  exact phase_lift_of_joined ((hpath.joinedIn _ hb _ h).mono (connectedComponentIn_subset _ _))

theorem face_lift_at_point (hc : IsClosed H) (hsub : H ⊆ G) {x p : Plane} (hx : x ∉ H)
    (hp : p ∈ interior (rectangle a) \ G)
    (he : x ∈ frontier (connectedComponentIn (interior (rectangle a) \ G) p)) :
    p ∈ connectedComponentIn Hᶜ x := by
  have ho : IsOpen (connectedComponentIn Hᶜ x) := hc.isOpen_compl.connectedComponentIn
  obtain ⟨y,hy',hy⟩ := mem_closure_iff.mp he.1 _ ho (mem_connectedComponentIn hx)
  have h := connectedComponentIn_mono p (show interior (rectangle a) \ G ⊆ Hᶜ from
    fun _ h e => h.2 (hsub e)) hy
  rw [connectedComponentIn_eq hy',← connectedComponentIn_eq h]
  exact mem_connectedComponentIn (fun e => hp.2 (hsub e))

theorem face_points_separated (hw : frontier (rectangle a) ⊆ G) {p q : Plane}
    (hp : p ∈ interior (rectangle a) \ G)
    (hne : connectedComponentIn (interior (rectangle a) \ G) p ≠
      connectedComponentIn (interior (rectangle a) \ G) q) :
    q ∉ connectedComponentIn Gᶜ p := by
  rw [inner_component hw hp]
  exact fun h => hne (connectedComponentIn_eq h)

/-- A single edge cannot separate three points that were in one face. -/
theorem no_triple_split (ha : 1 ≤ a) (hw : frontier (rectangle a) ⊆ G)
    (hc : IsClosed H) (A : Arc) (he : G = H ∪ A.trace) (hends : A.ends ⊆ H)
    (hd : Disjoint A.core H) {p q r : Plane}
    (hp : p ∈ interior (rectangle a) \ G) (hq : q ∈ interior (rectangle a) \ G)
    (hr : r ∈ interior (rectangle a) \ G)
    (hpr : p ∈ connectedComponentIn Hᶜ r) (hqr : q ∈ connectedComponentIn Hᶜ r)
    (hpq' : q ∉ connectedComponentIn Gᶜ p) (hpr' : r ∉ connectedComponentIn Gᶜ p)
    (hqr' : r ∉ connectedComponentIn Gᶜ q) : False := by
  have hs : H ⊆ G := he.symm ▸ subset_union_left
  have hc' : IsClosed G := he.symm ▸ hc.union A.compact.isClosed
  obtain ⟨f,hf,ef⟩ := phase_lift_of_component hc (fun h => hp.2 (hs h))
    (show r ∈ connectedComponentIn Hᶜ p by
      rw [← connectedComponentIn_eq hpr]
      exact mem_connectedComponentIn (fun h => hr.2 (hs h)))
  obtain ⟨g,hg,eg⟩ := phase_lift_of_component hc (fun h => hq.2 (hs h))
    (show r ∈ connectedComponentIn Hᶜ q by
      rw [← connectedComponentIn_eq hqr]
      exact mem_connectedComponentIn (fun h => hr.2 (hs h)))
  have hP : ContinuousOn (phase p r) (H ∪ A.trace) :=
    (phase_continuous _ _).mono (fun x hx h => h.elim
      (fun e => hp.2 (e ▸ (he.symm ▸ hx : x ∈ G))) (fun e => hr.2 (e ▸ (he.symm ▸ hx : x ∈ G))))
  have hQ : ContinuousOn (phase q r) (H ∪ A.trace) :=
    (phase_continuous _ _).mono (fun x hx h => h.elim
      (fun e => hq.2 (e ▸ (he.symm ▸ hx : x ∈ G))) (fun e => hr.2 (e ▸ (he.symm ▸ hx : x ∈ G))))
  obtain ⟨n,m,hn,k,hk,ek⟩ := arc_lift A hc hends hd hf hg hP hQ ef eg
  rw [← he] at hk ek
  rcases hn with hn | hm
  · exact no_phase_product_lift hc' hp.2 hq.2 hr.2 hpq' hpr'
      (inner_component_bounded ha hw hp) n m hn k hk ek
  · have hqp' : p ∉ connectedComponentIn Gᶜ q := fun h =>
      hpq' (by rw [← connectedComponentIn_eq h]; exact mem_connectedComponentIn hq.2)
    exact no_phase_product_lift hc' hq.2 hp.2 hr.2 hqp' hqr'
      (inner_component_bounded ha hw hq) m n hm k hk (fun x hx => (ek x hx).trans (mul_comm _ _))

theorem Dissection.no_triple_point (D : Dissection a) (hg : EmbeddedGraph G)
    (hw : frontier (rectangle a) ⊆ G) :
    ∃ V : Set Plane, V.Finite ∧ ∀ x ∈ G, x ∉ V →
      ∀ E ∈ innerFaces a G, ∀ F ∈ innerFaces a G, ∀ B ∈ innerFaces a G,
        x ∈ frontier E → x ∈ frontier F → x ∈ frontier B → E ≠ F → E ≠ B → F = B := by
  obtain ⟨S,hS,he,hd⟩ := hg
  let V := ⋃ A ∈ S, A.ends
  refine ⟨V,hS.biUnion (fun A _ => (finite_singleton _).insert _),?_⟩
  rintro x hx hx' _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ _ ⟨r,hr,rfl⟩ hE hF hB hEF hEB
  by_contra hFB
  obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp (he ▸ hx)
  rw [A.trace_eq] at hxA
  have hxa := hxA.resolve_right (fun h => hx' (mem_iUnion₂.mpr ⟨A,hA,h⟩))
  let H := G \ A.core
  have hc : IsClosed H := isOpen_compl_iff.mp (open_subarc hS he hd hA le_rfl le_rfl A.lt)
  have hs : H ⊆ G := sdiff_subset
  have hends : A.ends ⊆ H := by
    intro y hy
    refine ⟨he.symm ▸ (mem_iUnion₂.mpr ⟨A,hA,A.trace_eq.symm ▸ Or.inr hy⟩),?_⟩
    rintro ⟨t,ht,rfl⟩
    rcases hy with h|h
    · exact ht.1.ne' (A.inj (Ioo_subset_Ico_self ht) (left_mem_Ico.mpr A.lt) h)
    · exact A.last t ht h
  have eh : G = H ∪ A.trace := by
    refine Subset.antisymm ?_ (union_subset hs (he.symm ▸ subset_iUnion₂ (s := fun B _ => B.trace) A hA))
    intro y hy
    by_cases h : y ∈ A.core
    · exact Or.inr (image_mono Ioo_subset_Icc_self h)
    exact Or.inl ⟨hy,h⟩
  have h₁ := face_lift_at_point hc hs (fun h => h.2 hxa) hp hE
  have h₂ := face_lift_at_point hc hs (fun h => h.2 hxa) hq hF
  have h₃ := face_lift_at_point hc hs (fun h => h.2 hxa) hr hB
  exact no_triple_split D.width hw hc A eh hends disjoint_sdiff_right hp hq hr
    (connectedComponentIn_eq h₃ ▸ h₁) (connectedComponentIn_eq h₃ ▸ h₂)
    (face_points_separated hw hp hEF) (face_points_separated hw hp hEB)
    (face_points_separated hw hq hFB)

/-- Almost every point of the interior graph belongs to exactly two
distinct face boundaries. The exceptional set consists of vertices. -/
theorem Dissection.internal_length_sum (D : Dissection a) (hs : G ⊆ D.supportSet)
    (hg : CyclicGraph G) (hw : frontier (rectangle a) ⊆ G) :
    ∑ E ∈ (D.reduced_faces_card hs hg.embedded.closed).1.toFinset,
      (μH[1] (frontier E ∩ interior (rectangle a))).toReal =
      2 * (μH[1] (G ∩ interior (rectangle a))).toReal := by
  classical
  let _ := Measure.nullSingletonClass_hausdorff Plane (zero_lt_one : (0:ℝ) < 1)
  let F := (D.reduced_faces_card hs hg.embedded.closed).1
  let U := interior (rectangle a)
  let f := fun E : Set Plane => (frontier E ∩ U).indicator (fun _ => (1:ℝ≥0∞))
  have hm (E : Set Plane) : MeasurableSet (frontier E ∩ U) :=
    isClosed_frontier.measurableSet.inter isOpen_interior.measurableSet
  have hf : ∀ E ∈ F.toFinset, Measurable (f E) := fun E _ => measurable_const.indicator (hm E)
  have hfinite : ∀ E ∈ F.toFinset, μH[1] (frontier E ∩ U) ≠ ∞ := fun E hE =>
    measure_ne_top_of_subset ((inter_subset_left.trans
      (D.face_frontier_subset hg.embedded.closed hw (F.mem_toFinset.mp hE))).trans hs)
      D.support_length.ne
  obtain ⟨V,hV,h⟩ := D.internal_two_faces hs hg hw
  obtain ⟨W,hW,h'⟩ := D.no_triple_point hg.embedded hw
  have hform : ∀ᵐ x ∂μH[1], ∑ E ∈ F.toFinset, f E x =
      (G ∩ U).indicator (fun _ => (2:ℝ≥0∞)) x := by
    apply ae_iff.mpr
    apply measure_mono_null _ ((hV.union hW).measure_zero _)
    intro x hx
    by_contra hx'
    apply hx
    by_cases hxg : x ∈ G ∩ U
    · obtain ⟨E,hE,B,hB,hne,he,hb⟩ := h x hxg (fun h => hx' (Or.inl h))
      have hpair : {E,B} ⊆ F.toFinset := by
        intro J hJ
        simp at hJ
        rcases hJ with rfl|rfl
        · exact F.mem_toFinset.mpr hE
        · exact F.mem_toFinset.mpr hB
      rw [← Finset.sum_subset hpair,Finset.sum_pair hne,indicator_of_mem hxg]
      · simp [f,indicator_of_mem (show x ∈ frontier E ∩ U from ⟨he,hxg.2⟩),
          indicator_of_mem (show x ∈ frontier B ∩ U from ⟨hb,hxg.2⟩),one_add_one_eq_two]
      · intro J hJ hJ'
        have hn : x ∉ frontier J ∩ U := by
          intro hJx
          have hne' : E ≠ J := fun e => hJ' (by simp [e])
          have eq := h' x hxg.1 (fun h => hx' (Or.inr h)) E hE B hB J
            (F.mem_toFinset.mp hJ) he hb hJx.1 hne hne'
          exact hJ' (by simp [eq])
        exact indicator_of_notMem hn _
    · rw [indicator_of_notMem hxg]
      apply Finset.sum_eq_zero
      intro E hE
      have hn : x ∉ frontier E ∩ U := fun h => hxg
        ⟨D.face_frontier_subset hg.embedded.closed hw (F.mem_toFinset.mp hE) h.1,h.2⟩
      exact indicator_of_notMem hn _
  have hsum := lintegral_congr_ae hform
  rw [lintegral_indicator_const (hg.embedded.closed.measurableSet.inter isOpen_interior.measurableSet),
    lintegral_finsetSum _ hf] at hsum
  have hsum' : ∑ E ∈ F.toFinset, μH[1] (frontier E ∩ U) = 2 * μH[1] (G ∩ U) := by
    refine Eq.trans (Finset.sum_congr rfl fun E _ => ?_) hsum
    rw [show f E = _ from rfl,lintegral_indicator_const (hm E),one_mul]
  have hr := congrArg ENNReal.toReal hsum'
  rw [ENNReal.toReal_mul,ENNReal.toReal_sum hfinite] at hr
  simpa using hr

theorem Dissection.internal_length_lower (D : Dissection a) (hs : G ⊆ D.supportSet)
    (hg : CyclicGraph G) (hw : frontier (rectangle a) ⊆ G) :
    2 * (μH[1] (G ∩ interior (rectangle a))).toReal ≤
      ∑ E ∈ (D.reduced_faces_card hs hg.embedded.closed).1.toFinset,
        (μH[1] (frontier E ∩ interior (rectangle a))).toReal :=
  (D.internal_length_sum hs hg hw).ge

end Ritangle2020
