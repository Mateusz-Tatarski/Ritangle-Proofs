module

public import Ritangle2020.Excursions
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-! Boundary incidences for faces of a finite cut graph. -/
namespace Ritangle2020
open Set Metric MeasureTheory Excursions
open scoped ENNReal

variable {a : ℝ} {G : Set Plane}

theorem Excursions.EmbeddedGraph.closed (hg : EmbeddedGraph G) : IsClosed G := by
  obtain ⟨E,hE,rfl,_⟩ := hg
  exact hE.isClosed_biUnion (fun A _ => A.compact.isClosed)

private theorem convex_rect (a : ℝ) : Convex ℝ (rectangle a) := by
  have hf (i : Fin 2) : IsLinearMap ℝ (fun x : Plane => x i) :=
    (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) i).isLinear
  exact (convex_halfSpace_ge (hf 0) 0).inter ((convex_halfSpace_le (hf 0) a).inter
    ((convex_halfSpace_ge (hf 1) 0).inter (convex_halfSpace_le (hf 1) 1)))

/-- Removing a subset of the support leaves a dense subset of the rectangle. -/
theorem Dissection.closure_reduced (D : Dissection a) (hs : G ⊆ D.supportSet) :
    closure (interior (rectangle a) \ G) = closure (rectangle a) := by
  obtain ⟨p,_,hp⟩ := D.exists_marks
  have hne : (interior (rectangle a)).Nonempty := by
    have h : p 0 ∈ interior (rectangle a) \ D.cuts :=
      D.cover ▸ mem_iUnion.mpr ⟨0,(hp 0).1⟩
    exact ⟨p 0,h.1⟩
  refine Subset.antisymm (closure_mono (sdiff_subset.trans interior_subset)) ?_
  rw [← (convex_rect a).closure_interior_eq_closure_of_nonempty_interior hne]
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  by_contra h
  let U := interior (rectangle a) ∩ (closure (interior (rectangle a) \ G))ᶜ
  have ho : IsOpen U := isOpen_interior.inter isClosed_closure.isOpen_compl
  have hu : U ⊆ G := fun _ hy => by
    by_contra h'
    exact hy.2 (subset_closure ⟨hy.1,h'⟩)
  exact (ho.measure_pos volume ⟨x,hx,h⟩).ne' (measure_mono_null (hu.trans hs) D.support_area_zero)

/-- A face of a closed graph cannot have boundary away from the graph
when the graph includes the entire rectangle boundary. -/
theorem Dissection.face_frontier_subset (_D : Dissection a) (hc : IsClosed G)
    (hw : frontier (rectangle a) ⊆ G) {E : Set Plane} (hE : E ∈ innerFaces a G) :
    frontier E ⊆ G := by
  obtain ⟨y,hy,rfl⟩ := hE
  let U := interior (rectangle a) \ G
  let F := connectedComponentIn U y
  have ho : IsOpen U := isOpen_interior.sdiff hc
  have hf : IsOpen F := ho.connectedComponentIn
  intro x hx
  by_contra h
  have hr : x ∈ closure (rectangle a) :=
    closure_mono ((connectedComponentIn_subset U y).trans (sdiff_subset.trans interior_subset)) hx.1
  have hu : x ∈ U := ⟨by_contra fun hn => h (hw ⟨hr,hn⟩),h⟩
  have hb : x ∈ connectedComponentIn U x := mem_connectedComponentIn hu
  obtain ⟨z,hz,hzf⟩ := mem_closure_iff.mp hx.1 _ ho.connectedComponentIn hb
  have he : F = connectedComponentIn U x :=
    (connectedComponentIn_eq hzf).trans (connectedComponentIn_eq hz).symm
  exact hx.2 (hf.interior_eq.symm ▸ (he.symm ▸ hb : x ∈ F))

/-- Every point of the graph is on some inner face boundary, including
all vertices and the corners of the rectangle. -/
theorem Dissection.face_frontier_cover (D : Dissection a) (hs : G ⊆ D.supportSet)
    (hc : IsClosed G) (hw : frontier (rectangle a) ⊆ G) :
    (⋃ E ∈ innerFaces a G, frontier E) = G := by
  refine Subset.antisymm (iUnion₂_subset fun _ hE => D.face_frontier_subset hc hw hE) ?_
  let U := interior (rectangle a) \ G
  let F := innerFaces a G
  have hF : F.Finite := (D.reduced_faces_card hs hc).1
  have hcu : U ⊆ ⋃ E ∈ F, closure E := fun x hx =>
    mem_iUnion₂.mpr ⟨_,⟨x,hx,rfl⟩,subset_closure (mem_connectedComponentIn hx)⟩
  have hsub : closure U ⊆ ⋃ E ∈ F, closure E :=
    closure_minimal hcu (hF.isClosed_biUnion fun _ _ => isClosed_closure)
  intro x hx
  have hr : x ∈ closure (rectangle a) :=
    (hs hx).elim (fun h => subset_closure (D.contained h)) (fun h => frontier_subset_closure h)
  rw [← D.closure_reduced hs] at hr
  obtain ⟨E,⟨y,hy,rfl⟩,hz⟩ := mem_iUnion₂.mp (hsub hr)
  exact mem_iUnion₂.mpr ⟨_,⟨y,hy,rfl⟩,hz,fun h =>
    (connectedComponentIn_subset U y (interior_subset h)).2 hx⟩

namespace Excursions

/-- The open part of any subarc is relatively open in the graph.
The complement is the union of the other edges and two compact tails. -/
theorem open_subarc {G : Set Plane} {E : Set Arc} (hE : E.Finite)
    (he : G = ⋃ A ∈ E, A.trace) (hd : E.Pairwise (fun A B => Disjoint A.core B.trace))
    {A : Arc} (hA : A ∈ E) {u v : ℝ} (hu : A.l ≤ u) (hv : v ≤ A.r) (huv : u < v) :
    IsOpen (G \ A.γ '' Ioo u v)ᶜ := by
  let H := ⋃ B ∈ E \ {A}, B.trace
  have hc : IsClosed H := (hE.sdiff).isClosed_biUnion (fun B _ => B.compact.isClosed)
  have h₁ : IsClosed (A.γ '' Icc A.l u) :=
    (isCompact_Icc.image_of_continuousOn (A.cont.mono (Icc_subset_Icc le_rfl
      (huv.le.trans hv)))).isClosed
  have h₂ : IsClosed (A.γ '' Icc v A.r) :=
    (isCompact_Icc.image_of_continuousOn (A.cont.mono (Icc_subset_Icc
      (hu.trans huv.le) le_rfl))).isClosed
  have eq : G \ A.γ '' Ioo u v = H ∪ (A.γ '' Icc A.l u ∪ A.γ '' Icc v A.r) := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      rw [he] at hx
      obtain ⟨B,hB,hx⟩ := mem_iUnion₂.mp hx
      by_cases h : B = A
      · subst B
        obtain ⟨t,ht,rfl⟩ := hx
        right
        by_cases h : t ≤ u
        · exact Or.inl ⟨t,⟨ht.1,h⟩,rfl⟩
        · exact Or.inr ⟨t,⟨le_of_not_gt (fun h' => hx' ⟨t,⟨lt_of_not_ge h,h'⟩,rfl⟩),ht.2⟩,rfl⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨B,⟨hB,h⟩,hx⟩)
    · rw [he]
      rintro (hx|hx)
      · obtain ⟨B,hB,hx⟩ := mem_iUnion₂.mp hx
        exact ⟨mem_iUnion₂.mpr ⟨B,hB.1,hx⟩,fun hy => disjoint_left.mp
          (hd hA hB.1 (Ne.symm hB.2)) (image_mono (Ioo_subset_Ioo hu hv) hy) hx⟩
      · have h : x ∈ A.trace := by
          rcases hx with hx|hx
          · exact image_mono (Icc_subset_Icc le_rfl (huv.le.trans hv)) hx
          · exact image_mono (Icc_subset_Icc (hu.trans huv.le) le_rfl) hx
        refine ⟨mem_iUnion₂.mpr ⟨A,hA,h⟩,?_⟩
        rintro ⟨t,ht,rfl⟩
        have ht' : t ∈ Ioo A.l A.r := Ioo_subset_Ioo hu hv ht
        rcases hx with ⟨s,hs,e⟩|⟨s,hs,e⟩
        · exact ht.1.not_ge ((A.inj ⟨hs.1,hs.2.trans_lt (huv.trans_le hv)⟩
            (Ioo_subset_Ico_self ht') e) ▸ hs.2)
        · rcases hs.2.eq_or_lt with h'|h'
          · exact A.last t ht' (e.symm.trans (congrArg A.γ h'))
          · exact ht.2.not_ge ((A.inj ⟨hu.trans (huv.le.trans hs.1),h'⟩
              (Ioo_subset_Ico_self ht') e) ▸ hs.1)
  rw [eq]
  exact (hc.union (h₁.union h₂)).isOpen_compl

private def pt (u v : ℝ) : Plane := WithLp.toLp 2 ![u,v]

private theorem pt_dist (u v x y : ℝ) :
    dist (pt u v) (pt x y) = Real.sqrt ((u-x)^2 + (v-y)^2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [pt,Real.norm_eq_abs]

/-- At any wall point, two nontrivial straight segments of wall may be
taken in an arbitrarily small ball, including at a corner. -/
private theorem wall_rays (ha : 1 ≤ a) {x : Plane} (hx : x ∈ frontier (rectangle a))
    {e : ℝ} (he : 0 < e) :
    ∃ y z : Plane, y ≠ x ∧ z ≠ x ∧ y ∈ ball x e ∧ z ∈ ball x e ∧
      segment ℝ x y ⊆ frontier (rectangle a) ∧ segment ℝ x z ⊆ frontier (rectangle a) ∧
      (∀ w ∈ segment ℝ x y, w ∈ segment ℝ x z → w = x) := by
  obtain ⟨⟨h₀,h₁,h₂,h₃⟩,hw⟩ := (frontier_coords a x).mp hx
  let X := x 0
  let Y := x 1
  have hxp : pt X Y = x := by ext i; fin_cases i <;> rfl
  have nearH (s : ℝ) (hs : |s| < e) : pt (X+s) Y ∈ ball x e := by
    rw [mem_ball, ← hxp, pt_dist]
    simpa [Real.sqrt_sq_eq_abs] using hs
  have nearV (s : ℝ) (hs : |s| < e) : pt X (Y+s) ∈ ball x e := by
    rw [mem_ball, ← hxp, pt_dist]
    simpa [Real.sqrt_sq_eq_abs] using hs
  have hH (hy : Y = 0 ∨ Y = 1) (s : ℝ) (hs : 0 ≤ X+s) (hs' : X+s ≤ a) :
      segment ℝ x (pt (X+s) Y) ⊆ frontier (rectangle a) := by
    intro w hw'
    have hr := (convex_rect a).segment_subset (x := x) (y := pt (X+s) Y)
      ⟨h₀,h₁,h₂,h₃⟩ ⟨hs,hs',h₂,h₃⟩ hw'
    have hw'' : w 1 = Y := by
      rw [segment_eq_image] at hw'
      obtain ⟨t,_,rfl⟩ := hw'
      change (1-t)*Y+t*Y = Y
      ring
    exact (frontier_coords a w).mpr ⟨hr,Or.inr (Or.inr (hw'' ▸ hy))⟩
  have hV (hx' : X = 0 ∨ X = a) (s : ℝ) (hs : 0 ≤ Y+s) (hs' : Y+s ≤ 1) :
      segment ℝ x (pt X (Y+s)) ⊆ frontier (rectangle a) := by
    intro w hw'
    have hr := (convex_rect a).segment_subset (x := x) (y := pt X (Y+s))
      ⟨h₀,h₁,h₂,h₃⟩ ⟨h₀,h₁,hs,hs'⟩ hw'
    have hw'' : w 0 = X := by
      rw [segment_eq_image] at hw'
      obtain ⟨t,_,rfl⟩ := hw'
      change (1-t)*X+t*X = X
      ring
    exact (frontier_coords a w).mpr ⟨hr,(hw'' ▸ hx'.imp id Or.inl)⟩
  have hH' (s : ℝ) (hs : s ≠ 0) : pt (X+s) Y ≠ x := by
    intro h
    have eq : X+s = X := congrArg (fun w => w 0) h
    exact hs (by linarith)
  have hV' (s : ℝ) (hs : s ≠ 0) : pt X (Y+s) ≠ x := by
    intro h
    have eq : Y+s = Y := congrArg (fun w => w 1) h
    exact hs (by linarith)
  have hcomb (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) (hs' : |s| < e) (ht' : |t| < e)
      (hs₀ : 0 ≤ X+s) (hs₁ : X+s ≤ a) (ht₀ : 0 ≤ Y+t) (ht₁ : Y+t ≤ 1)
      (hX : X = 0 ∨ X = a) (hY : Y = 0 ∨ Y = 1) :
      ∃ y z : Plane, y ≠ x ∧ z ≠ x ∧ y ∈ ball x e ∧ z ∈ ball x e ∧
        segment ℝ x y ⊆ frontier (rectangle a) ∧ segment ℝ x z ⊆ frontier (rectangle a) ∧
        (∀ w ∈ segment ℝ x y, w ∈ segment ℝ x z → w = x) := by
    refine ⟨_,_,hH' s hs,hV' t ht,nearH s hs',nearV t ht',hH hY s hs₀ hs₁,
      hV hX t ht₀ ht₁,?_⟩
    intro w hy hz
    rw [segment_eq_image] at hy hz
    obtain ⟨u,_,rfl⟩ := hy
    obtain ⟨v,_,hv⟩ := hz
    have eq : (1-v)*X+v*X = (1-u)*X+u*(X+s) := congrArg (fun w => w 0) hv
    have hu : u = 0 := (mul_eq_zero.mp (show u*s = 0 by linarith)).resolve_right hs
    simp [hu]
  change X = 0 ∨ X = a ∨ Y = 0 ∨ Y = 1 at hw
  change 0 ≤ X at h₀
  change X ≤ a at h₁
  change 0 ≤ Y at h₂
  change Y ≤ 1 at h₃
  by_cases hX : X = 0 ∨ X = a
  · by_cases hY : Y = 0 ∨ Y = 1
    · let d := min (e/2) (1/2)
      have hd : 0 < d := lt_min (by linarith) (by norm_num)
      have hd' : d < e := (min_le_left _ _).trans_lt (by linarith)
      have hd'' : d ≤ 1/2 := min_le_right _ _
      have hs : ∃ s : ℝ, s ≠ 0 ∧ |s| < e ∧ 0 ≤ X+s ∧ X+s ≤ a := by
        rcases hX with h|h
        · exact ⟨d,hd.ne',by rw [abs_of_pos hd]; exact hd',by linarith,by linarith⟩
        · exact ⟨-d,neg_ne_zero.mpr hd.ne',by rw [abs_neg,abs_of_pos hd]; exact hd',
            by linarith,by linarith⟩
      have ht : ∃ t : ℝ, t ≠ 0 ∧ |t| < e ∧ 0 ≤ Y+t ∧ Y+t ≤ 1 := by
        rcases hY with h|h
        · exact ⟨d,hd.ne',by rw [abs_of_pos hd]; exact hd',by linarith,by linarith⟩
        · exact ⟨-d,neg_ne_zero.mpr hd.ne',by rw [abs_neg,abs_of_pos hd]; exact hd',
            by linarith,by linarith⟩
      obtain ⟨s,hs,hs',hs₀,hs₁⟩ := hs
      obtain ⟨t,ht,ht',ht₀,ht₁⟩ := ht
      exact hcomb s t hs ht hs' ht' hs₀ hs₁ ht₀ ht₁ hX hY
    · let d := min (e/2) (min Y (1-Y))
      have hd : 0 < d := lt_min (by linarith) (lt_min (by grind) (by grind))
      have hd' : d < e := (min_le_left _ _).trans_lt (by linarith)
      have hd'' : d ≤ min Y (1-Y) := min_le_right _ _
      refine ⟨_,_,hV' (-d) (neg_ne_zero.mpr hd.ne'),hV' d hd.ne',
        nearV _ (by rw [abs_neg,abs_of_pos hd]; exact hd'), nearV _ (by rw [abs_of_pos hd]; exact hd'),
        hV hX _ (by linarith [min_le_left Y (1-Y)]) (by linarith),
        hV hX _ (by linarith) (by linarith [min_le_right Y (1-Y)]),?_⟩
      intro w hy hz
      rw [segment_eq_image] at hy hz
      obtain ⟨u,hu,rfl⟩ := hy
      obtain ⟨v,hv,h⟩ := hz
      have eq : (1-v)*Y+v*(Y+d) = (1-u)*Y+u*(Y + -d) := congrArg (fun w => w 1) h
      have hu' : u = 0 := by nlinarith [hu.1,hv.1]
      simp [hu']
  · have hY : Y = 0 ∨ Y = 1 := by grind
    let d := min (e/2) (min X (a-X))
    have hd : 0 < d := lt_min (by linarith) (lt_min (by grind) (by grind))
    have hd' : d < e := (min_le_left _ _).trans_lt (by linarith)
    have hd'' : d ≤ min X (a-X) := min_le_right _ _
    refine ⟨_,_,hH' (-d) (neg_ne_zero.mpr hd.ne'),hH' d hd.ne',
      nearH _ (by rw [abs_neg,abs_of_pos hd]; exact hd'), nearH _ (by rw [abs_of_pos hd]; exact hd'),
      hH hY _ (by linarith [min_le_left X (a-X)]) (by linarith),
      hH hY _ (by linarith) (by linarith [min_le_right X (a-X)]),?_⟩
    intro w hy hz
    rw [segment_eq_image] at hy hz
    obtain ⟨u,hu,rfl⟩ := hy
    obtain ⟨v,hv,h⟩ := hz
    have eq : (1-v)*X+v*(X+d) = (1-u)*X+u*(X + -d) := congrArg (fun w => w 0) h
    have hu' : u = 0 := by nlinarith [hu.1,hv.1]
    simp [hu']


/-- A nonvertex point on the walls has a neighbourhood in which the whole
graph is on the walls. Use the two wall rays and the inverse of the edge
on a compact parameter interval to see that they fill an open subarc. -/
theorem local_wall {E : Set Arc} (ha : 1 ≤ a) (hE : E.Finite)
    (he : G = ⋃ A ∈ E, A.trace) (hd : E.Pairwise (fun A B => Disjoint A.core B.trace))
    (hw : frontier (rectangle a) ⊆ G) {A : Arc} (hA : A ∈ E)
    {x : Plane} (hx : x ∈ A.core) (hwall : x ∈ frontier (rectangle a)) :
    ∃ r > 0, G ∩ ball x r ⊆ frontier (rectangle a) := by
  obtain ⟨t,ht,rfl⟩ := hx
  let l := (A.l+t)/2
  let r := (t+A.r)/2
  have h₁ : A.l < l := by unfold l; linarith [ht.1]
  have h₂ : l < t := by unfold l; linarith [ht.1]
  have h₃ : t < r := by unfold r; linarith [ht.2]
  have h₄ : r < A.r := by unfold r; linarith [ht.2]
  have ho := open_subarc hE he hd hA h₁.le h₄.le (h₂.trans h₃)
  obtain ⟨e,he',hb⟩ := Metric.isOpen_iff.mp ho (A.γ t)
    (fun h => h.2 ⟨t,⟨h₂,h₃⟩,rfl⟩)
  obtain ⟨y,z,hy,hz,hyb,hzb,hyw,hzw,hdis⟩ := wall_rays ha hwall he'
  let K := Icc l r
  let f := fun s : K => A.γ s
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp
    (A.cont.mono (Icc_subset_Icc h₁.le h₄.le))
  have hi : Function.Injective f := fun s u h => Subtype.ext
    (A.inj ⟨h₁.le.trans s.property.1,s.property.2.trans_lt h₄⟩
      ⟨h₁.le.trans u.property.1,u.property.2.trans_lt h₄⟩ h)
  have hr (w : Plane) (hwb : w ∈ ball (A.γ t) e)
      (hww : segment ℝ (A.γ t) w ⊆ frontier (rectangle a)) :
      ∃ s : K, f s = w ∧ IsPreconnected (f ⁻¹' segment ℝ (A.γ t) w) := by
    have hsub : segment ℝ (A.γ t) w ⊆ range f := by
      intro v hv
      have h := (convex_ball (A.γ t) e).segment_subset (mem_ball_self he') hwb hv
      obtain ⟨s,hs,rfl⟩ := not_not.mp (fun h' => hb h ⟨hw (hww hv),h'⟩)
      exact ⟨⟨s,Ioo_subset_Icc_self hs⟩,rfl⟩
    obtain ⟨s,hs⟩ := hsub (right_mem_segment ℝ _ _)
    exact ⟨s,hs,(convex_segment _ _).isPreconnected.preimage_of_isClosedMap
      hi hf.isClosedMap hsub⟩
  obtain ⟨s,hs,hps⟩ := hr y hyb hyw
  obtain ⟨u,hu,hpu⟩ := hr z hzb hzw
  let t' : K := ⟨t,h₂.le,h₃.le⟩
  have hst : s ≠ t' := fun h => hy (hs.symm.trans (congrArg f h))
  have hut : u ≠ t' := fun h => hz (hu.symm.trans (congrArg f h))
  have hys : s ∈ f ⁻¹' segment ℝ (A.γ t) y := hs.symm ▸ right_mem_segment ℝ _ _
  have hzu : u ∈ f ⁻¹' segment ℝ (A.γ t) z := hu.symm ▸ right_mem_segment ℝ _ _
  have hyt : t' ∈ f ⁻¹' segment ℝ (A.γ t) y := left_mem_segment ℝ _ _
  have hzt : t' ∈ f ⁻¹' segment ℝ (A.γ t) z := left_mem_segment ℝ _ _
  have hbetween : ∃ m n : K, m < t' ∧ t' < n ∧
      ∀ w ∈ Icc m n, f w ∈ frontier (rectangle a) := by
    rcases lt_or_gt_of_ne hst with hs'|hs' <;> rcases lt_or_gt_of_ne hut with hu'|hu'
    · rcases le_total s u with h|h
      · exact (hut (hi (hdis _ (hps.Icc_subset hys hyt ⟨h,hu'.le⟩) hzu))).elim
      · exact (hst (hi (hdis _ hys (hpu.Icc_subset hzu hzt ⟨h,hs'.le⟩)))).elim
    · refine ⟨s,u,hs',hu',fun w hw' => ?_⟩
      rcases le_total w t' with h|h
      · exact hyw (hps.Icc_subset hys hyt ⟨hw'.1,h⟩)
      · exact hzw (hpu.Icc_subset hzt hzu ⟨h,hw'.2⟩)
    · refine ⟨u,s,hu',hs',fun w hw' => ?_⟩
      rcases le_total w t' with h|h
      · exact hzw (hpu.Icc_subset hzu hzt ⟨hw'.1,h⟩)
      · exact hyw (hps.Icc_subset hyt hys ⟨h,hw'.2⟩)
    · rcases le_total s u with h|h
      · exact (hst (hi (hdis _ hys (hpu.Icc_subset hzt hzu ⟨hs'.le,h⟩)))).elim
      · exact (hut (hi (hdis _ (hps.Icc_subset hyt hys ⟨hu'.le,h⟩) hzu))).elim
  obtain ⟨m,n,hm,hn,hsub⟩ := hbetween
  have hmo : A.l ≤ m.val := h₁.le.trans m.property.1
  have hno : n.val ≤ A.r := n.property.2.trans h₄.le
  have hmn : m.val < n.val := hm.trans hn
  obtain ⟨d,hd',hb'⟩ := Metric.isOpen_iff.mp (open_subarc hE he hd hA hmo hno hmn)
    (A.γ t) (fun h => h.2 ⟨t,⟨hm,hn⟩,rfl⟩)
  refine ⟨d,hd',fun w hw' => ?_⟩
  obtain ⟨v,hv,rfl⟩ := not_not.mp (fun h => hb' hw'.2 ⟨hw'.1,h⟩)
  exact hsub ⟨v,m.property.1.trans hv.1.le,hv.2.le.trans n.property.2⟩ ⟨hv.1.le,hv.2.le⟩

/-- A whole edge core is either interior or on the walls. -/
theorem edge_core_cases (ha : 1 ≤ a) {E : Set Arc} (hE : E.Finite)
    (he : G = ⋃ A ∈ E, A.trace) (hd : E.Pairwise (fun A B => Disjoint A.core B.trace))
    (hw : frontier (rectangle a) ⊆ G) (hs : G ⊆ rectangle a) {A : Arc} (hA : A ∈ E) :
    A.core ⊆ interior (rectangle a) ∨ A.core ⊆ frontier (rectangle a) := by
  have hc : A.core ⊆ G := he.symm ▸ (image_mono Ioo_subset_Icc_self).trans
    (subset_iUnion₂ (s := fun B _ => B.trace) A hA)
  let W := ⋃ x : ↥(A.core ∩ frontier (rectangle a)), ball x.val
    (local_wall ha hE he hd hw hA x.property.1 x.property.2).choose
  have ho : IsOpen W := isOpen_iUnion fun _ => isOpen_ball
  have hW : G ∩ W ⊆ frontier (rectangle a) := by
    rintro x ⟨hg,hx⟩
    obtain ⟨y,hy⟩ := mem_iUnion.mp hx
    exact (local_wall ha hE he hd hw hA y.property.1 y.property.2).choose_spec.2 ⟨hg,hy⟩
  have hp : IsPreconnected A.core := isPreconnected_Ioo.image _ (A.cont.mono Ioo_subset_Icc_self)
  by_cases h : A.core ⊆ interior (rectangle a)
  · exact Or.inl h
  right
  have h' : A.core ⊆ W ∪ interior (rectangle a) := by
    intro x hx
    by_cases hi : x ∈ interior (rectangle a)
    · right
      exact hi
    left
    let y : ↥(A.core ∩ frontier (rectangle a)) := ⟨x,hx,subset_closure (hs (hc hx)),hi⟩
    exact mem_iUnion.mpr ⟨y,mem_ball_self
      (local_wall ha hE he hd hw hA y.property.1 y.property.2).choose_spec.1⟩
  obtain ⟨x,hx,hi⟩ := not_subset.mp h
  intro y hy
  by_cases hy' : y ∈ interior (rectangle a)
  · obtain ⟨z,hz,hzw,hzi⟩ := hp W (interior (rectangle a)) ho isOpen_interior h'
      ⟨x,hx,(h' hx).resolve_right hi⟩ ⟨y,hy,hy'⟩
    exact ((hW ⟨hc hz,hzw⟩).2 hzi).elim
  exact ⟨subset_closure (hs (hc hy)),hy'⟩

end Excursions

/-- Each nonvertex wall point belongs to exactly one inner face boundary. -/
theorem Dissection.wall_unique (D : Dissection a) (hg : EmbeddedGraph G)
    (hw : frontier (rectangle a) ⊆ G) :
    ∃ V : Set Plane, V.Finite ∧ ∀ x ∈ frontier (rectangle a), x ∉ V →
      ∀ E ∈ innerFaces a G, ∀ F ∈ innerFaces a G,
        x ∈ frontier E → x ∈ frontier F → E = F := by
  obtain ⟨B,hB,he,hd⟩ := hg
  refine ⟨⋃ A ∈ B, A.ends, hB.biUnion (fun A _ => (finite_singleton _).insert _),?_⟩
  intro x hx hx' E hE F hF hxe hxf
  obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp (he ▸ hw hx)
  rw [Arc.trace_eq] at hxA
  have hcore := hxA.resolve_right (fun h => hx' (mem_iUnion₂.mpr ⟨A,hA,h⟩))
  obtain ⟨r,hr,hball⟩ := local_wall D.width hB he hd hw hA hcore hx
  let U := interior (rectangle a) \ G
  let T := ball x r ∩ interior (rectangle a)
  have hT : IsPreconnected T := ((convex_ball x r).inter (convex_rect a).interior).isPreconnected
  have hsub : T ⊆ U := fun _ hz => ⟨hz.2,fun h => (hball ⟨h,hz.1⟩).2 hz.2⟩
  obtain ⟨p,hp,rfl⟩ := hE
  obtain ⟨q,hq,rfl⟩ := hF
  obtain ⟨u,hu,hu'⟩ := Metric.mem_closure_iff.mp hxe.1 r hr
  obtain ⟨v,hv,hv'⟩ := Metric.mem_closure_iff.mp hxf.1 r hr
  have hut : u ∈ T := ⟨mem_ball.mpr (by rw [dist_comm]; exact hu'),
    (connectedComponentIn_subset U p hu).1⟩
  have hvt : v ∈ T := ⟨mem_ball.mpr (by rw [dist_comm]; exact hv'),
    (connectedComponentIn_subset U q hv).1⟩
  exact (connectedComponentIn_eq hu).trans
    ((connectedComponentIn_eq (hT.subset_connectedComponentIn hut hsub hvt)).trans
      (connectedComponentIn_eq hv).symm)

/-- Additivity of the portions of all inner face boundaries on any
measurable subset of the walls. -/
theorem Dissection.wall_length_sum (D : Dissection a) (hs : G ⊆ D.supportSet)
    (hg : EmbeddedGraph G) (hw : frontier (rectangle a) ⊆ G)
    {W : Set Plane} (hW : W ⊆ frontier (rectangle a)) (hm : MeasurableSet W) :
    ∑ E ∈ (D.reduced_faces_card hs hg.closed).1.toFinset,
      (μH[1] (frontier E ∩ W)).toReal = (μH[1] W).toReal := by
  let _ := Measure.nullSingletonClass_hausdorff Plane (by norm_num : (0:ℝ) < 1)
  let F := (D.reduced_faces_card hs hg.closed).1
  have hcover : (⋃ E ∈ F.toFinset, frontier E ∩ W) = W := by
    refine Subset.antisymm (iUnion₂_subset fun _ _ => inter_subset_right) ?_
    intro x hx
    have h := hw (hW hx)
    rw [← D.face_frontier_cover hs hg.closed hw] at h
    obtain ⟨E,hE,hxE⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨E,F.mem_toFinset.mpr hE,hxE,hx⟩
  obtain ⟨V,hV,hu⟩ := D.wall_unique hg hw
  have hfinite : μH[1] W < ∞ :=
    (measure_mono hW).trans_lt (walls_finite_length a D.width)
  rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top_of_subset inter_subset_right hfinite.ne),
    ← measure_biUnion_finset₀, hcover]
  · intro E hE B hB hne
    apply measure_mono_null _ (hV.measure_zero _)
    rintro x ⟨⟨hx,hx'⟩,hy,_⟩
    by_contra hn
    exact hne (hu x (hW hx') hn E (F.mem_toFinset.mp hE) B (F.mem_toFinset.mp hB) hx hy)
  · exact fun _ _ => (isClosed_frontier.measurableSet.inter hm).nullMeasurableSet

/-- The two sides of the rectangle of height one. -/
def verticalWalls (a : ℝ) : Set Plane :=
  {x | (x 0 = 0 ∨ x 0 = a) ∧ x 1 ∈ Icc 0 1}

private theorem vertical_segment (u : ℝ) :
    {x : Plane | x 0 = u ∧ x 1 ∈ Icc 0 1} = segment ℝ (Excursions.pt u 0) (Excursions.pt u 1) := by
  rw [segment_eq_image]
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    refine ⟨x 1,hy,?_⟩
    ext i
    fin_cases i <;> simp [Excursions.pt,hx]
    ring
  · rintro ⟨t,ht,rfl⟩
    simp [Excursions.pt]
    exact ⟨by ring,ht⟩

theorem Dissection.vertical_length_sum (D : Dissection a) (hs : G ⊆ D.supportSet)
    (hg : EmbeddedGraph G) (hw : frontier (rectangle a) ⊆ G) :
    ∑ E ∈ (D.reduced_faces_card hs hg.closed).1.toFinset,
      (μH[1] (frontier E ∩ verticalWalls a)).toReal = 2 := by
  have sub : verticalWalls a ⊆ frontier (rectangle a) := by
    rintro x ⟨hx,hy⟩
    apply (frontier_coords a x).mpr
    refine ⟨⟨?_,?_,hy.1,hy.2⟩,hx.imp id Or.inl⟩
    · rcases hx with h|h <;> linarith [D.width]
    · rcases hx with h|h <;> linarith [D.width]
  let V := fun u => {x : Plane | x 0 = u ∧ x 1 ∈ Icc 0 1}
  have hV : verticalWalls a = V 0 ∪ V a := by
    ext x
    simp [V,verticalWalls]
    exact or_and_right
  have hm (u : ℝ) : MeasurableSet (V u) :=
    by rw [show V u = _ from vertical_segment u, segment_eq_image]; exact (isCompact_Icc.image (by fun_prop)).measurableSet
  have hl (u : ℝ) : μH[1] (V u) = 1 := by
    rw [show V u = _ from vertical_segment u,hausdorffMeasure_segment,edist_dist,Excursions.pt_dist]
    norm_num
  have hd : Disjoint (V 0) (V a) := disjoint_left.mpr fun _ h h' =>
    (show 0 < a by linarith [D.width]).ne (h.1.symm.trans h'.1)
  rw [D.wall_length_sum hs hg hw sub (hV.symm ▸ (hm 0).union (hm a)),hV,measure_union hd (hm a),
    hl,hl]
  norm_num

end Ritangle2020
