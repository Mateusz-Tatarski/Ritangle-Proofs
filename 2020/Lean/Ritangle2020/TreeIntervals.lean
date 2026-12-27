module

public import Ritangle2020.TreeFaces
public import Ritangle2020.WallPath

@[expose] public section

/-! Intervals between successive wall leaves of a tree, including the
interval crossing the starting point of the frame. -/
namespace Ritangle2020.ReducedGraph
open Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {a : ℝ} {D : Dissection a} (R : ReducedGraph D)
    (U : R.forest.ConnectedComponent)

/-- Each wall leaf has a unique parameter in the half-open period. -/
def leafParam (l : R.Leaf) : ℝ := (frame_param D.width l.2.property.2).exists.choose

theorem leafParam_spec (l : R.Leaf) :
    R.leafParam l ∈ Ico 0 4 ∧ frame a (R.leafParam l) = R.pos (.inr l) :=
  (frame_param D.width l.2.property.2).exists.choose_spec

def leafParams := R.leafParam '' R.treeLeaves U

theorem leafParams_finite : (R.leafParams U).Finite :=
  (toFinite (R.treeLeaves U)).image _

theorem leafParams_card (hwall : R.WallContact) :
    (R.leafParams U).ncard = (R.treeLeaves U).ncard := by
  apply InjOn.ncard_image
  intro x hx y hy he
  apply Sum.inr_injective
  apply R.tree_pos_injective U hwall hx hy
  rw [← (R.leafParam_spec x).2,← (R.leafParam_spec y).2,he]

theorem leafParams_subset : R.leafParams U ⊆ Ico 0 4 := by
  rintro _ ⟨l,_,rfl⟩
  exact (R.leafParam_spec l).1

theorem leafParams_image :
    frame a '' R.leafParams U = R.treeVertices U ∩ frontier (rectangle a) := by
  rw [R.tree_vertices_wall,leafParams,image_image]
  exact image_congr (fun x _ => (R.leafParam_spec x).2)

def extendedParams := R.leafParams U ∪ (fun t => t+4) '' R.leafParams U

def nextParam (s : ℝ) : ℝ := sInf (R.extendedParams U ∩ Ioi s)

theorem nextParam_spec {s : ℝ} (hs : s ∈ R.leafParams U) :
    R.nextParam U s ∈ R.extendedParams U ∧ s < R.nextParam U s ∧
      ∀ t ∈ R.extendedParams U, s < t → R.nextParam U s ≤ t := by
  have hf : (R.extendedParams U ∩ Ioi s).Finite :=
    ((R.leafParams_finite U).union ((R.leafParams_finite U).image _)).inter_of_left _
  have hn : (R.extendedParams U ∩ Ioi s).Nonempty :=
    ⟨s+4,Or.inr ⟨s,hs,rfl⟩,by simp⟩
  have he := hf.isCompact.sInf_mem hn
  exact ⟨he.1,he.2,fun t ht h => csInf_le hf.bddBelow ⟨ht,h⟩⟩

theorem nextParam_lt (hwall : R.WallContact) {s : ℝ} (hs : s ∈ R.leafParams U) :
    R.nextParam U s < s+4 := by
  have hn : ∃ t ∈ R.leafParams U, t ≠ s := by
    by_contra! h
    have h₁ := ncard_le_ncard (show R.leafParams U ⊆ {s} from h) (finite_singleton _)
    rw [ncard_singleton,R.leafParams_card U hwall] at h₁
    have := R.tree_leaves_lower U hwall
    omega
  obtain ⟨t,ht,ht'⟩ := hn
  have h₁ := R.leafParams_subset U hs
  have h₂ := R.leafParams_subset U ht
  rcases lt_or_gt_of_ne ht' with h|h
  · exact ((R.nextParam_spec U hs).2.2 (t+4) (Or.inr ⟨t,ht,rfl⟩)
      (by linarith [h₁.2,h₂.1])).trans_lt (by linarith)
  · exact ((R.nextParam_spec U hs).2.2 t (Or.inl ht) h).trans_lt (by linarith [h₁.1,h₂.2])

def wallInterval (s : ↥(R.leafParams U)) : Curve := wallPath D.width s.val (R.nextParam U s.val)

theorem wallInterval_core (s : ↥(R.leafParams U)) :
    (R.wallInterval U s).core = frame a '' Ioo s.val (R.nextParam U s.val) :=
  wallPath_core D.width (R.nextParam_spec U s.property).2.1

theorem wallInterval_connected (s : ↥(R.leafParams U)) :
    IsConnected (R.wallInterval U s).core := by
  rw [R.wallInterval_core]
  exact (isConnected_Ioo (R.nextParam_spec U s.property).2.1).image _
    (frame_lip D.width).continuous.continuousOn

theorem wallInterval_wall (s : ↥(R.leafParams U)) :
    (R.wallInterval U s).core ⊆ frontier (rectangle a) := by
  rw [R.wallInterval_core]
  rintro _ ⟨t,ht,rfl⟩
  have hs := R.leafParams_subset U s.property
  have h := (R.nextParam_spec U s.property).2.2 (s.val+4) (Or.inr ⟨_,s.property,rfl⟩) (by simp)
  exact frame_mem D.width ⟨hs.1.trans ht.1.le,by linarith [hs.2,ht.2]⟩


theorem wallInterval_disjoint (s : ↥(R.leafParams U)) :
    Disjoint (R.wallInterval U s).core (R.treeVertices U) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hw := R.wallInterval_wall U s hx
  rw [R.wallInterval_core] at hx
  obtain ⟨t,ht,rfl⟩ := hx
  obtain ⟨u,hu,he⟩ := (R.leafParams_image U).symm ▸
    (show frame a t ∈ R.treeVertices U ∩ frontier (rectangle a) from ⟨hx',hw⟩)
  have hs := R.leafParams_subset U s.property
  have hu' := R.leafParams_subset U hu
  have h := R.nextParam_spec U s.property
  have ht' : t < s.val+4 := ht.2.trans_le
    (h.2.2 _ (Or.inr ⟨_,s.property,rfl⟩) (by simp))
  have he' : t = u ∨ t = u+4 := by
    by_cases h₁ : t < 4
    · have ht'' : t ∈ Ico 0 4 := ⟨hs.1.trans ht.1.le,h₁⟩
      exact Or.inl ((frame_param D.width hw).unique ⟨ht'',rfl⟩ ⟨hu',he⟩)
    · have hh : t-4 ∈ Ico 0 4 := ⟨by linarith,by linarith [hs.2]⟩
      have e := (frame_param D.width hw).unique
        ⟨hh,by rw [frame_first _ hh.2.le,frame_second _ (le_of_not_gt h₁)]⟩ ⟨hu',he⟩
      exact Or.inr (by linarith)
  have hmem : t ∈ R.extendedParams U := by
    rcases he' with rfl|rfl
    · exact Or.inl hu
    · exact Or.inr ⟨u,hu,rfl⟩
  exact ht.2.not_ge (h.2.2 t hmem ht.1)

private theorem preceding_leaf (hwall : R.WallContact) {p : ℝ} (hp : p ∈ Ico 0 4)
    (hn : p ∉ R.leafParams U) :
    ∃ s ∈ R.leafParams U, ∃ t ∈ Ioo s (R.nextParam U s), frame a t = frame a p := by
  have hs : (R.leafParams U).Nonempty := (ncard_pos (R.leafParams_finite U)).mp (by
    rw [R.leafParams_card U hwall]
    exact (show 0 < 2 by decide).trans_le (R.tree_leaves_lower U hwall))
  by_cases h : (R.leafParams U ∩ Iio p).Nonempty
  · have hf := (R.leafParams_finite U).inter_of_left (Iio p)
    let s := sSup (R.leafParams U ∩ Iio p)
    have hm : s ∈ R.leafParams U ∩ Iio p := hf.isCompact.sSup_mem h
    have hnext := R.nextParam_spec U hm.1
    refine ⟨s,hm.1,p,⟨hm.2,?_⟩,rfl⟩
    by_contra h'
    have ht := le_of_not_gt h'
    rcases hnext.1 with ht'|⟨t,ht',e⟩
    · have hlt : R.nextParam U s < p := ht.lt_of_ne (fun e => hn (e ▸ ht'))
      exact hnext.2.1.not_ge (le_csSup hf.bddAbove ⟨ht',hlt⟩)
    · exact (show False by linarith [(R.leafParams_subset U ht').1,hp.2])
  · let s := sSup (R.leafParams U)
    have hm : s ∈ R.leafParams U := (R.leafParams_finite U).isCompact.sSup_mem hs
    have hnext := R.nextParam_spec U hm
    refine ⟨s,hm,p+4,⟨by linarith [(R.leafParams_subset U hm).2,hp.1],?_⟩,
      frame_period _ (Ico_subset_Icc_self hp)⟩
    by_contra h'
    have ht := le_of_not_gt h'
    rcases hnext.1 with ht'|⟨t,ht',e⟩
    · exact hnext.2.1.not_ge (le_csSup (R.leafParams_finite U).bddAbove ht')
    · have hlt : t < p := (show t ≤ p by linarith).lt_of_ne (fun e => hn (e ▸ ht'))
      exact h ⟨t,ht',hlt⟩

theorem wallInterval_cover (hwall : R.WallContact) :
    frontier (rectangle a) \ R.treeVertices U ⊆ ⋃ s : ↥(R.leafParams U), (R.wallInterval U s).core := by
  rintro x ⟨hx,hx'⟩
  obtain ⟨p,⟨hp,he⟩,_⟩ := frame_param D.width hx
  have hn : p ∉ R.leafParams U := by
    intro h
    have hm : x ∈ frame a '' R.leafParams U := ⟨p,h,he⟩
    rw [R.leafParams_image] at hm
    exact hx' hm.1
  obtain ⟨s,hs,t,ht,e⟩ := R.preceding_leaf U hwall hp hn
  exact mem_iUnion.mpr ⟨⟨s,hs⟩,by rw [R.wallInterval_core]; exact ⟨t,ht,e.trans he⟩⟩

theorem wallInterval_faces (hwall : R.WallContact) :
    ∃ F : ↥(R.leafParams U) → Set Plane, Function.Injective F ∧
      ∀ s, F s ∈ innerFaces a (R.treeGraph U) ∧ (R.wallInterval U s).core ⊆ frontier (F s) := by
  let _ : Finite ↥(R.leafParams U) := R.leafParams_finite U
  exact R.interval_faces U hwall (fun s => (R.wallInterval U s).core)
    (R.wallInterval_connected U) (R.wallInterval_wall U) (R.wallInterval_disjoint U)
    (R.wallInterval_cover U hwall) (R.leafParams_card U hwall)


/-- A face adjacent to a wall point away from the leaves fits inside
the corresponding component after removing any of the tree edges. -/
theorem tree_face_sub {S E F : Set Plane} (hS : S ⊆ R.treeGraph U)
    (hE : E ∈ innerFaces a S) (hF : F ∈ innerFaces a (R.treeGraph U))
    {x : Plane} (hw : x ∈ frontier (rectangle a)) (hn : x ∉ R.treeVertices U)
    (hx : x ∈ frontier E) (hx' : x ∈ frontier F) : F ⊆ E := by
  let H := R.treeGraph U
  let B := ⋃ A ∈ R.treeEdges U, A.trace
  have hc : IsClosed B := (R.treeEdges U).finite_toSet.isClosed_biUnion fun A _ => A.compact.isClosed
  have hxB : x ∉ B := by
    intro h
    obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp h
    rw [A.trace_eq] at hxA
    exact hn (mem_iUnion₂.mpr ⟨A,hA,hxA.resolve_left
      (fun h => hw.2 (R.core_interior ⟨A,R.treeEdges_sub U hA⟩ h))⟩)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl x hxB
  let T := Metric.ball x r ∩ interior (rectangle a)
  have hT : IsPreconnected T := by
    have hf (i : Fin 2) : IsLinearMap ℝ (fun x : Plane => x i) :=
      (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) i).isLinear
    have hrect : Convex ℝ (rectangle a) := (convex_halfSpace_ge (hf 0) 0).inter
      ((convex_halfSpace_le (hf 0) a).inter
        ((convex_halfSpace_ge (hf 1) 0).inter (convex_halfSpace_le (hf 1) 1)))
    exact ((convex_ball _ _).inter hrect.interior).isPreconnected
  have hsub : T ⊆ interior (rectangle a) \ S := fun _ hz =>
    ⟨hz.2,fun h => (hS h).elim (fun h => h.2 hz.2) (hball hz.1)⟩
  obtain ⟨p,hp,rfl⟩ := hE
  obtain ⟨q,hq,rfl⟩ := hF
  obtain ⟨u,hu,hu'⟩ := Metric.mem_closure_iff.mp hx.1 r hr
  obtain ⟨v,hv,hv'⟩ := Metric.mem_closure_iff.mp hx'.1 r hr
  have hut : u ∈ T := ⟨Metric.mem_ball.mpr (by rw [dist_comm]; exact hu'),
    (connectedComponentIn_subset _ _ hu).1⟩
  have hvt : v ∈ T := ⟨Metric.mem_ball.mpr (by rw [dist_comm]; exact hv'),
    (connectedComponentIn_subset _ _ hv).1⟩
  have hve := hT.subset_connectedComponentIn hut hsub hvt
  have hv' : v ∈ connectedComponentIn (interior (rectangle a) \ S) p := by
    rw [connectedComponentIn_eq hu]
    exact hve
  dsimp only
  rw [connectedComponentIn_eq hv,connectedComponentIn_eq hv']
  exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right hS)

/-- Each wall interval contributes at least the area of one original
piece when the interval lies on the boundary of the chosen side. -/
theorem interval_area (hwall : R.WallContact) (J : Finset ↥(R.leafParams U))
    {S E : Set Plane} (hS : S ⊆ R.treeGraph U) (hE : E ∈ innerFaces a S)
    (hJ : ∀ s ∈ J, (R.wallInterval U s).core ⊆ frontier E) :
    ENNReal.ofReal (J.card * (a/4)) ≤ volume E := by
  obtain ⟨F,hinj,hF⟩ := R.wallInterval_faces U hwall
  have hm (s : ↥(R.leafParams U)) : ∃ i : Fin 4, F s =
      connectedComponentIn (interior (rectangle a) \ R.treeGraph U) (R.marks i) := by
    have h := (hF s).1
    rw [D.reduced_faces ((R.tree_support U).trans R.support) (R.tree_closed U) R.marked] at h
    obtain ⟨i,hi⟩ := h
    exact ⟨i,hi.symm⟩
  choose i hi using hm
  have hi' : Function.Injective i := fun x y h => hinj ((hi x).trans
    ((congrArg (fun j => connectedComponentIn (interior (rectangle a) \ R.treeGraph U)
      (R.marks j)) h).trans (hi y).symm))
  have hsub : (⋃ s ∈ J, D.pieces (i s)) ⊆ E := by
    apply iUnion₂_subset
    intro s hs
    obtain ⟨x,hx⟩ := (R.wallInterval_connected U s).nonempty
    have hFE := R.tree_face_sub U hS hE (hF s).1 (R.wallInterval_wall U s hx)
      (Set.disjoint_left.mp (R.wallInterval_disjoint U s) hx) (hJ s hs hx) ((hF s).2 hx)
    rw [hi] at hFE
    exact ((R.agreement (i s)).1.trans
      (connectedComponentIn_mono _ (sdiff_subset_sdiff_right (R.tree_support U)))).trans hFE
  apply le_trans _ (measure_mono hsub)
  rw [measure_biUnion_finset (fun x _ y _ h => D.disjoint (hi'.ne h))
    (fun s _ => (D.isOpen (i s)).measurableSet)]
  simp only [D.equalArea,Finset.sum_const,nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

end
end Ritangle2020.ReducedGraph
