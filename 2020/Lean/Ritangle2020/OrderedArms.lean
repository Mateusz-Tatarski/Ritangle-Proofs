module

public import Ritangle2020.RouteAreas

@[expose] public section

/-! Ordered wall leaves, incident arms and the routes between all pairs
of leaves in each of the four forest configurations. -/
namespace Ritangle2020.ReducedGraph
open Set SimpleGraph Excursions
open scoped Classical
noncomputable section

variable {a : ℝ} {D : Dissection a} (R : ReducedGraph D)

structure OrderedArms (n : ℕ) where
  U : R.forest.ConnectedComponent
  param : Fin n ≃ R.Param U
  ordered : StrictMono (fun i => (param i).val)
  leaf : Fin n → R.Leaf
  leaf_mem : ∀ i, leaf i ∈ R.treeLeaves U
  leaf_param : ∀ i, R.leafParam (leaf i) = (param i).val
  branch : Fin n → R.InteriorVertex
  c : Fin n → R.Path
  arm : ∀ i, R.ChainArm U (.inl (branch i)) (.inr (leaf i)) (c i)
  bridgeLength : ℝ
  bridgeMoment : R.InteriorVertex → R.InteriorVertex → ℝ
  bridge_zero : ∀ u, bridgeMoment u u = 0
  route : ∀ i j, i ≠ j → R.Route U (.inr (leaf i)) (.inr (leaf j))
  route_length : ∀ i j h, (route i j h).P.length =
    (arm i).P.length + (arm j).P.length + (if branch i = branch j then 0 else bridgeLength)
  route_moment : ∀ i j h, (route i j h).P.moment =
    (arm j).P.moment - (arm i).P.moment + bridgeMoment (branch i) (branch j)

def OrderedArms.total {n : ℕ} (A : R.OrderedArms n) : ℝ :=
  ∑ i, (A.arm i).P.length

structure OrderedCut where
  U : R.forest.ConnectedComponent
  left : R.Leaf
  right : R.Leaf
  left_mem : left ∈ R.treeLeaves U
  right_mem : right ∈ R.treeLeaves U
  ordered : R.leafParam left < R.leafParam right
  c : R.Path
  arm : R.ChainArm U (.inr left) (.inr right) c

/-- An edge-disjoint family of chains incident at one leaf has at most
one member, since the leaf has degree one. -/
private theorem unique_leaf {c d : R.Path} (h : Disjoint c.walk.edgeSet d.walk.edgeSet)
    {l : R.Leaf} (hc : Sum.inr l ∈ c.ends) (hd : Sum.inr l ∈ d.ends) : False := by
  obtain ⟨y,hy⟩ := c.edge_at_end hc
  obtain ⟨z,hz⟩ := d.edge_at_end hd
  have hsub : ({y,z} : Set R.Vertex) ⊆ R.forest.neighborSet (.inr l) := by
    rintro _ (rfl|rfl)
    · exact c.walk.adj_of_mem_edges hy
    · exact d.walk.adj_of_mem_edges hz
  have he : y = z := by
    by_contra hn
    have hle := ncard_le_ncard hsub
    rw [ncard_pair hn,R.leaf_valence] at hle
    omega
  exact Set.disjoint_left.mp h hy (he.symm ▸ hz)

private theorem cut_of_pair (hwall : R.WallContact) {c : R.Path} (hc : R.between_leaves c) :
    ∃ B : R.OrderedCut, B.c = c := by
  obtain ⟨x,y,he⟩ := hc
  have hne : x ≠ y := by
    intro h
    have hu : c.u ∈ ({Sum.inr x,Sum.inr y} : Set R.Vertex) :=
      he ▸ (show c.u ∈ c.ends from Or.inl rfl)
    have hv : c.v ∈ ({Sum.inr x,Sum.inr y} : Set R.Vertex) :=
      he ▸ (show c.v ∈ c.ends from Or.inr rfl)
    rw [h] at hu hv
    exact c.ne ((hu.elim id id).trans (hv.elim id id).symm)
  let U := R.forest.connectedComponentMk (.inr x)
  have hx : x ∈ R.treeLeaves U := rfl
  obtain ⟨A⟩ := R.chainArm_exists hwall (U := U) hx he
  have hy : y ∈ R.treeLeaves U := by
    have h : Sum.inr y ∈ c.ends := he.symm ▸ (show Sum.inr y ∈
      ({Sum.inr x,Sum.inr y} : Set R.Vertex) from Or.inr rfl)
    exact R.walk_in_component U c.walk A.mem (h.elim (fun e => e.symm ▸ c.walk.start_mem_support)
      (fun e => e.symm ▸ c.walk.end_mem_support))
  have h : R.leafParam x ≠ R.leafParam y := fun e => hne (Sum.inr_injective
    (R.tree_pos_injective U hwall hx hy (by rw [← (R.leafParam_spec x).2,← (R.leafParam_spec y).2,e])))
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨⟨U,x,y,hx,hy,h,c,A⟩,rfl⟩
  · exact ⟨⟨U,y,x,hy,hx,h,c,A.rev⟩,rfl⟩


private theorem ordered_arms (hwall : R.WallContact) (U : R.forest.ConnectedComponent)
    (T : Finset R.Path)
    (hd : (T : Set R.Path).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet))
    (ha : ∀ c ∈ T, ∃ x : R.InteriorVertex, Sum.inl x ∈ U.supp ∧ R.from_branch x c)
    (L : ℝ) (M : R.InteriorVertex → R.InteriorVertex → ℝ) (hzero : ∀ u, M u u = 0)
    (hb : ∀ x y : R.InteriorVertex, Sum.inl x ∈ U.supp → Sum.inl y ∈ U.supp →
      x ∈ R.branches → y ∈ R.branches → x ≠ y →
      ∃ c : R.Path, ∃ B : R.ChainArm U (.inl x) (.inl y) c, B.P.moment = M x y ∧ B.P.length = L ∧
        ∀ d ∈ T, Disjoint c.walk.edgeSet d.walk.edgeSet)
    (hb' : ∀ c ∈ T, ∀ x : R.InteriorVertex, Sum.inl x ∈ c.ends → x ∈ R.branches)
    {n : ℕ} (hn : T.card = n) (hn' : (R.treeLeaves U).ncard = n) :
    ∃ A : R.OrderedArms n, A.U = U ∧ A.bridgeLength = L ∧ A.bridgeMoment = M ∧
      Function.Injective A.c ∧ range A.c = (T : Set R.Path) ∧
      A.total R = ∑ c ∈ T, R.walkLength c.walk := by
  choose x hx hx' using fun c : ↥T => ha c.val c.property
  choose l hl using fun c => hx' c
  let arm := fun c : ↥T => (R.chainArm_exists hwall (hx c) (hl c)).some
  have hl' (c : ↥T) : l c ∈ R.treeLeaves U := by
    have h : Sum.inr (l c) ∈ c.val.ends := (hl c).symm ▸
      (show Sum.inr (l c) ∈ ({Sum.inl (x c),Sum.inr (l c)} : Set R.Vertex) from Or.inr rfl)
    exact R.walk_in_component U c.val.walk (arm c).mem (h.elim
      (fun e => e.symm ▸ c.val.walk.start_mem_support) (fun e => e.symm ▸ c.val.walk.end_mem_support))
  let f : ↥T → R.Param U := fun c => ⟨R.leafParam (l c),l c,hl' c,rfl⟩
  have hi : Function.Injective f := by
    intro c d e
    by_contra hn
    have h : l c = l d := Sum.inr_injective (R.tree_pos_injective U hwall (hl' c) (hl' d)
      (by rw [← (R.leafParam_spec (l c)).2,← (R.leafParam_spec (l d)).2]
          exact congrArg (fun u : R.Param U => frame a u.val) e))
    have h₁ : Sum.inr (l c) ∈ c.val.ends := (hl c).symm ▸
      (show Sum.inr (l c) ∈ ({Sum.inl (x c),Sum.inr (l c)} : Set R.Vertex) from Or.inr rfl)
    have h₂ : Sum.inr (l d) ∈ d.val.ends := (hl d).symm ▸
      (show Sum.inr (l d) ∈ ({Sum.inl (x d),Sum.inr (l d)} : Set R.Vertex) from Or.inr rfl)
    exact R.unique_leaf (hd c.property d.property (fun e => hn (Subtype.ext e)))
      h₁ (h.symm ▸ h₂)
  let _ := (R.leafParams_finite U).fintype
  have hcard : Fintype.card (R.Param U) = n := by
    rw [Set.fintypeCard_eq_ncard,R.leafParams_card U hwall,hn']
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,by rw [Fintype.card_coe,hcard,hn]⟩
  let g := Fintype.orderIsoFinOfCardEq (R.Param U) hcard
  let e := g.toEquiv.trans (Equiv.ofBijective f hbij).symm
  have he (i : Fin n) : f (e i) = g i := (Equiv.ofBijective f hbij).apply_symm_apply _
  have hroute (c d : ↥T) (hne : c ≠ d) :
      ∃ p : R.Route U (.inr (l c)) (.inr (l d)), p.P.length =
        (arm c).P.length + (arm d).P.length + (if x c = x d then 0 else L) ∧
        p.P.moment = (arm d).P.moment - (arm c).P.moment + M (x c) (x d) := by
    have hcd := hd c.property d.property (fun h => hne (Subtype.ext h))
    have hld : l c ≠ l d := fun h => hne (hi (Subtype.ext (congrArg R.leafParam h)))
    by_cases h : x c = x d
    · obtain ⟨B,hB⟩ : ∃ B : R.ChainArm U (.inl (x d)) (.inr (l c)) c.val, B.P = (arm c).P := by
        rw [← h]
        exact ⟨arm c,rfl⟩
      refine ⟨B.rev.two hwall (arm d) hcd (Sum.inr_injective.ne hld) (x d).property.2,?_⟩
      let P := B.P.reverse.glue (arm d).P
        ((B.P.reverse_finish.trans B.start).trans (arm d).start.symm)
      change P.length = _ ∧ P.moment = _
      unfold P
      rw [Curve.glue_length,Curve.reverse_length,Curve.glue_moment,Curve.reverse_moment,hB,
        ite_eq_left h,add_zero,show M (x c) (x d) = 0 by rw [h,hzero]]
      exact ⟨rfl,by ring⟩
    · have h₁ : Sum.inl (x c) ∈ c.val.ends := (hl c).symm ▸
        (show Sum.inl (x c) ∈ ({Sum.inl (x c),Sum.inr (l c)} : Set R.Vertex) from Or.inl rfl)
      have h₂ : Sum.inl (x d) ∈ d.val.ends := (hl d).symm ▸
        (show Sum.inl (x d) ∈ ({Sum.inl (x d),Sum.inr (l d)} : Set R.Vertex) from Or.inl rfl)
      obtain ⟨b,B,hm,hlen,hb⟩ := hb (x c) (x d) (hx c) (hx d) (hb' _ c.property _ h₁)
        (hb' _ d.property _ h₂) h
      refine ⟨(arm c).rev.three hwall B (arm d) (hb c.val c.property).symm
        (hb d.val d.property) hcd (by simp) (by simp) (Sum.inr_injective.ne hld)
        (x c).property.2 (x d).property.2,?_⟩
      rw [ite_eq_right h]
      let P := ((arm c).P.reverse.glue B.P
        (((arm c).P.reverse_finish.trans (arm c).start).trans B.start.symm)).glue (arm d).P
        (by rw [Curve.glue_finish,B.finish,(arm d).start])
      change P.length = _ ∧ P.moment = _
      unfold P
      rw [Curve.glue_length,Curve.glue_length,Curve.reverse_length,hlen,
        Curve.glue_moment,Curve.glue_moment,Curve.reverse_moment,hm]
      exact ⟨by ring,by ring⟩
  let A : R.OrderedArms n := {
    U := U
    param := g.toEquiv
    ordered := fun _ _ h => g.strictMono h
    leaf := fun i => l (e i)
    leaf_mem := fun i => hl' (e i)
    leaf_param := fun i => congrArg Subtype.val (he i)
    branch := fun i => x (e i)
    c := fun i => (e i).val
    arm := fun i => arm (e i)
    bridgeLength := L
    bridgeMoment := M
    bridge_zero := hzero
    route := fun i j h => (hroute _ _ (e.injective.ne h)).choose
    route_length := fun i j h => (hroute _ _ (e.injective.ne h)).choose_spec.1
    route_moment := fun i j h => (hroute _ _ (e.injective.ne h)).choose_spec.2 }
  refine ⟨A,rfl,rfl,rfl,fun i j h => e.injective (Subtype.ext h),?_,?_⟩
  · ext c
    exact ⟨fun ⟨i,h⟩ => h ▸ (e i).property,fun hc => ⟨e.symm ⟨c,hc⟩,
      congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  · unfold OrderedArms.total
    simp_rw [fun i => (A.arm i).length]
    rw [e.sum_comp (fun c => R.walkLength c.val.walk),Finset.univ_eq_attach]
    exact Finset.sum_attach T (fun c => R.walkLength c.walk)


namespace OrderedArms
variable {R} {n : ℕ} (A : R.OrderedArms n)

theorem leaf_injective : Function.Injective A.leaf := by
  intro i j h
  apply A.param.injective
  exact Subtype.ext ((A.leaf_param i).symm.trans ((congrArg R.leafParam h).trans (A.leaf_param j)))

theorem leaf_pos (i : Fin n) : R.pos (.inr (A.leaf i)) = frame a (A.param i).val := by
  rw [← A.leaf_param i]
  exact (R.leafParam_spec _).2.symm

theorem arm_disjoint (hwall : R.WallContact) {i j : Fin n} (hne : A.branch i ≠ A.branch j)
    (hd : Disjoint (A.c i).walk.edgeSet (A.c j).walk.edgeSet) :
    Disjoint (A.arm i).P.trace (A.arm j).P.trace := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨v,⟨hv,hv'⟩,_⟩ := (A.arm i).meet hwall (A.arm j) hd ⟨hz,hz'⟩
  rcases hv with rfl|rfl <;> rcases hv' with h|h
  · exact hne (Sum.inl.inj h)
  · cases h
  · cases h
  · exact hne (congrArg A.branch (A.leaf_injective (Sum.inr.inj h)))

theorem same_branch_route (hwall : R.WallContact) {i j : Fin n} (hne : i ≠ j)
    (he : A.branch i = A.branch j)
    (hd : Disjoint (A.c i).walk.edgeSet (A.c j).walk.edgeSet) :
    ∃ B : R.Route A.U (.inr (A.leaf i)) (.inr (A.leaf j)),
      B.P.trace = (A.arm i).P.trace ∪ (A.arm j).P.trace := by
  have h : (A.c i).ends = {Sum.inl (A.branch j),Sum.inr (A.leaf i)} := he ▸ (A.arm i).ends
  obtain ⟨B⟩ := R.chainArm_exists hwall
    (show Sum.inl (A.branch j) ∈ A.U.supp from by
      have := (A.arm j).ends
      have hm : Sum.inl (A.branch j) ∈ (A.c j).ends := this.symm ▸
        (show Sum.inl (A.branch j) ∈ ({Sum.inl (A.branch j),Sum.inr (A.leaf j)} : Set R.Vertex)
          from Or.inl rfl)
      exact R.walk_in_component A.U (A.c j).walk (A.arm j).mem
        (hm.elim (fun h => h.symm ▸ (A.c j).walk.start_mem_support)
          (fun h => h.symm ▸ (A.c j).walk.end_mem_support))) h
  refine ⟨B.rev.two hwall (A.arm j) hd (Sum.inr_injective.ne (A.leaf_injective.ne hne))
    (A.branch j).property.2,?_⟩
  change (B.P.reverse.glue (A.arm j).P
    ((B.P.reverse_finish.trans B.start).trans (A.arm j).start.symm)).trace = _
  rw [Curve.glue_trace,Curve.reverse_trace,B.trace_eq,(A.arm i).trace_eq]

theorem non_alternating (A : R.OrderedArms 4) (hwall : R.WallContact)
    (hd : ∀ i j, i ≠ j → Disjoint (A.c i).walk.edgeSet (A.c j).walk.edgeSet)
    (h₁ : A.branch 0 = A.branch 2) (h₂ : A.branch 1 = A.branch 3) :
    A.branch 0 = A.branch 1 := by
  by_contra h
  obtain ⟨P,hP⟩ := A.same_branch_route hwall (by decide : (0 : Fin 4) ≠ 2) h₁
    (hd 0 2 (by decide))
  obtain ⟨Q,hQ⟩ := A.same_branch_route hwall (by decide : (1 : Fin 4) ≠ 3) h₂
    (hd 1 3 (by decide))
  have hdis : Disjoint P.P.trace Q.P.trace := by
    rw [hP,hQ]
    exact ((A.arm_disjoint hwall h (hd 0 1 (by decide))).union_right
      (A.arm_disjoint hwall (h₂ ▸ h) (hd 0 3 (by decide)))).union_left
      ((A.arm_disjoint hwall (h₁ ▸ h) (hd 2 1 (by decide))).union_right
        (A.arm_disjoint hwall (h₁ ▸ (h₂ ▸ h)) (hd 2 3 (by decide))))
  have hs := R.leafParams_subset A.U (A.param 0).property
  have ht := R.leafParams_subset A.U (A.param 2).property
  have hst := A.ordered (show (0 : Fin 4) < 2 by decide)
  refine Curve.no_alternation D.width P.P Q.P P.simple P.inside Q.inside hdis hs hst
    (by linarith [ht.2,hs.1]) (P.start.trans (A.leaf_pos 0)) (P.finish.trans (A.leaf_pos 2))
    ⟨_,⟨A.ordered (by decide),A.ordered (by decide)⟩,(Q.start.trans (A.leaf_pos 1)).symm⟩ ?_
  rw [Q.finish,A.leaf_pos]
  have hu := R.leafParams_subset A.U (A.param 3).property
  refine ⟨frame_mem D.width ⟨hu.1,by linarith [hu.2]⟩,?_⟩
  rintro ⟨u,hu',e⟩
  have hu'' : u < (A.param 3).val := hu'.2.trans (A.ordered (by decide))
  exact hu''.ne (frame_inj D.width (hs.1.trans hu'.1.le) (by linarith [hu.2,hs.1,hu'.1])
    (by linarith [hu.2]) hu''.le e)

end OrderedArms

private theorem ordered_pairs (A : R.OrderedArms 4) (hwall : R.WallContact)
    (hd : ∀ i j, i ≠ j → Disjoint (A.c i).walk.edgeSet (A.c j).walk.edgeSet)
    (x y : R.InteriorVertex) (hne : x ≠ y)
    (hb : ∀ i, A.branch i = x ∨ A.branch i = y)
    (hx : {i | A.branch i = x}.ncard = 2) (hy : {i | A.branch i = y}.ncard = 2) :
    (A.branch 0 = A.branch 1 ∧ A.branch 2 = A.branch 3) ∨
      (A.branch 0 = A.branch 3 ∧ A.branch 1 = A.branch 2) := by
  have h (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      ¬(A.branch i = A.branch j ∧ A.branch i = A.branch k) := by
    rintro ⟨h₁,h₂⟩
    have hsub : ({i,j,k} : Set (Fin 4)) ⊆ {t | A.branch t = A.branch i} := by
      rintro _ (rfl|rfl|rfl)
      · rfl
      · exact h₁.symm
      · exact h₂.symm
    have hle := ncard_le_ncard hsub
    rw [ncard_insert_of_notMem (by simp [hij,hik]),ncard_pair hjk] at hle
    rcases hb i with e|e
    · rw [e,hx] at hle; omega
    · rw [e,hy] at hle; omega
  have h₁ := h 0 1 2 (by decide) (by decide) (by decide)
  have h₂ := h 0 1 3 (by decide) (by decide) (by decide)
  have h₃ := h 0 2 3 (by decide) (by decide) (by decide)
  have h₄ := h 1 2 3 (by decide) (by decide) (by decide)
  have h₅ := A.non_alternating hwall hd
  grind [hb 0,hb 1,hb 2,hb 3]

/-- The complete ordered configurations. The length equality counts
each original internal edge once. -/
inductive OrderedCases : Prop where
  | three_paths (A : Fin 3 → R.OrderedCut)
      (hlen : (∑ i, (A i).arm.P.length) = ∑ c : ↥R.internal,
        armLength (R.arms c).y (R.arms c).x)
  | path_tripod (A : R.OrderedArms 3) (B : R.OrderedCut)
      (x : R.InteriorVertex) (hx : ∀ i, A.branch i = x)
      (hlen : A.total R + B.arm.P.length = ∑ c : ↥R.internal,
        armLength (R.arms c).y (R.arms c).x)
  | four_star (A : R.OrderedArms 4)
      (x : R.InteriorVertex) (hx : ∀ i, A.branch i = x)
      (hlen : A.total R = ∑ c : ↥R.internal, armLength (R.arms c).y (R.arms c).x)
  | double_tripod (A : R.OrderedArms 4)
      (x y : R.InteriorVertex) (hne : x ≠ y)
      (hbranch : ∀ i, A.branch i = x ∨ A.branch i = y)
      (hpair : (A.branch 0 = A.branch 1 ∧ A.branch 2 = A.branch 3) ∨
        (A.branch 0 = A.branch 3 ∧ A.branch 1 = A.branch 2))
      (hsep : A.branch 0 ≠ A.branch 2)
      (c : R.Path) (B : R.ChainArm A.U (.inl x) (.inl y) c)
      (hL : A.bridgeLength = B.P.length)
      (hM : ∀ u v, A.bridgeMoment u v = if u = v then 0 else if u = x then B.P.moment else -B.P.moment)
      (hlen : A.total R + B.P.length = ∑ c : ↥R.internal,
        armLength (R.arms c).y (R.arms c).x)

private theorem branch_of_end (hwall : R.WallContact) {x : R.InteriorVertex} {c : R.Path}
    (h : Sum.inl x ∈ c.ends) : x ∈ R.branches := by
  have he : (R.forest.neighborSet (.inl x)).ncard ≠ 2 :=
    h.elim (fun h => h.symm ▸ c.left) (fun h => h.symm ▸ c.right)
  rw [R.interior_valence hwall] at he
  exact he

private theorem single_arms (hwall : R.WallContact) (P T : Finset R.Path)
    (hc : ∀ e ∈ R.forest.edgeSet, ∃ c ∈ P, e ∈ c.walk.edgeSet)
    (hd : (P : Set R.Path).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet))
    (hP : P.card = 4) (hsub : T ⊆ P)
    {x : R.InteriorVertex} (hT : ∀ d ∈ T, R.from_branch x d)
    (hT' : ∀ d ∈ P, Sum.inl x ∈ d.ends → d ∈ T)
    {n : ℕ} (hn : T.card = n) (hn'' : 2 ≤ n) :
    ∃ A : R.OrderedArms n, (∀ i, A.branch i = x) ∧ A.total R = ∑ c ∈ T, R.walkLength c.walk := by
  let U := R.forest.connectedComponentMk (.inl x)
  obtain ⟨d,hd'⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hx := R.branch_of_end hwall (R.from_branch_mem (hT d hd'))
  have hcount := R.chain_count_eq hwall P hc hd
  have hb : R.branches = {x} := by
    have hsub : ({x} : Set R.InteriorVertex) ⊆ R.branches := singleton_subset_iff.mpr hx
    exact (eq_of_subset_of_ncard_le hsub (by rw [ncard_singleton]; omega) (toFinite _)).symm
  have hbn : R.treeBranches U = {x} := by
    ext y
    simp [treeBranches,hb,U]
    rintro rfl
    exact Reachable.rfl
  have hi := R.incidence_count hwall P hc hd x hx
  have he : R.incident P x = (T : Set R.Path) := by
    ext c
    exact ⟨fun h => hT' c h.1 h.2,fun h => ⟨hsub h,R.from_branch_mem (hT c h)⟩⟩
  rw [he,ncard_coe_finset,hn] at hi
  have htree := R.tree_balance U hwall
  simp [hbn] at htree
  obtain ⟨A,_,_,_,_,_,hlen⟩ := R.ordered_arms hwall U T (hd.mono hsub)
    (fun c h => ⟨x,rfl,hT c h⟩) 0 (fun _ _ => 0) (fun _ => rfl) (fun y z _ _ hy hz hne => by
      rw [hb] at hy hz
      exact (hne (hy.trans hz.symm)).elim)
    (fun _ _ _ h => R.branch_of_end hwall h) hn (by omega)
  refine ⟨A,fun i => ?_,hlen⟩
  have hm : Sum.inl (A.branch i) ∈ (A.c i).ends := (A.arm i).ends.symm ▸
    (show Sum.inl (A.branch i) ∈ ({Sum.inl (A.branch i),Sum.inr (A.leaf i)} : Set R.Vertex)
      from Or.inl rfl)
  exact (show A.branch i ∈ ({x} : Set R.InteriorVertex) from hb ▸ R.branch_of_end hwall hm)


private theorem double_arms (hwall : R.WallContact) (P : Finset R.Path)
    (hc : ∀ e ∈ R.forest.edgeSet, ∃ c ∈ P, e ∈ c.walk.edgeSet)
    (hd : (P : Set R.Path).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet))
    (hP : P.card = 5) (x y : R.InteriorVertex) (hne : x ≠ y)
    (c : R.Path) (hm : c ∈ P) (he : c.ends = {Sum.inl x,Sum.inl y})
    (h : ∀ d ∈ P, d ≠ c → R.from_branch x d ∨ R.from_branch y d)
    (hx : {d ∈ (P : Set R.Path) | R.from_branch x d}.ncard = 2)
    (hy : {d ∈ (P : Set R.Path) | R.from_branch y d}.ncard = 2) :
    R.OrderedCases := by
  let U := R.forest.connectedComponentMk (.inl x)
  have hx' : Sum.inl x ∈ c.ends := he.symm ▸ (show Sum.inl x ∈
    ({Sum.inl x,Sum.inl y} : Set R.Vertex) from Or.inl rfl)
  have hy' : Sum.inl y ∈ c.ends := he.symm ▸ (show Sum.inl y ∈
    ({Sum.inl x,Sum.inl y} : Set R.Vertex) from Or.inr rfl)
  have hyU : Sum.inl y ∈ U.supp := by
    have hu : c.u ∈ U.supp := by
      rcases hx' with h|h
      · exact h ▸ (show Sum.inl x ∈ U.supp from rfl)
      · exact R.walk_in_component U c.walk.reverse (h ▸ (show Sum.inl x ∈ U.supp from rfl)) (by simp)
    exact R.walk_in_component U c.walk hu (hy'.elim
      (fun h => h.symm ▸ c.walk.start_mem_support) (fun h => h.symm ▸ c.walk.end_mem_support))
  have hcount := R.chain_count_eq hwall P hc hd
  have hb : R.branches = {x,y} := by
    have hsub : ({x,y} : Set R.InteriorVertex) ⊆ R.branches :=
      insert_subset (R.branch_of_end hwall hx') (singleton_subset_iff.mpr (R.branch_of_end hwall hy'))
    exact (eq_of_subset_of_ncard_le hsub (by rw [ncard_pair hne]; omega) (toFinite _)).symm
  have hbn : R.treeBranches U = {x,y} := by
    ext z
    rw [treeBranches,hb]
    exact ⟨And.left,fun h => ⟨h,h.elim (fun e => e.symm ▸ (show Sum.inl x ∈ U.supp from rfl))
      (fun e => e.symm ▸ hyU)⟩⟩
  have htree := R.tree_balance U hwall
  simp [hbn,hne] at htree
  have hdeg1 := R.degree_lower x.property
  have hdeg2 := R.degree_lower y.property
  have hl := R.forest_balance hwall
  have hp := R.forest_component_pos hwall
  have hdeg3 : R.degree x.val + R.degree y.val ≤ 6 := by
    have hsub : {x.val,y.val} ⊆
        (R.vertices_finite.inter_of_left (interior (rectangle a))).toFinset := by
      exact Finset.insert_subset_iff.mpr ⟨(R.vertices_finite.inter_of_left _).mem_toFinset.mpr x.property,
        Finset.singleton_subset_iff.mpr ((R.vertices_finite.inter_of_left _).mem_toFinset.mpr y.property)⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z => R.degree z - 2)
      hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (Subtype.coe_injective.ne hne)] at hsum
    omega
  have hdeg4 : R.degree x.val ≠ 2 := R.branch_of_end hwall hx'
  have hdeg5 : R.degree y.val ≠ 2 := R.branch_of_end hwall hy'
  let T := P.erase c
  have ht (d : R.Path) (hd' : d ∈ T) := h d (Finset.mem_erase.mp hd').2 (Finset.mem_erase.mp hd').1
  have hd' : (T : Set R.Path).Pairwise (fun c d => Disjoint c.walk.edgeSet d.walk.edgeSet) :=
    hd.mono (Finset.erase_subset _ _)
  obtain ⟨B⟩ := R.chainArm_exists hwall (show Sum.inl x ∈ U.supp from rfl) he
  let M := fun u v : R.InteriorVertex => if u = v then 0 else if u = x then B.P.moment else -B.P.moment
  have hb' (z w : R.InteriorVertex) (_ : Sum.inl z ∈ U.supp) (_ : Sum.inl w ∈ U.supp)
      (hz : z ∈ R.branches) (hw : w ∈ R.branches) (hn : z ≠ w) :
      ∃ b : R.Path, ∃ A : R.ChainArm U (.inl z) (.inl w) b, A.P.moment = M z w ∧
        A.P.length = B.P.length ∧
        ∀ d ∈ T, Disjoint b.walk.edgeSet d.walk.edgeSet := by
    have disj : ∀ d ∈ T, Disjoint c.walk.edgeSet d.walk.edgeSet :=
      fun d hd' => hd hm (Finset.mem_erase.mp hd').2 (Finset.mem_erase.mp hd').1.symm
    rw [hb] at hz hw
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl
    · exact (hn rfl).elim
    · exact ⟨c,B,by simp [M,hne],rfl,disj⟩
    · exact ⟨c,B.rev,by change B.P.reverse.moment = _; simp [M,hne.symm,Curve.reverse_moment],
        Curve.reverse_length _,disj⟩
    · exact (hn rfl).elim
  obtain ⟨A,hU,hL,hM,hinj,hcov,hlen⟩ := R.ordered_arms hwall U T hd'
    (fun d h => (ht d h).elim (fun h => ⟨x,rfl,h⟩) (fun h => ⟨y,hyU,h⟩))
    B.P.length M (fun _ => by simp [M]) hb' (fun _ _ _ h => R.branch_of_end hwall h)
    (show T.card = 4 by rw [Finset.card_erase_of_mem hm,hP]) (by omega)
  have hbranch (i : Fin 4) : A.branch i = x ∨ A.branch i = y := by
    have hmem : Sum.inl (A.branch i) ∈ (A.c i).ends := R.from_branch_mem
      (show R.from_branch (A.branch i) (A.c i) from ⟨_,(A.arm i).ends⟩)
    exact (show A.branch i ∈ ({x,y} : Set R.InteriorVertex) from hb ▸ R.branch_of_end hwall hmem)
  have hcount' (z : R.InteriorVertex) :
      {i | A.branch i = z}.ncard = {d ∈ (P : Set R.Path) | R.from_branch z d}.ncard := by
    have he' : A.c '' {i | A.branch i = z} = {d ∈ (P : Set R.Path) | R.from_branch z d} := by
      ext d
      constructor
      · rintro ⟨i,hi,rfl⟩
        have hm' : A.c i ∈ (T : Set R.Path) := hcov ▸ mem_range_self i
        exact ⟨(Finset.mem_erase.mp hm').2, (show A.branch i = z from hi) ▸
          (show R.from_branch (A.branch i) (A.c i) from ⟨_,(A.arm i).ends⟩)⟩
      · rintro ⟨hd',l,hl⟩
        have hn : d ≠ c := by
          intro e
          rw [e,he] at hl
          have h : Sum.inr l ∈ ({Sum.inl x,Sum.inl y} : Set R.Vertex) :=
            hl.symm ▸ (show Sum.inr l ∈ ({Sum.inl z,Sum.inr l} : Set R.Vertex) from Or.inr rfl)
          rcases h with h|h <;> cases h
        obtain ⟨i,rfl⟩ := (show d ∈ range A.c from hcov.symm ▸
          (show d ∈ T from Finset.mem_erase.mpr ⟨hn,hd'⟩))
        have h : Sum.inl (A.branch i) ∈ ({Sum.inl z,Sum.inr l} : Set R.Vertex) :=
          hl ▸ (R.from_branch_mem (show R.from_branch (A.branch i) (A.c i) from ⟨_,(A.arm i).ends⟩))
        exact ⟨i,h.elim (fun e => Sum.inl.inj e) (fun e => by cases e),rfl⟩
    rw [← he',hinj.injOn.ncard_image]
  have hd'' (i j : Fin 4) (hn : i ≠ j) : Disjoint (A.c i).walk.edgeSet (A.c j).walk.edgeSet :=
    hd' (hcov ▸ mem_range_self i) (hcov ▸ mem_range_self j) (hinj.ne hn)
  have hpairs := R.ordered_pairs A hwall hd'' x y hne hbranch
    ((hcount' x).trans hx) ((hcount' y).trans hy)
  obtain ⟨B',e⟩ : ∃ B' : R.ChainArm A.U (.inl x) (.inl y) c, B'.P = B.P := by
    rw [hU]
    exact ⟨B,rfl⟩
  have hsep : A.branch 0 ≠ A.branch 2 := by
    intro h
    have hsame : ∀ i, A.branch i = A.branch 0 := by
      intro i
      fin_cases i
      · rfl
      · exact hpairs.elim (fun hp => hp.1.symm) (fun hp => hp.2.trans h.symm)
      · exact h.symm
      · exact hpairs.elim (fun hp => hp.2.symm.trans h.symm) (fun hp => hp.1.symm)
    have heq : {i | A.branch i = A.branch 0} = univ := eq_univ_of_forall hsame
    have hcard : {i | A.branch i = A.branch 0}.ncard = 2 := by
      rcases hbranch 0 with h'|h'
      · rw [h']; exact (hcount' x).trans hx
      · rw [h']; exact (hcount' y).trans hy
    rw [heq,ncard_univ] at hcard
    simp at hcard
  refine .double_tripod A x y hne hbranch hpairs hsep c B' (by rw [hL,e]) (by simp [hM,e,M]) ?_
  rw [hlen,e,B.length,Finset.sum_erase_add _ _ hm]
  exact R.chain_length_sum P (fun e => hc _ (R.forest_edges.symm ▸ mem_range_self e)) hd


theorem ordered_classification (hwall : R.WallContact) : R.OrderedCases := by
  obtain ⟨P,hc,hd⟩ := (R.forest_acyclic hwall).chain_partition
  have hlen := R.chain_length_sum P (fun A => hc _ (R.forest_edges.symm ▸ mem_range_self A)) hd
  cases R.chain_type hwall P hc hd with
  | three_paths hn h =>
    let e : Fin 3 ≃ ↥P := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hn])).symm
    choose A hA using fun i => R.cut_of_pair hwall (h (e i).val (e i).property)
    refine .three_paths A ?_
    have hs : (∑ i, (A i).arm.P.length) = ∑ i, R.walkLength (e i).val.walk := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(A i).arm.length,hA i]
    rw [hs]
    rw [e.sum_comp (fun c => R.walkLength c.val.walk),Finset.univ_eq_attach]
    exact (Finset.sum_attach P (fun c => R.walkLength c.walk)).trans hlen
  | path_tripod hn x c hm hp h =>
    obtain ⟨B,hB⟩ := R.cut_of_pair hwall hp
    obtain ⟨A,hx,hA⟩ := R.single_arms hwall P (P.erase c) hc hd hn (Finset.erase_subset _ _)
      (fun d hd' => h d (Finset.mem_erase.mp hd').2 (Finset.mem_erase.mp hd').1)
      (fun d hd' he => Finset.mem_erase.mpr ⟨fun e => R.leaf_pair_not_branch x hp (e ▸ he),hd'⟩)
      (show (P.erase c).card = 3 by rw [Finset.card_erase_of_mem hm,hn]) (by decide)
    refine .path_tripod A B x hx ?_
    rw [hA,B.arm.length,hB,Finset.sum_erase_add _ _ hm]
    exact hlen
  | four_star hn x h =>
    obtain ⟨A,hx,hA⟩ := R.single_arms hwall P P hc hd hn subset_rfl h (fun _ h _ => h)
      hn (by decide)
    exact .four_star A x hx (hA.trans hlen)
  | double_tripod hn x y hne c hm he h hx hy =>
    exact R.double_arms hwall P hc hd hn x y hne c hm he h hx hy

end
end Ritangle2020.ReducedGraph
