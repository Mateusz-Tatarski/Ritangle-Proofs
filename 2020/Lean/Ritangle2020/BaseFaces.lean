module

public import Ritangle2020.EulerBound
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-! The initial graph in the Euler count has one open face.
Every marked interior vertex is an isolated path component. -/
namespace Ritangle2020
open Set

variable {a : ℝ} {V : Set Plane}

private theorem convex_rectangle (a : ℝ) : Convex ℝ (rectangle a) := by
  have hf (i : Fin 2) : IsLinearMap ℝ (fun x : Plane => x i) :=
    (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) i).isLinear
  exact (convex_halfSpace_ge (hf 0) 0).inter ((convex_halfSpace_le (hf 0) a).inter
    ((convex_halfSpace_ge (hf 1) 0).inter (convex_halfSpace_le (hf 1) 1)))

/-- Only countably many of the segments in a transverse family can hit
a countable forbidden set. -/
private theorem bad_segments {x y c : Plane} (h : LinearIndependent ℝ ![x,y])
    (hv : V.Countable) (hx : c+x ∉ V) :
    {t : ℝ | (segment ℝ (c+x) (c+t • y) ∩ V).Nonempty}.Countable := by
  apply countable_ofPred_nonempty_of_disjoint _ (fun _ => inter_subset_right) hv
  intro t t' htt'
  apply disjoint_left.mpr
  rintro z ⟨h₁,hz⟩ ⟨h₂,_⟩
  have he : z ∈ ({c+x} : Set Plane) :=
    (segment_inter_eq_endpoint_of_linearIndependent_of_ne h htt'.symm c) ▸
      (show z ∈ segment ℝ (c+x) (c+t • y) ∩ segment ℝ (c+x) (c+t' • y) from ⟨h₁,h₂⟩)
  exact hx (he ▸ hz)

/-- The midpoint can be perturbed within the open convex set so that
both segments miss every forbidden point. -/
theorem convex_sdiff_countable_joined {U : Set Plane} (ho : IsOpen U) (hc : Convex ℝ U)
    (hv : V.Countable) {p q : Plane} (hp : p ∈ U \ V) (hq : q ∈ U \ V) :
    JoinedIn (U \ V) p q := by
  by_cases he : p = q
  · exact he ▸ JoinedIn.refl hp
  let c := (2 : ℝ)⁻¹ • (p + q)
  let x := (2 : ℝ)⁻¹ • (q - p)
  have hp' : c - x = p := by simp only [c,x]; module
  have hq' : c + x = q := by simp only [c,x]; module
  have hx : x ≠ 0 := by simpa [x] using sub_ne_zero.mpr (Ne.symm he)
  have hr : 1 < Module.rank ℝ Plane :=
    Module.one_lt_rank_of_one_lt_finrank (by norm_num [Plane,finrank_euclideanSpace_fin])
  obtain ⟨y,hy⟩ := exists_linearIndependent_pair_of_one_lt_rank hr hx
  have hy' : LinearIndependent ℝ ![-x,y] := by
    convert hy.units_smul ![-1,1]
    simp [← List.ofFn_inj]
  have h₁ := bad_segments (c := c) hy hv (hq'.symm ▸ hq.2)
  have h₂ := bad_segments (c := c) hy' hv (by rw [← sub_eq_add_neg,hp']; exact hp.2)
  have hm : c ∈ U := by
    rw [show c = midpoint ℝ p q by simp [c,midpoint_eq_smul_add,invOf_eq_inv]]
    exact hc.midpoint_mem hp.1 hq.1
  have hU : IsOpen {t : ℝ | c+t • y ∈ U} :=
    ho.preimage (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨t,ht,ht'⟩ := ((h₁.union h₂).dense_compl ℝ).inter_open_nonempty _
    hU ⟨0,by simpa using hm⟩
  let z := c+t • y
  have hz : z ∈ U := ht
  have hqz : JoinedIn (U \ V) q z := by
    apply JoinedIn.of_segment_subset
    intro w hw
    refine ⟨hc.segment_subset hq.1 hz hw,fun hw' => ht' (Or.inl ⟨w,?_,hw'⟩)⟩
    rw [hq']
    exact hw
  have hpz : JoinedIn (U \ V) p z := by
    apply JoinedIn.of_segment_subset
    intro w hw
    refine ⟨hc.segment_subset hp.1 hz hw,fun hw' => ht' (Or.inr ⟨w,?_,hw'⟩)⟩
    rw [← sub_eq_add_neg,hp']
    exact hw
  exact hpz.trans hqz.symm

theorem Dissection.base_faces (D : Dissection a) (hv : V.Finite) (hs : V ⊆ D.supportSet) :
    (innerFaces a (frontier (rectangle a) ∪ V)).ncard = 1 := by
  let G := frontier (rectangle a) ∪ V
  have hg : G ⊆ D.supportSet := union_subset subset_union_right hs
  obtain ⟨p,_,hp⟩ := D.exists_marks
  have hm (i : Fin 4) : p i ∈ interior (rectangle a) \ G := by
    have hx : p i ∈ interior (rectangle a) \ D.cuts :=
      D.cover ▸ mem_iUnion.mpr ⟨i,(hp i).1⟩
    exact ⟨hx.1,fun h => (hp i).2 (hg h)⟩
  have eq : interior (rectangle a) \ G = interior (rectangle a) \ V := by
    ext x
    exact ⟨fun hx => ⟨hx.1,fun h => hx.2 (Or.inr h)⟩,
      fun hx => ⟨hx.1,fun h => h.elim (fun e => e.2 hx.1) hx.2⟩⟩
  have h (i : Fin 4) : connectedComponentIn (interior (rectangle a) \ G) (p i) =
      connectedComponentIn (interior (rectangle a) \ G) (p 0) := by
    have hj : JoinedIn (interior (rectangle a) \ G) (p i) (p 0) := by
      rw [eq]
      exact convex_sdiff_countable_joined isOpen_interior (convex_rectangle a).interior
        hv.countable (eq ▸ hm i) (eq ▸ hm 0)
    have hsub := (isPathConnected_pathComponentIn (hm i)).isConnected.isPreconnected
    exact connectedComponentIn_eq (hsub.subset_connectedComponentIn
      (mem_pathComponentIn_self (hm i)) pathComponentIn_subset hj)
  rw [D.reduced_faces hg (isClosed_frontier.union hv.isClosed) (fun i => (hp i).1)]
  have he : (range fun i => connectedComponentIn (interior (rectangle a) \ G) (p i)) =
      {connectedComponentIn (interior (rectangle a) \ G) (p 0)} := by
    ext x
    exact ⟨fun ⟨i,hi⟩ => hi.symm.trans (h i),fun hx => ⟨0,hx.symm⟩⟩
  rw [he,ncard_singleton]



/-- Interior marks are isolated before any interior edge is inserted. -/
theorem isolated_vertex_pathComponent (hv : V.Finite) {x : Plane}
    (hx : x ∈ V ∩ interior (rectangle a)) :
    pathComponentIn (frontier (rectangle a) ∪ V) x = {x} := by
  let W := frontier (rectangle a) ∪ V
  let F := frontier (rectangle a) ∪ (V \ {x})
  have hF : IsClosed F := isClosed_frontier.union hv.sdiff.isClosed
  have hx' : x ∉ F := fun h => h.elim (fun e => e.2 hx.2) (fun e => e.2 rfl)
  have hx₀ : x ∈ W := Or.inr hx.1
  have hx₁ : x ∈ pathComponentIn W x := mem_pathComponentIn_self hx₀
  have hp : IsPreconnected (pathComponentIn W x) :=
    (isPathConnected_pathComponentIn hx₀).isConnected.isPreconnected
  ext y
  refine ⟨fun hy => ?_,fun e => e.symm ▸ hx₁⟩
  by_contra h
  have hcov : pathComponentIn W x ⊆ Fᶜ ∪ ({x} : Set Plane)ᶜ := by
    intro z hz
    by_cases e : z = x
    · exact Or.inl (e.symm ▸ hx')
    · exact Or.inr e
  obtain ⟨z,hz,hz₁,hz₂⟩ := hp _ _ hF.isOpen_compl isClosed_singleton.isOpen_compl
    hcov ⟨x,hx₁,hx'⟩ ⟨y,hy,h⟩
  rcases pathComponentIn_subset hz with hW|hV
  · exact hz₁ (Or.inl hW)
  · exact hz₁ (Or.inr ⟨hV,hz₂⟩)

theorem vertex_count_start_eq (ha : 1 ≤ a) (hv : V.Finite)
    (hrect : V ⊆ rectangle a) (hw : (V ∩ frontier (rectangle a)).Nonempty) :
    pathCount V (frontier (rectangle a) ∪ V) = (V ∩ interior (rectangle a)).ncard + 1 := by
  let W := frontier (rectangle a) ∪ V
  let f := pathComponentIn W
  let U := V ∩ interior (rectangle a)
  obtain ⟨p,hp,hp'⟩ := hw
  have hu : U.Finite := hv.inter_of_left _
  have hi : InjOn f U := by
    intro x hx y hy e
    change pathComponentIn W x = pathComponentIn W y at e
    rw [isolated_vertex_pathComponent hv hx,isolated_vertex_pathComponent hv hy] at e
    exact singleton_eq_singleton_iff.mp e
  have hd : Disjoint (f '' U) {f p} := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ e
    have he : p ∈ f x := (show f x = f p from e).symm ▸ mem_pathComponentIn_self (Or.inr hp)
    rw [show f x = {x} from isolated_vertex_pathComponent hv hx] at he
    exact hp'.2 (he.symm ▸ hx.2)
  have hsub : f '' U ∪ {f p} ⊆ range (fun v : V => f v.val) := by
    rintro _ (⟨x,hx,rfl⟩|e)
    · exact ⟨⟨x,hx.1⟩,rfl⟩
    · exact ⟨⟨p,hp⟩,e.symm⟩
  have h := ncard_le_ncard hsub (by let _ := hv.fintype; exact finite_range _)
  rw [ncard_union_eq hd (hu.image _) (finite_singleton _),hi.ncard_image,ncard_singleton] at h
  exact le_antisymm (vertex_count_start ha hv hrect) h

end Ritangle2020
