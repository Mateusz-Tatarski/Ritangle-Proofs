module

public import Ritangle2020.Graph

@[expose] public section

/-! Counting the classes of a finite set of marks before and after
adding a portion of the cut. -/
namespace Ritangle2020
open Set

section
variable {ι α β : Type*} {f : ι → α} {g : ι → β}

private theorem range_factor (h : ∀ x y, f x = f y → g x = g y) :
    ∃ F : range f → β, ∀ x, F ⟨f x,mem_range_self x⟩ = g x := by
  choose r hr using fun z : range f => z.property
  exact ⟨fun z => g (r z),fun x => h _ _ (hr ⟨_,mem_range_self x⟩)⟩

private theorem factor_image {F : range f → β} (h : ∀ x, F ⟨f x,mem_range_self x⟩ = g x) :
    F '' univ = range g := by
  ext y
  constructor
  · rintro ⟨⟨_,x,rfl⟩,_,rfl⟩
    exact ⟨x,(h x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,mem_univ _,h x⟩

variable [Finite ι]

/-- A coarsening of a finite partition can only reduce its number of classes. -/
theorem range_ncard_le (h : ∀ x y, f x = f y → g x = g y) :
    (range g).ncard ≤ (range f).ncard := by
  obtain ⟨F,hF⟩ := range_factor h
  rw [← factor_image hF]
  simpa using ncard_image_le (s := univ) (f := F)

/-- A coarsening that identifies two distinct classes reduces the count strictly. -/
theorem range_ncard_lt (h : ∀ x y, f x = f y → g x = g y)
    (h' : ∃ x y, f x ≠ f y ∧ g x = g y) :
    (range g).ncard < (range f).ncard := by
  obtain ⟨F,hF⟩ := range_factor h
  obtain ⟨x,y,hxy,hxy'⟩ := h'
  refine lt_of_le_of_ne (range_ncard_le h) (fun e => hxy ?_)
  have hinj : InjOn F univ := injOn_of_ncard_image_eq (by rw [factor_image hF,e]; simp)
  exact congrArg Subtype.val (hinj (mem_univ _) (mem_univ _)
    ((hF x).trans (hxy'.trans (hF y).symm)))

end

variable {a : ℝ} {G H V : Set Plane}

private theorem face_coarsening (hg : G ⊆ H) {x y : Plane}
    (hy : y ∈ interior (rectangle a) \ H)
    (he : connectedComponentIn (interior (rectangle a) \ H) x =
      connectedComponentIn (interior (rectangle a) \ H) y) :
    connectedComponentIn (interior (rectangle a) \ G) x =
      connectedComponentIn (interior (rectangle a) \ G) y := by
  have hy' : y ∈ connectedComponentIn (interior (rectangle a) \ H) x :=
    he.symm ▸ mem_connectedComponentIn hy
  exact connectedComponentIn_eq (connectedComponentIn_mono _ (sdiff_subset_sdiff_right hg) hy')

private theorem marks_outside (D : Dissection a) (hh : H ⊆ D.supportSet)
    {p : Fin 4 → Plane} (hp : ∀ i, p i ∈ D.pieces i) (i : Fin 4) :
    p i ∈ interior (rectangle a) \ H := by
  have h : p i ∈ interior (rectangle a) \ D.cuts := D.cover ▸ mem_iUnion.mpr ⟨i,hp i⟩
  exact ⟨h.1,fun e => D.piece_outside_support i (hp i) (hh e)⟩

/-- Enlarging the graph inside the support cannot merge two open faces. -/
theorem Dissection.innerFaces_mono (D : Dissection a) (hg : G ⊆ H) (hh : H ⊆ D.supportSet)
    (hc : IsClosed G) (hc' : IsClosed H) :
    (innerFaces a G).ncard ≤ (innerFaces a H).ncard := by
  obtain ⟨p,_,hp⟩ := D.exists_marks
  have hp' := fun i => (hp i).1
  rw [D.reduced_faces (hg.trans hh) hc hp',D.reduced_faces hh hc' hp']
  exact range_ncard_le fun _ j => face_coarsening hg (marks_outside D hh hp' j)

/-- A new separation increases the number of open faces strictly. -/
theorem Dissection.innerFaces_strict (D : Dissection a) (hg : G ⊆ H) (hh : H ⊆ D.supportSet)
    (hc : IsClosed G) (hc' : IsClosed H)
    {x y : Plane} (hx : x ∈ interior (rectangle a) \ H) (hy : y ∈ interior (rectangle a) \ H)
    (hxy : y ∈ connectedComponentIn (interior (rectangle a) \ G) x)
    (hxy' : y ∉ connectedComponentIn (interior (rectangle a) \ H) x) :
    (innerFaces a G).ncard < (innerFaces a H).ncard := by
  obtain ⟨p,_,hp⟩ := D.exists_marks
  have hp' := fun i => (hp i).1
  rw [D.reduced_faces (hg.trans hh) hc hp',D.reduced_faces hh hc' hp']
  apply range_ncard_lt (fun _ j => face_coarsening hg (marks_outside D hh hp' j))
  have hm (z : Plane) (hz : z ∈ interior (rectangle a) \ H) :
      ∃ i, connectedComponentIn (interior (rectangle a) \ H) (p i) =
        connectedComponentIn (interior (rectangle a) \ H) z := by
    have hmem : connectedComponentIn (interior (rectangle a) \ H) z ∈ innerFaces a H :=
      ⟨z,hz,rfl⟩
    rw [D.reduced_faces hh hc' hp'] at hmem
    exact hmem
  obtain ⟨i,hi⟩ := hm x hx
  obtain ⟨j,hj⟩ := hm y hy
  refine ⟨i,j,fun he => hxy' ((hi.symm.trans (he.trans hj)) ▸ mem_connectedComponentIn hy),?_⟩
  exact (face_coarsening hg hx hi).trans
    ((connectedComponentIn_eq hxy).trans (face_coarsening hg hy hj).symm)

/-- The number of path components represented by the marks in V. -/
noncomputable def pathCount (V G : Set Plane) := (range (fun v : V => pathComponentIn G v.val)).ncard

private theorem path_coarsening (hV : V ⊆ G) (h : G ⊆ H) (x y : V)
    (e : pathComponentIn G x.val = pathComponentIn G y.val) :
    pathComponentIn H x.val = pathComponentIn H y.val := by
  have hxy : x.val ∈ pathComponentIn G y.val := e ▸ mem_pathComponentIn_self (hV x.property)
  exact pathComponentIn_congr (pathComponentIn_mono h hxy)

theorem pathCount_mono (hv : V.Finite) (hV : V ⊆ G) (h : G ⊆ H) :
    pathCount V H ≤ pathCount V G := by
  let _ := hv.fintype
  exact range_ncard_le (path_coarsening hV h)

theorem pathCount_strict (hv : V.Finite) (hV : V ⊆ G) (h : G ⊆ H)
    {x y : Plane} (hx : x ∈ V) (hy : y ∈ V)
    (hxy : ¬ JoinedIn G x y) (hxy' : JoinedIn H x y) : pathCount V H < pathCount V G := by
  let _ := hv.fintype
  refine range_ncard_lt (path_coarsening hV h)
    ⟨⟨x,hx⟩,⟨y,hy⟩,?_,(pathComponentIn_congr hxy').symm⟩
  intro e
  have h' : y ∈ pathComponentIn G x := e.symm ▸ mem_pathComponentIn_self (hV hy)
  exact hxy h'

end Ritangle2020
