module

public import Ritangle2020.FaceLimit
public import Ritangle2020.ClassCount

@[expose] public section

/-! An arc that joins two path components creates no new inner face. -/
namespace Ritangle2020
open Set Excursions

variable {H : Set Plane} {a : ℝ}

/-- In a finite union of compact path-connected sets each path component
and its relative complement are closed. -/
theorem closed_path_components {ι : Type*} [Finite ι] (F : ι → Set Plane)
    (hc : ∀ i, IsCompact (F i)) (hp : ∀ i, IsPathConnected (F i)) :
    ∀ x ∈ ⋃ i, F i, IsClosed (pathComponentIn (⋃ i, F i) x) ∧
      IsClosed ((⋃ i, F i) \ pathComponentIn (⋃ i, F i) x) := by
  intro x _
  let C := pathComponentIn (⋃ i, F i) x
  have hsub (i : ι) {y : Plane} (hy : y ∈ F i) (hy' : y ∈ C) : F i ⊆ C := by
    rw [show C = _ from (pathComponentIn_congr hy').symm]
    exact (hp i).subset_pathComponentIn hy (subset_iUnion F i)
  have h₁ : C = ⋃ i, ⋃ _ : F i ⊆ C, F i := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun _ h => h)
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (pathComponentIn_subset hy)
    exact mem_iUnion₂.mpr ⟨i,hsub i hi hy,hi⟩
  have h₂ : (⋃ i, F i) \ C = ⋃ i, ⋃ _ : F i ⊆ Cᶜ, F i := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun i h y hy => ⟨subset_iUnion F i hy,h hy⟩)
    rintro y ⟨hy,hy'⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion₂.mpr ⟨i,fun _ hz hz' => hy' (hsub i hz hz' hi),hi⟩
  change IsClosed C ∧ IsClosed ((⋃ i, F i) \ C)
  rw [h₂,h₁]
  constructor <;> exact isClosed_iUnion_of_finite fun i =>
    isClosed_iUnion_of_finite fun _ => (hc i).isClosed

/-- If the endpoints are in distinct path components, adjust the angle by
an integer number of complete turns on the component of the final endpoint. -/
theorem Excursions.join_lift (A : Arc) (hc : IsClosed H) (hends : A.ends ⊆ H)
    (hd : Disjoint A.core H) (hj : ¬ JoinedIn H (A.γ A.l) (A.γ A.r))
    (hpc : ∀ x ∈ H, IsClosed (pathComponentIn H x) ∧ IsClosed (H \ pathComponentIn H x))
    {f : Plane → ℝ} {P : Plane → Circle} (hf : ContinuousOn f H)
    (hP : ContinuousOn P (H ∪ A.trace)) (ef : ∀ x ∈ H, Circle.exp (f x) = P x) :
    ∃ k : Plane → ℝ, ContinuousOn k (H ∪ A.trace) ∧
      ∀ x ∈ H ∪ A.trace, Circle.exp (k x) = P x := by
  classical
  obtain ⟨u,hu,hu₀,hu',d,hu₁⟩ := lift_parameter A hends hP ef
  let C := pathComponentIn H (A.γ A.r)
  have hr : A.γ A.r ∈ H := hends (Or.inr rfl)
  have hr' : A.γ A.r ∈ C := mem_pathComponentIn_self hr
  have hl : A.γ A.l ∉ C := fun h => hj (JoinedIn.symm h)
  let g := fun x => if x ∈ C then f x + d * (2*Real.pi) else f x
  have hg : ContinuousOn g H := by
    have h₁ : ContinuousOn g C :=
      ((hf.mono pathComponentIn_subset).add continuousOn_const).congr
        (fun _ hx => ite_eq_left hx)
    have h₂ : ContinuousOn g (H \ C) :=
      (hf.mono sdiff_subset).congr fun _ hx => ite_eq_right hx.2
    have hcover : H ⊆ C ∪ (H \ C) := fun x hx =>
      if h : x ∈ C then Or.inl h else Or.inr ⟨hx,h⟩
    exact (h₁.union_of_isClosed h₂ (hpc _ hr).1 (hpc _ hr).2).mono hcover
  have eg (x : Plane) (hx : x ∈ H) : Circle.exp (g x) = P x := by
    unfold g
    split
    · rw [Circle.exp_add,ef x hx,← zsmul_eq_mul,Circle.exp_zsmul,Circle.exp_two_pi,one_zpow,mul_one]
    · exact ef x hx
  obtain ⟨k,hk,hk₀,hk₁⟩ := glue A hc hd hg hu
    (hu₀.trans (ite_eq_right hl).symm) (hu₁.trans (ite_eq_left hr').symm)
  refine ⟨k,hk,?_⟩
  rintro x (hx|⟨t,ht,rfl⟩)
  · rw [hk₀ x hx,eg x hx]
  · rw [hk₁ t ht,hu' t ht]


/-- Joining distinct path components cannot create an additional inner face. -/
theorem Dissection.join_no_split (D : Dissection a) (A : Arc) (hc : IsClosed H)
    (hw : frontier (rectangle a) ⊆ H) (hs : H ∪ A.trace ⊆ D.supportSet)
    (hends : A.ends ⊆ H) (hd : Disjoint A.core H)
    (hj : ¬ JoinedIn H (A.γ A.l) (A.γ A.r))
    (hpc : ∀ x ∈ H, IsClosed (pathComponentIn H x) ∧ IsClosed (H \ pathComponentIn H x)) :
    (innerFaces a (H ∪ A.trace)).ncard = (innerFaces a H).ncard := by
  let G := H ∪ A.trace
  have hc' : IsClosed G := hc.union A.compact.isClosed
  have hsub : H ⊆ G := subset_union_left
  have hw' : frontier (rectangle a) ⊆ G := hw.trans hsub
  refine le_antisymm ?_ (D.innerFaces_mono hsub hs hc hc')
  obtain ⟨p,_,hp⟩ := D.exists_marks
  have hp' : ∀ i, p i ∈ interior (rectangle a) \ G := by
    intro i
    have h : p i ∈ interior (rectangle a) \ D.cuts := D.cover ▸ mem_iUnion.mpr ⟨i,(hp i).1⟩
    exact ⟨h.1,fun e => (hp i).2 (hs e)⟩
  rw [D.reduced_faces hs hc' (fun i => (hp i).1),
    D.reduced_faces (hsub.trans hs) hc (fun i => (hp i).1)]
  apply range_ncard_le
  intro i j he
  by_contra hn
  have hi : p i ∈ interior (rectangle a) \ H := sdiff_subset_sdiff_right hsub (hp' i)
  have hj' : p j ∈ interior (rectangle a) \ H := sdiff_subset_sdiff_right hsub (hp' j)
  have hcomp : p j ∈ connectedComponentIn Hᶜ (p i) := by
    rw [inner_component hw hi]
    exact he.symm ▸ mem_connectedComponentIn hj'
  have hsep : p j ∉ connectedComponentIn Gᶜ (p i) := face_points_separated hw' (hp' i) hn
  obtain ⟨f,hf,ef⟩ := phase_lift_of_component hc hi.2 hcomp
  have hP : ContinuousOn (phase (p i) (p j)) G :=
    (phase_continuous _ _).mono (fun x hx h => h.elim
      (fun e => (hp' i).2 (e ▸ hx)) (fun e => (hp' j).2 (e ▸ hx)))
  obtain ⟨k,hk,ek⟩ := join_lift A hc hends hd hj hpc hf hP ef
  exact no_phase_lift hc' (hp' i).2 (hp' j).2 hsep
    (inner_component_bounded D.width hw' (hp' i)) k hk ek

end Ritangle2020

