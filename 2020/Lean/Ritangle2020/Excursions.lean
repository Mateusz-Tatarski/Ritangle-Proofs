module

public import Ritangle2020.Graph
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The excursion count in the proof of the graph reduction. -/
namespace Ritangle2020
open Set MeasureTheory
open scoped unitInterval

namespace Excursions

/-- An arc parametrised by a compact real interval. The endpoints are
permitted to coincide, and each interior point is visited just once. -/
structure Arc where
  γ : ℝ → Plane
  l : ℝ
  r : ℝ
  lt : l < r
  cont : ContinuousOn γ (Icc l r)
  lip : ∃ K : NNReal, LipschitzOnWith K γ (Icc l r)
  inj : InjOn γ (Ico l r)
  last : ∀ t ∈ Ioo l r, γ t ≠ γ r

def Arc.trace (A : Arc) := A.γ '' Icc A.l A.r
def Arc.core (A : Arc) := A.γ '' Ioo A.l A.r
def Arc.ends (A : Arc) : Set Plane := {A.γ A.l,A.γ A.r}

theorem Arc.compact (A : Arc) : IsCompact A.trace :=
  isCompact_Icc.image_of_continuousOn A.cont

theorem Arc.pathConnected (A : Arc) : IsPathConnected A.trace :=
  ((convex_Icc A.l A.r).isPathConnected (nonempty_Icc.mpr A.lt.le)).image' A.cont

theorem Arc.trace_eq (A : Arc) : A.trace = A.core ∪ A.ends := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with h|h
    · right; exact Or.inl (congrArg A.γ h.symm)
    rcases ht.2.eq_or_lt with h'|h'
    · right; exact Or.inr (congrArg A.γ h')
    exact Or.inl ⟨t,⟨h,h'⟩,rfl⟩
  · rintro (⟨t,ht,rfl⟩|h)
    · exact ⟨t,Ioo_subset_Icc_self ht,rfl⟩
    rcases h with h|h
    · exact ⟨_,left_mem_Icc.mpr A.lt.le,h.symm⟩
    · exact ⟨_,right_mem_Icc.mpr A.lt.le,h.symm⟩

/-- A closed parameter set recording the visits to the existing graph. -/
def visits (G : Set Plane) (γ : ℝ → Plane) := Icc 0 1 ∩ γ ⁻¹' G

def gaps (G : Set Plane) (γ : ℝ → Plane) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ visits G γ ∧ z.2 ∈ visits G γ ∧ z.1 < z.2 ∧
     Disjoint (Ioo z.1 z.2) (visits G γ)}

theorem gap_cover {G : Set Plane} {γ : ℝ → Plane} (hc : IsClosed G)
    (hγ : ContinuousOn γ (Icc 0 1)) (h₀ : γ 0 ∈ G) (h₁ : γ 1 ∈ G)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ht' : γ t ∉ G) :
    ∃ z ∈ gaps G γ, t ∈ Ioo z.1 z.2 := by
  have hv : IsCompact (visits G γ) :=
    isCompact_Icc.of_isClosed_subset (hγ.preimage_isClosed_of_isClosed isClosed_Icc hc) inter_subset_left
  have hL := (hv.inter_right isClosed_Iic).isGreatest_sSup
    (show (visits G γ ∩ Iic t).Nonempty from ⟨0, ⟨by simp,h₀⟩, ht.1⟩)
  have hR := (hv.inter_right isClosed_Ici).isLeast_sInf
    (show (visits G γ ∩ Ici t).Nonempty from ⟨1, ⟨by simp,h₁⟩, ht.2⟩)
  let l := sSup (visits G γ ∩ Iic t)
  let r := sInf (visits G γ ∩ Ici t)
  have hl : l < t := lt_of_le_of_ne hL.1.2 (fun he => ht' (he ▸ hL.1.1.2))
  have hr : t < r := lt_of_le_of_ne hR.1.2 (fun he => ht' (he.symm ▸ hR.1.1.2))
  refine ⟨(l,r), ⟨hL.1.1,hR.1.1,hl.trans hr,disjoint_left.mpr ?_⟩,hl,hr⟩
  intro x hx he
  rcases le_total x t with h|h
  · exact hx.1.not_ge (hL.2 ⟨he,h⟩)
  · exact hx.2.not_ge (hR.2 ⟨he,h⟩)

theorem gaps_disjoint {G : Set Plane} {γ : ℝ → Plane} {z w : ℝ × ℝ}
    (hz : z ∈ gaps G γ) (hw : w ∈ gaps G γ) (hne : z ≠ w) :
    Disjoint (Ioo z.1 z.2) (Ioo w.1 w.2) := by
  rw [disjoint_left]
  intro t ht ht'
  have hl : z.1 = w.1 := by
    rcases lt_trichotomy z.1 w.1 with h | h | h
    · exact False.elim (disjoint_left.mp hz.2.2.2 ⟨h, ht'.1.trans ht.2⟩ hw.1)
    · exact h
    · exact False.elim (disjoint_left.mp hw.2.2.2 ⟨h, ht.1.trans ht'.2⟩ hz.1)
  have hr : z.2 = w.2 := by
    rcases lt_trichotomy z.2 w.2 with h | h | h
    · exact False.elim (disjoint_left.mp hw.2.2.2 ⟨ht'.1.trans ht.2,h⟩ hz.2.1)
    · exact h
    · exact False.elim (disjoint_left.mp hz.2.2.2 ⟨ht.1.trans ht'.2,h⟩ hw.2.1)
  exact hne (Prod.ext hl hr)

/-- For an added arc whose endpoints can be joined in the old graph, the
new boundary separates two points that used to be in the same face. -/
def ExcursionSeparation {a : ℝ} (D : Dissection a) : Prop :=
  ∀ (G : Set Plane) (A : Arc), IsClosed G → frontier (rectangle a) ⊆ G →
    G ⊆ D.supportSet → A.trace ⊆ D.supportSet → Disjoint A.core G →
    JoinedIn G (A.γ A.l) (A.γ A.r) →
    ∃ x y : Plane, x ∈ interior (rectangle a) \ (G ∪ A.trace) ∧
      y ∈ interior (rectangle a) \ (G ∪ A.trace) ∧
      y ∈ connectedComponentIn (interior (rectangle a) \ G) x ∧
      y ∉ connectedComponentIn (interior (rectangle a) \ (G ∪ A.trace)) x

/-- A finite set of representatives, one or more per path component. -/
def Representatives (G : Set Plane) (V : Set Plane) : Prop :=
  V.Finite ∧ ∀ x ∈ G, ∃ y ∈ V, JoinedIn G x y

variable {a : ℝ} {D : Dissection a}

def separated (a : ℝ) (p : Fin 4 → Plane) (G : Set Plane) : Set (Fin 4 × Fin 4) :=
  {z | p z.2 ∉ connectedComponentIn (interior (rectangle a) \ G) (p z.1)}

def joined (V G : Set Plane) : Set (Plane × Plane) :=
  {z | z.1 ∈ V ∧ z.2 ∈ V ∧ JoinedIn G z.1 z.2}

theorem separated_mono {p : Fin 4 → Plane} {G H : Set Plane} (h : G ⊆ H) :
    separated a p G ⊆ separated a p H := by
  intro z hz he
  exact hz (connectedComponentIn_mono _ (sdiff_subset_sdiff_right h) he)

theorem joined_mono {V G H : Set Plane} (h : G ⊆ H) : joined V G ⊆ joined V H :=
  fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.mono h⟩

theorem joined_finite {V G : Set Plane} (h : V.Finite) : (joined V G).Finite :=
  (h.prod h).subset (fun _ hz => ⟨hz.1,hz.2.1⟩)

theorem separated_strict (D : Dissection a) {p : Fin 4 → Plane}
    (hp : ∀ i, p i ∈ D.pieces i) {G H : Set Plane}
    (hg : G ⊆ H) (hh : H ⊆ D.supportSet) (hc : IsClosed H)
    {x y : Plane} (hx : x ∈ interior (rectangle a) \ H) (hy : y ∈ interior (rectangle a) \ H)
    (hxy : y ∈ connectedComponentIn (interior (rectangle a) \ G) x)
    (hxy' : y ∉ connectedComponentIn (interior (rectangle a) \ H) x) :
    separated a p G ⊂ separated a p H := by
  have hm : ∀ z ∈ interior (rectangle a) \ H, ∃ i, p i ∈ connectedComponentIn
      (interior (rectangle a) \ H) z := by
    intro z hz
    have hmem : connectedComponentIn (interior (rectangle a) \ H) z ∈ innerFaces a H :=
      ⟨z,hz,rfl⟩
    rw [D.reduced_faces hh hc hp] at hmem
    obtain ⟨i,hi⟩ := hmem
    have hip : p i ∈ interior (rectangle a) \ H := by
      have hi' : p i ∈ interior (rectangle a) \ D.cuts := by
        rw [← D.cover]
        exact mem_iUnion.mpr ⟨i,hp i⟩
      exact ⟨hi'.1, fun h => D.piece_outside_support i (hp i) (hh h)⟩
    exact ⟨i,hi ▸ mem_connectedComponentIn hip⟩
  obtain ⟨i,hi⟩ := hm x hx
  obtain ⟨j,hj⟩ := hm y hy
  have sub := sdiff_subset_sdiff_right (s := interior (rectangle a)) hg
  refine ⟨separated_mono hg, fun h => ?_⟩
  have hij : (i,j) ∈ separated a p H := by
    intro h'
    change p j ∈ connectedComponentIn (interior (rectangle a) \ H) (p i) at h'
    rw [← connectedComponentIn_eq hi] at h'
    have eq := (connectedComponentIn_eq h').trans (connectedComponentIn_eq hj).symm
    exact hxy' (eq ▸ mem_connectedComponentIn hy)
  have hij' := h hij
  have hi' := connectedComponentIn_mono _ sub hi
  have hj' := connectedComponentIn_mono _ sub hj
  apply hij'
  change p j ∈ connectedComponentIn (interior (rectangle a) \ G) (p i)
  rw [← connectedComponentIn_eq hi', connectedComponentIn_eq hxy]
  exact hj'

theorem reps_add {G V : Set Plane} (hv : Representatives G V) (A : Arc)
    (h₀ : A.γ A.l ∈ G) : Representatives (G ∪ A.trace) V := by
  refine ⟨hv.1,?_⟩
  rintro x (hx|hx)
  · obtain ⟨y,hy,hxy⟩ := hv.2 x hx
    exact ⟨y,hy,hxy.mono subset_union_left⟩
  · obtain ⟨y,hy,hxy⟩ := hv.2 _ h₀
    have h : JoinedIn A.trace x (A.γ A.l) :=
      A.pathConnected.joinedIn _ hx _ ⟨_,left_mem_Icc.mpr A.lt.le,rfl⟩
    exact ⟨y,hy,(h.mono subset_union_right).trans (hxy.mono subset_union_left)⟩

theorem joined_strict {G V : Set Plane} (hv : Representatives G V) (A : Arc)
    (h₀ : A.γ A.l ∈ G) (h₁ : A.γ A.r ∈ G)
    (hn : ¬JoinedIn G (A.γ A.l) (A.γ A.r)) :
    joined V G ⊂ joined V (G ∪ A.trace) := by
  obtain ⟨u,hu,hu'⟩ := hv.2 _ h₀
  obtain ⟨v,hv,hv'⟩ := hv.2 _ h₁
  have h : JoinedIn A.trace (A.γ A.l) (A.γ A.r) :=
    A.pathConnected.joinedIn _ ⟨_,left_mem_Icc.mpr A.lt.le,rfl⟩ _ ⟨_,right_mem_Icc.mpr A.lt.le,rfl⟩
  refine ⟨joined_mono subset_union_left,fun hs => ?_⟩
  have he : (u,v) ∈ joined V (G ∪ A.trace) :=
    ⟨hu,hv,(hu'.symm.mono subset_union_left).trans
      ((h.mono subset_union_right).trans (hv'.mono subset_union_left))⟩
  exact hn (hu'.trans ((hs he).2.2.trans hv'.symm))

/-- The total number of changes in the relations on the marks and on
the old component representatives is bounded by two finite squares. -/
theorem finite_arc_bound (D : Dissection a) (sep : ExcursionSeparation D)
    {G V : Set Plane} (hc : IsClosed G) (hw : frontier (rectangle a) ⊆ G)
    (hs : G ⊆ D.supportSet) (hv : Representatives G V)
    {ι : Type*} (A : ι → Arc) (hA : ∀ i, (A i).trace ⊆ D.supportSet)
    (he : ∀ i, (A i).ends ⊆ G) (hd : ∀ i, Disjoint (A i).core G)
    (hd' : Pairwise (fun i j => Disjoint (A i).core (A j).core)) :
    ∀ t : Finset ι, t.card ≤ 16 + (V ×ˢ V).ncard := by
  classical
  obtain ⟨p,_,hp⟩ := D.exists_marks
  let H := fun t : Finset ι => G ∪ ⋃ i ∈ t, (A i).trace
  have hH (t : Finset ι) : IsClosed (H t) ∧ H t ⊆ D.supportSet ∧ Representatives (H t) V := by
    induction t using Finset.induction_on with
    | empty => simpa [H] using And.intro hc (And.intro hs hv)
    | @insert i t _ ih =>
      have eq : H (insert i t) = H t ∪ (A i).trace := by
        simp only [H,Finset.set_biUnion_insert]
        rw [union_assoc, union_comm (A i).trace, ← union_assoc]
      rw [eq]
      refine ⟨ih.1.union (A i).compact.isClosed, union_subset ih.2.1 (hA i), ?_⟩
      exact reps_add ih.2.2 (A i) (Or.inl (he i (Or.inl rfl)))
  have hbound : ∀ t : Finset ι, t.card ≤ (separated a p (H t)).ncard + (joined V (H t)).ncard := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      have eq : H (insert i t) = H t ∪ (A i).trace := by
        simp only [H,Finset.set_biUnion_insert]
        rw [union_assoc, union_comm (A i).trace, ← union_assoc]
      rw [Finset.card_insert_of_notMem hi,eq]
      have hsep := ncard_le_ncard (separated_mono (a := a) (p := p)
        (subset_union_left : H t ⊆ H t ∪ (A i).trace))
      have hjoin := ncard_le_ncard (joined_mono (V := V)
        (subset_union_left : H t ⊆ H t ∪ (A i).trace)) (joined_finite hv.1)
      have h₀ : (A i).γ (A i).l ∈ H t := Or.inl (he i (Or.inl rfl))
      have h₁ : (A i).γ (A i).r ∈ H t := Or.inl (he i (Or.inr rfl))
      by_cases h : JoinedIn (H t) ((A i).γ (A i).l) ((A i).γ (A i).r)
      · have hdis : Disjoint (A i).core (H t) := by
          rw [disjoint_left]
          rintro x hx (hx'|hx')
          · exact disjoint_left.mp (hd i) hx hx'
          obtain ⟨j,hj⟩ := mem_iUnion.mp hx'
          obtain ⟨hj',hxj⟩ := mem_iUnion.mp hj
          rw [Arc.trace_eq] at hxj
          rcases hxj with hc'|he'
          · exact disjoint_left.mp (hd' (show i ≠ j by rintro rfl; contradiction)) hx hc'
          · exact disjoint_left.mp (hd i) hx (he j he')
        obtain ⟨x,y,hx,hy,hxy,hxy'⟩ := sep (H t) (A i) (hH t).1
          (hw.trans subset_union_left) (hH t).2.1 (hA i) hdis h
        have hstrict := ncard_lt_ncard (separated_strict D (fun i => (hp i).1) subset_union_left
          (union_subset (hH t).2.1 (hA i)) ((hH t).1.union (A i).compact.isClosed) hx hy hxy hxy')
        omega
      · have hstrict := ncard_lt_ncard (joined_strict (hH t).2.2 (A i) h₀ h₁ h) (joined_finite hv.1)
        omega
  intro t
  have h₁ : (separated a p (H t)).ncard ≤ 16 := by
    have h := ncard_le_ncard (subset_univ (separated a p (H t)))
    simpa using h
  have h₂ := ncard_le_ncard (show joined V (H t) ⊆ V ×ˢ V from fun _ h => ⟨h.1,h.2.1⟩)
    (hv.1.prod hv.1)
  exact (hbound t).trans (add_le_add h₁ h₂)

theorem arc_finite (D : Dissection a) (sep : ExcursionSeparation D)
    {G V : Set Plane} (hc : IsClosed G) (hw : frontier (rectangle a) ⊆ G)
    (hs : G ⊆ D.supportSet) (hv : Representatives G V)
    {ι : Type*} (A : ι → Arc) (hA : ∀ i, (A i).trace ⊆ D.supportSet)
    (he : ∀ i, (A i).ends ⊆ G) (hd : ∀ i, Disjoint (A i).core G)
    (hd' : Pairwise (fun i j => Disjoint (A i).core (A j).core)) :
    Finite ι := by
  classical
  by_contra! hf
  have h : (univ : Set ι).Infinite := infinite_univ
  obtain ⟨s,_,hs₁,hs₂⟩ := h.exists_subset_ncard_eq (16 + (V ×ˢ V).ncard + 1)
  have hh := finite_arc_bound D sep hc hw hs hv A hA he hd hd' hs₁.toFinset
  rw [← ncard_eq_toFinset_card _ hs₁,hs₂] at hh
  omega

/-- A finite family of simple arcs with disjoint interiors. An endpoint
may lie in the interior of a previous arc, pending subdivision. -/
def FiniteNetwork (G : Set Plane) : Prop :=
  ∃ E : Set Arc, E.Finite ∧ G = ⋃ A ∈ E, A.trace ∧
    E.Pairwise (fun A B => Disjoint A.core B.core)

theorem FiniteNetwork.closed {G : Set Plane} (h : FiniteNetwork G) : IsClosed G := by
  obtain ⟨E,hE,rfl,_⟩ := h
  exact hE.isClosed_biUnion (fun A _ => A.compact.isClosed)

theorem FiniteNetwork.reps {G : Set Plane} (h : FiniteNetwork G) :
    ∃ V : Set Plane, Representatives G V := by
  obtain ⟨E,hE,rfl,_⟩ := h
  refine ⟨(fun A => A.γ A.l) '' E,hE.image _,?_⟩
  intro x hx
  obtain ⟨A,hA,hx⟩ := mem_iUnion₂.mp hx
  exact ⟨A.γ A.l,mem_image_of_mem _ hA,
    (A.pathConnected.joinedIn _ hx _ ⟨_,left_mem_Icc.mpr A.lt.le,rfl⟩).mono
      (subset_iUnion₂ (s := fun A _ => A.trace) A hA)⟩

theorem FiniteNetwork.add {G : Set Plane} (h : FiniteNetwork G)
    {ι : Type*} [Finite ι] (A : ι → Arc) (hdis : ∀ i, Disjoint (A i).core G)
    (hh : Pairwise (fun i j => Disjoint (A i).core (A j).core)) :
    FiniteNetwork (G ∪ ⋃ i, (A i).trace) := by
  obtain ⟨E,hE,rfl,hp⟩ := h
  refine ⟨E ∪ range A, hE.union (finite_range _), ?_, ?_⟩
  · rw [biUnion_union,biUnion_range]
  · intro B hB C hC hne
    rcases hB with hB|⟨i,rfl⟩ <;> rcases hC with hC|⟨j,rfl⟩
    · exact hp hB hC hne
    · exact (hdis j).symm.mono_left (fun x hx => mem_iUnion₂.mpr
        ⟨B,hB,by rw [Arc.trace_eq];exact Or.inl hx⟩)
    · exact (hdis i).mono_right (fun x hx => mem_iUnion₂.mpr
        ⟨C,hC,by rw [Arc.trace_eq];exact Or.inl hx⟩)
    · exact hh (fun he => hne (congrArg A he))

/-- A loop with a chosen initial point, including the case of a disjoint loop. -/
theorem FiniteNetwork.add_loop (D : Dissection a) (sep : ExcursionSeparation D)
    {G : Set Plane} (h : FiniteNetwork G) (hw : frontier (rectangle a) ⊆ G)
    (hs : G ⊆ D.supportSet)
    (γ : ℝ → Plane) (hγ : ContinuousOn γ (Icc 0 1)) (hlip : ∃ K : NNReal, LipschitzOnWith K γ (Icc 0 1))
    (hi : InjOn γ (Ico 0 1)) (he : γ 0 = γ 1) (hsub : γ '' Icc 0 1 ⊆ D.supportSet)
    (hbase : γ 0 ∈ G ∨ Disjoint (γ '' Icc 0 1) G) :
    FiniteNetwork (G ∪ γ '' Icc 0 1) := by
  rcases hbase with h₀ | hd
  · have h₁ : γ 1 ∈ G := he ▸ h₀
    let ι := gaps G γ
    let A : ι → Arc := fun i => {
      γ := γ
      l := i.val.1
      r := i.val.2
      lt := i.property.2.2.1
      cont := hγ.mono (Icc_subset_Icc i.property.1.1.1 i.property.2.1.1.2)
      lip := ⟨hlip.choose,hlip.choose_spec.mono (Icc_subset_Icc i.property.1.1.1 i.property.2.1.1.2)⟩
      inj := hi.mono (Ico_subset_Ico i.property.1.1.1 i.property.2.1.1.2)
      last := by
        intro t ht e
        have h₁' : t ∈ Ico (0:ℝ) 1 := ⟨i.property.1.1.1.trans ht.1.le, ht.2.trans_le i.property.2.1.1.2⟩
        rcases i.property.2.1.1.2.eq_or_lt with hr|hr
        · rw [hr,← he] at e
          exact (i.property.1.1.1.trans_lt ht.1).ne' (hi h₁' (by simp) e)
        · exact ht.2.ne (hi h₁' ⟨i.property.2.1.1.1,hr⟩ e) }
    have hA : ∀ i, (A i).trace ⊆ D.supportSet := fun i =>
      (image_mono (Icc_subset_Icc i.property.1.1.1 i.property.2.1.1.2)).trans hsub
    have ha : ∀ i, (A i).ends ⊆ G := by
      rintro i x (hx|hx)
      · exact hx.symm ▸ i.property.1.2
      · exact hx.symm ▸ i.property.2.1.2
    have hdis : ∀ i, Disjoint (A i).core G := by
      intro i
      rw [disjoint_left]
      rintro _ ⟨t,ht,rfl⟩ hg
      exact disjoint_left.mp i.property.2.2.2 ht
        ⟨⟨i.property.1.1.1.trans ht.1.le,ht.2.le.trans i.property.2.1.1.2⟩,hg⟩
    have hd' : Pairwise (fun i j => Disjoint (A i).core (A j).core) := by
      intro i j hne
      rw [disjoint_left]
      rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,heq⟩
      have e : u = t := hi
        ⟨j.property.1.1.1.trans hu.1.le,hu.2.trans_le j.property.2.1.1.2⟩
        ⟨i.property.1.1.1.trans ht.1.le,ht.2.trans_le i.property.2.1.1.2⟩ heq
      exact disjoint_left.mp (gaps_disjoint i.property j.property (fun he => hne (Subtype.ext he)))
        ht (e ▸ hu)
    obtain ⟨V,hv⟩ := h.reps
    have : Finite ι := arc_finite D sep h.closed hw hs hv A hA ha hdis hd'
    have eq : G ∪ γ '' Icc 0 1 = G ∪ ⋃ i, (A i).trace := by
      apply Subset.antisymm
      · rintro x (hG|⟨t,ht,rfl⟩)
        · exact Or.inl hG
        by_cases hm : γ t ∈ G
        · exact Or.inl hm
        obtain ⟨z,hz,htz⟩ := gap_cover h.closed hγ h₀ h₁ ht hm
        exact Or.inr (mem_iUnion.mpr ⟨⟨z,hz⟩,t,Ioo_subset_Icc_self htz,rfl⟩)
      · exact union_subset subset_union_left ((iUnion_subset fun i => image_mono (Icc_subset_Icc i.property.1.1.1 i.property.2.1.1.2)).trans subset_union_right)
    rw [eq]
    exact h.add A hdis hd'
  · let A : Arc := ⟨γ,0,1,zero_lt_one,hγ,hlip,hi, fun t ht e =>
      ht.1.ne' (hi (Ioo_subset_Ico_self ht) (by simp) (e.trans he.symm))⟩
    have hdis : Disjoint A.core G := hd.mono_left (image_mono Ioo_subset_Icc_self)
    have H := h.add (fun _ : Unit => A) (fun _ => hdis) (fun i j hne => False.elim (hne (Subsingleton.elim i j)))
    rw [iUnion_const] at H
    exact H

/-- A graph with vertices including all meeting points of distinct edges. -/
def EmbeddedGraph (G : Set Plane) : Prop :=
  ∃ E : Set Arc, E.Finite ∧ G = ⋃ A ∈ E, A.trace ∧
    E.Pairwise (fun A B => Disjoint A.core B.trace)

def Arc.marks (A : Arc) (V : Set Plane) := Icc A.l A.r ∩ A.γ ⁻¹' V

theorem Arc.marks_finite (A : Arc) {V : Set Plane} (hv : V.Finite) : (A.marks V).Finite := by
  have hf : (A.marks V ∩ Ico A.l A.r).Finite := by
    apply Finite.of_finite_image (f := A.γ) _ (A.inj.mono inter_subset_right)
    exact hv.subset (by rintro _ ⟨_,⟨⟨_,h⟩,_⟩,rfl⟩; exact h)
  apply (hf.union (finite_singleton A.r)).subset
  intro t ht
  rcases ht.1.2.eq_or_lt with h|h
  · exact Or.inr h
  · exact Or.inl ⟨ht,ht.1.1,h⟩

/-- The subintervals between consecutive marked parameters. -/
def Arc.subdivision (A : Arc) (V : Set Plane) : Set Arc :=
  {B | ∃ u ∈ A.marks V, ∃ v ∈ A.marks V, B.γ = A.γ ∧ B.l = u ∧ B.r = v ∧
    Disjoint (Ioo u v) (A.marks V)}

theorem Arc.subdivision_finite (A : Arc) {V : Set Plane} (hv : V.Finite) :
    (A.subdivision V).Finite := by
  apply Finite.of_finite_image (f := fun B => (B.l,B.r))
  · apply ((A.marks_finite hv).prod (A.marks_finite hv)).subset
    rintro _ ⟨B,⟨u,hu,v,hv',_,e₁,e₂,_⟩,rfl⟩
    simpa [e₁,e₂] using (And.intro hu hv')
  · intro B hB C hC he
    obtain ⟨u,_,v,_,hb,_⟩ := hB
    obtain ⟨u',_,v',_,hc,_⟩ := hC
    cases B
    cases C
    simp only [Prod.mk.injEq] at he
    simp_all

theorem Arc.subdivision_cover (A : Arc) {V : Set Plane} (hv : V.Finite)
    (h : A.ends ⊆ V) {t : ℝ} (ht : t ∈ Icc A.l A.r) :
    ∃ B ∈ A.subdivision V, A.γ t ∈ B.trace := by
  have hm := A.marks_finite hv
  have hl : A.l ∈ A.marks V := ⟨left_mem_Icc.mpr A.lt.le,h (Or.inl rfl)⟩
  have hr : A.r ∈ A.marks V := ⟨right_mem_Icc.mpr A.lt.le,h (Or.inr rfl)⟩
  have hL := (hm.inter_of_left (t := Iic t)).isCompact.isGreatest_sSup ⟨A.l,hl,ht.1⟩
  have hR := (hm.inter_of_left (t := Ici t)).isCompact.isLeast_sInf ⟨A.r,hr,ht.2⟩
  have hh : ∃ u ∈ A.marks V, ∃ v ∈ A.marks V, u < v ∧ t ∈ Icc u v ∧
      Disjoint (Ioo u v) (A.marks V) := by
    by_cases h₀ : t ∈ A.marks V
    · by_cases h₁ : t < A.r
      · have h' := (hm.inter_of_left (t := Ioi t)).isCompact.isLeast_sInf ⟨A.r,hr,h₁⟩
        refine ⟨t,h₀,_,h'.1.1,h'.1.2,⟨le_rfl,h'.1.2.le⟩,disjoint_left.mpr ?_⟩
        intro x hx he
        exact hx.2.not_ge (h'.2 ⟨he,hx.1⟩)
      · have h₁' : A.l < t := A.lt.trans_le (le_of_not_gt h₁)
        have h' := (hm.inter_of_left (t := Iio t)).isCompact.isGreatest_sSup ⟨A.l,hl,h₁'⟩
        refine ⟨_,h'.1.1,t,h₀,h'.1.2,⟨h'.1.2.le,le_rfl⟩,disjoint_left.mpr ?_⟩
        intro x hx he
        exact hx.1.not_ge (h'.2 ⟨he,hx.2⟩)
    · have hl' := lt_of_le_of_ne (show sSup (A.marks V ∩ Iic t) ≤ t from hL.1.2) (fun e => h₀ (e ▸ hL.1.1))
      have hr' := lt_of_le_of_ne (show t ≤ sInf (A.marks V ∩ Ici t) from hR.1.2) (fun e => h₀ (e.symm ▸ hR.1.1))
      refine ⟨_,hL.1.1,_,hR.1.1,hl'.trans hr',⟨hl'.le,hr'.le⟩,disjoint_left.mpr ?_⟩
      intro x hx he
      rcases le_total x t with h|h
      · exact hx.1.not_ge (hL.2 ⟨he,h⟩)
      · exact hx.2.not_ge (hR.2 ⟨he,h⟩)
  obtain ⟨u,hu,v,hv',h₁,h₂,h₃⟩ := hh
  let B : Arc := ⟨A.γ,u,v,h₁,A.cont.mono (Icc_subset_Icc hu.1.1 hv'.1.2),
    ⟨A.lip.choose,A.lip.choose_spec.mono (Icc_subset_Icc hu.1.1 hv'.1.2)⟩,
    A.inj.mono (Ico_subset_Ico hu.1.1 hv'.1.2), by
      intro t ht he
      rcases hv'.1.2.eq_or_lt with hv''|hv''
      · rw [hv''] at he
        exact A.last t ⟨hu.1.1.trans_lt ht.1,ht.2.trans_le hv'.1.2⟩ he
      · exact ht.2.ne (A.inj ⟨hu.1.1.trans ht.1.le,ht.2.trans_le hv'.1.2⟩ ⟨hv'.1.1,hv''⟩ he)⟩
  exact ⟨B,⟨u,hu,v,hv',rfl,rfl,rfl,h₃⟩,t,h₂,rfl⟩

theorem Arc.subdivision_properties {A B : Arc} {V : Set Plane} (h : B ∈ A.subdivision V) :
    B.trace ⊆ A.trace ∧ B.core ⊆ A.core ∧ B.ends ⊆ V ∧ Disjoint B.core V := by
  obtain ⟨u,hu,v,hv,he,e₁,e₂,hd⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · unfold trace
    rw [he,e₁,e₂]
    exact image_mono (Icc_subset_Icc hu.1.1 hv.1.2)
  · unfold core
    rw [he,e₁,e₂]
    exact image_mono (Ioo_subset_Ioo hu.1.1 hv.1.2)
  · unfold ends
    rw [he,e₁,e₂]
    exact insert_subset hu.2 (singleton_subset_iff.mpr hv.2)
  · unfold core
    rw [he,e₁,e₂]
    rw [disjoint_left]
    rintro _ ⟨t,ht,rfl⟩ hm
    exact disjoint_left.mp hd ht ⟨⟨hu.1.1.trans ht.1.le,ht.2.le.trans hv.1.2⟩,hm⟩

theorem Arc.subdivision_pair {A B C : Arc} {V : Set Plane}
    (hB : B ∈ A.subdivision V) (hC : C ∈ A.subdivision V) (hne : B ≠ C) :
    Disjoint B.core C.core := by
  obtain ⟨u,hu,v,hv,he,e₁,e₂,hd⟩ := hB
  obtain ⟨p,hp,q,hq,he',e₁',e₂',hd'⟩ := hC
  unfold core
  rw [he,e₁,e₂,he',e₁',e₂',disjoint_left]
  rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,eq⟩
  have et : s = t := A.inj ⟨hp.1.1.trans hs.1.le,hs.2.trans_le hq.1.2⟩
    ⟨hu.1.1.trans ht.1.le,ht.2.trans_le hv.1.2⟩ eq
  subst s
  have hl : u = p := by
    rcases lt_trichotomy u p with h|h|h
    · exact False.elim (disjoint_left.mp hd ⟨h,hs.1.trans ht.2⟩ hp)
    · exact h
    · exact False.elim (disjoint_left.mp hd' ⟨h,ht.1.trans hs.2⟩ hu)
  have hr : v = q := by
    rcases lt_trichotomy v q with h|h|h
    · exact False.elim (disjoint_left.mp hd' ⟨hs.1.trans ht.2,h⟩ hv)
    · exact h
    · exact False.elim (disjoint_left.mp hd ⟨ht.1.trans hs.2,h⟩ hq)
  exact hne (by cases B; cases C; simp_all)

/-- Subdivide at a finite set containing every endpoint of the network. -/
theorem subdivide {E : Set Arc} (hE : E.Finite)
    (hpair : E.Pairwise (fun A B => Disjoint A.core B.core))
    {V : Set Plane} (hv : V.Finite) (hends : ∀ A ∈ E, A.ends ⊆ V) :
    let F := ⋃ A ∈ E, A.subdivision V
    F.Finite ∧ (⋃ A ∈ E, A.trace) = ⋃ A ∈ F, A.trace ∧
      F.Pairwise (fun A B => Disjoint A.core B.trace) := by
  let F := ⋃ A ∈ E, A.subdivision V
  have hf : F.Finite := hE.biUnion (fun A _ => A.subdivision_finite hv)
  refine ⟨hf,?_,?_⟩
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨A,hA,t,ht,rfl⟩ := mem_iUnion₂.mp hx
      obtain ⟨B,hB,hx⟩ := A.subdivision_cover hv (hends A hA) ht
      exact mem_iUnion₂.mpr ⟨B,mem_iUnion₂.mpr ⟨A,hA,hB⟩,hx⟩
    · intro x hx
      obtain ⟨B,hB,hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨A,hA,hB⟩ := mem_iUnion₂.mp hB
      exact mem_iUnion₂.mpr ⟨A,hA,(Arc.subdivision_properties hB).1 hx⟩
  · intro B hB C hC hne
    obtain ⟨A,hA,hB⟩ := mem_iUnion₂.mp hB
    obtain ⟨A',hA',hC⟩ := mem_iUnion₂.mp hC
    rw [C.trace_eq,disjoint_union_right]
    refine ⟨?_, (Arc.subdivision_properties hB).2.2.2.mono_right (Arc.subdivision_properties hC).2.2.1⟩
    by_cases he : A = A'
    · subst A'
      exact Arc.subdivision_pair hB hC hne
    · exact (hpair hA hA' he).mono (Arc.subdivision_properties hB).2.1
        (Arc.subdivision_properties hC).2.1

theorem FiniteNetwork.embedded {G : Set Plane} (h : FiniteNetwork G) : EmbeddedGraph G := by
  obtain ⟨E,hE,rfl,hpair⟩ := h
  let V := ⋃ A ∈ E, A.ends
  have hv : V.Finite := hE.biUnion (fun A _ => (finite_singleton _).insert _)
  exact ⟨_,subdivide hE hpair hv (fun A hA _ hz => mem_iUnion₂.mpr ⟨A,hA,hz⟩)⟩

noncomputable def rotate (γ : ℝ → Plane) (b t : ℝ) := if t+b ≤ 1 then γ (t+b) else γ (t+b-1)

theorem rotate_lip {γ : ℝ → Plane} {K : NNReal}
    (hγ : LipschitzOnWith K γ (Icc 0 1)) (he : γ 0 = γ 1)
    {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    LipschitzOnWith K (rotate γ b) (Icc 0 1) := by
  have h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
      dist (rotate γ b x) (rotate γ b y) ≤ K * (y-x) := by
    intro x hx y hy hxy
    unfold rotate
    split_ifs with h₁ h₂ h₂
    · apply (hγ.dist_le_mul (x+b) ⟨by linarith [hx.1,hb.1],h₁⟩ (y+b) ⟨by linarith [hy.1,hb.1],h₂⟩).trans
      rw [Real.dist_eq,show x+b-(y+b)=x-y by ring,abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub]
    · have hl := hγ.dist_le_mul (x+b) (show x+b ∈ Icc 0 1 from ⟨by linarith [hx.1,hb.1],h₁⟩) 1 (by simp : (1:ℝ) ∈ Icc 0 1)
      have hr := hγ.dist_le_mul 0 (by simp : (0:ℝ) ∈ Icc 0 1) (y+b-1)
        (show y+b-1 ∈ Icc 0 1 from ⟨by linarith,by linarith [hy.2,hb.2]⟩)
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h₁)] at hl
      rw [he,Real.dist_eq,abs_of_nonpos (by linarith : 0-(y+b-1) ≤ 0)] at hr
      linarith [dist_triangle (γ (x+b)) (γ 1) (γ (y+b-1))]
    · exact (h₁ (by linarith)).elim
    · apply (hγ.dist_le_mul (x+b-1) (show x+b-1 ∈ Icc 0 1 from ⟨by linarith,by linarith [hx.2,hb.2]⟩) (y+b-1)
        (show y+b-1 ∈ Icc 0 1 from ⟨by linarith,by linarith [hy.2,hb.2]⟩)).trans
      rw [Real.dist_eq,show x+b-1-(y+b-1)=x-y by ring,abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total x y with hxy|hxy
  · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub]
    exact h x hx y hy hxy
  · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy),dist_comm]
    exact h y hy x hx hxy

theorem rotate_preserves (γ : ℝ → Plane) (hi : InjOn γ (Ico 0 1)) (he : γ 0 = γ 1)
    {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    InjOn (rotate γ b) (Ico 0 1) ∧ rotate γ b 0 = γ b ∧ rotate γ b 0 = rotate γ b 1 ∧
    rotate γ b '' Icc 0 1 = γ '' Icc 0 1 := by
  have h₀ : rotate γ b 0 = γ b := by simp [rotate,hb.2]
  have h₁ : rotate γ b 1 = γ b := by
    unfold rotate
    split
    · rw [show b = 0 by linarith [hb.1],add_zero,he]
    · rw [show 1+b-1=b by ring]
  refine ⟨?_,h₀,h₀.trans h₁.symm,?_⟩
  · have h (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ∃ x ∈ Ico (0:ℝ) 1,
        (x=t+b ∨ x=t+b-1) ∧ rotate γ b t = γ x := by
      unfold rotate
      split
      · rcases (show t+b ≤ 1 by assumption).eq_or_lt with h|h
        · exact ⟨0,by simp,Or.inr (by linarith),by rw [h,he]⟩
        · exact ⟨_,⟨by linarith [ht.1,hb.1],h⟩,Or.inl rfl,rfl⟩
      · exact ⟨_,⟨by linarith,by linarith [ht.2,hb.2]⟩,Or.inr rfl,rfl⟩
    intro t ht u hu htu
    obtain ⟨x,hx,hx',ex⟩ := h t ht
    obtain ⟨y,hy,hy',ey⟩ := h u hu
    have eq := hi hx hy (ex.symm.trans (htu.trans ey))
    rcases hx' with h'|h' <;> rcases hy' with h''|h'' <;>
      linarith [ht.1,ht.2,hu.1,hu.2]
  · apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      unfold rotate
      split
      · exact ⟨_,⟨by linarith [ht.1,hb.1],by assumption⟩,rfl⟩
      · exact ⟨_,⟨by linarith,by linarith [ht.2,hb.2]⟩,rfl⟩
    · rintro _ ⟨t,ht,rfl⟩
      rcases le_total b t with h|h
      · exact ⟨t-b,⟨by linarith,by linarith [ht.2,hb.1]⟩,by
          rw [rotate,show t-b+b = t by ring,ite_eq_left ht.2]⟩
      · refine ⟨t+1-b,⟨by linarith [ht.1,hb.2],by linarith⟩,?_⟩
        rw [rotate,show t+1-b+b = t+1 by ring]
        split
        · rw [show t = 0 by linarith [ht.1],zero_add,he]
        · rw [add_sub_cancel_right]

theorem FiniteNetwork.add_any_loop (D : Dissection a) (sep : ExcursionSeparation D)
    {G : Set Plane} (h : FiniteNetwork G) (hw : frontier (rectangle a) ⊆ G)
    (hs : G ⊆ D.supportSet)
    (γ : ℝ → Plane) (hlip : ∃ K : NNReal, LipschitzOnWith K γ (Icc 0 1))
    (hi : InjOn γ (Ico 0 1)) (he : γ 0 = γ 1) (hsub : γ '' Icc 0 1 ⊆ D.supportSet) :
    FiniteNetwork (G ∪ γ '' Icc 0 1) := by
  by_cases hd : Disjoint (γ '' Icc 0 1) G
  · exact h.add_loop D sep hw hs γ hlip.choose_spec.continuousOn hlip hi he hsub (Or.inr hd)
  obtain ⟨_,⟨b,hb,rfl⟩,hb'⟩ := not_disjoint_iff.mp hd
  obtain ⟨hinj,h₀,h₁,hI⟩ := rotate_preserves γ hi he hb
  have hrot := rotate_lip hlip.choose_spec he hb
  rw [← hI]
  exact h.add_loop D sep hw hs _ hrot.continuousOn ⟨_,hrot⟩ hinj h₁
    (hI.symm ▸ hsub) (Or.inl (h₀.symm ▸ hb'))


private def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

private theorem point_dist (x y u v : ℝ) :
    dist (point x y) (point u v) = Real.sqrt ((x-u)^2 + (y-v)^2) := by
  rw [dist_eq_norm,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp [point, Real.norm_eq_abs]

theorem frontier_coords (a : ℝ) (p : Plane) :
    p ∈ frontier (rectangle a) ↔ p ∈ rectangle a ∧
      (p 0 = 0 ∨ p 0 = a ∨ p 1 = 0 ∨ p 1 = 1) := by
  have x : Continuous (fun p : Plane => p 0) := by fun_prop
  have y : Continuous (fun p : Plane => p 1) := by fun_prop
  have hc : IsClosed (rectangle a) :=
    (isClosed_le continuous_const x).inter ((isClosed_le x continuous_const).inter
      ((isClosed_le continuous_const y).inter (isClosed_le y continuous_const)))
  have hi : p ∈ interior (rectangle a) ↔ 0 < p 0 ∧ p 0 < a ∧ 0 < p 1 ∧ p 1 < 1 := by
    constructor
    · intro h
      obtain ⟨e,he,h⟩ := Metric.isOpen_iff.mp isOpen_interior p h
      have hp : p = point (p 0) (p 1) := by ext i; fin_cases i <;> rfl
      have hx (t : ℝ) (ht : |t| < e) : point (p 0+t) (p 1) ∈ rectangle a := by
        apply interior_subset (h _)
        rw [Metric.mem_ball,hp,point_dist]
        simpa [point,Real.sqrt_sq_eq_abs] using ht
      have hy (t : ℝ) (ht : |t| < e) : point (p 0) (p 1+t) ∈ rectangle a := by
        apply interior_subset (h _)
        rw [Metric.mem_ball,hp,point_dist]
        simpa [point,Real.sqrt_sq_eq_abs] using ht
      have hl : |-(e/2)| < e := by rw [abs_neg,abs_of_pos (by linarith)]; linarith
      have hr : |e/2| < e := by rw [abs_of_pos (by linarith)]; linarith
      refine ⟨?_,?_,?_,?_⟩
      · linarith [show 0 ≤ p 0 + -(e/2) from (hx _ hl).1]
      · linarith [show p 0 + e/2 ≤ a from (hx _ hr).2.1]
      · linarith [show 0 ≤ p 1 + -(e/2) from (hy _ hl).2.2.1]
      · linarith [show p 1 + e/2 ≤ 1 from (hy _ hr).2.2.2]
    · intro hp
      refine interior_maximal (t := {q : Plane | 0 < q 0 ∧ q 0 < a ∧ 0 < q 1 ∧ q 1 < 1}) ?_ ?_ hp
      · exact fun q hq => ⟨hq.1.le,hq.2.1.le,hq.2.2.1.le,hq.2.2.2.le⟩
      · exact (isOpen_lt (continuous_const (y := (0:ℝ))) x).inter
          ((isOpen_lt x (continuous_const (y := a))).inter
            ((isOpen_lt (continuous_const (y := (0:ℝ))) y).inter
             (isOpen_lt y (continuous_const (y := (1:ℝ))))))
  rw [frontier,hc.closure_eq,mem_sdiff,hi]
  unfold rectangle
  simp only [mem_ofPred_eq]
  grind

private noncomputable def horizontal {a : ℝ} (ha : 1 ≤ a) (y : ℝ) : Arc :=
  let f := fun t => point t y
  have h : LipschitzOnWith 1 f (Icc 0 a) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u _ v _
    simp [f,point_dist,Real.dist_eq,Real.sqrt_sq_eq_abs]
  ⟨f,0,a,by linarith,h.continuousOn,⟨1,h⟩,
    fun _ _ _ _ e => congrArg (fun p : Plane => p 0) e,
    fun _ ht e => ht.2.ne (congrArg (fun p : Plane => p 0) e)⟩

private noncomputable def vertical (x : ℝ) : Arc :=
  let f := fun t => point x t
  have h : LipschitzOnWith 1 f (Icc 0 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u _ v _
    simp [f,point_dist,Real.dist_eq,Real.sqrt_sq_eq_abs]
  ⟨f,0,1,zero_lt_one,h.continuousOn,⟨1,h⟩,
    fun _ _ _ _ e => congrArg (fun p : Plane => p 1) e,
    fun _ ht e => ht.2.ne (congrArg (fun p : Plane => p 1) e)⟩

theorem walls_network (ha : 1 ≤ a) : FiniteNetwork (frontier (rectangle a)) := by
  let E : Set Arc := {horizontal ha 0, horizontal ha 1, vertical 0, vertical a}
  refine ⟨E, (((finite_singleton _).insert _).insert _).insert _,?_,?_⟩
  · ext p
    rw [frontier_coords,mem_iUnion₂]
    constructor
    · rintro ⟨hp,h⟩
      have ep : point (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
      rcases h with h|h|h|h
      · exact ⟨vertical 0,by simp [E],p 1,hp.2.2,by rw [← h];exact ep⟩
      · exact ⟨vertical a,by simp [E],p 1,hp.2.2,by rw [← h];exact ep⟩
      · exact ⟨horizontal ha 0,by simp [E],p 0,⟨hp.1,hp.2.1⟩,by rw [← h];exact ep⟩
      · exact ⟨horizontal ha 1,by simp [E],p 0,⟨hp.1,hp.2.1⟩,by rw [← h];exact ep⟩
    · rintro ⟨A,hA,t,ht,rfl⟩
      rcases hA with rfl|rfl|rfl|rfl <;>
        simp [horizontal,vertical,point,rectangle] at ht ⊢ <;> grind
  · intro A hA B hB hne
    rw [disjoint_left]
    rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
    have ex := congrArg (fun p : Plane => p 0) he
    have ey := congrArg (fun p : Plane => p 1) he
    rcases hA with rfl|rfl|rfl|rfl <;> rcases hB with rfl|rfl|rfl|rfl <;>
      simp [horizontal,vertical,point] at ht hu ex ey hne <;> grind

/-- Adjoin a finite family of simple closed curves to the four walls,
then subdivide at all intersections of the resulting arcs. -/
theorem graph_of_loops (D : Dissection a) (sep : ExcursionSeparation D)
    {ι : Type*} [Finite ι] (γ : ι → ℝ → Plane)
    (hlip : ∀ i, ∃ K : NNReal, LipschitzOnWith K (γ i) (Icc 0 1))
    (hi : ∀ i, InjOn (γ i) (Ico 0 1)) (he : ∀ i, γ i 0 = γ i 1)
    (hsub : ∀ i, γ i '' Icc 0 1 ⊆ D.supportSet) :
    EmbeddedGraph (frontier (rectangle a) ∪ ⋃ i, γ i '' Icc 0 1) := by
  classical
  let _ := Fintype.ofFinite ι
  have h (s : Finset ι) : FiniteNetwork (frontier (rectangle a) ∪ ⋃ i ∈ s, γ i '' Icc 0 1) := by
    induction s using Finset.induction_on with
    | empty => simpa using walls_network D.width
    | @insert i s _ ih =>
      rw [Finset.set_biUnion_insert, union_comm (γ i '' Icc 0 1), ← union_assoc]
      exact ih.add_any_loop D sep subset_union_left
        (union_subset subset_union_right (iUnion₂_subset fun j _ => hsub j))
        (γ i) (hlip i) (hi i) (he i) (hsub i)
  simpa using (h Finset.univ).embedded

end Excursions
end Ritangle2020
