import GlobalOptimality.FaceLedger
import GlobalOptimality.RepairMarks

/-! # Finite marks covering every possible repair credit

All addresses within reach of an open face get one slot. The sites
are selected afresh on each translate since the real periods need not
preserve the square lattice. -/
namespace GlobalOptimality.Cells.Marking
open FinalDensity Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {G : Grants A C.classes.r}

def valid (C : Candidate A) (d : DiscAddress A) :=
  d.size = C.classes.s ∨ d.size = C.classes.r

def reach (C : Candidate A) {X : Finset ℂ}
    (P : SupportedPacking A (C.relevant ⊕ X)) :=
  1.02*C.classes.r + (2*P.radius_bounded.choose + 2*P.b)

def slots (C : Candidate A) {X : Finset ℂ}
    (P : SupportedPacking A (C.relevant ⊕ X)) :=
  (univ : Finset P.Face).biUnion fun f =>
    ({f} : Finset P.Face).product
      ((A.finite_positions_in_closedBall (P.positionAt (f,0) 0) (reach C P)).toFinset.filter
        (valid C))

abbrev Index (C : Candidate A) {X : Finset ℂ}
    (P : SupportedPacking A (C.relevant ⊕ X)) := ↥(slots C P)

def target (C : Candidate A) (G : Grants A C.classes.r) (d : DiscAddress A) :=
  if d.size = C.classes.s then assigned d else G.reserved d \ assigned d

def source (j : Index C P) (z : Period) := j.val.2.translate z

theorem at_source (j : Index C P) (z : Period) :
    source j z = ⟨j.val.2.index,(z+(j.val.2.i,j.val.2.j)).1,(z+(j.val.2.i,j.val.2.j)).2⟩ := by
  simp only [source,DiscAddress.translate,Prod.fst_add,Prod.snd_add,add_comm]

theorem eligible (j : Index C P) : valid C j.val.2 := by
  obtain ⟨_,_,h⟩ := mem_biUnion.mp j.property
  exact (mem_filter.mp (mem_product.mp h).2).2

def scheme (C : Candidate A) {X : Finset ℂ}
    (P : SupportedPacking A (C.relevant ⊕ X)) (G : Grants A C.classes.r) :
    Repairs.Marks C P G (Index C P) where
  face j := j.val.1
  index j := j.val.2.index
  offset j := (j.val.2.i,j.val.2.j)
  sites j z := (target C G (source j z)).filter (fun y => grid y.1 y.2 ∈ P.region (j.val.1,z))
  allowed j := eligible j
  unique := by
    rintro ⟨⟨f,⟨i,u,v⟩⟩,h⟩ ⟨⟨g,⟨l,x,y⟩⟩,k⟩ hf hi hz
    simp only [Prod.mk.injEq] at hz
    obtain ⟨rfl,rfl⟩ := hz
    change f = g at hf
    change i = l at hi
    subst g l
    rfl
  inside := fun _ _ _ hy => (mem_filter.mp hy).2
  small := by
    intro j z h y hy
    have hm := (mem_filter.mp hy).1
    rw [at_source,target,ite_eq_left (by exact h)] at hm
    exact hm
  middle := by
    intro j z h y hy
    have hm := (mem_filter.mp hy).1
    rw [at_source,target,ite_eq_right (by exact h.trans_ne C.classes.hsr.ne.symm)] at hm
    exact hm

theorem represented {f : P.Face} {z : Period} {y : Site} {d : DiscAddress A}
    (hi : grid y.1 y.2 ∈ P.region (f,z)) (hd : valid C d) (hy : y ∈ target C G d) :
    ∃ j : Index C P, j.val.1 = f ∧ source j z = d ∧ y ∈ (scheme C P G).sites j z := by
  have hn : dist d.position (grid y.1 y.2) ≤ 1.02*C.classes.r := by
    unfold target at hy
    split at hy
    · next h =>
      rw [dist_comm]
      apply (assigned_mem.mp hy).2.trans
      linarith only [h,C.classes.hsr,C.classes.hs']
    exact G.outer d y (mem_filter.mp (mem_sdiff.mp hy).1).1
  have hb : dist (grid y.1 y.2) (P.positionAt (f,z) 0) ≤ 2*P.radius_bounded.choose+2*P.b :=
    Metric.mem_closedBall.mp (P.bounded_region (f,z) P.radius_bounded.choose_spec.2
      (P.region_subset _ hi))
  have h : (f,d.translate (-z)) ∈ slots C P := by
    refine mem_biUnion.mpr ⟨f,mem_univ _,mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨?_,hd⟩⟩⟩
    rw [Set.Finite.mem_toFinset,Set.mem_ofPred,Metric.mem_closedBall]
    have hx := (dist_triangle d.position (grid y.1 y.2) _).trans (add_le_add hn hb)
    simp only [SupportedPacking.positionAt,SupportedPacking.vertexAt,P.position_shift] at hx
    simp only [SupportedPacking.positionAt,SupportedPacking.vertexAt,P.position_shift,map_zero,zero_add]
    rw [← dist_add_left (A.periodTranslation z),← DiscAddress.translate_position,
      DiscAddress.translate_cancel]
    exact hx
  let j : Index C P := ⟨(f,d.translate (-z)),h⟩
  have he : source j z = d := d.translate_cancel z
  exact ⟨j,rfl,he,mem_filter.mpr ⟨he.symm ▸ hy,hi⟩⟩

end
end GlobalOptimality.Cells.Marking
