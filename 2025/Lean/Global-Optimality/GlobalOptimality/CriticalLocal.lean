import GlobalOptimality.CriticalTransport
import GlobalOptimality.CriticalTally

/-! # Incidence accounting inside one finite middle window -/

namespace GlobalOptimality.Critical
open Finset FinalDensity
open scoped Classical

noncomputable section

variable {ι : Type*}

def hits (s : Finset ι) (f : ι → Finset Site) (z : Site) :=
  s.filter fun i => z ∈ f i

theorem incidence (s : Finset ι) (f : ι → Finset Site) (g : Finset Site)
    (h : ∀ i ∈ s, f i ⊆ g) :
    ∑ i ∈ s, (f i).card = ∑ z ∈ g, (hits s f z).card := by
  have he : ∀ i ∈ s, g.filter (fun z => z ∈ f i) = f i := by
    intro i hi
    ext z
    simp only [mem_filter]
    exact ⟨And.right, fun hz => ⟨h i hi hz,hz⟩⟩
  calc
    _ = ∑ i ∈ s, ∑ z ∈ g, if z ∈ f i then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [sum_boole, he i hi]
      simp
    _ = ∑ z ∈ g, ∑ i ∈ s, if z ∈ f i then 1 else 0 := sum_comm
    _ = _ := by simp [hits,sum_boole]

theorem hit_mem (s : Finset ι) (f : ι → Finset Site) (z : Site) (i : ι) :
    i ∈ hits s f z ↔ i ∈ s ∧ z ∈ f i := mem_filter

variable [DecidableEq ι]

def shared (s : Finset ι) (f : ι → Finset Site) (i : ι) :=
  ∑ j ∈ s.erase i, (f i ∩ f j).card

theorem overlap_credit (s : Finset ι) (f : ι → Finset Site)
    (h : ∀ z, (hits s f z).card ≤ 2) :
    2*(s.biUnion f).card + ∑ i ∈ s, shared s f i ≤
      2*(∑ i ∈ s, (f i).card) := by
  let g := s.biUnion f
  let t := fun i : ι => fun z : Site =>
    if z ∈ f i then (hits s f z).card - 1 else 0
  have he (i : ι) (hi : i ∈ s) : shared s f i = ∑ z ∈ g, t i z := by
    unfold shared
    rw [incidence (s.erase i) (fun j => f i ∩ f j) g (by
      intro j hj z hz
      exact mem_biUnion.mpr ⟨i,hi,(mem_inter.mp hz).1⟩)]
    apply sum_congr rfl
    intro z hz
    unfold t
    by_cases hz' : z ∈ f i
    · rw [ite_eq_left hz']
      have h1 : hits (s.erase i) (fun j => f i ∩ f j) z = (hits s f z).erase i := by
        ext j
        simp [hits,hz',and_assoc]
      rw [h1,card_erase_of_mem ((hit_mem _ _ _ _).mpr ⟨hi,hz'⟩)]
    · rw [ite_eq_right hz']
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun j hj =>
        hz' (mem_inter.mp (mem_filter.mp hj).2).1
  have hs : ∑ i ∈ s, shared s f i = ∑ z ∈ g, ∑ i ∈ s, t i z := by
    rw [sum_congr rfl he, sum_comm]
  rw [hs,incidence s f g (fun i hi z hz => mem_biUnion.mpr ⟨i,hi,hz⟩),mul_sum,
    ← show ∑ _ ∈ g, 2 = 2*(s.biUnion f).card by simp [g,mul_comm],← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  have ht : ∑ i ∈ s, t i z = (hits s f z).card * ((hits s f z).card - 1) := by
    unfold t
    rw [← sum_filter,sum_const,smul_eq_mul]
    rfl
  have hh := h z
  have h0 : 0 < (hits s f z).card := by
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hz⟩⟩
  rw [ht]
  by_cases h1 : (hits s f z).card = 1
  · simp [h1]
  · rw [show (hits s f z).card = 2 by omega]
    decide


/-- The only middle sites outside the rounded grants belong to
unrounded discs. -/
theorem free_union {p r : Finset ι} (a g : ι → Finset Site)
    (_hsub : r ⊆ p) (hcover : ∀ i ∈ r, a i ⊆ g i) :
    (p.biUnion a) \ (r.biUnion g) ⊆
      (p \ r).biUnion (fun i => a i \ r.biUnion g) := by
  intro z hz
  obtain ⟨h,h'⟩ := mem_sdiff.mp hz
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp h
  have hn : i ∉ r := fun he => h' (mem_biUnion.mpr ⟨i,he,hcover i he hz⟩)
  exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,hn⟩,mem_sdiff.mpr ⟨hz,h'⟩⟩

/-- Count a site only once even if two discs are tangent there. -/
theorem local_union_payment {p r : Finset ι} (a g t : ι → Finset Site)
    (hsub : r ⊆ p)
    (hcover : ∀ i ∈ r, a i ⊆ g i)
    (htriple : ∀ z, (hits r g z).card ≤ 2)
    (hround : ∀ i ∈ r, 2*(g i).card ≤ 60 + shared r g i + (t i \ r.biUnion g).card)
    (hunround : ∀ i ∈ p \ r, 2*(a i \ r.biUnion g).card +
      ∑ j ∈ r, ((a i \ r.biUnion g) ∩ t j).card ≤ 69) :
    2*(p.biUnion a).card ≤ 60*p.card + 9*(p \ r).card +
      ∑ i ∈ r, (t i \ (r.biUnion g ∪ p.biUnion a)).card := by
  let E := p.biUnion a
  let G := r.biUnion g
  let f := fun i => a i \ G
  let u := fun i => t i \ (G ∪ E)
  have hf : E \ G ⊆ (p \ r).biUnion f := free_union a g hsub hcover
  have h₁ : E.card ≤ G.card + ∑ i ∈ p \ r, (f i).card := by
    have ht := (card_le_card hf).trans card_biUnion_le
    have he' : E ⊆ G ∪ E \ G := by intro z hz; by_cases h : z ∈ G <;> simp [h,hz]
    have h₀ := (card_le_card he').trans (card_union_le _ _)
    omega
  have h₂ : 2*G.card ≤ 60*r.card + ∑ i ∈ r, (t i \ G).card := by
    have h₀ := overlap_credit r g htriple
    have h₁' := sum_le_sum hround
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at h₁'
    change 2*G.card + _ ≤ _ at h₀
    change _ ≤ _ + ∑ i ∈ r, (t i \ G).card at h₁'
    omega
  have h₃ : ∑ i ∈ r, (t i \ G).card ≤
      ∑ i ∈ r, (u i).card + ∑ j ∈ p \ r, ∑ i ∈ r, (f j ∩ t i).card := by
    rw [sum_comm (s := p \ r), ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h : t i \ G ⊆ u i ∪ (p \ r).biUnion (fun j => f j ∩ t i) := by
      intro z hz
      obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
      by_cases hz' : z ∈ E
      · obtain ⟨j,hj,hzj⟩ := mem_biUnion.mp (hf (mem_sdiff.mpr ⟨hz',hn⟩))
        exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hzj,hz⟩⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,by simp [hn,hz']⟩)
    exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have h₄ : 2*(∑ i ∈ p \ r, (f i).card) + ∑ j ∈ p \ r, ∑ i ∈ r, (f j ∩ t i).card ≤
      (p \ r).card * 69 := by
    rw [mul_sum,← sum_add_distrib,← smul_eq_mul,← sum_const]
    exact sum_le_sum hunround
  have h₅ := card_sdiff_of_subset hsub
  have h₆ := card_le_card hsub
  change 2*E.card ≤ _ + ∑ i ∈ r, (u i).card
  omega

theorem local_payment {p r : Finset ι} (a g t : ι → Finset Site)
    (hsub : r ⊆ p)
    (ha : ∀ i ∈ p, ∀ j ∈ p, i ≠ j → Disjoint (a i) (a j))
    (hcover : ∀ i ∈ r, a i ⊆ g i)
    (htriple : ∀ z, (hits r g z).card ≤ 2)
    (hround : ∀ i ∈ r, 2*(g i).card ≤ 60 + shared r g i + (t i \ r.biUnion g).card)
    (hunround : ∀ i ∈ p \ r, 2*(a i \ r.biUnion g).card +
      ∑ j ∈ r, ((a i \ r.biUnion g) ∩ t j).card ≤ 69) :
    2*(∑ i ∈ p, (a i).card) ≤ 60*p.card + 9*(p \ r).card +
      ∑ i ∈ r, (t i \ (r.biUnion g ∪ p.biUnion a)).card := by
  rw [← card_biUnion ha]
  exact local_union_payment a g t hsub hcover htriple hround hunround

end
end GlobalOptimality.Critical
