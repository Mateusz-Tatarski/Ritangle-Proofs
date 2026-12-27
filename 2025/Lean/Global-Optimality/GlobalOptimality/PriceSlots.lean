import GlobalOptimality.PriceWeighted

/-! # Allocating the unused site allowances

Only the four-site rows use trapped occupants. At larger capacities
the selected radius for the occupant list is zero, so its slot type
is empty by positivity of the radii in the original covering.
-/
namespace GlobalOptimality.Prices
open Cells Mixed Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {A : Arrangement} {C : Candidate A} {b : Band} {q : Terms} {v : Column}
open FinalDensity
open SupportedPacking hiding Period
variable {X : Finset ℂ} {P : SupportedPacking A (C.relevant ⊕ X)}
    {G : Grants A C.classes.r} {T : Repairs.Transfers (C.relevant ⊕ X)}
open Finset

def occupantRadius (C : Candidate A) (b : Prices.Band) : ℝ :=
  if b.k = 4 then C.classes.s else 0

abbrev Slots (C : Candidate A) {X : Finset ℂ} (P : SupportedPacking A (C.relevant ⊕ X))
    (b : Prices.Band) :=
  (P.occupants (occupantRadius C b)).Slot C.classes.r

namespace Setup
variable (s : Setup C b)
include s

omit s in
theorem smaller : occupantRadius C b < C.classes.r := by
  unfold occupantRadius
  split
  · exact C.classes.hsr
  exact C.classes.hs'

theorem below : occupantRadius C b < 1 := by
  unfold occupantRadius
  split
  · next h => exact s.four h
  norm_num

def slots (s : Setup C b) (P : SupportedPacking A (C.relevant ⊕ X)) (G : Grants A C.classes.r) :
    TrappedLosses A P.Face (Slots C P b) (occupantRadius C b) G :=
  (P.occupants (occupantRadius C b)).losses G (smaller (C := C) (b := b)) s.below

omit s in
theorem empty_slots (hk : b.k ≠ 4) (j : Slots C P b) : False := by
  have he : j.owner.size = occupantRadius C b := (P.occupants (occupantRadius C b)).radius _ _ j.owner_mem
  exact (A.radius_pos j.owner.index).ne' (he.trans (ite_eq_right hk))

theorem total (G : Grants A C.classes.r) (f : P.Face) (z : Period) :
    let L := s.slots P G
    (∑ j, if L.face j = f then L.cost j z else 0) = amount C b G f z := by
  by_cases hk : b.k = 4
  · have eq (d : ℝ) (hd : d = C.classes.s) (hl : d < C.classes.r) (hu : d < 1) :
        let L := (P.occupants d).losses G hl hu
        (∑ j, if L.face j = f then L.cost j z else 0) = FaceDeduction P G f z := by
      subst d
      exact deduction_eq P G hu f z
    rw [amount,ite_eq_left hk]
    exact eq (occupantRadius C b) (by simp [occupantRadius,hk]) smaller s.below
  rw [amount,ite_eq_right hk]
  exact sum_eq_zero fun j _ => (empty_slots hk j).elim

theorem small (P : SupportedPacking A (C.relevant ⊕ X)) (G : Grants A C.classes.r)
    (i : Fin A.orbitCount) (z : Period) (hi : A.radius i = C.classes.s) :
    let L := s.slots P G
    (∑ j, if L.index j = i then L.cost j (z-L.offset j) else 0) ≤
      (b.k:ℝ)-(A.assignedSites i z).card := by
  by_cases hk : b.k = 4
  · have he : A.radius i = occupantRadius C b := by simp [occupantRadius,hk,hi]
    apply ((s.slots P G).capacity i z he).trans
    exact sub_le_sub (by exact_mod_cast s.k) le_rfl
  dsimp only
  rw [sum_eq_zero (fun j _ => (empty_slots hk j).elim)]
  apply sub_nonneg.mpr
  apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
  rw [hi]
  exact s.cap _

end Setup

def weight (C : Candidate A) (b : Prices.Band) (q : Terms) (v : Column)
    (G : Grants A C.classes.r) (i : Fin A.orbitCount) (z : Period) :=
  revenue C G q.mu 1 b.k C.classes.r v.d.c i z / (q.mu:ℝ)

theorem weight_bounded (C : Candidate A) (b : Prices.Band) (q : Terms) (v : Column)
    (G : Grants A C.classes.r) (i : Fin A.orbitCount) :
    ∃ M, ∀ z, |weight C b q v G i z| ≤ M := by
  let N := π*(1.02*C.classes.r+√(1/2))^2
  let D := (q.mu:ℝ)*largeCost C.classes.R C.classes.r v.d.c
  refine ⟨(|D|+N+b.k)/|(q.mu:ℝ)|,?_⟩
  intro z
  have hN : 0 ≤ N := by unfold N; positivity
  have h : ((G.sites ⟨i,z.1,z.2⟩).card:ℝ) ≤ N := by
    have hsub : G.sites ⟨i,z.1,z.2⟩ ⊆ discSiteFinset (A.orbitPosition i z) (1.02*C.classes.r) := by
      intro y hy
      rw [mem_discSiteFinset,A.orbitPosition_address,dist_comm]
      exact G.outer _ y hy
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (discSiteFinset_card_le_tile_area _ (by have := G.pos; positivity))
  rw [weight,abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  unfold revenue
  split_ifs
  · exact (le_add_of_nonneg_right hN).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · rw [one_mul]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
    exact add_le_add (h.trans (le_add_of_nonneg_left (abs_nonneg _))) le_rfl
  rw [abs_zero];positivity

end
end GlobalOptimality.Prices
