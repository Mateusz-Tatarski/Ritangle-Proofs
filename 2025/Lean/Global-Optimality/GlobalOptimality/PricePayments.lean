import GlobalOptimality.PriceIncidences

/-! # From the checked local estimates to a strict score bound -/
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

namespace Plan
variable (L : Plan C P b q v) (w : Window C b q v)

def payments (M : Model C P v.d)
    {fan : ∀ i, VoronoiFan A C.classes.R i} (hfan : ∀ i, ValidFan (fan i)) :
    Pricing.Payments A w.rate fan P.FaceIndex
      (Endpoints P (C.original X) C.classes.r ⊕ Slots C P b) := by
  let H := supportedGrantEdges P (C.original X) C.classes.r (C.original_inj X)
  let slots := liftSlots P C.classes.r (w.setup.slots P L.G)
  let alloc := allocation (I := L.inc w) L.G H slots (chargedFace P (C.original X) C.classes.r)
    q.mu (by
      intro f z
      cases f <;> simp [inc,SupportedPacking.incidences,reduction,faceLoss,
        SupportedPacking.extendFace,chargedFace,liftSlots,slots,H])
  refine ⟨L.inc w,alloc,weight C b q v L.G,weight_bounded C b q v L.G,L.bounds w,?_,?_⟩
  · exact Prices.site w L.G H slots _ (w.setup.small P L.G) _
  rw [inc,P.allEdgeCost_sum]
  apply short_edge_coverage P (M.radius_lt.le.trans C.classes.hrR.le)
    (le_add_of_nonneg_right (mul_nonneg w.nonneg.1 C.classes.hs'.le)) _
    (by positivity) w.nonneg.2 hfan
  · intro i hi
    let j : C.relevant := ⟨i,mem_union_right _ hi⟩
    refine ⟨.inl j,(M.orig j).1,?_⟩
    rw [(M.orig j).2]
    simp [Candidate.comparisonRadius,j,(mem_filter.mp hi).2]
  rw [M.base]
  exact w.short

include L w in
theorem exclude (disc : BoundedCounts) (M : Model C P v.d) (hs : bound ≤ A.score) : False := by
  obtain ⟨fan,hfan,_⟩ := voronoi_fan_with_degree A C.classes.hR
  exact (L.payments w M hfan).exclude hs C.classes.hR (by exact_mod_cast w.setup.k)
    w.clearance.1 (A.large_packing C.classes.hR w.clearance.1 w.clearance.2) (w.large disc) hfan

end Plan

theorem Complete.exclude {l h : ℕ} (hc : Complete b l h) (disc : BoundedCounts)
    (s : Setup C b) (hs : bound ≤ A.score)
    (hl : l ≤ 262144*C.classes.r^2) (hh : 262144*C.classes.r^2 < h) : False := by
  obtain ⟨q,v,e,w,ht,he,hv⟩ := select hc s hl hh
  have hp : 0 < (v.d.scale.base:ℝ) := by linarith only [v.d.scale.bounds.1]
  have hu : (v.d.scale.base:ℝ) ≤ 1 := by linarith only [v.d.scale.bounds.2.1]
  obtain ⟨X,P,hP,h₁,h₂⟩ := C.reduced_extension (mul_pos hp C.classes.hs')
    (mul_le_of_le_one_left C.classes.hs'.le hu)
  have M : Model C P v.d :=
    ⟨w.applies,hP,by rw [hP];exact h₁,by rw [hP];exact fun x => (h₂ x).2,w.sep⟩
  obtain ⟨L⟩ := w.plans disc M ht he hv
  exact L.exclude w disc M hs

end
end GlobalOptimality.Prices
