import GlobalOptimality.PriceAllocation

/-! # Combining angle, edge and overlap terms in area units -/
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

variable (L : Plan C P b q v)

def charge (j : P.Incidence) (z : Period) := L.T.charge j z / (2*(q.mu:ℝ))

theorem bounded (j : P.Incidence) : ∃ M, ∀ z, |L.charge j z| ≤ M := by
  refine ⟨(2/3)/|2*(q.mu:ℝ)|,fun z => ?_⟩
  rw [charge,abs_div]
  exact div_le_div_of_nonneg_right (L.T.bound _ _) (abs_nonneg _)

theorem cancel (j : P.Incidence) (z : Period) :
    L.charge j z = -L.charge (P.pairing j) (z+P.edgeShift j) := by
  rw [charge,L.T.cancel,neg_div]
  rfl

variable (w : Window C b q v)

def reduction (f : P.Face) (z : Period) :=
  faceLoss P (C.original X) C.classes.r (C.original_inj X) (w.setup.slots P L.G) q.mu f z

def inc : Incidences A P.FaceIndex :=
  P.incidences (C.original X) (C.original_inj X) L.charge L.bounded L.cancel (edge C P v)
    (L.reduction w)

theorem real_bound (f : P.Face) (z : Period) :
    (L.inc w).payment (weight C b q v L.G) (.inl f) z ≤ P.faceArea f := by
  rw [inc,P.real_payment]
  have hp := w.mu_pos
  have hc : 2*(q.mu:ℝ) * (∑ i : Fin 3, P.cornerAngle (f,i)/(2*π) *
        ((C.original X (f.corner i).1).elim 0
          (fun j => weight C b q v L.G j (z+(f.corner i).2)))) =
      angles C L.G q.mu 1 b.k C.classes.r v.d.c f z := by
    rw [mul_sum,angles]
    apply sum_congr rfl
    intro i _
    unfold bill
    cases he : C.original X (f.corner i).1 with
    | none => simp
    | some j =>
      simp only [Option.elim_some,weight]
      field_simp
  have ht : 2*(q.mu:ℝ)*(∑ i, L.charge (f,i) z) = ∑ i, L.T.charge (f,i) z := by
    simp only [charge,← sum_div]
    field_simp
  have hl : Repairs.overlaps C L.G f z+2*amount C b L.G f z ≤ 2*(q.mu:ℝ)*L.reduction w f z := by
    have h := faceLoss_overlap P (C.original X) C.classes.r (C.original_inj X)
      (w.setup.slots P L.G) q.mu f z hp
    rw [w.setup.total L.G f z] at h
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(q.mu:ℝ)))
    simp only [Repairs.overlaps,overlapCost,← sum_div]
    apply le_of_eq
    field_simp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(q.mu:ℝ))
  linarith only [hc,ht,hl,L.local_bound f z]

theorem bounds (f : P.FaceIndex) (z : Period) :
    (L.inc w).payment (weight C b q v L.G) f z ≤ (L.inc w).area f := by
  apply P.local_bound
  · exact L.real_bound w
  intro i hi g
  have he := C.omitted X i hi
  simp [weight,revenue,he,C.classes.hsr.ne,(C.classes.hsr.trans C.classes.hrR).ne]

end Plan
end
end GlobalOptimality.Prices
