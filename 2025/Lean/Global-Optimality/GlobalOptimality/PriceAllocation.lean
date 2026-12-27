import GlobalOptimality.PriceSlots

/-! # Each original orbit can pay its allocated charge -/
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

theorem site {F E S : Type} [Fintype F] [Fintype E] [Fintype S]
    {I : Incidences A F} (w : Window C b q v) (G : Grants A C.classes.r)
    (H : GrantEdges A C.classes.r E) (L : TrappedLosses A F S (occupantRadius C b) G)
    (f : E → F)
    (hsmall : ∀ i z, A.radius i = C.classes.s →
      (∑ j, if L.index j = i then L.cost j (z-L.offset j) else 0) ≤
        (b.k:ℝ) - (A.assignedSites i z).card)
    (hpay : ∀ x z, I.loss x z ≤ (∑ e, if f e = x then H.cost G q.mu e z else 0) +
      (∑ j, if L.face j = x then L.cost j z else 0)/(q.mu:ℝ))
    (i : Fin A.orbitCount) (z : Period) :
    if A.radius i = C.classes.R then
      largeCost C.classes.R C.classes.r v.d.c ≤
        weight C b q v G i z - (allocation G H L f q.mu hpay).credit i z
    else ((A.assignedSites i z).card-(b.k:ℝ))/(q.mu:ℝ) ≤
        weight C b q v G i z - (allocation G H L f q.mu hpay).credit i z := by
  have hcredit :
      (allocation G H L f q.mu hpay).credit i z =
        (∑ e, if H.src e = i then H.cost G q.mu e (z-H.start e) else 0) +
        (∑ j, if L.index j = i then L.cost j (z-L.offset j) else 0)/(q.mu:ℝ) := by
    rw [Allocation.credit,Fintype.sum_sum_type,sum_div]
    simp [allocation,ite_div]
    rfl
  have h₁ (hi : A.radius i ≠ C.classes.r) : ∀ e, H.src e ≠ i :=
    fun e he => hi (he ▸ H.radius e)
  have h₂ (hi : A.radius i = C.classes.R) : ∀ j, L.index j ≠ i := by
    intro j hj
    have h := L.allowed j
    rw [hj,hi] at h
    exact h.elim (Setup.smaller.trans C.classes.hrR).ne.symm C.classes.hrR.ne.symm
  have hp := w.mu_pos
  unfold weight revenue
  rw [hcredit]
  rcases C.classes.all i with hi | hi | hi
  · have hs := hsmall i z hi
    simp only [ite_eq_right (hi.trans_ne (C.classes.hsr.trans C.classes.hrR).ne),
      ite_eq_right (hi.trans_ne C.classes.hsr.ne),ite_eq_right (h₁ (hi.trans_ne C.classes.hsr.ne) _),
      sum_const_zero,zero_add,zero_div,zero_sub,← neg_div]
    exact div_le_div_of_nonneg_right (by linarith only [hs]) hp.le
  · simp only [ite_eq_right (hi.trans_ne C.classes.hrR.ne),ite_eq_left hi,one_mul]
    have h := H.cost_vertex G _ hp i z
    have h' := div_le_div_of_nonneg_right (L.reserved i z hi) hp.le
    rw [le_sub_iff_add_le]
    apply (add_le_add_right (add_le_add h h') _).trans
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  simp only [ite_eq_left hi,ite_eq_right (h₁ (hi.trans_ne C.classes.hrR.ne.symm) _),
    ite_eq_right (h₂ hi _),sum_const_zero,zero_div,add_zero,sub_zero]
  rw [mul_div_cancel_left₀ _ hp.ne']

end
end GlobalOptimality.Prices
