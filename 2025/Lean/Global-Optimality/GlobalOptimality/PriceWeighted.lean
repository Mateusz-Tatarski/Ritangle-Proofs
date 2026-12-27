import GlobalOptimality.PriceFaces

/-! # Applying the verified subdivision to a row with mesh grants -/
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

namespace Window
variable (w : Window C b q v)
include w

theorem refined (M : Model C P v.d) {l : Line}
    (h : l.qualified b.S) (he : Basis.check b q (.refined l) = true)
    (hs : Basis.suitable (.refined l) v = true) : Nonempty (Plan C P b q v) := by
  have hd : v.d.scale = .weighted := by
    unfold Basis.suitable at hs
    cases hv : v.d.scale
    · rfl
    simp [hv] at hs
  simp only [Basis.check,decide_eq_true_eq] at he
  obtain ⟨hl,hu,hk,hp,hm⟩ := he
  have ht : l.applies (C.classes.r^2) := by
    have hlo := w.lo
    have hhi := w.hi
    simp only [Terms.low,Terms.high,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] at hlo hhi
    constructor
    · linarith only [hlo,show (l.lo:ℝ)*64 ≤ q.lo by exact_mod_cast hl]
    linarith only [hhi,show (q.hi:ℝ) ≤ l.hi*64 by exact_mod_cast hu]
  let E : Run C P v.d l := ⟨M,Line.approved h.1 C.classes.hs' ht⟩
  have hμ : l.j.mult = (q.mu:ℝ) := by simp [Terms.mu,Job.mult,hp]
  have hg : l.j.unit = 1 := by norm_num [Job.unit,h.2.1]
  have hk' : l.j.fixed = (b.k:ℝ) := by simp [Job.fixed,hk]
  have ha : Allowed C v.d E.grants E.transfers q.mu 1 b.k := by
    rw [← hg,← hk']
    apply E.allowed_of_margin hμ.le (Or.inl hd)
    have h₁ := (Rat.cast_le (K := ℝ)).mpr hm
    push_cast at h₁
    rw [← w.parameters.2.2.2.2.2.2.2.2.2]
    have h₂ := mul_le_mul_of_nonneg_left w.lo
      (mul_nonneg w.mu_pos.le (show 0 ≤ (q.W:ℝ) by linarith only [w.W_bound]))
    linarith only [h₁,h₂]
  apply w.plan M ha
  intro f z hmid
  obtain ⟨H⟩ := E.cut z hmid
  have hf (hh : l.j.k = 12000000) : C.classes.s < 1 ∧
      FaceDeduction P E.grants f z ≤ amount C b E.grants f z := by
    have heq : b.k = 4 := by omega
    exact ⟨w.setup.four heq,by rw [amount,ite_eq_left heq]⟩
  have hv := H.paid_price hd h w.setup.lower w.setup.s (w.positive_loss E.grants f z) hf
  have hh := H.bound (v := C.classes.r) (c := v.d.c) hμ.le hv
  rw [hg,hk',one_mul,mul_div_cancel_left₀ _ (by norm_num : (3000000:ℝ) ≠ 0)] at hh
  exact hh

theorem plans (disc : BoundedCounts) (M : Model C P v.d)
    {e : Basis} (h : e.evidence b) (he : e.check b q = true) (hs : e.suitable v = true) :
    Nonempty (Plan C P b q v) := by
  cases e with
  | disc r n => exact w.ordinary M (w.direct he)
  | ratio t => exact w.ordinary M (w.tail disc he)
  | refined l => exact w.refined M h he hs

end Window
end
end GlobalOptimality.Prices
