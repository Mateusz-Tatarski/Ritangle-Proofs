import GlobalOptimality.CellPayments
import GlobalOptimality.CellMixedRates
import GlobalOptimality.WeightedIntervals

/-! # The two-site repair plan exists throughout the remaining range -/
namespace GlobalOptimality.Cells
open Mixed Real FinalDensity SupportedPacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {d : Fee} {w : Line}
open Repairs

theorem Cut.paid {E : Run C P d w} {f : P.Face} {z : FinalDensity.Period} (H : Cut E f z) (hs : C.classes.s < 1/√2)
    (hd : d.scale = .weighted) (ht : w.Verified)
    (v : Rate) (hv : 3000000*v.β = (w.j.rebate:ℝ)) :
    H.total ≤ w.j.p*(2*P.faceArea f)+
      (w.j.g*H.plot.sharedCount+2*(3000000*Marking.fund v E.grants f z)) := by
  rcases le_or_gt (0.931*(w.j.L:ℝ)) (w.j.factor*(2*P.faceArea f)) with h|h
  · apply (H.far hd h).trans
    have := Marking.fund_nonneg v E.grants f z
    exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))
  have hh := H.view hd h
  obtain ⟨Q,hQ⟩ := H.survey.normalize w.start
  have hp := (H.account hs hh Q v hv).paid (by unfold Job.rebate;omega)
  have hb := (H.survey.change Q).weighted_price E.validLine (View.change hh Q) hQ ht hp
  rw [Q.overlap_eq,H.survey.invariant] at hb
  exact hb

theorem Run.marked (E : Run C P d w) (hs : C.classes.s < 1/√2)
    (hd : d.scale = .weighted) (hc : (d.c:ℝ) = mixedRate C) (hW : (w.rate:ℝ) ≤ 100*d.W)
    (ht : w.Verified) (ha : w.applies (C.classes.r^2)) :
    Nonempty (MarkedRow C P (Marking.Index C P)) := by
  obtain ⟨v,hv,hg,hp,hk⟩ := rates ht.1
  have hallow := E.allowed (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht.1).1).2
    ha hW hp.ge (Or.inl hd)
  have he (f : P.Face) (z : FinalDensity.Period) : corners C v E.grants f z =
      angles C E.grants v.p w.j.unit w.j.fixed C.classes.r (mixedRate C) f z := by
    rw [← hg,hk];rfl
  refine ⟨⟨v,E.grants,Marking.scheme C P E.grants,E.transfers,?_,?_⟩⟩
  · intro f z hm
    obtain ⟨H⟩ := E.cut z hm
    rw [he,hg]
    have hh := H.bound (v := C.classes.r) (c := mixedRate C) hp.ge (H.paid hs hd ht v hv)
    rw [mul_div_cancel_left₀ _ (by norm_num : (3000000:ℝ) ≠ 0)] at hh
    exact hh
  intro f z hm
  rw [he]
  exact E.plain hallow (by rw [hc]) f z hm

theorem marked : MarkedChecks := by
  intro A C hs hl hu hD X P hb ho hf
  obtain ⟨w,ht,ha⟩ := WeightedCases.obtain_line C hl hu hD
  obtain ⟨d,hd,he,hc,hW,hg⟩ := fee_exists hu ha
  have H : Model C P d := by
    refine ⟨hd,?_,?_,?_,?_⟩
    · rw [he,hb]
      norm_num [Scale.base]
    · rw [hb]; exact ho
    · rw [hb];exact fun x => (hf x).2
    rw [hg]; exact gap_zero C
  have E : Run C P d w := ⟨H,Line.good (Bool.and_eq_true_iff.mp ht.1).2 C.classes.hs' ha⟩
  exact ⟨_,inferInstance,E.marked hs he hc hW ht ha⟩

end
end GlobalOptimality.Cells
