import GlobalOptimality.CellTickets
import GlobalOptimality.CellTrapBounds
import GlobalOptimality.CellPeakRate

/-! # The local price and credit bound for the remaining small radii -/
namespace GlobalOptimality.Cells
open Mixed Real FinalDensity SupportedPacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {d : Fee} {w : Line}

namespace Cut
variable {E : Run C P d w} {f : P.Face} {z : FinalDensity.Period} (H : Cut E f z)

variable {S : ℕ} {K : ℝ}

theorem permitted (h : H.seen) (Q : Chart w.j.mesh) (hn : (H.survey.change Q).Flat)
    (hl : 707/1000 ≤ C.classes.s) (hs : (S:ℝ)/1000 ≤ C.classes.s)
    (hk : 0 ≤ K) (hf : w.j.k = 12000000 → C.classes.s < 1 ∧ FaceDeduction P E.grants f z ≤ K) :
    Permitted (priced w.j (Q.plot H.plot).p w.R S) w.j
      ((H.survey.change Q).triangle (View.change h Q) hn) H.counts
      (w.j.g*(Q.plot H.plot).sharedCount+2*(3000000*K)) := by
  intro t ht y
  have G := E.validLine.gauge
  have grid := (H.survey.change Q).on_grid (View.change h Q) hn
  have fit := grid.fits ht.frame
  have h₀ : (0:ℝ) ≤ S/1000 := by positivity
  have short := short_sound (S := S) (View.change h Q) (H.survey.change Q) hn ht G
  have hr (x : ℕ) : (rebate w.j (Q.plot H.plot).p w.R S t x:ℝ) ≤ 2*(3000000*K) := by
    unfold rebate
    split
    · simp; positivity
    split
    · split
      · next hu =>
        simp only [Bool.and_eq_true,beq_iff_eq] at hu
        have ⟨ha,hb⟩ := hf hu.1
        have hw := H.wasted Q h (H.short Q hs (short hu.2)) fit hl ha (x >>> 3)
        push_cast
        linarith only [hw,hb]
      simp; positivity
    split
    · next hu =>
      simp only [forced,Bool.and_eq_true] at hu
      have hm := fit.missed hu.1
      exfalso
      have hh := hu.2
      split at hh
      · rw [Bool.and_eq_true] at hh
        exact enclosure_sound fit G (H.safe Q h₀ hs) (short hh.1) hm hh.2
      exact obstruct_sound fit G (H.pair Q h₀ hs) hm hh
    simp; positivity
  have hu := shared_le ht.frame grid.a grid.b grid.c y
  unfold priced Plot.sharedCount
  rw [Nat.cast_add,Nat.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)) (hr _)

theorem paid_price (hd : d.scale = .weighted) (ht : w.qualified S)
    (hl : 707/1000 ≤ C.classes.s) (hs : (S:ℝ)/1000 ≤ C.classes.s)
    (hk : 0 ≤ K) (hf : w.j.k = 12000000 → C.classes.s < 1 ∧ FaceDeduction P E.grants f z ≤ K) :
    H.total ≤ w.j.p*(2*P.faceArea f)+(w.j.g*H.plot.sharedCount+2*(3000000*K)) := by
  rcases le_or_gt (0.931*(w.j.L:ℝ)) (w.j.factor*(2*P.faceArea f)) with h|h
  · apply (H.far hd h).trans
    exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))
  have hh := H.view hd h
  obtain ⟨Q,hQ⟩ := H.survey.normalize w.start
  have hp := H.permitted hh Q hQ.2 hl hs hk hf
  have hb := (H.survey.change Q).price E.validLine (View.change hh Q) hQ ht.2.2 (by positivity) hp
  rw [Q.overlap_eq,H.survey.invariant] at hb
  exact hb

end Cut
end
end GlobalOptimality.Cells
