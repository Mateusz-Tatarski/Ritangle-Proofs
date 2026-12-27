import GlobalOptimality.CriticalTally
import GlobalOptimality.BoundedDiscrepancy

/-! # The long critical interval

The only required transfer is the charge on middle sites. Near misses
are counted by the arc tests. The incidence bound is the annulus count
at the original large centres.
-/

namespace GlobalOptimality.Critical
open FinalDensity Filter Finset
open scoped Classical
noncomputable section

variable {A : Arrangement} (C : Classes A)

set_option maxHeartbeats 800000 in
theorem Tally.area (h : Tally C) (hR : 75 ≤ C.R) (hsmall : C.s < 1/Real.sqrt 2)
    (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    {N m : ℝ} (hN : SiteCap C.R N)
    (hm : ∀ a, a.1 ∈ C.large → m ≤ (C.nearMisses.sites a).card) :
    2 ≤ 2*N*C.K + 60*C.J + 58*C.S - 27*m*C.K + 9*(2*Real.pi*(C.R+5.24)/5.38)*C.K := by
  let t := 2*Real.pi*(C.R+5.24)/5.38
  let w := 2*N*C.large.card + 60*C.middle.card + 58*C.small.card -
    27*m*C.large.card + 9*t*C.large.card
  have hw : 2*A.cellArea ≤ w := by
    apply le_of_forall_pos_le_add
    intro ε hε
    suffices A.cellArea ≤ (w+ε)/2 by linarith
    apply A.cellArea_le_window_average A.assignedSites _ A.assigned_cover
    intro B
    filter_upwards [h ε hε B] with n ht
    let W := window B n
    let f := fun i g => ((A.assignedSites i g).card:ℝ)
    have h₁ : (∑ a ∈ C.large ×ˢ W, assignedCount a) ≤
        (C.large.card:ℝ)*W.card*N := by
      rw [← Nat.cast_mul,← card_product,← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro a ha
      have hi := (mem_filter.mp (mem_product.mp ha).1).2
      have hc : (A.assignedSites a.1 a.2).card ≤
          (discSiteFinset (A.orbitPosition a.1 a.2) C.R).card := by
        rw [← hi]
        exact card_filter_le _ _
      exact (Nat.cast_le.mpr hc).trans (hN _)
    have h₂ : (∑ a ∈ C.small ×ˢ W, assignedCount a) ≤
        (C.small.card:ℝ)*W.card*2 := by
      rw [← Nat.cast_mul,← card_product,← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro a ha
      have hi := (mem_filter.mp (mem_product.mp ha).1).2
      have hc : (A.assignedSites a.1 a.2).card ≤
          (discSiteFinset (A.orbitPosition a.1 a.2) C.s).card := by
        rw [← hi]
        exact card_filter_le _ _
      exact (Nat.cast_le.mpr hc).trans (SiteCap.two hsmall _)
    have h₃ : (C.large.card:ℝ)*W.card*m ≤
        ∑ a ∈ C.large ×ˢ W, ((C.nearMisses.sites a).card:ℝ) := by
      rw [← Nat.cast_mul,← card_product,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun a ha => hm a (mem_product.mp ha).1
    have h₄ : (∑ a ∈ C.large ×ˢ W, ((C.collarMiddle (address a)).card:ℝ)) ≤
        (C.large.card:ℝ)*W.card*t := by
      rw [← Nat.cast_mul,← card_product,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun a ha => C.collar_middle_count hR hr hr' (address a)
        (mem_filter.mp (mem_product.mp ha).1).2
    change (∑ i, ∑ g ∈ W, f i g) ≤ _
    rw [← C.split,sum_union C.disjoint,sum_union C.small_middle]
    have hd (J : Finset (Fin A.orbitCount)) :
        (∑ i ∈ J, ∑ g ∈ W, f i g) = ∑ a ∈ J ×ˢ W, assignedCount a := by
      rw [sum_product]
      rfl
    rw [hd,hd,hd]
    change 2*(∑ a ∈ C.middle ×ˢ W, assignedCount a) ≤
      60*C.middle.card*(W.card:ℝ) +
      27*(2*C.small.card*(W.card:ℝ) - ∑ a ∈ C.large ×ˢ W, ((C.nearMisses.sites a).card:ℝ)) +
      9*(∑ a ∈ C.large ×ˢ W, ((C.collarMiddle (address a)).card:ℝ)) + ε*W.card at ht
    rw [← card_window_real]
    change _ ≤ (w+ε)/2*W.card
    unfold w
    linarith only [h₁,h₂,h₃,h₄,ht]
  unfold Classes.K Classes.J Classes.S Arrangement.largeDensity
  have hp := A.cellArea_pos
  simp only [← mul_div_assoc, ← add_div, ← sub_div, le_div_iff₀ hp]
  unfold w t Classes.small Classes.middle Classes.large at hw
  simpa only [← mul_div_assoc] using hw

theorem Tally.exclude (h : Tally C) (hs : bound ≤ A.score)
    (hR : 250 ≤ C.R) (hsmall : C.s < 1/Real.sqrt 2)
    (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (disc : BoundedCounts) (bins : ∀ b : MovingArc.Band, ∀ i < 256, MovingArc.checkBin b i = true) :
    False := by
  have hR₀ : 75 ≤ C.R := by linarith
  have hN : SiteCap C.R (Real.pi*C.R^2+2*0.1073*Real.pi*C.R) := by
    by_cases hR' : C.R < 900
    · apply (disc.arc hR₀ hR').mono le_rfl
      linarith [mul_nonneg Real.pi_pos.le C.hR.le]
    · apply (DiscFourier.discrepancy (le_of_not_gt hR')).mono le_rfl
      linarith
  have hm : ∀ a, a.1 ∈ C.large → 2*Real.pi*C.R*0.079 ≤ (C.nearMisses.sites a).card := by
    intro a ha
    have hh := C.near_arc_from_bins .r250 (by norm_num [MovingArc.Band.A];exact hR)
      hr hr' (bins _) a ha
    norm_num [MovingArc.Band.h, MovingArc.Band.targetMilli] at hh
    linarith
  have hnear := C.near_density C.nearMisses hsmall hm
  have harea := h.area C hR₀ hsmall hr hr' hN hm
  let I := (1+5.24/C.R)/5.38*C.perimeter
  have he : I = 2*Real.pi*(C.R+5.24)/5.38*C.K := by
    unfold I Classes.perimeter
    have hp := C.hR
    field_simp
  have hN' : 0.079*C.perimeter ≤ 2*C.S := by
    unfold Classes.perimeter
    linarith
  apply C.critical_long (e := 0.1073) (h := 0.079) (I := I)
    (Hn := 0.079*C.perimeter) (Hf := 2*C.S-0.079*C.perimeter)
    (U := 1-C.Q-0.1073*C.perimeter-2*C.S) hs hR le_rfl
    (by linarith) (by linarith) le_rfl (by linarith) ?_ (by norm_num)
  rw [he]
  unfold Classes.perimeter Classes.Q
  linarith

end
end GlobalOptimality.Critical
