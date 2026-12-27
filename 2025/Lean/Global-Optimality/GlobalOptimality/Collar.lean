import GlobalOptimality.CollarTwo
import GlobalOptimality.PreliminaryPacking

/-! # The uniform collar

Removed small discs are omitted in the two-radius packing. Fillers
participate in the angular count and can subsequently be dropped.
The only external comparison is the two-large interval test.
-/

namespace GlobalOptimality
open Real Finset
noncomputable section

namespace Collar
variable {A : Arrangement} {ι : Type} [Fintype ι] (P : SupportedPacking A ι)

theorem packing (hnum : TwoLargeCheck) {r R : ℝ} (hr : 0 < r) (hR : 8*r ≤ R)
    (hb : P.b = r) (hradii : ∀ i, P.radius i = r ∨ P.radius i = R) :
    ∑ i, π * charge r R (P.radius i) ≤ A.cellArea := by
  classical
  let C := fun j : P.Incidence => charge r R (P.radius j.first.1) * P.cornerAngle j
  have hsum : (∑ j, C j) ≤ 2*(∑ f : P.Face, P.faceArea f) := by
    rw [Fintype.sum_prod_type,mul_sum]
    exact sum_le_sum fun f _ => face_charge P hnum hr hR hb hradii f
  have hp := P.pieces.area_sum P.faceArea (fun f => (P.faceArea_pos f).le)
    (fun f => (P.faceArea_volume f).symm.le)
  have h : (∑ j, C j) = ∑ i, (2*π) * charge r R (P.radius i) := by
    calc
      _ = ∑ j : P.Incidence, ∑ i, if j.first.1 = i then
          charge r R (P.radius i) * P.cornerAngle j else 0 := by simp [C]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [mul_comm,← P.turn_sum i,mul_sum]
        apply sum_congr rfl
        intro j _
        split <;> simp
  rw [h] at hsum
  simp only [mul_assoc,← mul_sum] at hsum
  rw [← mul_sum]
  linarith

theorem charge_unit {r R : ℝ} (hr : 0 < r) (hR : 8*r ≤ R) :
    π * charge r R r = 2*√3*r^2 := by
  rw [charge,ite_eq_right (show r ≠ R by linarith),mul_div_cancel₀ _ pi_ne_zero]
  unfold weight
  ring

theorem charge_large {r R : ℝ} (hr : 0 < r) (hR : 8*r ≤ R) :
    π * charge r R R = (1+(if 12*r ≤ R then 0.22*r/R else 0.16*r/R)) * (π*R^2) := by
  have hR' : 0 < R := by linarith
  rw [charge,ite_eq_left rfl]
  unfold rate
  simp only [le_div_iff₀ hr]
  split <;> field_simp <;> ring

end Collar

namespace Candidate
variable {A : Arrangement} (C : Candidate A)

theorem collar (hnum : Collar.TwoLargeCheck) (hR : 8*C.classes.r ≤ C.classes.R) :
    2*√3*C.classes.r^2*C.classes.J + (1+C.classes.collarGain)*C.classes.Q ≤ 1 := by
  let c := C.classes
  let r := c.r
  let R := c.R
  have hr : 0 < r := c.hs'
  obtain ⟨X,P,hb,hreal,hfill⟩ := C.packing_extension hr le_rfl
  have hradii (i : C.relevant ⊕ X) : P.radius i = r ∨ P.radius i = R := by
    rcases i with i|x
    · rw [(hreal i).2]
      rcases mem_union.mp i.property with h | h
      · exact Or.inl (mem_filter.mp h).2
      · exact Or.inr (mem_filter.mp h).2
    · exact Or.inl (hfill x).2
  have harea := Collar.packing P hnum hr hR hb hradii
  rw [Fintype.sum_sum_type] at harea
  have hfill' : 0 ≤ ∑ x : X, π * Collar.charge r R (P.radius (.inr x)) := by
    apply sum_nonneg
    intro x _
    rw [(hfill x).2,Collar.charge_unit hr hR]
    positivity
  have hreal' : (∑ i : C.relevant, π * Collar.charge r R (P.radius (.inl i))) =
      (c.middle.card:ℝ) * (2*√3*r^2) +
        (c.large.card:ℝ) * ((1+c.collarGain) * (π*R^2)) := by
    let f := fun i : Fin A.orbitCount => π * Collar.charge r R (A.radius i)
    have h₀ : (∑ i : C.relevant, π * Collar.charge r R (P.radius (.inl i))) =
        ∑ i ∈ C.relevant, f i := by
      simp_rw [fun i => (hreal i).2]
      exact sum_coe_sort C.relevant f
    rw [h₀, relevant, sum_union c.middle_large]
    have h₁ : (∑ i ∈ c.middle, f i) = (c.middle.card:ℝ) * (2*√3*r^2) := by
      rw [sum_congr rfl (g := fun _ => 2*√3*r^2) (fun i hi => ?_),sum_const,nsmul_eq_mul]
      unfold f
      rw [(mem_filter.mp hi).2]
      exact Collar.charge_unit hr hR
    have h₂ : (∑ i ∈ c.large, f i) = (c.large.card:ℝ) * ((1+c.collarGain) * (π*R^2)) := by
      rw [sum_congr rfl (g := fun _ => (1+c.collarGain) * (π*R^2)) (fun i hi => ?_),sum_const,nsmul_eq_mul]
      unfold f
      rw [(mem_filter.mp hi).2]
      exact Collar.charge_large hr hR
    exact congrArg₂ (·+·) h₁ h₂
  rw [hreal'] at harea
  have hp := A.cellArea_pos
  apply (mul_le_mul_iff_right₀ hp).mp
  unfold Classes.J Classes.Q Classes.K Arrangement.largeDensity
  field_simp
  unfold r R c at harea
  unfold Classes.middle Classes.large at harea
  linarith
end Candidate

end
end GlobalOptimality

