import GlobalOptimality.CellAllowance
import GlobalOptimality.RepairFees

/-! # Matching a weighted row to a mixed-face estimate -/
namespace GlobalOptimality.Cells
open Mixed Real FinalDensity SupportedPacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {d : Fee} {w : Line}
open Repairs

theorem rates (h : w.two = true) :
    ∃ v : Rate, 3000000*v.β = (w.j.rebate:ℝ) ∧
      v.g = w.j.unit ∧ v.p = w.j.mult ∧ w.j.fixed = 2 := by
  simp only [Line.two,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hl,hu,he⟩ := h.1.1
  have hl' : (1600000:ℝ) ≤ w.j.g := by exact_mod_cast hl
  have he' : (w.j.p:ℝ)+200018 = w.j.g := by exact_mod_cast he
  have hb : (w.j.rebate:ℝ) = 3000000-w.j.g := by simp [Job.rebate,Nat.cast_sub hu]
  refine ⟨⟨w.j.rebate/3000000,by positivity,by linarith only [hb,hl']⟩,?_,?_,?_,?_⟩
  · dsimp; ring
  · simp only [Rate.g,Job.unit,hb];ring
  · simp only [Rate.p,Job.mult,hb];linarith only [he']
  norm_num [Job.fixed,hk]

theorem fee_exists (hu : C.classes.r^2 < 100) (hw : w.applies (C.classes.r^2)) :
    ∃ d : Fee, d.Applies (C.classes.R/C.classes.r) ∧ d.scale = .weighted ∧
      (d.c:ℝ) = mixedRate C ∧ (w.rate:ℝ) ≤ 100*d.W ∧ (d.t:ℝ) = 0 := by
  have hR : 75 ≤ C.classes.R := C.radius_lower
  have hr := C.classes.hs'
  have hq := hw.2
  have h₁ : w.hi ≤ 4096*11 → C.classes.r^2 < 11 := fun h =>
    by linarith only [hq,show (w.hi:ℝ) ≤ 4096*11 by exact_mod_cast h]
  have h₂ : w.hi ≤ 4096*35 → C.classes.r^2 < 35 := fun h =>
    by linarith only [hq,show (w.hi:ℝ) ≤ 4096*35 by exact_mod_cast h]
  have hmax : w.rate ≤ 380 := by unfold Line.rate; split_ifs <;> decide
  have hb : C.classes.r < 10 := by nlinarith only [hu]
  by_cases h : C.classes.R < 900
  · by_cases ha : C.classes.r^2 < 11
    · have hm : C.classes.r < 3.4 := by nlinarith only [ha]
      refine ⟨close_small,⟨close_small_ok,⟨?_,Or.inl rfl⟩⟩,rfl,?_,?_,?_⟩
      · rw [le_div_iff₀ hr]
        norm_num [close_small]
        linarith
      · norm_num [mixedRate,h,show C.classes.r^2 < 35 by linarith,close_small]
      · norm_num [close_small]
        omega
      norm_num [close_small]
    by_cases hc : C.classes.r^2 < 35
    · have hm : C.classes.r < 6 := by nlinarith only [hc]
      refine ⟨close_medium,⟨close_medium_ok,⟨?_,Or.inl rfl⟩⟩,rfl,?_,?_,?_⟩
      · rw [le_div_iff₀ hr]
        norm_num [close_medium]
        linarith
      · norm_num [mixedRate,h,hc,close_medium]
      · have hh : w.rate ≤ 373 := by
          rw [Line.rate,ite_eq_right (mt h₁ ha)]
          split <;> decide
        norm_num [close_medium]
        exact hh
      norm_num [close_medium]
    refine ⟨close_big,⟨close_big_ok,⟨?_,Or.inl rfl⟩⟩,rfl,?_,?_,?_⟩
    · rw [le_div_iff₀ hr]
      norm_num [close_big]
      linarith
    · norm_num [mixedRate,h,hc,close_big]
    · rw [Line.rate,ite_eq_right (mt h₁ ha),ite_eq_right (mt h₂ hc)]
      norm_num [close_big]
    norm_num [close_big]
  refine ⟨distant,⟨distant_ok,⟨?_,Or.inl rfl⟩⟩,rfl,?_,?_,?_⟩
  · rw [le_div_iff₀ hr]
    norm_num [distant]
    linarith
  · norm_num [mixedRate,h,distant]
  · norm_num [distant]
    exact hmax
  norm_num [distant]

end
end GlobalOptimality.Cells
