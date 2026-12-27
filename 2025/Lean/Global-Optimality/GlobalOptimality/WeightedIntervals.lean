import GlobalOptimality.WeightedData
import GlobalOptimality.GapData
import GlobalOptimality.GapBound

/-! # Verified coverage of 581/64 < r² < 100 -/

namespace GlobalOptimality.Cells.WeightedCases
open Repairs
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

theorem complete : spans (patched strips rows) 37184 409600 = true := by decide +kernel

theorem obtain_line {A : Arrangement} (C : Candidate A)
    (hl : 581/64 < C.classes.r^2) (hu : C.classes.r^2 < 100) (hd : ¬ Direct C) :
    ∃ w : Line, w.Verified ∧ w.applies (C.classes.r^2) := by
  rcases patch hl hu complete with ⟨s,hs,h₁,h₂⟩ | ⟨w,hw,ht⟩
  · exact (hd (Strip.direct (List.all_eq_true.mp direct _ hs) h₁ h₂)).elim
  exact ⟨w,checked w hw,ht⟩

end
end GlobalOptimality.Cells.WeightedCases
