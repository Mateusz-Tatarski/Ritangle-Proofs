import Ritangle2023.Bounds
import Ritangle2023.Verify

/-! The exact optima and the four rounded scores in submission order. -/

namespace Ritangle2023

theorem eleven_optimal : Optimal eleven := by
  refine ⟨eleven_valid, fun s hs => ?_⟩
  rw [eleven_score]
  exact eleven_lower s hs

theorem twelve_optimal : Optimal twelve := by
  refine ⟨twelve_valid, fun s _ => ?_⟩
  rw [twelve_score]
  exact twelve_lower s

theorem combined_score : Q eleven + Q twelve = 9 / 55 := by
  rw [eleven_score, twelve_score]
  norm_num

theorem finalQuestion : FinalQuestion 2027 16 9 7 eleven twelve := by
  refine ⟨⟨sample, sample_matches, sample_valid, ?_⟩,
    eleven_optimal, twelve_optimal, ?_, ?_, ?_⟩
  · rw [sample_score]
    decide +kernel
  · rw [combined_score]
    decide +kernel
  · rw [eleven_score]
    decide +kernel
  · rw [twelve_score]
    decide +kernel

end Ritangle2023
