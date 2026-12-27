import Ritangle2023.Witnesses

/-! Direct finite checks of the original predicates, using kernel reduction. -/

namespace Ritangle2023

set_option maxHeartbeats 2000000

theorem sample_matches : IsExample sample := by
  unfold IsExample
  decide +kernel

theorem sample_valid : Valid sample := by
  unfold Valid Pairings Function.Involutive Function.Injective TeamBalance BoardBalance
  decide +kernel

theorem eleven_valid : Valid eleven := by
  unfold Valid Pairings Function.Involutive Function.Injective TeamBalance BoardBalance
  decide +kernel

theorem twelve_valid : Valid twelve := by
  unfold Valid Pairings Function.Involutive Function.Injective TeamBalance BoardBalance
  decide +kernel

theorem sample_score : Q sample = 304 / 15 := by decide +kernel
theorem eleven_score : Q eleven = 1 / 11 := by decide +kernel
theorem twelve_score : Q twelve = 4 / 55 := by decide +kernel

end Ritangle2023
