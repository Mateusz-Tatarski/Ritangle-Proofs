import GlobalOptimality.CriticalIncidences
import GlobalOptimality.OwnerDensity

/-! # Window counts for the critical shell -/

namespace GlobalOptimality.Critical
open Finset FinalDensity Filter
noncomputable section

variable {A : Arrangement} (C : Classes A)

def assignedCount (a : Fin A.orbitCount × Period) : ℝ :=
  (A.assignedSites a.1 a.2).card

def Tally : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
    let W := window B n
    2*(∑ a ∈ C.middle ×ˢ W, assignedCount a) ≤
      60*C.middle.card*(W.card:ℝ) +
      27*(2*C.small.card*(W.card:ℝ) - ∑ a ∈ C.large ×ˢ W, ((C.nearMisses.sites a).card:ℝ)) +
      9*(∑ a ∈ C.large ×ˢ W, ((C.collarMiddle (address a)).card:ℝ)) + ε*W.card

end
end GlobalOptimality.Critical
