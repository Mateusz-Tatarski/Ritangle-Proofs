import Solution.Bounds

/-!
# Volcania

The route in Submission.txt satisfies the original specification in Problem.lean.
Run `lake build` from this directory to check the proof.
-/
namespace Ritangle2022

theorem solution : FinalQuestion winningRoute 9393928 :=
  ⟨Proof.speeds, Proof.winning_valid, Proof.shortest, Proof.rounded⟩

end Ritangle2022
