import Solution.Certificate
import Solution.Leaves

/-! Each split considers the absence and then the presence of one edge. -/
namespace Ritangle2022.Proof

theorem all_cases : Bound [] [] := by
  apply split_on (22,24)
  · apply split_on (20,22)
    · apply split_on (48,56)
      · exact certify leaf1
      · apply split_on (33,35)
        · apply split_on (6,20)
          · exact certify leaf2
          · exact certify leaf3
        · exact certify leaf4
    · exact certify leaf5
  · apply split_on (4,13)
    · apply split_on (5,10)
      · exact certify leaf6
      · apply split_on (8,13)
        · apply split_on (48,56)
          · exact certify leaf7
          · apply split_on (33,35)
            · apply split_on (45,47)
              · exact certify leaf8
              · exact certify leaf9
            · exact certify leaf10
        · exact certify leaf11
    · apply split_on (18,21)
      · apply split_on (48,56)
        · exact certify leaf12
        · apply split_on (33,35)
          · exact certify leaf13
          · exact certify leaf14
      · exact certify leaf15

theorem dichotomy {l : List ℕ} (hl : l.Perm vertices) (hs : tour l ⊆ graph) :
    ((tour l).map key).Perm (first.map key) ∨ target ≤ ((tour l).map weight).sum := by
  by_cases ha : (tour l).Perm first
  · exact .inl (ha.map _)
  by_cases hb : (tour l).Perm second
  · exact .inl ((hb.map _).trans same_keys)
  exact .inr (all_cases l hl hs ha hb (by simp [Respects]))

end Ritangle2022.Proof
