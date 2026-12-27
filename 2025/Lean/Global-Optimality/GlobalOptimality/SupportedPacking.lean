import GlobalOptimality.PowerCellPeriod

/-! # Periodic saturated packing used for support circles -/

namespace GlobalOptimality

structure SupportedPacking (A : Arrangement) (ι : Type) where
  centre : ι → ℂ
  radius : ι → ℝ
  b : ℝ
  b_pos : 0 < b
  radius_ge : ∀ i, b ≤ radius i
  separation : ∀ (i j : ι) (g h : ℤ × ℤ), i ≠ j ∨ g ≠ h →
    radius i + radius j ≤ dist (A.periodTranslation g + centre i) (A.periodTranslation h + centre j)
  saturated : ∀ x : ℂ, ∃ i g, dist x (A.periodTranslation g + centre i) < b + radius i

namespace SupportedPacking

variable {A : Arrangement} {ι : Type} (P : SupportedPacking A ι)

abbrev Address (ι : Type) := ι × (ℤ × ℤ)

noncomputable def position (a : Address ι) := A.periodTranslation a.2 + P.centre a.1
noncomputable def size (a : Address ι) := P.radius a.1

theorem separate {a d : Address ι} (hne : a ≠ d) :
    P.size a + P.size d ≤ dist (P.position a) (P.position d) :=
  P.separation _ _ _ _ (or_iff_not_imp_left.mpr fun hi hg =>
    hne (Prod.ext (not_not.mp hi) hg))

theorem size_pos (a : Address ι) : 0 < P.size a := P.b_pos.trans_le (P.radius_ge _)

theorem support_radius {z : ℂ} {ρ : ℝ}
    (h : ∀ a, ρ + P.size a ≤ dist z (P.position a)) : ρ < P.b := by
  obtain ⟨i,g,hg⟩ := P.saturated z
  have hh := h (i,g)
  exact lt_of_add_lt_add_right (hh.trans_lt hg)

end SupportedPacking
end GlobalOptimality
