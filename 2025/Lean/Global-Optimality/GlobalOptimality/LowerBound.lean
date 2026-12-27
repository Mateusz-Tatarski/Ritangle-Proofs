import GlobalOptimality.Basic
import Achievability

/-! # Sharpness in the full class of periodic coverings

The integral periods of the construction give particular real period vectors.
The index equivalence transports separation and coverage without changing the score.
-/

namespace GlobalOptimality

open Achievability
open Filter
open scoped Topology

noncomputable section

def bound : ℝ := 30 / (1 - Real.pi / (2 * Real.sqrt 3))

private theorem translate_eq (R H i j : ℤ) :
    (i : ℂ) * point (2 * R) 0 + (j : ℂ) * point R H = large R H i j := by
  apply Complex.ext <;> simp [large, grid, point, Complex.mul_re, Complex.mul_im] <;> ring

/-- Forget the special form of the periods in an integral construction. -/
def ofPeriodicCover (C : PeriodicCover) : Arrangement := by
  letI := C.indexFintype
  let e := Fintype.equivFin C.Index
  have hne : Nonempty C.Index := by
    obtain ⟨k, _, _, _⟩ := C.covers 0 0
    exact ⟨k⟩
  letI := hne
  exact {
    orbitCount := Fintype.card C.Index
    orbitCount_pos := Fintype.card_pos
    u := point (2 * C.R) 0
    v := point C.R C.H
    det_ne := by
      have hr : 0 < (C.R : ℝ) := by exact_mod_cast C.radius_pos
      have hh : 0 < (C.H : ℝ) := by exact_mod_cast C.height_pos
      simp [point, hr.ne', hh.ne']
    centre := fun k => (C.reference (e.symm k)).1
    radius := fun k => (C.reference (e.symm k)).2
    radius_pos := fun k => C.positive _
    sizes := {C.r₁, C.r₂, C.r₃}
    sizes_card := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      exact Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _
    radius_mem := by
      intro k
      simpa using C.three_radii (e.symm k)
    separate := by
      intro k l i j a b h
      simp only [add_assoc, translate_eq]
      exact C.separated _ _ i j a b (h.imp (fun hkl => e.symm.injective.ne hkl) id)
    cover := by
      intro x y
      obtain ⟨k, i, j, hk⟩ := C.covers x y
      exact ⟨e k, i, j, by simpa only [e.symm_apply_apply, add_assoc, translate_eq] using hk⟩
  }

theorem ofPeriodicCover_score (C : PeriodicCover) : (ofPeriodicCover C).score = C.P := by
  have hr : 0 < (C.R : ℝ) := by exact_mod_cast C.radius_pos
  have hh : 0 < (C.H : ℝ) := by exact_mod_cast C.height_pos
  change |2 * (C.R : ℝ) * C.H - 0 * C.R| / _ = _
  rw [zero_mul, sub_zero, abs_of_pos (by positivity)]
  rfl

def approaching (m : ℕ) : Arrangement := ofPeriodicCover (construction m)

theorem approaching_limit : Tendsto (fun m => (approaching m).score) atTop (𝓝 bound) := by
  simp only [approaching, ofPeriodicCover_score]
  exact achievability_limit

theorem exists_score_gt {p : ℝ} (hp : p < bound) : ∃ A : Arrangement, p < A.score := by
  obtain ⟨C, hC⟩ := exists_periodic_cover_above hp
  exact ⟨ofPeriodicCover C, by rwa [ofPeriodicCover_score]⟩

/-- Every real upper bound on the scores is at least the proposed optimum. -/
theorem bound_le_of_upperBound {p : ℝ} (hp : ∀ A : Arrangement, A.score ≤ p) : bound ≤ p := by
  by_contra! h
  obtain ⟨A, hA⟩ := exists_score_gt h
  exact (hp A).not_gt hA

theorem bound_le_Pstar (h : BddAbove allScores) : bound ≤ Pstar :=
  bound_le_of_upperBound fun A => le_csSup h ⟨A, rfl⟩

theorem isLUB_of_strict_upper (h : ∀ A : Arrangement, A.score < bound) :
    IsLUB allScores bound :=
  ⟨by rintro _ ⟨A, rfl⟩; exact (h A).le,
    fun _ hu => bound_le_of_upperBound fun A => hu ⟨A, rfl⟩⟩

end
end GlobalOptimality
