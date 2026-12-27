import GlobalOptimality.GrantPayments

/-! # Closed mesh grants

The centre of each disc selects a grid square by the two floor
coordinates. A site is granted if some point of the closed square
is within the upper radius. This makes the boundary convention
independent of the choices in the covering.
-/

namespace GlobalOptimality.FinalDensity
open Finset
noncomputable section

def coordinateBox (m : ℕ) (x y : ℝ) : Prop :=
  (⌊(m:ℝ)*x⌋ : ℝ) ≤ m*y ∧ m*y ≤ (⌊(m:ℝ)*x⌋ : ℝ)+1

def centreBox (m : ℕ) (c z : ℂ) : Prop :=
  coordinateBox m c.re z.re ∧ coordinateBox m c.im z.im

theorem centreBox_self (m : ℕ) (c : ℂ) : centreBox m c c :=
  ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩, ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩

theorem coordinate_bound {m : ℕ} (hm : 0 < m) {x y : ℝ} (hy : coordinateBox m x y) :
    |x-y| ≤ 1/(m:ℝ) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [le_div_iff₀ hp, ← abs_of_nonneg hp.le, ← abs_mul, abs_le]
  constructor <;> linarith [hy.1,hy.2,Int.floor_le ((m:ℝ)*x), Int.lt_floor_add_one ((m:ℝ)*x)]

theorem box_distance {m : ℕ} (hm : 0 < m) {c z : ℂ} (h : centreBox m c z) :
    dist c z ≤ Real.sqrt 2/m := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_sq_coordinates, div_pow, Real.sq_sqrt (by norm_num)]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (coordinate_bound hm h.1) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (coordinate_bound hm h.2) 2
  rw [sq_abs, div_pow, one_pow] at h₁ h₂
  exact (add_le_add h₁ h₂).trans_eq (by rw [← add_div]; norm_num)

def boxGrant (m : ℕ) (u : ℝ) (c : ℂ) : Finset Site := by
  classical
  exact (discSiteFinset c (u+Real.sqrt 2/m)).filter (fun z =>
    ∃ y, centreBox m c y ∧ dist (grid z.1 z.2) y ≤ u)

theorem boxGrant_mem {m : ℕ} (hm : 0 < m) {u : ℝ} {c : ℂ} {z : Site} :
    z ∈ boxGrant m u c ↔ ∃ y, centreBox m c y ∧ dist (grid z.1 z.2) y ≤ u := by
  classical
  rw [boxGrant, mem_filter, mem_discSiteFinset]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨y,hy,hd⟩ := h
  have h' := box_distance hm hy
  linarith [dist_triangle (grid z.1 z.2) y c, dist_comm y c]

/-- The upper-radius and mesh-width condition ensures that the
enlarged grants cannot make a triple intersection. -/
def meshGrants (A : Arrangement) {r u : ℝ} {m : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hu : r ≤ u) (hwidth : u+Real.sqrt 2/m ≤ 1.02*r) : Grants A r := by
  classical
  exact {
    pos := hr
    sites := fun d => if d.size = r then boxGrant m u d.position else ∅
    radius := by
      intro d hd
      by_contra h
      simp [h] at hd
    outer := by
      intro d z hz
      split at hz
      · rw [dist_comm]
        exact (mem_discSiteFinset.mp (mem_filter.mp hz).1).trans hwidth
      · simp at hz
    covers := by
      intro d h z hz
      rw [ite_eq_left h, boxGrant_mem hm]
      exact ⟨d.position, centreBox_self _ _, (mem_discSiteFinset.mp hz).trans hu⟩
  }

end
end GlobalOptimality.FinalDensity
