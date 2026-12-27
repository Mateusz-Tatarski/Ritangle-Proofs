import GlobalOptimality.CellRanges
import GlobalOptimality.CellCover
import GlobalOptimality.WeightedRepairs

/-! # The direct alternative for a class of small repair discs -/

namespace GlobalOptimality.Cells
open MeshWords Real Finset Repairs
noncomputable section
set_option maxHeartbeats 700000

theorem site_bound {d : Raster} {r : ℝ} {n : ℕ}
    (hd : meshOK d n = true) (hr : ((d.m:ℝ)*r)^2 < d.q+1) : SiteCap r n := by
  intro x
  apply Nat.cast_le.mpr
  apply mesh_capacity hd (a := d.cell x)
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Raster.at_cell d x
  have h₅ := pow_le_pow_left₀ (Nat.cast_nonneg _) (Raster.gap_bounds (z := p.1) h₁ h₂).1 2
  have h₆ := pow_le_pow_left₀ (Nat.cast_nonneg _) (Raster.gap_bounds (z := p.2) h₃ h₄).1 2
  rw [sq_abs] at h₅ h₆
  have hm := mem_discSiteFinset.mp hp
  rw [dist_comm] at hm
  have h₇ := lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d.m)) 2) hr
  rw [mul_pow,dist_sq_coordinates] at h₇
  change (d.m:ℝ)^2*((x.re-p.1)^2+(x.im-p.2)^2) < _ at h₇
  have h : (Raster.gap d.m (d.cell x).1 p.1:ℝ)^2 +
      (Raster.gap d.m (d.cell x).2 p.2:ℝ)^2 < d.q+1 := by
    linarith only [h₅,h₆,h₇]
  exact Nat.le_of_lt_succ (by exact_mod_cast h)

theorem Strip.direct {s : Strip} (ht : s.test = true) {A : Arrangement} {C : Candidate A}
    (hl : s.lo ≤ 4096*C.classes.r^2) (hu : 4096*C.classes.r^2 < s.hi) : Direct C := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hm : 0 < (s.r.m:ℝ) := by exact_mod_cast (mesh_valid ht.2).pos
  have h : ((s.r.m:ℝ)*C.classes.r)^2 < s.r.q+1 := by
    have h₁ : (s.hi:ℝ)*s.r.m*s.r.m ≤ 4096*(s.r.q+1:ℝ) := by exact_mod_cast ht.1.1
    linarith only [h₁,mul_lt_mul_of_pos_right hu (sq_pos_of_pos hm)]
  apply (site_bound ht.2 h).mono le_rfl
  have h₂ : 409600000*(s.N:ℝ) ≤ 819200000+323314*s.lo := by exact_mod_cast ht.1.2
  have h₃ : (1.7320508:ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)];norm_num
  linarith only [hl,h₂,mul_le_mul_of_nonneg_right h₃ (sq_nonneg C.classes.r),sq_nonneg C.classes.r]

end
end GlobalOptimality.Cells
