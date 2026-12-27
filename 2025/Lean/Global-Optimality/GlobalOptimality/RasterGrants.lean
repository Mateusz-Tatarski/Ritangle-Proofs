import GlobalOptimality.RasterCount
import GlobalOptimality.Grants

/-! # Integer tests for the grants on a closed centre mesh

The radius limit q is inclusive and is measured in squared mesh units.
The actual radius can be any real number whose square, in those units,
is strictly less than q+1.
-/
namespace GlobalOptimality.MeshWords.Raster
open Finset Real FinalDensity
open scoped Classical
noncomputable section

structure Fits (d : Raster) (r : ℝ) : Prop extends d.Valid where
  positive : 0 < r
  lower : ((d.m:ℝ)*r)^2 < d.q+1
  upper : √d.q+√2 ≤ 1.02*d.m*r

def cell (d : Raster) (x : ℂ) : Site := (⌊d.m*x.re⌋,⌊d.m*x.im⌋)

def atCell (d : Raster) (a : Site) (x : ℂ) : Prop :=
    a.1 ≤ (d.m:ℝ)*x.re ∧ (d.m:ℝ)*x.re ≤ a.1+1 ∧
    a.2 ≤ (d.m:ℝ)*x.im ∧ (d.m:ℝ)*x.im ≤ a.2+1

theorem at_cell (d : Raster) (x : ℂ) : d.atCell (d.cell x) x :=
  ⟨Int.floor_le _,(Int.lt_floor_add_one _).le,Int.floor_le _,(Int.lt_floor_add_one _).le⟩

theorem gap_bounds {m : ℕ} {a z : ℤ} {x : ℝ}
    (hl : a ≤ (m:ℝ)*x) (hu : (m:ℝ)*x ≤ a+1) :
    gap m a z ≤ |(m:ℝ)*(x-z)| ∧ |(m:ℝ)*(x-z)| ≤ gap m a z + 1 := by
  constructor
  · unfold gap
    rw [Nat.cast_max,mul_sub]
    apply max_le
    · by_cases h : 0 ≤ a-m*z
      · rw [← Int.cast_natCast,Int.toNat_of_nonneg h]
        push_cast
        exact le_trans (by linarith) (le_abs_self _)
      · rw [Int.toNat_of_nonpos (le_of_not_ge h),Nat.cast_zero]
        positivity
    · by_cases h : 0 ≤ m*z-a-1
      · rw [← Int.cast_natCast,Int.toNat_of_nonneg h]
        push_cast
        exact le_trans (by linarith) (neg_le_abs _)
      · rw [Int.toNat_of_nonpos (le_of_not_ge h),Nat.cast_zero]
        positivity
  · have h := allowed (show gap m a z ≤ gap m a z from le_rfl)
    have h₁ : (a:ℝ)-gap m a z ≤ (m:ℝ)*z := by exact_mod_cast h.1
    have h₂ : (m:ℝ)*z ≤ (a:ℝ)+1+gap m a z := by exact_mod_cast h.2
    rw [abs_le]
    constructor <;> linarith

variable {d : Raster} {a : Site} {x : ℂ} {r : ℝ}

theorem distance {p : Site} (hc : d.atCell a x) (hp : d.has a p) :
    d.m*dist x (grid p.1 p.2) ≤ √d.q + √2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  let u : ℝ := gap d.m a.1 p.1
  let v : ℝ := gap d.m a.2 p.2
  have h₅ : u^2+v^2 ≤ d.q := by unfold u v; unfold has at hp; exact_mod_cast hp
  have h₆ : u+v ≤ √d.q*√2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by norm_num)]
    linarith [sq_nonneg (u-v)]
  have h₇ := pow_le_pow_left₀ (abs_nonneg _) (gap_bounds (z := p.1) h₁ h₂).2 2
  have h₈ := pow_le_pow_left₀ (abs_nonneg _) (gap_bounds (z := p.2) h₃ h₄).2 2
  rw [sq_abs] at h₇ h₈
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,dist_sq_coordinates,add_sq,sq_sqrt (by positivity),sq_sqrt (by norm_num)]
  change (d.m:ℝ)^2*((x.re-p.1)^2+(x.im-p.2)^2) ≤ _
  unfold u v at h₅ h₆
  linarith only [h₅,h₆,h₇,h₈]

theorem contains (hd : d.Fits r) (hc : d.atCell a x) {p : Site}
    (hm : dist (grid p.1 p.2) x ≤ r) : d.has a p := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  have h₅ := pow_le_pow_left₀ (Nat.cast_nonneg _) (gap_bounds (z := p.1) h₁ h₂).1 2
  have h₆ := pow_le_pow_left₀ (Nat.cast_nonneg _) (gap_bounds (z := p.2) h₃ h₄).1 2
  rw [sq_abs] at h₅ h₆
  rw [dist_comm] at hm
  have h₇ := lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d.m)) 2) hd.lower
  rw [mul_pow,dist_sq_coordinates] at h₇
  change (d.m:ℝ)^2*((x.re-p.1)^2+(x.im-p.2)^2) < _ at h₇
  have h : (gap d.m a.1 p.1:ℝ)^2+(gap d.m a.2 p.2:ℝ)^2 < d.q+1 := by
    linarith only [h₅,h₆,h₇]
  exact Nat.le_of_lt_succ (by exact_mod_cast h)

def sites (d : Raster) (r : ℝ) (x : ℂ) : Finset Site :=
  (discSiteFinset x (1.02*r)).filter (fun p => d.has (d.cell x) p)

theorem mem_sites (hd : d.Fits r) {p : Site} :
    p ∈ d.sites r x ↔ d.has (d.cell x) p := by
  rw [sites,mem_filter,mem_discSiteFinset,dist_comm]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hd.pos : 0 < (d.m:ℝ))
  linarith only [distance (at_cell d x) h,hd.upper]

def Fits.grants (hd : d.Fits r) (A : Arrangement) : Grants A r where
  pos := hd.positive
  sites e := if e.size = r then d.sites r e.position else ∅
  radius := by
    intro e h
    by_contra hn
    simp [hn] at h
  outer := by
    intro e p hp
    split at hp
    · rw [dist_comm]
      exact mem_discSiteFinset.mp (mem_filter.mp hp).1
    · simp at hp
  covers := by
    intro e he p hp
    rw [ite_eq_left he,mem_sites hd]
    exact contains hd (at_cell _ _) (mem_discSiteFinset.mp hp)

end
end GlobalOptimality.MeshWords.Raster
