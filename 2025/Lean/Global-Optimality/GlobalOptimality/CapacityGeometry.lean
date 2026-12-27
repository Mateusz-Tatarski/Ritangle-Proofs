module

public import GlobalOptimality.PackingArea

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

open Achievability

namespace GlobalOptimality

noncomputable section

/-- The integer sites of a closed disc, including boundary points. -/
def discSites (c : ℂ) (r : ℝ) : Set (ℤ × ℤ) :=
  {z | dist (grid z.1 z.2) c ≤ r}

theorem discSites_finite (c : ℂ) (r : ℝ) : (discSites c r).Finite := by
  classical
  let B : ℤ := ⌈|c.re|+|c.im|+max 0 r⌉
  have hB : |c.re|+|c.im|+max 0 r ≤ (B:ℝ) := Int.le_ceil _
  let box := (Finset.Icc (-B) B) ×ˢ (Finset.Icc (-B) B)
  refine box.finite_toSet.subset ?_
  intro z hz
  have hz' : dist (grid z.1 z.2) c ≤ r := hz
  have hr : 0 ≤ r := dist_nonneg.trans hz'
  have hdist := pow_le_pow_left₀ dist_nonneg hz' 2
  rw [dist_sq_coordinates] at hdist
  change ((z.1:ℝ)-c.re)^2+((z.2:ℝ)-c.im)^2 ≤ r^2 at hdist
  have hxy (x y : ℝ) (h : x^2+y^2 ≤ r^2) : |x| ≤ r := by
    by_contra! hn
    have hp := pow_lt_pow_left₀ hn hr (by decide : 2 ≠ 0)
    rw [sq_abs] at hp
    nlinarith [sq_nonneg y]
  have hx := abs_le.mp (hxy _ _ hdist)
  have hy := abs_le.mp (hxy ((z.2:ℝ)-c.im) ((z.1:ℝ)-c.re) (by linarith only [hdist]))
  have hzr : -(B:ℝ) ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ B := by
    constructor <;> linarith [hx.1,hx.2,le_abs_self c.re,neg_le_abs c.re,
      abs_nonneg c.im,le_max_right 0 r]
  have hzi : -(B:ℝ) ≤ (z.2:ℝ) ∧ (z.2:ℝ) ≤ B := by
    constructor <;> linarith [hy.1,hy.2,le_abs_self c.im,neg_le_abs c.im,
      abs_nonneg c.re,le_max_right 0 r]
  change z ∈ box
  simp only [box,Finset.mem_product,Finset.mem_Icc]
  exact ⟨by exact_mod_cast hzr,by exact_mod_cast hzi⟩

def discSiteFinset (c : ℂ) (r : ℝ) : Finset (ℤ × ℤ) := (discSites_finite c r).toFinset

theorem mem_discSiteFinset {c : ℂ} {r : ℝ} {z : ℤ × ℤ} :
    z ∈ discSiteFinset c r ↔ dist (grid z.1 z.2) c ≤ r := by
  simp [discSiteFinset,discSites]

/-- Each real point belongs to the unit tile of an integer site. -/
theorem unit_tile_covers (p : ℂ) : ∃ z : ℤ × ℤ, p ∈ rectangle 1 1 (grid z.1 z.2) := by
  let a := ⌊p.re+1/2⌋
  let b := ⌊p.im+1/2⌋
  refine ⟨(a,b),?_⟩
  change ((a:ℝ)-1/2 ≤ p.re ∧ p.re < (a:ℝ)+1/2) ∧
    ((b:ℝ)-1/2 ≤ p.im ∧ p.im < (b:ℝ)+1/2)
  have ha : (a:ℝ) ≤ p.re+1/2 := Int.floor_le _
  have ha' : p.re+1/2 < (a:ℝ)+1 := Int.lt_floor_add_one _
  have hb : (b:ℝ) ≤ p.im+1/2 := Int.floor_le _
  have hb' : p.im+1/2 < (b:ℝ)+1 := Int.lt_floor_add_one _
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem unit_tile_dist_le_one {p : ℂ} {z : ℤ × ℤ}
    (hp : p ∈ rectangle 1 1 (grid z.1 z.2)) :
    dist p (grid z.1 z.2) ≤ 1 := by
  have h := rectangle_dist hp
  nlinarith [dist_nonneg (x := p) (y := grid z.1 z.2)]

/-- Union of the unit tiles attached to the sites of one closed disc. -/
def discSiteTiles (c : ℂ) (r : ℝ) : Set ℂ :=
  ⋃ z ∈ discSiteFinset c r, rectangle 1 1 (grid z.1 z.2)

theorem discSiteTiles_volume_le (c : ℂ) (r : ℝ) :
    volume (discSiteTiles c r) ≤ ((discSiteFinset c r).card : ℝ≥0∞) := by
  unfold discSiteTiles
  calc
    _ ≤ ∑ z ∈ discSiteFinset c r, volume (rectangle 1 1 (grid z.1 z.2)) :=
      measure_biUnion_finset_le _ _
    _ = _ := by simp [rectangle_volume zero_le_one zero_le_one]

/-- A direct capacity estimate from unit tiles. It is valid for every real
centre and every nonnegative radius. -/
theorem discSiteFinset_card_le_tile_area (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ((discSiteFinset c r).card : ℝ) ≤ Real.pi*(r+Real.sqrt (1/2))^2 := by
  let h := Real.sqrt (1/2)
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hsub : discSiteTiles c r ⊆ Metric.closedBall c (r+h) := by
    intro p hp
    simp only [discSiteTiles,mem_iUnion] at hp
    obtain ⟨z,hz,hzp⟩ := hp
    have hs := rectangle_dist hzp
    have hsh : h^2 = 1/2 := Real.sq_sqrt (by norm_num)
    have hdist : dist p (grid z.1 z.2) ≤ h := by
      by_contra! hbad
      have hh' := pow_lt_pow_left₀ hbad hh (by decide : 2 ≠ 0)
      linarith only [hs,hsh,hh']
    have hzc := mem_discSiteFinset.mp hz
    exact (dist_triangle p (grid z.1 z.2) c).trans (by linarith)
  have hmeas := measure_mono (μ := volume) hsub
  unfold discSiteTiles at hmeas
  rw [union_rectangle_volume (discSiteFinset c r) (fun z => grid z.1 z.2)
    (by norm_num) (by norm_num) (fun i _ j _ hij => grid_rectangle_disjoint i j hij),
    metric_closedBall_area c (add_nonneg hr hh)] at hmeas
  have he : (1:ℝ)*1=1 := by norm_num
  rw [he,mul_one] at hmeas
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmeas

end

end GlobalOptimality

end
