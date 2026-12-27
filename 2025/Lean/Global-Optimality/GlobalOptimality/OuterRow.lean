module

public import GlobalOptimality.RowRun

@[expose] public section

namespace GlobalOptimality

/-- The strictly exterior cardinal row and a consecutive run whose
midpoint is within half a lattice spacing of the vertical axis. -/
theorem outer_row_sites (c : ℂ) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ∃ X Y : ℤ,
      let gap := (Y : ℝ)-c.im-r
      let site := fun i : ℕ => grid (X+(i:ℤ)) Y-c
      0 < gap ∧ gap ≤ 1 ∧
      (∀ i ≤ n, r < ‖site i‖ ∧ ‖site i‖-r ≤ gap+((n:ℝ)+1)^2/(8*r)) ∧
      (∀ i : ℕ, dist (site i) (site (i+1)) = 1) ∧
      dist (site 0) (site n) = n ∧
      dist (point (((site 0).re+(site n).re)/2) (((site 0).im+(site n).im)/2)) 0 - r
        ≤ gap+1/(8*r) := by
  let X := ⌊c.re-(n:ℝ)/2+1/2⌋
  let Y := ⌊c.im+r⌋+1
  let gap := (Y : ℝ)-c.im-r
  let site := fun i : ℕ => grid (X+(i:ℤ)) Y-c
  have hxl : (X:ℝ) ≤ c.re-(n:ℝ)/2+1/2 := Int.floor_le _
  have hxh : c.re-(n:ℝ)/2+1/2 < (X:ℝ)+1 := Int.lt_floor_add_one _
  have hyl := Int.floor_le (c.im+r)
  have hyh := Int.lt_floor_add_one (c.im+r)
  have hg : 0 < gap := by
    dsimp [gap,Y]
    push_cast
    linarith
  have hg' : gap ≤ 1 := by
    dsimp [gap,Y]
    push_cast
    linarith
  have hsite (i : ℕ) : site i = point ((X:ℝ)+i-c.re) (r+gap) := by
    apply Complex.ext
    · simp [site,grid,point]
    · change (Y:ℝ)-c.im = r+gap
      dsimp [gap]
      ring
  have hdist (i j : ℕ) : dist (site i) (site j)^2 = ((i:ℝ)-j)^2 := by
    rw [hsite i,hsite j,dist_point_sq]
    ring
  refine ⟨X,Y,hg,hg',?_,?_,?_,?_⟩
  · intro i hi
    change r < ‖site i‖ ∧ ‖site i‖-r ≤ _
    rw [hsite]
    let x := (X:ℝ)+i-c.re
    have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
    have hit : (0:ℝ) ≤ i := by positivity
    have hxl' : -(((n:ℝ)+1)/2) ≤ x := by dsimp [x]; linarith
    have hxh' : x ≤ ((n:ℝ)+1)/2 := by dsimp [x]; linarith
    have hrn : 0 ≤ ((n:ℝ)+1)/2 := by positivity
    have hxabs : |x| ≤ ((n:ℝ)+1)/2 := abs_le.mpr ⟨hxl',hxh'⟩
    have hsquare : x^2 ≤ (((n:ℝ)+1)/2)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hxabs 2
    constructor
    · have hsq := dist_sq_coordinates (point x (r+gap)) 0
      change dist (point x (r+gap)) 0 ^ 2 = (x-0)^2+(r+gap-0)^2 at hsq
      have hpos : 0 ≤ ‖point x (r+gap)‖ := norm_nonneg _
      rw [dist_zero_right] at hsq
      by_contra! hb
      have hpow := pow_le_pow_left₀ hpos hb 2
      nlinarith [sq_nonneg x, mul_pos hr hg]
    · have h := outer_row_height (x := x) hr hg.le
      rw [dist_zero_right] at h
      have hb := div_le_div_of_nonneg_right hsquare (show 0 ≤ 2*r by positivity)
      have he : (((n:ℝ)+1)/2)^2/(2*r) = ((n:ℝ)+1)^2/(8*r) := by ring
      linarith
  · intro i
    change dist (site i) (site (i+1)) = 1
    have h := hdist i (i+1)
    push_cast at h
    have h' : ((i:ℝ)-((i:ℝ)+1))^2 = 1 := by ring
    rw [h'] at h
    nlinarith [dist_nonneg (x := site i) (y := site (i+1))]
  · change dist (site 0) (site n) = n
    have h := hdist 0 n
    norm_num at h
    have h' : (0:ℝ) ≤ n := by positivity
    nlinarith [dist_nonneg (x := site 0) (y := site n)]
  · change dist (point (((site 0).re+(site n).re)/2)
      (((site 0).im+(site n).im)/2)) 0-r ≤ _
    rw [hsite 0,hsite n]
    let x := ((X:ℝ)-c.re)+(n:ℝ)/2
    have hxe : (((point ((X:ℝ)+(0:ℕ)-c.re) (r+gap)).re+
        (point ((X:ℝ)+n-c.re) (r+gap)).re)/2) = x := by
      simp [x,point]
      ring
    have hye : ((r+gap)+(r+gap))/2 = r+gap := by ring
    rw [hxe]
    change dist (point x (((r+gap)+(r+gap))/2)) 0-r ≤ _
    rw [hye]
    have hxabs : |x| ≤ 1/2 := by
      apply abs_le.mpr
      dsimp [x]
      constructor <;> linarith
    have hsq : x^2 ≤ (1/2:ℝ)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hxabs 2
    have hdiv := div_le_div_of_nonneg_right hsq (show 0 ≤ 2*r by positivity)
    have he : (1/2:ℝ)^2/(2*r) = 1/(8*r) := by ring
    linarith [outer_row_height (x := x) hr hg.le]

end GlobalOptimality

end
