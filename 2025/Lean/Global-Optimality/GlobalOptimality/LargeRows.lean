import GlobalOptimality.Result
import GlobalOptimality.ArrangementRows

/-! # The large-radius row obstruction

On a horizontal chord of a disc of radius at least 900, two runs of
consecutive lattice sites lie just outside its boundary. One run cannot
have a large owner. On that run, a middle owner would have to cover too
many sites. Finally, three small owners have insufficient separation.
-/

namespace GlobalOptimality
namespace LargeRows

/-- Squared deviation of the projected centre of a shrunken owner.
The excess u above the tangency distance is kept in the estimate. -/
private theorem deviation {R a e u : ℝ} {x c : ℂ}
    (hR : 0 < R) (he : 0 ≤ e) (hea : e ≤ a)
    (hu : 0 ≤ u) (hx : R ≤ ‖x‖) (hxe : ‖x‖ ≤ R + e)
    (hc : ‖c‖ = R + a + u) (hcov : dist x c ≤ a) :
    dist (radialProjection R x) (radialProjection R c) ^ 2 ≤
      e * (2 * a - e) - 2 * (a - e) * u - u ^ 2 := by
  have ha : 0 ≤ a := he.trans hea
  have hcx : 0 < ‖c‖ := by rw [hc]; positivity
  have hx' : 0 < ‖x‖ := hR.trans_le hx
  have hdiff : 0 ≤ a + u - e := by linarith
  have hd : a + u - e ≤ ‖c‖ - ‖x‖ := by linarith
  have hds := pow_le_pow_left₀ hdiff hd 2
  have hcs := pow_le_pow_left₀ dist_nonneg hcov 2
  have hscale := mul_le_mul hx (show R ≤ ‖c‖ by linarith) hR.le hx'.le
  have hid := radial_projection_pair_identity R x c hx' hcx
  let D := dist (radialProjection R x) (radialProjection R c)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
  have hmul := mul_le_mul_of_nonneg_right hscale (sq_nonneg D)
  have hsub : dist x c ^ 2 - (‖x‖ - ‖c‖) ^ 2 ≤
      e * (2 * a - e) - 2 * (a - e) * u - u ^ 2 := by
    nlinarith only [hds, hcs]
  change (‖x‖ * ‖c‖) * D ^ 2 = _ at hid
  linarith only [hid, hmul, mul_le_mul_of_nonneg_left hsub (sq_nonneg R)]

private theorem scale {R a b u v : ℝ} (hR : 900 ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha' : a + u ≤ 21) (hb' : b + v ≤ 21) :
    (R + a + u) * (R + b + v) ≤
      R ^ 2 * ((1 + a / 900) * (1 + b / 900) + (u + v) / 800) := by
  have hR' : 0 < R := by linarith
  have h₁ : R + a ≤ R * (1 + a / 900) := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) ha]
  have h₂ : R + b ≤ R * (1 + b / 900) := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) hb]
  have hbase := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have h₃ : R + b + v ≤ R ^ 2 / 800 := by nlinarith
  have h₄ : R + a ≤ R ^ 2 / 800 := by nlinarith
  nlinarith only [hbase, mul_le_mul_of_nonneg_left h₃ hu, mul_le_mul_of_nonneg_left h₄ hv]

/-- A squared-distance test for unlike radii. The loss from the radial
displacements of both centres is paid by the reduction in their deviations. -/
private theorem pay {a b e f E F u v X Y D B : ℝ}
    (hab : b ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hD : 0 ≤ D)
    (hX₂ : X ^ 2 ≤ E ^ 2 - 2 * (a - e) * u - u ^ 2)
    (hY₂ : Y ^ 2 ≤ F ^ 2 - 2 * (b - f) * v - v ^ 2)
    (ha : 0 ≤ E) (hb : 0 ≤ F)
    (he : e ≤ a) (hf : f ≤ b)
    (hk : 2 * (a - e) ≥ 2 * E * 0.4)
    (hl : 2 * (b - f) ≥ 2 * F * 0.08)
    (hD' : D ≤ 1 + X + Y) (hW : (1 + E + F) ^ 2 ≤ 80)
    (hleft : 2 * (a - e) + 0.8 ≥ 2 * (a - b) + 0.1)
    (hright : 2 * (b - f) + 0.16 ≥ 0.1)
    (hB : 1 ≤ B) (hcut : B * (1 + E + F) ^ 2 < 4 * a * b) :
    (B + (u + v) / 800) * D ^ 2 + (a + u - b - v) ^ 2 < (a + b) ^ 2 := by
  have hX' : X ≤ E := by nlinarith [mul_nonneg (sub_nonneg.mpr he) hu, sq_nonneg u]
  have hY' : Y ≤ F := by nlinarith [mul_nonneg (sub_nonneg.mpr hf) hv, sq_nonneg v]
  have hXdiff : 0.4 * u ≤ E - X := by
    have h₁ := mul_le_mul_of_nonneg_right hk hu
    have h₂ := mul_nonneg (sub_nonneg.mpr hX') (sub_nonneg.mpr hX')
    have h₃ : 2 * E * (0.4 * u) ≤ 2 * E * (E - X) := by nlinarith
    by_cases he' : E = 0
    · nlinarith [mul_nonneg (sub_nonneg.mpr he) hu]
    exact le_of_mul_le_mul_left h₃ (mul_pos (by norm_num) (lt_of_le_of_ne ha (Ne.symm he')))
  have hYdiff : 0.08 * v ≤ F - Y := by
    have h₁ := mul_le_mul_of_nonneg_right hl hv
    have h₂ := mul_nonneg (sub_nonneg.mpr hY') (sub_nonneg.mpr hY')
    have h₃ : 2 * F * (0.08 * v) ≤ 2 * F * (F - Y) := by nlinarith
    by_cases hf' : F = 0
    · nlinarith [mul_nonneg (sub_nonneg.mpr hf) hv]
    exact le_of_mul_le_mul_left h₃ (mul_pos (by norm_num) (lt_of_le_of_ne hb (Ne.symm hf')))
  have hD₂ := pow_le_pow_left₀ hD hD' 2
  have hprod := mul_le_mul hX' hY' hY ha
  have hdiff : D ^ 2 ≤ (1 + E + F) ^ 2 -
      (2 * (a - e) + 0.8) * u - u ^ 2 - (2 * (b - f) + 0.16) * v - v ^ 2 := by
    linarith only [hD₂, hprod, hXdiff, hYdiff, hX₂, hY₂]
  have hDW := pow_le_pow_left₀ hD (show D ≤ 1 + E + F by linarith) 2
  have hB₁ := mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hDW)
  have hB₂ := mul_le_mul_of_nonneg_left (hDW.trans hW) (add_nonneg hu hv)
  have hp := mul_le_mul_of_nonneg_right hleft hu
  have hq := mul_le_mul_of_nonneg_right hright hv
  linarith only [hcut, hdiff, hB₁, hB₂, hp, hq, mul_nonneg (sub_nonneg.mpr hab) hv,
    mul_nonneg hu hv]

private theorem switch {R a b e f E F : ℝ} {x y c d : ℂ}
    (hR : 900 ≤ R) (hab : b ≤ a)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hea : e ≤ a) (hfb : f ≤ b)
    (ha' : a + e ≤ 21) (hb' : b + f ≤ 21)
    (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hE₂ : e * (2 * a - e) ≤ E ^ 2) (hF₂ : f * (2 * b - f) ≤ F ^ 2)
    (hk : 2 * (a - e) ≥ 2 * E * 0.4) (hl : 2 * (b - f) ≥ 2 * F * 0.08)
    (hW : (1 + E + F) ^ 2 ≤ 80)
    (hleft : 2 * (a - e) + 0.8 ≥ 2 * (a - b) + 0.1)
    (hright : 2 * (b - f) + 0.16 ≥ 0.1)
    (hcut : (1 + a / 900) * (1 + b / 900) * (1 + E + F) ^ 2 < 4 * a * b)
    (hx : R ≤ ‖x‖) (hy : R ≤ ‖y‖) (hxe : ‖x‖ ≤ R + e) (hyf : ‖y‖ ≤ R + f)
    (hxy : dist x y ≤ 1) (hc : R + a ≤ ‖c‖) (hd : R + b ≤ ‖d‖)
    (hxc : dist x c ≤ a) (hyd : dist y d ≤ b)
    (hsep : a + b ≤ dist c d) : False := by
  have hR' : 0 < R := by linarith
  have ha : 0 ≤ a := he.trans hea
  have hb : 0 ≤ b := hf.trans hfb
  let u := ‖c‖ - (R + a)
  let v := ‖d‖ - (R + b)
  have hu : 0 ≤ u := sub_nonneg.mpr hc
  have hv : 0 ≤ v := sub_nonneg.mpr hd
  have hue : u ≤ e := by
    have h := norm_le_insert' c x
    rw [← dist_eq_norm, dist_comm c x] at h
    dsimp [u]
    linarith
  have hvf : v ≤ f := by
    have h := norm_le_insert' d y
    rw [← dist_eq_norm, dist_comm d y] at h
    dsimp [v]
    linarith
  have hcu : ‖c‖ = R + a + u := by dsimp [u]; ring
  have hdv : ‖d‖ = R + b + v := by dsimp [v]; ring
  have hxc' := deviation hR' he hea hu hx hxe hcu hxc
  have hyd' := deviation hR' hf hfb hv hy hyf hdv hyd
  have hxy' := radial_projection_dist_le hR' hR'.le hx hy
  rw [div_self hR'.ne', one_mul] at hxy'
  let D := dist (radialProjection R c) (radialProjection R d)
  let B := (1 + a / 900) * (1 + b / 900)
  have hD' : D ≤ 1 + dist (radialProjection R x) (radialProjection R c) +
      dist (radialProjection R y) (radialProjection R d) := by
    dsimp [D]
    linarith only [hxy, hxy', dist_comm (radialProjection R c) (radialProjection R x),
      dist_triangle (radialProjection R c) (radialProjection R x) (radialProjection R d),
      dist_triangle (radialProjection R x) (radialProjection R y) (radialProjection R d)]
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [mul_nonneg ha hb]
  have hpay := pay hab hu hv dist_nonneg dist_nonneg dist_nonneg
    (by linarith only [hxc', hE₂]) (by linarith only [hyd', hF₂]) hE hF hea hfb
    hk hl hD' hW hleft hright hB hcut
  have hscale := scale hR ha hb hu hv (by linarith) (by linarith)
  have hid := radial_projection_pair_identity R c d (by linarith) (by linarith)
  change (‖c‖ * ‖d‖) * D ^ 2 = _ at hid
  rw [← hcu, ← hdv] at hscale
  change ‖c‖ * ‖d‖ ≤ R ^ 2 * (B + (u + v) / 800) at hscale
  have hmul := mul_le_mul_of_nonneg_right hscale (sq_nonneg D)
  have hsq := pow_le_pow_left₀ (add_nonneg ha hb) hsep 2
  have hbad : dist c d ^ 2 ≤ (B + (u + v) / 800) * D ^ 2 + (a + u - b - v) ^ 2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR')
    rw [hcu, hdv] at hid
    linarith only [hid, hmul]
  exact (hpay.trans_le hsq).not_ge hbad


private structure Row (A : Arrangement) (d : DiscAddress A) where
  large : 900 ≤ d.size
  sign : ℝ
  unit : sign ^ 2 = 1
  depth : ℝ
  depth_pos : 0 < depth
  depth_le : depth ≤ 1
  half : ℝ
  half_pos : 0 ≤ half
  half_sq : half ^ 2 = 2 * d.size * depth - depth ^ 2
  offset : ℝ
  offset_pos : 0 < offset
  offset_le : offset ≤ 1
  site : ℕ → ℂ
  re : ∀ i, (site i).re = sign * (half + offset + i)
  im : ∀ i, (site i).im = d.size - depth
  owner : ℕ → DiscAddress A
  covers : ∀ i, dist (site i) ((owner i).position - d.position) ≤ (owner i).size

variable {A : Arrangement} {d : DiscAddress A}

private theorem make_row (d : DiscAddress A) (hd : 900 ≤ d.size) (s : ℤ)
    (hs : (s : ℝ) ^ 2 = 1) :
    ∃ row : Row A d, row.sign = s ∧
      row.depth = d.position.im + d.size - ((⌈d.position.im + d.size⌉ - 1 : ℤ) : ℝ) ∧
      row.half = Real.sqrt (2 * d.size * row.depth - row.depth ^ 2) := by
  let Y := ⌈d.position.im + d.size⌉ - 1
  let t := d.position.im + d.size - (Y : ℝ)
  let h := Real.sqrt (2 * d.size * t - t ^ 2)
  let B := (s : ℝ) * d.position.re + h
  let X := ⌊B⌋ + 1
  let o := (X : ℝ) - B
  have ht : 0 < t := by
    dsimp [t, Y]
    push_cast
    linarith [Int.ceil_lt_add_one (d.position.im + d.size)]
  have ht' : t ≤ 1 := by
    dsimp [t, Y]
    push_cast
    linarith [Int.le_ceil (d.position.im + d.size)]
  have ho : 0 < o := by
    dsimp [o, X]
    push_cast
    linarith [Int.lt_floor_add_one B]
  have ho' : o ≤ 1 := by
    dsimp [o, X]
    push_cast
    linarith [Int.floor_le B]
  have hh : h ^ 2 = 2 * d.size * t - t ^ 2 :=
    Real.sq_sqrt (by nlinarith [mul_nonneg ht.le (show 0 ≤ d.size - t by linarith)])
  choose owners hc using fun i : ℕ => A.covered_by_address (s * (X + i)) Y
  let z (i : ℕ) := grid (s * (X + i)) Y - d.position
  have hz (i : ℕ) : (z i).re = (s : ℝ) * (h + o + i) := by
    simp [z, grid, point, o, B]
    linear_combination d.position.re * hs
  have hzim (i : ℕ) : (z i).im = d.size - t := by
    simp [z, grid, point, t]
    ring
  have hcov (i : ℕ) : dist (z i) ((owners i).position - d.position) ≤ (owners i).size := by
    dsimp [z]
    rw [dist_sub_right]
    exact hc i
  exact ⟨⟨hd, s, hs, t, ht, ht', h, Real.sqrt_nonneg _, hh, o, ho, ho', z, hz, hzim,
    owners, hcov⟩, rfl, rfl, rfl⟩

private theorem Row.x_sq (row : Row A d) (x : ℝ) :
    (row.sign * x) ^ 2 = x ^ 2 := by rw [mul_pow, row.unit, one_mul]

private theorem Row.site_norm_sq (row : Row A d) (i : ℕ) :
    ‖row.site i‖ ^ 2 = (row.half + row.offset + i) ^ 2 + (d.size - row.depth) ^ 2 := by
  rw [← dist_zero_right, dist_sq_coordinates, row.re, row.im]
  simp only [Complex.zero_re, Complex.zero_im, sub_zero, row.x_sq]

private theorem Row.exterior (row : Row A d) (i : ℕ) : d.size < ‖row.site i‖ := by
  have hh := row.half_pos
  have ho := row.offset_pos
  have h : 0 < row.offset + (i : ℝ) := by positivity
  by_contra! hbad
  nlinarith [row.site_norm_sq i, row.half_sq, mul_nonneg hh h.le,
    sq_pos_of_pos h, pow_le_pow_left₀ (norm_nonneg _) hbad 2]

private theorem Row.distinct (row : Row A d) (i : ℕ) : row.owner i ≠ d := by
  intro he
  have h := row.covers i
  rw [he, sub_self, dist_zero_right] at h
  exact (row.exterior i).not_ge h

private theorem Row.separation (row : Row A d) (i : ℕ) :
    d.size + (row.owner i).size ≤ ‖(row.owner i).position - d.position‖ := by
  rw [← dist_eq_norm, add_comm]
  exact DiscAddress.separation (row.distinct i)

private theorem Row.distance (row : Row A d) (i j : ℕ) :
    dist (row.site i) (row.site j) ^ 2 = ((i : ℝ) - j) ^ 2 := by
  rw [dist_sq_coordinates, row.re, row.re, row.im, row.im, sub_self, zero_pow (by decide), add_zero,
    ← mul_sub, row.x_sq]
  ring

private theorem Row.adjacent (row : Row A d) (i : ℕ) :
    dist (row.site i) (row.site (i+1)) ≤ 1 := by
  have h := row.distance i (i+1)
  push_cast at h
  nlinarith

private theorem Row.shrunk (row : Row A d) (i : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hsize : a ≤ (row.owner i).size) :
    ∃ c : ℂ, dist c ((row.owner i).position - d.position) ≤ (row.owner i).size - a ∧
      dist (row.site i) c ≤ a ∧ d.size + a ≤ ‖c‖ := by
  obtain ⟨c, hc, hcov⟩ := shrink_toward ((row.owner i).position - d.position)
    (row.site i) ha hsize (le_refl (0:ℝ)) (by simpa using row.covers i)
  refine ⟨c, hc, by simpa using hcov, ?_⟩
  have h := norm_le_insert' ((row.owner i).position - d.position) c
  rw [← dist_eq_norm ((row.owner i).position - d.position) c, dist_comm _ c] at h
  linarith [row.separation i]

private theorem Row.half_le (row : Row A d) : row.half ≤ 1.415 * Real.sqrt d.size := by
  have hR := row.large
  have ht := row.depth_le
  have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ d.size by linarith)
  have hs := Real.sq_sqrt (show 0 ≤ d.size by linarith)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [row.half_sq, sq_nonneg row.depth]

private theorem Row.height_bound (row : Row A d) {u : ℝ} (hu : 0 ≤ u) :
    let x := point (row.sign * (row.half + u)) (d.size - row.depth)
    ‖x‖ - d.size ≤ 1.415 * u / Real.sqrt d.size + u ^ 2 / (2 * d.size) := by
  intro x
  have hR := row.large
  have hR' : 0 < d.size := by linarith
  have hs : 0 < Real.sqrt d.size := by positivity
  have hsq := Real.sq_sqrt hR'.le
  have hx : ‖x‖ ^ 2 = (row.half + u) ^ 2 + (d.size - row.depth) ^ 2 := by
    rw [← dist_zero_right, dist_sq_coordinates]
    simp only [x, point, Complex.zero_re, Complex.zero_im, sub_zero, row.x_sq]
  have h := mul_le_mul_of_nonneg_right row.half_le hu
  have h₁ : 2 * d.size * (‖x‖ - d.size) ≤
      2 * 1.415 * Real.sqrt d.size * u + u ^ 2 := by
    nlinarith only [hx, row.half_sq, h, sq_nonneg (‖x‖ - d.size)]
  have h₂ : 2 * d.size * (1.415 * u / Real.sqrt d.size + u ^ 2 / (2 * d.size)) =
      2 * 1.415 * Real.sqrt d.size * u + u ^ 2 := by
    field_simp
    linear_combination -2 * 1.415 * u * hsq
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * d.size)
  exact h₁.trans_eq h₂.symm

private theorem Row.site_height (row : Row A d) (i : ℕ) :
    (‖row.site i‖ - d.size) * Real.sqrt d.size ≤
      1.415 * ((i : ℝ) + 1) + ((i : ℝ) + 1) ^ 2 / 60 := by
  have hR := row.large
  have hR' : 0 < d.size := by linarith
  have hs : 30 ≤ Real.sqrt d.size := by
    apply Real.le_sqrt_of_sq_le
    linarith
  let u := row.offset + (i : ℝ)
  have hu : 0 ≤ u := add_nonneg row.offset_pos.le (Nat.cast_nonneg _)
  have hu' : u ≤ (i : ℝ) + 1 := by dsimp [u]; linarith [row.offset_le]
  have hx := row.height_bound hu
  have he : row.site i = point (row.sign * (row.half + u)) (d.size - row.depth) := by
    apply Complex.ext
    · rw [row.re]
      dsimp [u, point]
      ring
    · rw [row.im]
      rfl
  rw [← he] at hx
  have hmul := mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg d.size)
  have hsq := Real.sq_sqrt hR'.le
  have hdiv : u ^ 2 / (2 * d.size) * Real.sqrt d.size ≤ ((i : ℝ) + 1) ^ 2 / 60 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hu' 2) (Real.sqrt_nonneg d.size)
    have h₂ := mul_le_mul_of_nonneg_left (show 30 * Real.sqrt d.size ≤ d.size by nlinarith)
      (sq_nonneg ((i : ℝ) + 1))
    nlinarith only [h₁, h₂]
  rw [add_mul, div_mul_cancel₀ _ (Real.sqrt_pos.2 hR').ne'] at hmul
  linarith

private theorem Row.height_lt (row : Row A d) (i : ℕ) {e : ℝ}
    (h : 1.415 * ((i : ℝ) + 1) + ((i : ℝ) + 1) ^ 2 / 60 ≤ 30 * e) :
    ‖row.site i‖ ≤ d.size + e := by
  have hs : 30 ≤ Real.sqrt d.size := by
    apply Real.le_sqrt_of_sq_le
    linarith [row.large]
  have hmul := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr (row.exterior i).le)
  linarith [row.site_height i]

private theorem Row.midpoint (row : Row A d) (i : ℕ) {e : ℝ}
    (h : 1.415 * (1 + (i : ℝ) / 2) / 30 + (1 + (i : ℝ) / 2) ^ 2 / 1800 ≤ e) :
    dist (point (((row.site 0).re + (row.site i).re) / 2)
      (((row.site 0).im + (row.site i).im) / 2)) 0 ≤ d.size + e := by
  let u := row.offset + (i : ℝ) / 2
  have hu : 0 ≤ u := add_nonneg row.offset_pos.le (by positivity)
  have hu' : u ≤ 1 + (i : ℝ) / 2 := by dsimp [u]; linarith [row.offset_le]
  have hR := row.large
  have hs : 30 ≤ Real.sqrt d.size := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have hx := row.height_bound hu
  have h₁ := div_le_div₀
    (by positivity) (show 1.415 * u ≤ 1.415 * (1 + (i : ℝ) / 2) by linarith)
    (by norm_num : (0:ℝ) < 30) hs
  have h₂ := div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hu hu' 2) (by norm_num : (0:ℝ) < 1800)
    (show 1800 ≤ 2 * d.size by linarith)
  rw [dist_zero_right]
  have heq : point (((row.site 0).re + (row.site i).re) / 2)
      (((row.site 0).im + (row.site i).im) / 2) =
      point (row.sign * (row.half + u)) (d.size - row.depth) := by
    apply Complex.ext <;> simp [row.re, row.im, point, u]; ring
  rw [heq]
  linarith


/-- A disc cannot contain two sites on opposite sides of the same chord.
Their connecting segment would meet the interior of the large disc. -/
private theorem no_common (left right : Row A d) (i j : ℕ)
    (hl : left.sign = -1) (hr : right.sign = 1) (ht : left.depth = right.depth) :
    left.owner i ≠ right.owner j := by
  intro he
  let p := (left.owner i).position - d.position
  let t := (left.owner i).size
  let x := left.site i
  let y := right.site j
  have hx : x.re < 0 := by
    dsimp [x]
    rw [left.re, hl]
    linarith [left.half_pos, left.offset_pos, Nat.cast_nonneg (α := ℝ) i]
  have hy : 0 < y.re := by
    dsimp [y]
    rw [right.re, hr]
    linarith [right.half_pos, right.offset_pos, Nat.cast_nonneg (α := ℝ) j]
  have hxy : x.im = y.im := by dsimp [x, y]; rw [left.im, right.im, ht]
  have h₁ : dist x p ≤ t := left.covers i
  have h₂ : dist y p ≤ t := by
    dsimp [y, p, t]
    rw [he]
    exact right.covers j
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
  rw [dist_sq_coordinates] at h₃ h₄
  rw [← hxy] at h₄
  have hmid : dist (point 0 x.im) p ≤ t := by
    have hsq : dist (point 0 x.im) p ^ 2 ≤ t ^ 2 := by
      rw [dist_sq_coordinates]
      change (0 - p.re) ^ 2 + (x.im - p.im) ^ 2 ≤ _
      apply le_of_mul_le_mul_left _ (show 0 < y.re - x.re by linarith)
      nlinarith only [mul_le_mul_of_nonneg_left h₃ hy.le,
        mul_le_mul_of_nonneg_left h₄ (neg_nonneg.mpr hx.le),
        mul_nonneg (mul_nonneg (neg_nonneg.mpr hx.le) hy.le)
          (sub_nonneg.mpr (show x.re ≤ y.re by linarith))]
    exact le_of_sq_le_sq hsq (dist_nonneg.trans h₁)
  have hR := left.large
  have ht' : 0 < x.im := by dsimp [x]; rw [left.im]; linarith [left.depth_le]
  have hnorm : dist (point 0 x.im) 0 < d.size := by
    have h := dist_sq_coordinates (point 0 x.im) 0
    change dist (point 0 x.im) 0 ^ 2 = (0 - 0) ^ 2 + (x.im - 0) ^ 2 at h
    have h' : x.im < d.size := by dsimp [x]; rw [left.im]; linarith [left.depth_pos]
    nlinarith
  have hsep : d.size + t ≤ dist p 0 := by rw [dist_zero_right]; exact left.separation i
  linarith [dist_triangle p (point 0 x.im) 0, dist_comm p (point 0 x.im)]

private theorem across (left right : Row A d) (i j : ℕ)
    (hl : left.sign = -1) (hr : right.sign = 1) (ht : left.depth = right.depth) :
    dist (left.site i) (right.site j) ≤
      2 * 1.415 * Real.sqrt d.size + (i : ℝ) + j + 2 := by
  have h := dist_sq_coordinates (left.site i) (right.site j)
  rw [left.re, right.re, left.im, right.im, ht, hl, hr] at h
  have hh := left.half_pos
  have hh' := right.half_pos
  have ho := left.offset_pos
  have ho' := right.offset_pos
  have hdist : dist (left.site i) (right.site j) ≤
      left.half + left.offset + i + (right.half + right.offset + j) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h]
  linarith [left.half_le, right.half_le, left.offset_le, right.offset_le]

/-- Projecting onto the radius R + a controls the separation of two
owners of radius at least a. Here a grows like the square root of R. -/
private theorem high_owner (row : Row A d) (i : ℕ) {q M E : ℝ}
    (hq : 0 < q) (hE : 0 ≤ E)
    (h₁ : 1.415 * ((i : ℝ) + 1) + ((i : ℝ) + 1) ^ 2 / 60 ≤ M)
    (h₂ : M ≤ 900 * q)
    (h₃ : (1 + q / 30) * (2 * q * M) ≤ 900 * E ^ 2)
    (ha : q * Real.sqrt d.size ≤ (row.owner i).size) :
    ∃ c : ℂ, dist c ((row.owner i).position - d.position) ≤
      (row.owner i).size - q * Real.sqrt d.size ∧
      dist c (radialProjection (d.size + q * Real.sqrt d.size) (row.site i)) ≤
      E * Real.sqrt d.size := by
  let R := d.size
  let L := Real.sqrt R
  let a := q * L
  let e := ‖row.site i‖ - R
  have hR : 900 ≤ R := row.large
  have hR' : 0 < R := by linarith
  have hL : 30 ≤ L := Real.le_sqrt_of_sq_le (by linarith)
  have hL' : 0 < L := by linarith
  have hsq : L ^ 2 = R := Real.sq_sqrt hR'.le
  have ha' : 0 ≤ a := by dsimp [a]; positivity
  have he : 0 ≤ e := sub_nonneg.mpr (row.exterior i).le
  have he' : e * L ≤ M := (row.site_height i).trans h₁
  have hea : e ≤ a := by
    apply le_of_mul_le_mul_right _ hL'
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_left hR hq.le]
  obtain ⟨c, hc, hxc, hcn⟩ := row.shrunk i ha' ha
  refine ⟨c, hc, ?_⟩
  change dist c (radialProjection (R + a) (row.site i)) ≤ E * L
  have hdev := shrunken_radial_error hR' he hea
    (show ‖row.site i‖ = R + e by dsimp [e]; ring) hcn
    (by rw [dist_comm]; exact hxc)
  have hfrac : (R + a) / (R + e) ≤ 1 + q / 30 := by
    apply (div_le_iff₀ (by positivity : 0 < R + e)).mpr
    dsimp [a]
    nlinarith [mul_nonneg hq.le he, mul_le_mul_of_nonneg_left
      (show 30 * L ≤ R by nlinarith) hq.le]
  have hbound : 2 * a * e - e ^ 2 ≤ 2 * q * M := by
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_left he' hq.le, sq_nonneg e]
  have hmul := mul_le_mul hfrac hbound
    (show 0 ≤ 2 * a * e - e ^ 2 by nlinarith [mul_nonneg he (sub_nonneg.mpr hea)])
    (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hdev, hmul, h₃, mul_le_mul_of_nonneg_left hR (sq_nonneg E),
    congrArg (fun x : ℝ => E ^ 2 * x) hsq]

set_option maxHeartbeats 500000 in
private theorem free_side (d : DiscAddress A) (hd : 900 ≤ d.size) (n : ℕ) {q M E : ℝ}
    (hq : 0 < q) (hE : 0 ≤ E)
    (h₁ : 1.415 * ((n : ℝ) + 1) + ((n : ℝ) + 1) ^ 2 / 60 ≤ M)
    (h₂ : M ≤ 900 * q)
    (h₃ : (1 + q / 30) * (2 * q * M) ≤ 900 * E ^ 2)
    (hcut : (1 + q / 30) * (2 * 1.415 + 2 * ((n : ℝ) + 1) / 30) + 2 * E < 2 * q) :
    ∃ row : Row A d, ∀ i ≤ n, (row.owner i).size < q * Real.sqrt d.size := by
  obtain ⟨left, hl, hlt, _⟩ := make_row d hd (-1) (by norm_num)
  obtain ⟨right, hr, hrt, _⟩ := make_row d hd 1 (by norm_num)
  norm_num at hl hr
  have ht := hlt.trans hrt.symm
  by_cases hleft : ∀ i ≤ n, (left.owner i).size < q * Real.sqrt d.size
  · exact ⟨left, hleft⟩
  refine ⟨right, ?_⟩
  push Not at hleft
  obtain ⟨i, hi, hai⟩ := hleft
  intro j hj
  by_contra! haj
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have haux (l : ℕ) (hl' : (l : ℝ) ≤ n) :
      1.415 * ((l : ℝ) + 1) + ((l : ℝ) + 1) ^ 2 / 60 ≤ M := by
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (l : ℝ) + 1)
      (show (l : ℝ) + 1 ≤ n + 1 by linarith) 2]
  obtain ⟨c, hc, hxc⟩ := high_owner left i hq hE (haux i hi') h₂ h₃ hai
  obtain ⟨p, hp, hyp⟩ := high_owner right j hq hE (haux j hj') h₂ h₃ haj
  let R := d.size
  let L := Real.sqrt R
  let a := q * L
  have hR : 0 < R := by dsimp [R]; linarith
  have hL : 30 ≤ L := Real.le_sqrt_of_sq_le (by dsimp [R]; linarith)
  have hL' : 0 < L := by linarith
  have hs : L ^ 2 = R := Real.sq_sqrt hR.le
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hsep := DiscAddress.separation (no_common left right i j hl hr ht)
  have hsep' := shrink_preserves_separation (by rw [dist_sub_right]; exact hsep) hc hp
  have hproj := radial_projection_dist_le hR (add_nonneg hR.le ha)
    (left.exterior i).le (right.exterior j).le
  have hfrac : (R + a) / R ≤ 1 + q / 30 := by
    apply (div_le_iff₀ hR).mpr
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_left (show 30 * L ≤ R by nlinarith) hq.le]
  have hdist : dist (left.site i) (right.site j) ≤
      (2 * 1.415 + 2 * ((n : ℝ) + 1) / 30) * L := by
    have h := across left right i j hl hr ht
    change dist (left.site i) (right.site j) ≤ 2 * 1.415 * L + (i : ℝ) + j + 2 at h
    nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have hproj' := hproj.trans (mul_le_mul hfrac hdist dist_nonneg (by positivity))
  apply shrunken_neighbours_impossible (F := E * L) hsep' hxc (by rw [dist_comm]; exact hyp) hproj'
  change E * L + _ + E * L < q * L + q * L
  linarith only [mul_lt_mul_of_pos_right hcut hL']


private theorem Row.same (row : Row A d) (i j : ℕ) {a b e f E F : ℝ}
    (ha : a ≤ (row.owner i).size) (hb : b ≤ (row.owner j).size)
    (hxy : dist (row.site i) (row.site j) ≤ 1)
    (hi : ‖row.site i‖ ≤ d.size + e) (hj : ‖row.site j‖ ≤ d.size + f)
    (hab : b ≤ a)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hea : e ≤ a) (hfb : f ≤ b)
    (ha' : a + e ≤ 21) (hb' : b + f ≤ 21)
    (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hE₂ : e * (2 * a - e) ≤ E ^ 2) (hF₂ : f * (2 * b - f) ≤ F ^ 2)
    (hk : 2 * (a - e) ≥ 2 * E * 0.4) (hl : 2 * (b - f) ≥ 2 * F * 0.08)
    (hW : (1 + E + F) ^ 2 ≤ 80)
    (hleft : 2 * (a - e) + 0.8 ≥ 2 * (a - b) + 0.1)
    (hright : 2 * (b - f) + 0.16 ≥ 0.1)
    (hcut : (1 + a / 900) * (1 + b / 900) * (1 + E + F) ^ 2 < 4 * a * b) :
    row.owner i = row.owner j := by
  by_contra hne
  obtain ⟨c, hc, hxc, hcn⟩ := row.shrunk i (he.trans hea) ha
  obtain ⟨p, hp, hyp, hpn⟩ := row.shrunk j (hf.trans hfb) hb
  have hsep := DiscAddress.separation hne
  have hsep' := shrink_preserves_separation (by rw [dist_sub_right]; exact hsep) hc hp
  exact switch row.large hab he hf hea hfb ha' hb' hE hF hE₂ hF₂ hk hl hW hleft hright hcut
    (row.exterior i).le (row.exterior j).le hi hj hxy hcn hpn hxc hyp hsep'

private theorem Row.run (row : Row A d) (n : ℕ) {a e E F : ℝ}
    (hmin : ∀ i, 0.707 ≤ (row.owner i).size)
    (hmax : 1.415 * ((n : ℝ) + 1) + ((n : ℝ) + 1) ^ 2 / 60 ≤ 30 * e)
    (hab : 0.707 ≤ a) (he : 0 ≤ e) (hea : e ≤ a) (hfb : e ≤ 0.707)
    (ha' : a + e ≤ 21) (hb' : 0.707 + e ≤ 21)
    (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hE₂ : e * (2 * a - e) ≤ E ^ 2) (hF₂ : e * (2 * 0.707 - e) ≤ F ^ 2)
    (hk : 2 * (a - e) ≥ 2 * E * 0.4) (hl : 2 * (0.707 - e) ≥ 2 * F * 0.08)
    (hW : (1 + E + F) ^ 2 ≤ 80)
    (hleft : 2 * (a - e) + 0.8 ≥ 2 * (a - 0.707) + 0.1)
    (hright : 2 * (0.707 - e) + 0.16 ≥ 0.1)
    (hcut : (1 + a / 900) * (1 + 0.707 / 900) * (1 + E + F) ^ 2 < 4 * a * 0.707)
    {k : ℕ} (hk' : k ≤ n) (hsize : a ≤ (row.owner k).size) :
    row.owner 0 = row.owner n ∧ row.owner k = row.owner 0 := by
  have hheight (i : ℕ) (hi : i ≤ n) : ‖row.site i‖ ≤ d.size + e := by
    apply row.height_lt
    have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (i : ℝ) + 1)
      (show (i : ℝ) + 1 ≤ n + 1 by linarith) 2]
  have hstep (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n)
      (hxy : dist (row.site i) (row.site j) ≤ 1)
      (h : row.owner k = row.owner i) : row.owner k = row.owner j := by
    apply h.trans
    exact row.same i j (h ▸ hsize) (hmin j) hxy (hheight i hi) (hheight j hj)
      hab he he hea hfb ha' hb' hE hF hE₂ hF₂ hk hl hW hleft hright hcut
  have hback (i : ℕ) (hi : i ≤ k) : row.owner k = row.owner (k - i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply hstep (k - i) (k - (i + 1)) (by omega) (by omega) _ (ih (by omega))
      rw [dist_comm, show k - i = k - (i + 1) + 1 by omega]
      exact row.adjacent _
  have hfwd (i : ℕ) (hi : k + i ≤ n) : row.owner k = row.owner (k + i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      exact hstep (k + i) (k + i + 1) (by omega) (by omega) (row.adjacent _) (ih (by omega))
  have h0 := hback k le_rfl
  rw [Nat.sub_self] at h0
  have hn := hfwd (n - k) (by omega)
  rw [Nat.add_sub_of_le hk'] at hn
  exact ⟨h0.symm.trans hn, h0⟩

private theorem Row.midpoint_impossible (row : Row A d) (n : ℕ) {e a : ℝ}
    (he : 0 ≤ e) (hle : e ≤ (row.owner 0).size)
    (hu : (row.owner 0).size ≤ a)
    (hm : 1.415 * (1 + (n : ℝ) / 2) / 30 + (1 + (n : ℝ) / 2) ^ 2 / 1800 ≤ e)
    (hcut : 2 * a * e < (n : ℝ) ^ 2 / 4)
    (heq : row.owner 0 = row.owner n) : False := by
  let p := (row.owner 0).position - d.position
  let mid := point (((row.site 0).re + (row.site n).re) / 2)
    (((row.site 0).im + (row.site n).im) / 2)
  have h := row.covers n
  rw [← heq] at h
  have hp := endpoint_midpoint_sq (row.covers 0) h
  rw [row.distance] at hp
  change dist mid p ^ 2 + _ ≤ _ at hp
  have hn : (row.owner 0).size - e ≤ dist mid p := by
    have hmid : dist mid 0 ≤ d.size + e := row.midpoint n hm
    have hnorm : d.size + (row.owner 0).size ≤ dist p 0 := by
      rw [dist_zero_right]
      exact row.separation 0
    linarith [dist_triangle p mid 0, dist_comm p mid]
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hle) hn 2
  nlinarith only [hp, hsq, hcut, mul_le_mul_of_nonneg_right hu he, sq_nonneg e]

private theorem Row.long_run (row : Row A d) (ha : 1 ≤ (row.owner 0).size)
    (hs : (row.owner 0).size < 1.9 * Real.sqrt d.size)
    (heq : row.owner 0 = row.owner 11) : False := by
  let R := d.size
  let a := (row.owner 0).size
  let c := (row.owner 0).position - d.position
  let x := row.site 0
  let y := row.site 11
  have hR : 900 ≤ R := row.large
  have hR' : 0 < R := by linarith
  have hsep : R + a ≤ ‖c‖ := row.separation 0
  have hcov : dist x c ≤ a := row.covers 0
  have hcov' : dist y c ≤ a := by
    dsimp [y, c, a]
    rw [heq]
    exact row.covers 11
  have hx : R ≤ ‖x‖ := (row.exterior 0).le
  have hy : R ≤ ‖y‖ := (row.exterior 11).le
  have hxe : ‖x‖ ≤ R + 0.646 := row.height_lt 0 (by norm_num)
  have hye : ‖y‖ ≤ R + 0.646 := row.height_lt 11 (by norm_num)
  have hxy : dist x y ^ 2 = 121 := by
    dsimp [x,y]
    rw [row.distance]
    norm_num
  have hc : R ≤ ‖c‖ := by linarith [dist_nonneg.trans hcov]
  have hdev (z : ℂ) (hz : R ≤ ‖z‖) (hze : ‖z‖ ≤ R + 0.646) (hzc : dist z c ≤ a) :
      dist (radialProjection R z) (radialProjection R c) ^ 2 ≤ 2 * a * (‖z‖ - R) := by
    have ht : 1 ≤ a := ha
    have h := deviation hR' (sub_nonneg.mpr hz) (by linarith : ‖z‖ - R ≤ a)
      (show 0 ≤ ‖c‖ - (R + a) by linarith) hz (by linarith) (by ring) hzc
    nlinarith [mul_nonneg (show 0 ≤ a - (‖z‖ - R) by linarith)
      (show 0 ≤ ‖c‖ - (R + a) by linarith), sq_nonneg (‖z‖ - R), sq_nonneg (‖c‖ - (R + a))]
  have hdx := hdev x hx hxe hcov
  have hdy := hdev y hy hye hcov'
  have hs' : a < 1.9 * Real.sqrt R := hs
  have h₁ : dist (radialProjection R x) (radialProjection R c) ≤ 2.34 := by
    apply le_of_sq_le_sq _ (by norm_num)
    have h := row.site_height 0
    change (‖x‖ - R) * Real.sqrt R ≤ _ at h
    norm_num at h
    nlinarith only [hdx, h, mul_le_mul_of_nonneg_right hs'.le (sub_nonneg.mpr hx)]
  have h₂ : dist (radialProjection R y) (radialProjection R c) ≤ 8.59 := by
    apply le_of_sq_le_sq _ (by norm_num)
    have h := row.site_height 11
    change (‖y‖ - R) * Real.sqrt R ≤ _ at h
    norm_num at h
    nlinarith only [hdy, h, mul_le_mul_of_nonneg_right hs'.le (sub_nonneg.mpr hy)]
  have hD : dist (radialProjection R x) (radialProjection R y) ≤ 10.93 := by
    linarith [dist_triangle (radialProjection R x) (radialProjection R c)
      (radialProjection R y), dist_comm (radialProjection R c) (radialProjection R y)]
  have hid := radial_projection_pair_identity R x y (hR'.trans_le hx) (hR'.trans_le hy)
  rw [hxy] at hid
  have hdiff : (‖x‖ - ‖y‖) ^ 2 ≤ 0.646 ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 0.646 - (‖x‖ - ‖y‖) by linarith)
      (show 0 ≤ 0.646 + (‖x‖ - ‖y‖) by linarith)]
  have hprod : ‖x‖ * ‖y‖ ≤ (1.001 * R) ^ 2 := by
    have h := mul_le_mul hxe hye (norm_nonneg _) (by positivity)
    nlinarith
  have hbad := mul_le_mul hprod (pow_le_pow_left₀ dist_nonneg hD 2)
    (sq_nonneg _) (sq_nonneg _)
  nlinarith only [hid, hbad, mul_le_mul_of_nonneg_left hdiff (sq_nonneg R), sq_pos_of_pos hR']

private theorem Row.middle_impossible (row : Row A d)
    (hmin : ∀ i, 0.707 ≤ (row.owner i).size)
    (hupper : ∀ i ≤ 11, (row.owner i).size < 1.9 * Real.sqrt d.size)
    {k : ℕ} (hk : k ≤ 2) (hm : 2.91 ≤ (row.owner k).size) : False := by
  by_cases hl : (row.owner k).size < 5
  · have h := row.run 2 (a := 2.91) (e := 0.147) (E := 0.914) (F := 0.432)
      hmin (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hk hm
    apply row.midpoint_impossible 2 (e := 0.097) (a := 5) (by norm_num)
      (by linarith [hmin 0]) _ (by norm_num) (by norm_num) h.1
    rw [← h.2]
    exact hl.le
  by_cases hu : (row.owner k).size < 10
  · have h := row.run 4 (a := 5) (e := 0.25) (E := 1.562) (F := 0.54)
      hmin (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by omega : k ≤ 4) (le_of_not_gt hl)
    apply row.midpoint_impossible 4 (e := 0.147) (a := 10) (by norm_num)
      (by linarith [hmin 0]) _ (by norm_num) (by norm_num) h.1
    rw [← h.2]
    exact hu.le
  by_cases hu' : (row.owner k).size < 20
  · have h := row.run 10 (a := 10) (e := 0.587) (E := 3.376) (F := 0.697)
      hmin (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by omega : k ≤ 10) (le_of_not_gt hu)
    apply row.midpoint_impossible 10 (e := 0.303) (a := 20) (by norm_num)
      (by linarith [hmin 0]) _ (by norm_num) (by norm_num) h.1
    rw [← h.2]
    exact hu'.le
  have h := row.run 11 (a := 20) (e := 0.646) (E := 5.043) (F := 0.705)
    hmin (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by omega : k ≤ 11) (le_of_not_gt hu')
  apply row.long_run _ (hupper 0 (by decide)) h.1
  rw [← h.2]
  linarith


/-- For three consecutive small owners, bound the vertical shortfall of
each centre from the tangency height and hence its horizontal offset. -/
private theorem Row.small_offset (row : Row A d) (i : ℕ) {h X : ℝ}
    (h₁ : 1.415 * ((i : ℝ) + 1 + 0.707) / 30 +
      ((i : ℝ) + 1 + 0.707) ^ 2 / 1800 + 0.707 / 900 ≤ h)
    (h₃ : h ≤ 0.707) (h₄ : 0 ≤ X) (h₅ : h * (1.414 - h) ≤ X ^ 2)
    (ha : 0.707 ≤ (row.owner i).size) :
    ∃ p : ℂ, dist p ((row.owner i).position - d.position) ≤ (row.owner i).size - 0.707 ∧
      |row.sign * p.re - (row.half + row.offset + i)| ≤ X ∧
      0.707 - h ≤ p.im - (d.size - row.depth) ∧ p.im - (d.size - row.depth) ≤ 0.707 := by
  obtain ⟨p, hp, hcov, hsep⟩ := row.shrunk i (by norm_num) ha
  let x := row.sign * p.re
  let y := p.im - (d.size - row.depth)
  let w := row.half + row.offset + i
  let j := (i : ℝ) + 1 + 0.707
  have hsq := pow_le_pow_left₀ dist_nonneg hcov 2
  rw [dist_sq_coordinates, row.re, row.im] at hsq
  have hcoord : (x - w) ^ 2 + y ^ 2 ≤ 0.707 ^ 2 := by
    have h := row.x_sq (row.sign * w - p.re)
    rw [mul_sub, ← mul_assoc, ← pow_two, row.unit, one_mul] at h
    change (row.sign * w - p.re) ^ 2 + _ ≤ _ at hsq
    dsimp [x, y]
    nlinarith only [hsq, h]
  have hY : -0.707 ≤ y ∧ y ≤ 0.707 := by
    constructor <;> nlinarith [sq_nonneg (x - w)]
  have hX : -0.707 ≤ x - w ∧ x - w ≤ 0.707 := by
    constructor <;> nlinarith [sq_nonneg y]
  have hR := row.large
  have hR' : 0 < d.size := by linarith
  have ht := row.depth_pos
  have ht' := row.depth_le
  have hhalf := row.half_pos
  have hx : x ^ 2 ≤ (row.half + j) ^ 2 := by
    rw [← sq_abs x]
    apply pow_le_pow_left₀ (abs_nonneg x) _ 2
    dsimp [w] at hX
    dsimp [j]
    apply abs_le.mpr
    constructor <;> linarith [row.offset_le, row.offset_pos, Nat.cast_nonneg (α := ℝ) i]
  have hpos : 0 ≤ j := by dsimp [j]; positivity
  have hs : 30 ≤ Real.sqrt d.size := Real.le_sqrt_of_sq_le (by linarith)
  have hheight : row.half * j + j ^ 2 / 2 + 0.707 ≤ d.size * h := by
    have h₆ : row.half ≤ 1.415 * d.size / 30 := by
      have ht₀ := Real.sq_sqrt hR'.le
      nlinarith [row.half_le]
    have h₂' : 1.415 * j / 30 + j ^ 2 / 1800 + 0.707 / 900 ≤ h := h₁
    linarith only [mul_le_mul_of_nonneg_right h₆ hpos,
      mul_le_mul_of_nonneg_left h₂' hR'.le,
      mul_le_mul_of_nonneg_right hR (sq_nonneg j), hR]
  have hsq' := pow_le_pow_left₀ (by positivity : 0 ≤ d.size + 0.707) hsep 2
  rw [← dist_zero_right, dist_sq_coordinates] at hsq'
  simp only [Complex.zero_re, Complex.zero_im, sub_zero] at hsq'
  have hp' : (d.size + 0.707) ^ 2 ≤ x ^ 2 + (d.size - row.depth + y) ^ 2 := by
    dsimp [x, y]
    rw [row.x_sq]
    linarith
  have hyl : 0.707 - h ≤ y := by
    apply le_of_mul_le_mul_left _ hR'
    nlinarith only [hp', hx, row.half_sq, hheight, mul_le_mul_of_nonneg_left hY.1 ht.le,
      mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 0.707), hcoord, sq_nonneg (x-w)]
  refine ⟨p, hp, ?_, hyl, hY.2⟩
  change |x - w| ≤ X
  apply le_of_sq_le_sq _ h₄
  rw [sq_abs]
  nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr h₃) hyl 2]

private theorem Row.gap (row : Row A d) (i : ℕ) {p q : ℂ} {h h' X X' D : ℝ}
    (hneq : row.owner i ≠ row.owner (i+1))
    (hp : dist p ((row.owner i).position - d.position) ≤ (row.owner i).size - 0.707)
    (hq : dist q ((row.owner (i+1)).position - d.position) ≤ (row.owner (i+1)).size - 0.707)
    (hpx : |row.sign * p.re - (row.half + row.offset + i)| ≤ X)
    (hqx : |row.sign * q.re - (row.half + row.offset + ↑(i+1))| ≤ X')
    (hpy : 0.707 - h ≤ p.im - (d.size - row.depth) ∧ p.im - (d.size - row.depth) ≤ 0.707)
    (hqy : 0.707 - h' ≤ q.im - (d.size - row.depth) ∧ q.im - (d.size - row.depth) ≤ 0.707)
    (hh : h ≤ h') (hx : X + X' ≤ 1)
    (hcut : D ^ 2 + h' ^ 2 ≤ 1.414 ^ 2) :
    D ≤ row.sign * q.re - row.sign * p.re := by
  have hsep := DiscAddress.separation hneq
  have hsep' := shrink_preserves_separation (by rw [dist_sub_right]; exact hsep) hp hq
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.707 + 0.707) hsep' 2
  rw [dist_sq_coordinates, ← row.x_sq (p.re - q.re), mul_sub] at hsq
  have hdy : (p.im - q.im) ^ 2 ≤ h' ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ h' - (p.im - q.im) by linarith)
      (show 0 ≤ h' + (p.im - q.im) by linarith)]
  have hdx : 0 ≤ row.sign * q.re - row.sign * p.re := by
    push_cast at hqx
    linarith [(abs_le.mp hpx).2, (abs_le.mp hqx).1]
  apply le_of_sq_le_sq _ hdx
  nlinarith


private theorem Row.no_pair (row : Row A d) (i : ℕ) (hi : i ≤ 1)
    (hlo : 0.707 ≤ (row.owner i).size) (hhi : (row.owner i).size < 1) :
    row.owner i ≠ row.owner (i+1) := by
  intro he
  let p := (row.owner i).position - d.position
  let m := point (((row.site i).re + (row.site (i+1)).re) / 2)
    (((row.site i).im + (row.site (i+1)).im) / 2)
  let j := row.offset + (i : ℝ) + 1 / 2
  have hj : 0 ≤ j := by dsimp [j]; linarith [row.offset_pos, Nat.cast_nonneg (α := ℝ) i]
  have hj' : j ≤ 2.5 := by
    have hi' : (i : ℝ) ≤ 1 := by exact_mod_cast hi
    dsimp [j]
    linarith [row.offset_le]
  have hR := row.large
  have hs : 30 ≤ Real.sqrt d.size := Real.le_sqrt_of_sq_le (by linarith)
  have hm : dist m 0 ≤ d.size + 0.123 := by
    have h := row.height_bound hj
    have h₁ := div_le_div₀ (by norm_num : 0 ≤ 1.415 * (2.5:ℝ))
      (show 1.415 * j ≤ 1.415 * 2.5 by linarith) (by norm_num : (0:ℝ) < 30) hs
    have h₂ := div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hj hj' 2) (by norm_num : (0:ℝ) < 1800)
      (show 1800 ≤ 2 * d.size by linarith)
    have heq : m = point (row.sign * (row.half + j)) (d.size - row.depth) := by
      apply Complex.ext <;> simp [m, row.re, row.im, point, j]
      ring
    rw [heq, dist_zero_right]
    linarith
  have hc := row.covers (i+1)
  rw [← he] at hc
  have hp := endpoint_midpoint_sq (row.covers i) hc
  rw [row.distance] at hp
  push_cast at hp
  change dist m p ^ 2 + _ ≤ _ at hp
  have hdist : (row.owner i).size - 0.123 ≤ dist m p := by
    have hnorm : d.size + (row.owner i).size ≤ dist p 0 := by
      rw [dist_zero_right]
      exact row.separation i
    linarith [dist_triangle p m 0, dist_comm p m]
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ (row.owner i).size - 0.123) hdist 2
  nlinarith only [hp, hsq, hhi]

private theorem Row.small_impossible (row : Row A d)
    (hmin : ∀ i, 0.707 ≤ (row.owner i).size)
    (hsmall : ∀ i ≤ 2, (row.owner i).size < 1.7)
    (heq : ∀ i ≤ 2, (row.owner i).size = (row.owner 0).size) : False := by
  have hlt : (row.owner 0).size < 1 := by
    by_contra! h
    have h' : 1 ≤ (row.owner 1).size := by rw [heq 1 (by decide)]; exact h
    have h₂ : 1 ≤ (row.owner 2).size := by rw [heq 2 (by decide)]; exact h
    have ha : row.owner 0 = row.owner 1 := by
      apply row.same 0 1 (a := 1) (b := 1) (e := 0.097) (f := 0.147)
        (E := 0.430) (F := 0.522) h h' (row.adjacent 0)
        (row.height_lt 0 (by norm_num)) (row.height_lt 1 (by norm_num)) <;> norm_num
    have hb : row.owner 1 = row.owner 2 := by
      apply row.same 1 2 (a := 1) (b := 1) (e := 0.097) (f := 0.147)
        (E := 0.430) (F := 0.522) h' h₂ (row.adjacent 1)
        (row.height_lt 1 (by norm_num)) (row.height_lt 2 (by norm_num)) <;> norm_num
    apply row.midpoint_impossible 2 (e := 0.097) (a := 1.7) (by norm_num)
      (by linarith) (hsmall 0 (by decide)).le (by norm_num) (by norm_num) (ha.trans hb)
  have h₁ := row.no_pair 0 (by decide) (hmin 0) hlt
  have h₂ := row.no_pair 1 (by decide) (hmin 1) (by rw [heq 1 (by decide)]; exact hlt)
  obtain ⟨p, hp, hpx, hpy⟩ := row.small_offset 0 (h := 0.083) (X := 0.333)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hmin 0)
  obtain ⟨q, hq, hqx, hqy⟩ := row.small_offset 1 (h := 0.133) (X := 0.414)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hmin 1)
  obtain ⟨x, hx, hxx, hxy⟩ := row.small_offset 2 (h := 0.1833) (X := 0.475)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hmin 2)
  have hg₁ := row.gap 0 (D := 1.407) h₁ hp hq hpx hqx hpy hqy
    (by norm_num) (by norm_num) (by norm_num)
  have hg₂ := row.gap 1 (D := 1.402) h₂ hq hx hqx hxx hqy hxy
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hpx hxx
  linarith [(abs_le.mp hpx).1, (abs_le.mp hxx).2]

end LargeRows

/-- At radius at least 900, a candidate must have a small radius below 0.707.
The proof uses the two horizontal runs just outside a largest disc. -/
theorem Candidate.small_lt_of_large {A : Arrangement} (C : Candidate A)
    (hR : 900 ≤ A.radius C.largest) : A.radius C.smallest < 0.707 := by
  by_contra! hsmall
  let d : DiscAddress A := ⟨C.largest, 0, 0⟩
  have hd : 900 ≤ d.size := hR
  have hm : 2.91 ≤ A.radius C.middle := by
    nlinarith [C.middle_lower (by linarith), A.radius_pos C.middle]
  have hmin (e : DiscAddress A) : 0.707 ≤ e.size := by
    change 0.707 ≤ A.radius e.index
    rcases C.sizes e.index with h | h | h <;> rw [h] <;> linarith
  have hL : 30 ≤ Real.sqrt d.size := Real.le_sqrt_of_sq_le (by linarith)
  have hR' : 4 * Real.sqrt d.size ≤ d.size := by
    nlinarith [Real.sq_sqrt (show 0 ≤ d.size by linarith)]
  have hr : ∃ row : LargeRows.Row A d, ∀ i ≤ 2, (row.owner i).size = A.radius C.smallest := by
    by_cases hmid : 1.9 * Real.sqrt d.size ≤ A.radius C.middle
    · obtain ⟨row, h⟩ := LargeRows.free_side d hd 2 (q := 1.9) (M := 4.4) (E := 0.15)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨row, fun i hi => ?_⟩
      have hcap := h i hi
      change A.radius (row.owner i).index < _ at hcap
      rcases C.sizes (row.owner i).index with he | he | he
      · exact he
      · linarith
      · linarith [C.second]
    · obtain ⟨row, h⟩ := LargeRows.free_side d hd 11 (q := 4) (M := 19.4) (E := 0.45)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hupper (i : ℕ) (hi : i ≤ 11) : (row.owner i).size < 1.9 * Real.sqrt d.size := by
        have hcap := h i hi
        change A.radius (row.owner i).index < _ at hcap
        change A.radius (row.owner i).index < _
        rcases C.sizes (row.owner i).index with he | he | he
        · linarith [C.small]
        · linarith
        · exact (hcap.not_ge (hR'.trans_eq he.symm)).elim
      refine ⟨row, fun i hi => ?_⟩
      have hcap := h i (by omega)
      change A.radius (row.owner i).index < _ at hcap
      rcases C.sizes (row.owner i).index with he | he | he
      · exact he
      · exact (row.middle_impossible (fun i => hmin (row.owner i)) hupper hi
          (hm.trans_eq he.symm)).elim
      · exact (hcap.not_ge (hR'.trans_eq he.symm)).elim
  obtain ⟨row, hr⟩ := hr
  exact row.small_impossible (fun i => hmin (row.owner i))
    (fun i hi => (hr i hi).trans_lt C.small) (fun i hi => (hr i hi).trans (hr 0 (by decide)).symm)

end GlobalOptimality



