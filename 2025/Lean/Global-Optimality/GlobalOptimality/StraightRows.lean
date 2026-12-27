import GlobalOptimality.Result
import GlobalOptimality.OwnerCap
import GlobalOptimality.LargeGap

/-! # Straight lattice rows beside a large disc

The arithmetic in the chord and upper-row tests is expressed using
squared projected distances and rational bounds. The lens obstruction
uses the two endpoint constraints on the small disc's centre.
-/

namespace GlobalOptimality
namespace StraightRows

/-- The excess above tangency is bounded by the site's height. -/
private theorem excess {R a e : ℝ} {x c : ℂ}
    (hxc : dist x c ≤ a) (hxe : ‖x‖ ≤ R + e) : ‖c‖ - (R + a) ≤ e := by
  have h := norm_le_insert' c x
  rw [← dist_eq_norm c x, dist_comm c x] at h
  linarith

/-- In the radial projection identity, the factor for the centre
is at least 1 + a / R. Retain it to handle the near-equality rows. -/
theorem deviation {R a e u : ℝ} {x c : ℂ}
    (hR : 0 < R) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hx : R ≤ ‖x‖) (hxe : ‖x‖ ≤ R + e)
    (hc : ‖c‖ = R + a + u) (hcov : dist x c ≤ a) :
    (1 + a / R) * dist (radialProjection R x) (radialProjection R c) ^ 2 ≤
      a ^ 2 - max 0 (a + u - e) ^ 2 := by
  have hcx : 0 < ‖c‖ := by rw [hc]; positivity
  have hx' := hR.trans_le hx
  have hds : max 0 (a + u - e) ^ 2 ≤ (‖x‖ - ‖c‖) ^ 2 := by
    rw [← sq_abs (‖x‖ - ‖c‖)]
    apply pow_le_pow_left₀ (le_max_left _ _) _ 2
    exact max_le (abs_nonneg _) (by linarith [neg_le_abs (‖x‖ - ‖c‖)])
  have hcs := pow_le_pow_left₀ dist_nonneg hcov 2
  have hscale := mul_le_mul hx (show R + a ≤ ‖c‖ by linarith) (by positivity) hx'.le
  have hid := radial_projection_pair_identity R x c hx' hcx
  let D := dist (radialProjection R x) (radialProjection R c)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
  have hmul := mul_le_mul_of_nonneg_right hscale (sq_nonneg D)
  have hsub : dist x c ^ 2 - (‖x‖ - ‖c‖) ^ 2 ≤ a ^ 2 - max 0 (a + u - e) ^ 2 := by
    linarith only [hds, hcs]
  change (‖x‖ * ‖c‖) * D ^ 2 = _ at hid
  have heq : R ^ 2 * ((1 + a / R) * D ^ 2) = R * (R + a) * D ^ 2 := by field_simp
  rw [heq]
  linarith only [hid, hmul, mul_le_mul_of_nonneg_left hsub (sq_nonneg R)]

private theorem first_error {a e E u X : ℝ}
    (hX : 0 ≤ X) (hE : 0 ≤ E) (hu : 0 ≤ u)
    (ha : E ≤ a - e)
    (h : X ^ 2 ≤ a ^ 2 - max 0 (a + u - e) ^ 2)
    (he : e * (2 * a - e) ≤ E ^ 2) :
    X ^ 2 ≤ E ^ 2 - 2 * (a - e) * u - u ^ 2 ∧ X ≤ E - u := by
  rw [max_eq_right (by linarith : 0 ≤ a + u - e)] at h
  have hsq : X ^ 2 ≤ E ^ 2 - 2 * (a - e) * u - u ^ 2 := by linarith only [h, he]
  have h₁ : X ≤ E := by nlinarith [mul_nonneg (show 0 ≤ a - e by linarith) hu]
  have h₂ : 2 * E * u ≤ 2 * E * (E - X) := by
    nlinarith [sq_nonneg (E-X), mul_le_mul_of_nonneg_right ha hu]
  refine ⟨hsq, ?_⟩
  by_cases hz : E = 0
  · nlinarith [mul_nonneg (show 0 ≤ a - e by linarith) hu]
  have := le_of_mul_le_mul_left h₂ (mul_pos (by norm_num) (lt_of_le_of_ne hE (Ne.symm hz)))
  linarith

private theorem second_error {b f F v Y : ℝ}
    (hF : 0 ≤ F) (hv : 0 ≤ v)
    (h : Y ^ 2 ≤ b ^ 2 - max 0 (b + v - f) ^ 2)
    (he : b ^ 2 - max 0 (b - f) ^ 2 ≤ F ^ 2) :
    Y ^ 2 ≤ F ^ 2 - 2 * (b - f) * v - v ^ 2 ∧ Y ≤ F := by
  have hm : max 0 (b - f) ≤ max 0 (b + v - f) :=
    max_le_max le_rfl (by linarith)
  have hsq := pow_le_pow_left₀ (le_max_left _ _) hm 2
  have h₁ : Y ≤ F := le_of_sq_le_sq (by linarith) hF
  refine ⟨?_, h₁⟩
  by_cases hf : b - f ≤ 0
  · rw [max_eq_left hf] at he
    by_cases hv' : b + v - f ≤ 0
    · rw [max_eq_left hv'] at h
      nlinarith [mul_nonneg hv (neg_nonneg.mpr hv')]
    · rw [max_eq_right (le_of_not_ge hv')] at h
      nlinarith [sq_nonneg (b - f)]
  · rw [max_eq_right (le_of_not_ge hf)] at he
    rw [max_eq_right (by linarith : 0 ≤ b + v - f)] at h
    linarith only [h, he]


private theorem scale {L R a b f u v : ℝ}
    (hL : 0 < L) (hR : L ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hvf : v ≤ f)
    (hf : f ≤ a) :
    (R + a + u) * (R + b + v) ≤ R ^ 2 *
      ((1 + a / R) * (1 + b / R) + (u + v) * (1 + (a+b) / L) / L) := by
  have hR' := hL.trans_le hR
  have h₁ := div_le_div_of_nonneg_left (add_nonneg ha hb) hL hR
  have h₂ := div_le_div_of_nonneg_left (show 0 ≤ 1 + (a+b) / L by positivity) hL hR
  have h₃ : R + a + b ≤ R ^ 2 * ((1 + (a+b) / L) / L) := by
    calc
      _ = R ^ 2 * ((1 + (a+b) / R) / R) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right (add_le_add_right h₁ 1) hR'.le).trans h₂) (sq_nonneg R)
  have hbase : (R + a) * (R + b) = R ^ 2 * ((1 + a / R) * (1 + b / R)) := by field_simp
  rw [mul_div_assoc]
  nlinarith only [hbase, mul_le_mul_of_nonneg_right h₃ (add_nonneg hu hv),
    mul_nonneg hu (show 0 ≤ a - v by linarith), mul_nonneg hb hv]

/-- All comparisons in this lemma can be checked by rational arithmetic.
The bounds U,V enclose the scale factors for the two owners. -/
structure Test (L a b e f w E F U V : ℝ) : Prop where
  positive : 0 < L
  larger : b ≤ a
  hb : 0 ≤ b
  first : e ≤ b
  second : f + 1 / 2 ≤ a
  pitch : 1 ≤ w
  error₁ : e * (2 * a - e) ≤ E ^ 2
  error₂ : b ^ 2 - max 0 (b - f) ^ 2 ≤ F ^ 2
  hE : 0 ≤ E
  hF : 0 ≤ F
  slack : E ≤ a - e
  hU : 1 ≤ U
  hV : 1 ≤ V
  scale₁ : 1 + a / L ≤ U ^ 2
  scale₂ : 1 + b / L ≤ V ^ 2
  change : (U * V * w + V * E + U * F) ^ 2 * (1 + (a+b) / L) ≤ L
  check : (U * V * w + V * E + U * F) ^ 2 < 4 * a * b

private theorem pay {L a b e f w E F U V u v X Y : ℝ}
    (T : Test L a b e f w E F U V)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h₁ : X ^ 2 ≤ E ^ 2 - 2 * (a - e) * u - u ^ 2 ∧ X ≤ E - u)
    (h₂ : Y ^ 2 ≤ F ^ 2 - 2 * (b - f) * v - v ^ 2 ∧ Y ≤ F) :
    (U * V * w + V * X + U * Y) ^ 2 + (u + v) + (a + u - b - v) ^ 2 < (a + b) ^ 2 := by
  have hU := T.hU
  have hV := T.hV
  have hvv : 1 ≤ V ^ 2 := by nlinarith
  have huu : 1 ≤ U ^ 2 := by nlinarith
  have huvv : 1 ≤ U * V ^ 2 * w :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hU hvv) T.pitch
  have h₃ := mul_le_mul_of_nonneg_left (show X ^ 2 ≤ E ^ 2 by nlinarith [h₁.2, T.hE])
    (sub_nonneg.mpr hvv)
  have h₄ := mul_le_mul_of_nonneg_left (show Y ^ 2 ≤ F ^ 2 by nlinarith [h₂.2, T.hF])
    (sub_nonneg.mpr huu)
  have h₆ := mul_le_mul_of_nonneg_left (show X * Y ≤ E * F by
    exact mul_le_mul (by linarith) h₂.2 hY T.hE) (show 0 ≤ U * V by nlinarith)
  have h₇ := mul_le_mul_of_nonneg_left h₁.2 (show 0 ≤ U * V ^ 2 * w by linarith)
  have h₈ := mul_le_mul_of_nonneg_left h₂.2 (show 0 ≤ U ^ 2 * V * w by
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith [T.pitch]))
  have h₉ := mul_le_mul_of_nonneg_right huvv hu
  have h₁₀ := mul_le_mul_of_nonneg_right T.first hu
  have h₁₁ := mul_le_mul_of_nonneg_right T.second hv
  linarith only [T.check, h₁.1, h₂.1, h₃, h₄, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hu,
    mul_nonneg hu hv]

theorem switch_projected {L R a b e f w E F U V : ℝ} {x y c d : ℂ}
    (T : Test L a b e f w E F U V) (hR : L ≤ R)
    (hx : R ≤ ‖x‖) (hy : R ≤ ‖y‖) (hxe : ‖x‖ ≤ R + e) (hyf : ‖y‖ ≤ R + f)
    (hxy : dist (radialProjection R x) (radialProjection R y) ≤ w) (hc : R + a ≤ ‖c‖) (hd : R + b ≤ ‖d‖)
    (hxc : dist x c ≤ a) (hyd : dist y d ≤ b)
    (hsep : a + b ≤ dist c d) : False := by
  have hR' := T.positive.trans_le hR
  have ha := T.hb.trans T.larger
  let u := ‖c‖ - (R + a)
  let v := ‖d‖ - (R + b)
  have hu : 0 ≤ u := sub_nonneg.mpr hc
  have hv : 0 ≤ v := sub_nonneg.mpr hd
  have hvb : v ≤ f := excess hyd hyf
  have hcu : ‖c‖ = R + a + u := by dsimp [u]; ring
  have hdv : ‖d‖ = R + b + v := by dsimp [v]; ring
  let P := Real.sqrt (1 + a / R)
  let Q := Real.sqrt (1 + b / R)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hP₂ : P ^ 2 = 1 + a / R := Real.sq_sqrt (by positivity)
  have hQ₂ : Q ^ 2 = 1 + b / R := Real.sq_sqrt (by have := T.hb; positivity)
  have hU : P ≤ U := by
    apply le_of_sq_le_sq _ (by linarith [T.hU])
    rw [hP₂]
    exact (add_le_add_right (div_le_div_of_nonneg_left ha T.positive hR) _).trans T.scale₁
  have hV : Q ≤ V := by
    apply le_of_sq_le_sq _ (by linarith [T.hV])
    rw [hQ₂]
    exact (add_le_add_right (div_le_div_of_nonneg_left T.hb T.positive hR) _).trans T.scale₂
  let X := P * dist (radialProjection R x) (radialProjection R c)
  let Y := Q * dist (radialProjection R y) (radialProjection R d)
  let D := dist (radialProjection R c) (radialProjection R d)
  let W := U * V * w + V * E + U * F
  let Z := U * V * w + V * X + U * Y
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hD : 0 ≤ D := dist_nonneg
  have hX' := first_error hX T.hE hu T.slack
    (by dsimp [X]; rw [mul_pow, hP₂]; exact deviation hR' ha hu hx hxe hcu hxc) T.error₁
  have hY' := second_error (Y := Y) T.hF hv
    (by dsimp [Y]; rw [mul_pow, hQ₂]; exact deviation hR' T.hb hv hy hyf hdv hyd) T.error₂
  have hD' : D ≤ w + dist (radialProjection R x) (radialProjection R c) +
      dist (radialProjection R y) (radialProjection R d) := by
    dsimp [D]
    linarith only [hxy, dist_comm (radialProjection R c) (radialProjection R x),
      dist_triangle (radialProjection R c) (radialProjection R x) (radialProjection R d),
      dist_triangle (radialProjection R x) (radialProjection R y) (radialProjection R d)]
  have hw : 0 ≤ w := by linarith [T.pitch]
  have hU' : 0 ≤ U := hP.trans hU
  have hV' : 0 ≤ V := hQ.trans hV
  have hPQ : P * Q * D ≤ Z := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul hU hV hQ hU') hw
    have h₂ := mul_le_mul_of_nonneg_right hV hX
    have h₃ := mul_le_mul_of_nonneg_right hU hY
    dsimp [Z, X, Y] at *
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hD' (mul_nonneg hP hQ)]
  have hz : Z ≤ W := by
    dsimp [Z, W]
    linarith [mul_le_mul_of_nonneg_left hX'.2 hV', mul_le_mul_of_nonneg_left hY'.2 hU',
      mul_nonneg hV' hu]
  have hD₂ : (1 + a / R) * (1 + b / R) * D ^ 2 ≤ Z ^ 2 := by
    rw [← hP₂, ← hQ₂, ← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hPQ 2
  have hD₃ : D ^ 2 ≤ W ^ 2 := by
    have hB : 1 ≤ (1 + a / R) * (1 + b / R) :=
      one_le_mul_of_one_le_of_one_le (by have := T.hb; simp [div_nonneg ha hR'.le])
        (by simp [div_nonneg T.hb hR'.le])
    nlinarith only [hD₂, mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg D),
      pow_le_pow_left₀ ((mul_nonneg (mul_nonneg hP hQ) hD).trans hPQ) hz 2]
  have hscale := scale T.positive hR ha T.hb hu hv hvb
    (by linarith [T.second] : f ≤ a)
  have hid := radial_projection_pair_identity R c d (by linarith) (by linarith [T.hb])
  change (‖c‖ * ‖d‖) * D ^ 2 = _ at hid
  rw [← hcu, ← hdv] at hscale
  have hmul := mul_le_mul_of_nonneg_right hscale (sq_nonneg D)
  have hsq := pow_le_pow_left₀ (add_nonneg ha T.hb) hsep 2
  have hbad : dist c d ^ 2 ≤ Z ^ 2 + (u + v) + (a + u - b - v) ^ 2 := by
    have h₁ : (1 + (a+b) / L) / L * D ^ 2 ≤ 1 := by
      have h₂ := T.change
      have hL := T.positive
      rw [div_mul_eq_mul_div, div_le_iff₀ hL]
      have h₃ := mul_le_mul_of_nonneg_left hD₃
        (show 0 ≤ 1 + (a+b)/L by have := T.hb; positivity)
      dsimp [W] at h₃
      linarith only [h₂,h₃]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (add_nonneg hu hv)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR')
    rw [hcu, hdv] at hid hmul
    rw [mul_div_assoc] at hmul
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add hD₂ h₂) (sq_nonneg R)
    rw [mul_one] at h₃
    linarith only [hid, hmul, h₃]
  exact ((pay T hu hv hX hY hX' hY').trans_le hsq).not_ge hbad

theorem switch {L R a b e f w E F U V : ℝ} {x y c d : ℂ}
    (T : Test L a b e f w E F U V) (hR : L ≤ R)
    (hx : R ≤ ‖x‖) (hy : R ≤ ‖y‖) (hxe : ‖x‖ ≤ R + e) (hyf : ‖y‖ ≤ R + f)
    (hxy : dist x y ≤ w) (hc : R + a ≤ ‖c‖) (hd : R + b ≤ ‖d‖)
    (hxc : dist x c ≤ a) (hyd : dist y d ≤ b)
    (hsep : a + b ≤ dist c d) : False := by
  have hR' := T.positive.trans_le hR
  have hxy' := radial_projection_dist_le hR' hR'.le hx hy
  rw [div_self hR'.ne', one_mul] at hxy'
  exact switch_projected T hR hx hy hxe hyf (hxy'.trans hxy) hc hd hxc hyd hsep


variable {A : Arrangement}

/-- A horizontal run of lattice sites with coordinates relative to the
large centre. The owner is an actual disc of the periodic arrangement. -/
private structure Row (d : DiscAddress A) where
  site : ℕ → ℂ
  owner : ℕ → DiscAddress A
  height : ℝ
  start : ℝ
  re : ∀ i, (site i).re = start + (i : ℝ)
  im : ∀ i, (site i).im = height
  covers : ∀ i, dist (site i) ((owner i).position - d.position) ≤ (owner i).size

variable {d : DiscAddress A}

private theorem row_exists (d : DiscAddress A) (X Y : ℤ) :
    ∃ r : Row d, r.start = (X : ℝ) - d.position.re ∧ r.height = (Y : ℝ) - d.position.im := by
  choose owners hc using fun i : ℕ => A.covered_by_address (X + i) Y
  let z (i : ℕ) := grid (X + i) Y - d.position
  have hz (i : ℕ) : (z i).re = (X : ℝ) - d.position.re + (i : ℝ) := by
    simp [z, grid, point]
    ring
  have hcov (i : ℕ) : dist (z i) ((owners i).position - d.position) ≤ (owners i).size := by
    dsimp [z]
    rw [dist_sub_right]
    exact hc i
  exact ⟨⟨z, owners, (Y : ℝ) - d.position.im, (X : ℝ) - d.position.re, hz,
    fun _ => rfl, hcov⟩, rfl, rfl⟩

private theorem Row.norm_sq (r : Row d) (i : ℕ) :
    ‖r.site i‖ ^ 2 = (r.start + i) ^ 2 + r.height ^ 2 := by
  rw [← dist_zero_right, dist_sq_coordinates, r.re, r.im]
  simp only [Complex.zero_re, Complex.zero_im, sub_zero]

private theorem Row.span (r : Row d) (i j : ℕ) :
    dist (r.site i) (r.site j) ^ 2 = ((i : ℝ) - j) ^ 2 := by
  rw [dist_sq_coordinates, r.re, r.re, r.im, r.im]
  ring

private theorem Row.adj (r : Row d) (i : ℕ) :
    dist (r.site i) (r.site (i+1)) ≤ 1 := by
  have h := r.span i (i+1)
  push_cast at h
  nlinarith

private theorem Row.ne (r : Row d) (i : ℕ) (hi : d.size < ‖r.site i‖) : r.owner i ≠ d := by
  intro he
  have h := r.covers i
  rw [he, sub_self, dist_zero_right] at h
  exact hi.not_ge h

private theorem Row.sep (r : Row d) (i : ℕ) (hi : d.size < ‖r.site i‖) :
    d.size + (r.owner i).size ≤ ‖(r.owner i).position - d.position‖ := by
  rw [← dist_eq_norm, add_comm]
  exact DiscAddress.separation (r.ne i hi)

private theorem Row.shrink (r : Row d) (i : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (hsize : a ≤ (r.owner i).size) (hi : d.size < ‖r.site i‖) :
    ∃ c : ℂ, dist c ((r.owner i).position - d.position) ≤ (r.owner i).size - a ∧
      dist (r.site i) c ≤ a ∧ d.size + a ≤ ‖c‖ := by
  obtain ⟨c, hc, hcov⟩ := shrink_toward ((r.owner i).position - d.position)
    (r.site i) ha hsize (le_refl (0:ℝ)) (by simpa using r.covers i)
  refine ⟨c, hc, by simpa using hcov, ?_⟩
  have h := norm_le_insert' ((r.owner i).position - d.position) c
  rw [← dist_eq_norm ((r.owner i).position - d.position) c, dist_comm _ c] at h
  linarith [r.sep i hi]

private theorem Row.same (r : Row d) {L a b e f E F U V : ℝ}
    (T : Test L a b e f 1 E F U V) (hR : L ≤ d.size)
    (i j : ℕ) (hxy : dist (r.site i) (r.site j) ≤ 1)
    (hi : d.size < ‖r.site i‖) (hj : d.size < ‖r.site j‖)
    (hxe : ‖r.site i‖ ≤ d.size + e) (hyf : ‖r.site j‖ ≤ d.size + f)
    (ha : a ≤ (r.owner i).size) (hb : b ≤ (r.owner j).size) :
    r.owner i = r.owner j := by
  by_contra hne
  obtain ⟨c, hc, hxc, hcn⟩ := r.shrink i (T.hb.trans T.larger) ha hi
  obtain ⟨p, hp, hyp, hpn⟩ := r.shrink j T.hb hb hj
  have hsep := DiscAddress.separation hne
  have hsep' := shrink_preserves_separation (by rw [dist_sub_right]; exact hsep) hc hp
  exact switch T hR hi.le hj.le hxe hyf hxy hcn hpn hxc hyp hsep'

private theorem Row.midpoint_bound (r : Row d) (i j : ℕ) {x a : ℝ}
    (hi : d.size < ‖r.site i‖) (heq : r.owner i = r.owner j)
    (hm : ‖point (r.start + ((i : ℝ) + j) / 2) r.height‖ ≤ d.size + x)
    (hx : 0 < x) (hle : x ≤ (r.owner i).size)
    (hcut : 2 * a * x ≤ ((i : ℝ) - j) ^ 2 / 4 + x ^ 2) : a ≤ (r.owner i).size := by
  let p := (r.owner i).position - d.position
  let mid := point (r.start + ((i : ℝ) + j) / 2) r.height
  have h := r.covers j
  rw [← heq] at h
  have hp := endpoint_midpoint_sq (r.covers i) h
  rw [r.span] at hp
  have hmid : point (((r.site i).re + (r.site j).re) / 2)
      (((r.site i).im + (r.site j).im) / 2) = mid := by
    apply Complex.ext <;> simp [r.re, r.im, point, mid]; ring
  rw [hmid] at hp
  have hdist : (r.owner i).size - x ≤ dist mid p := by
    have hnorm : d.size + (r.owner i).size ≤ dist p 0 := by
      rw [dist_zero_right]
      exact r.sep i hi
    rw [← dist_zero_right] at hm
    change dist mid 0 ≤ _ at hm
    linarith [dist_triangle p mid 0, dist_comm p mid]
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hle) hdist 2
  apply le_of_mul_le_mul_right _ hx
  nlinarith only [hp, hsq, hcut]

/-- For an exterior row the owner cannot be the central disc. If the
triple test holds, a bound on any other owner follows from its height. -/
private theorem Row.owner_cap (r : Row d) (i : ℕ)
    (hi : d.size < ‖r.site i‖) (hh : ‖r.site i‖ - d.size ≤ 1.38)
    {L b C : ℚ} (hR : (L:ℝ) ≤ d.size)
    (hmin : ∀ x : DiscAddress A, (b:ℝ) ≤ x.size)
    (ht : forbiddenTriple (707107/1000000) L C b = true) :
    (r.owner i).size ≤ (C:ℝ) := by
  have h := A.nearby_owner_lt_of_forbidden ht hR hmin (r.ne i hi)
    (r.site i + d.position) (by rw [add_sub_cancel_right]; linarith) (by
      have hc := r.covers i
      rw [← dist_add_right (r.site i) _ d.position, sub_add_cancel] at hc
      exact hc)
  exact h.le


private structure Chord (d : DiscAddress A) extends Row d where
  depth : ℝ
  half : ℝ
  hdepth : 0 ≤ depth
  hhalf : 0 ≤ half
  hsq : half ^ 2 = 2 * d.size * depth - depth ^ 2
  hheight : height = d.size - depth
  hstart : half < start
  hstart' : start ≤ half + 1

private theorem chord_exists (d : DiscAddress A) (hr : 1 ≤ d.size) :
    ∃ c : Chord d, c.depth = d.position.im + d.size - (⌊d.position.im + d.size⌋ : ℤ) := by
  let Y := ⌊d.position.im + d.size⌋
  let t := d.position.im + d.size - (Y:ℝ)
  let p := Real.sqrt (2 * d.size * t - t ^ 2)
  let X := ⌊d.position.re + p⌋ + 1
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
  have ht' : t ≤ 1 := by
    change d.position.im + d.size - (⌊d.position.im + d.size⌋ : ℤ) ≤ 1
    linarith [Int.lt_floor_add_one (d.position.im + d.size)]
  have hp : p ^ 2 = 2 * d.size * t - t ^ 2 :=
    Real.sq_sqrt (by nlinarith [mul_nonneg ht (show 0 ≤ d.size - t by linarith)])
  obtain ⟨r, hx, hy⟩ := row_exists d X Y
  have hstart : p < r.start := by
    rw [hx]
    dsimp [X]
    push_cast
    linarith [Int.lt_floor_add_one (d.position.re + p)]
  have hstart' : r.start ≤ p + 1 := by
    rw [hx]
    dsimp [X]
    push_cast
    linarith [Int.floor_le (d.position.re + p)]
  exact ⟨⟨r, t, p, ht, Real.sqrt_nonneg _, hp, by dsimp [t]; linarith, hstart, hstart'⟩, rfl⟩

private theorem Chord.outside (c : Chord d) (i : ℕ) : d.size < ‖c.site i‖ := by
  have h : c.half < c.start + i := by linarith [c.hstart, Nat.cast_nonneg (α := ℝ) i]
  have hsq := c.toRow.norm_sq i
  rw [c.hheight] at hsq
  have hdist : d.size ^ 2 < ‖c.site i‖ ^ 2 := by
    linarith only [hsq, c.hsq, pow_lt_pow_left₀ h c.hhalf (by decide : 2 ≠ 0)]
  by_contra! hbad
  exact hdist.not_ge (pow_le_pow_left₀ (norm_nonneg _) hbad 2)

private theorem Chord.height_bound (c : Chord d) {L t P y q : ℝ}
    (hR : L ≤ d.size) (hL : 0 < L) (ht : c.depth ≤ t)
    (hP : 0 ≤ P) (hp : 2 * t ≤ L * P ^ 2)
    (hy : c.half ≤ y) (hy' : y ≤ c.half + q) :
    ‖point y c.height‖ ≤ d.size + P*q + q^2/(2*L) := by
  have hR' := hL.trans_le hR
  have hq : 0 ≤ q := by linarith
  have hhalf : c.half ≤ d.size * P := by
    apply le_of_sq_le_sq _ (by positivity)
    have h₁ := mul_le_mul_of_nonneg_left ht hR'.le
    have h₂ := mul_le_mul_of_nonneg_right hR (sq_nonneg P)
    nlinarith [c.hsq, sq_nonneg c.depth, mul_le_mul_of_nonneg_left hp hR'.le,
      mul_le_mul_of_nonneg_left h₂ hR'.le]
  have hz : ‖point y c.height‖ ^ 2 = y ^ 2 + (d.size - c.depth) ^ 2 := by
    rw [← dist_zero_right, dist_sq_coordinates, c.hheight]
    simp [point]
  have hsq := pow_le_pow_left₀ (c.hhalf.trans hy) hy' 2
  have h₁ : 2 * d.size * (‖point y c.height‖ - d.size) ≤
      2 * d.size * P * q + q ^ 2 := by
    nlinarith only [hz, hsq, c.hsq, mul_le_mul_of_nonneg_right hhalf hq,
      sq_nonneg (‖point y c.height‖ - d.size)]
  have h₂ : q ^ 2 ≤ 2 * d.size * (q ^ 2 / (2 * L)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hR (sq_nonneg q)]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * d.size by positivity)
  linarith only [h₁, h₂]

private theorem Chord.site_bound (c : Chord d) {L t P e : ℝ}
    (hR : L ≤ d.size) (hL : 0 < L) (ht : c.depth ≤ t)
    (hP : 0 ≤ P) (hp : 2 * t ≤ L * P ^ 2)
    (i : ℕ) (he : P * ((i : ℝ)+1) + ((i : ℝ)+1)^2/(2*L) ≤ e) :
    ‖c.site i‖ ≤ d.size + e := by
  have h := c.height_bound hR hL ht hP hp (y := c.start + i) (q := (i:ℝ)+1)
    (by linarith [c.hstart, Nat.cast_nonneg (α := ℝ) i]) (by linarith [c.hstart'])
  have heq : c.site i = point (c.start + i) c.height := by
    apply Complex.ext
    · exact c.re i
    · exact c.im i
  rw [heq]
  linarith

private theorem Chord.mid_bound (c : Chord d) {L t P x : ℝ}
    (hR : L ≤ d.size) (hL : 0 < L) (ht : c.depth ≤ t)
    (hP : 0 ≤ P) (hp : 2 * t ≤ L * P ^ 2)
    (i : ℕ) (hx : P * (1+(i:ℝ)/2) + (1+(i:ℝ)/2)^2/(2*L) ≤ x) :
    ‖point (c.start + ((0:ℝ)+i)/2) c.height‖ ≤ d.size + x := by
  have h := c.height_bound hR hL ht hP hp (y := c.start + ((0:ℝ)+i)/2)
    (q := 1+(i:ℝ)/2) (by linarith [c.hstart, Nat.cast_nonneg (α := ℝ) i])
    (by linarith [c.hstart'])
  linarith


/-- Upper bound on the norm of a centre that covers the first two sites.
The vertical loss in the lens pays for the horizontal displacement. -/
private theorem lens_norm {d v t y z : ℝ}
    (hd : 0 ≤ d) (hv : 0 ≤ v) 
    (hy : 0 ≤ y)  (hs : z ^ 2 + v + v ^ 2 ≤ y ^ 2)
    (hcut : 2 * d * y ≤ t) :
    (d + v) ^ 2 + (t + z) ^ 2 ≤ d ^ 2 + (t + y) ^ 2 := by
  have hzy : z ≤ y := by nlinarith
  have hvy : v ≤ 2 * y * (y - z) := by nlinarith [sq_nonneg (y-z), sq_nonneg v]
  have h₁ := mul_le_mul_of_nonneg_left hvy hd
  have h₂ := mul_le_mul_of_nonneg_right hcut (sub_nonneg.mpr hzy)
  linarith only [h₁, h₂, hs, hv]

/-- The lens comparison at the lower endpoint L and maximum depth τ. -/
structure Lens (L b S τ P Y : ℝ) : Prop where
  hL : 0 < L
  hb : 1 / 2 ≤ b
  ht : 0 < τ
  ht' : τ < L
  hP : 0 ≤ P
  hY : 0 ≤ Y
  root : 2 * τ ≤ L * P ^ 2
  height : S ^ 2 - 1 / 4 ≤ Y ^ 2
  slope : 2 * (L * P + 1.5) * Y < L - τ
  mono : 2 * L * Y ≤ (L - τ) * (S + b)
  increasing : 4 * τ * Y ≤ 3 * L * P
  sign : 0 ≤ 2 - 2 * τ * Y
  cut : 3 * L * P + 2 < 2 * L * S - 2 * (L - τ) * Y

private theorem Lens.excludes {L b S τ P Y : ℝ} (T : Lens L b S τ P Y)
    (c : Chord d) (hR : L ≤ d.size) (ht : c.depth ≤ τ)
    (hs : b ≤ (c.owner 0).size) (hs' : (c.owner 0).size ≤ S)
    (he : c.owner 0 = c.owner 1) : False := by
  let R := d.size
  let s := (c.owner 0).size
  let x := c.start + 1/2
  let p := (c.owner 0).position - d.position
  let v := |p.re - x|
  let z := |p.im - c.height|
  let y := Real.sqrt (s ^ 2 - 1 / 4)
  have hs₀ : 1/2 ≤ s := T.hb.trans hs
  have hs₁ : s ≤ S := hs'
  have hs₂ : b ≤ s := hs
  have hR₀ : L ≤ R := hR
  have hR' : 0 < R := T.hL.trans_le hR₀
  have hh : c.height = R - c.depth := c.hheight
  have hh' : 0 ≤ c.height := by linarith [T.ht']
  have hx : 0 ≤ x := by dsimp [x]; linarith [c.hstart, c.hhalf]
  have hx' : x ≤ c.half + 1.5 := by dsimp [x]; linarith [c.hstart']
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hy₂ : y ^ 2 = s ^ 2 - 1/4 := Real.sq_sqrt (by nlinarith)
  have hy' : y ≤ Y := by
    apply le_of_sq_le_sq _ T.hY
    linarith [T.height, pow_le_pow_left₀ (show 0 ≤ s by linarith) hs₁ 2]
  have hv : 0 ≤ v := abs_nonneg _
  have hsq : z ^ 2 + v + v ^ 2 ≤ y ^ 2 := by
    have h₀ : dist (c.site 0) p ≤ s := c.covers 0
    have h₁ : dist (c.site 1) p ≤ s := by
      dsimp [p, s]
      rw [he]
      exact c.covers 1
    have h₀' := pow_le_pow_left₀ dist_nonneg h₀ 2
    have h₁' := pow_le_pow_left₀ dist_nonneg h₁ 2
    rw [dist_sq_coordinates, c.re, c.im] at h₀' h₁'
    norm_num at h₀' h₁'
    dsimp [z, v, x]
    rw [sq_abs, sq_abs]
    rcases le_total 0 (p.re - (c.start + 1/2)) with h | h
    · rw [abs_of_nonneg h]
      nlinarith only [h₀', hy₂]
    · rw [abs_of_nonpos h]
      nlinarith only [h₁', hy₂]
  have hsp : c.half ≤ R * P := by
    apply le_of_sq_le_sq _ (mul_nonneg hR'.le T.hP)
    have h₁ := mul_le_mul_of_nonneg_left ht hR'.le
    have h₂ := mul_le_mul_of_nonneg_right hR₀ (sq_nonneg P)
    nlinarith [c.hsq, sq_nonneg c.depth, mul_le_mul_of_nonneg_left T.root hR'.le,
      mul_le_mul_of_nonneg_left h₂ hR'.le]
  have hslope : 2 * x * y ≤ c.height := by
    have h₁ := mul_le_mul (show x ≤ R * P + 1.5 by linarith) hy' hy
      (by linarith : 0 ≤ R * P + 1.5)
    have h₂ := mul_le_mul_of_nonneg_left T.slope.le hR'.le
    have h₃ := mul_le_mul_of_nonneg_right hR₀ (show 0 ≤ τ + 3 * Y by linarith [T.ht, T.hY])
    apply le_of_mul_le_mul_left _ T.hL
    linarith only [mul_le_mul_of_nonneg_left h₁ T.hL.le, h₂, h₃,
      mul_le_mul_of_nonneg_left ht T.hL.le, congrArg (fun z : ℝ => L * z) hh]
  have hnorm := lens_norm hx hv hy hsq hslope
  have hsep : R + s ≤ ‖p‖ := c.toRow.sep 0 (c.outside 0)
  have hsep₂ := pow_le_pow_left₀ (by linarith : 0 ≤ R + s) hsep 2
  have hbound : ‖p‖ ^ 2 ≤ (x + v) ^ 2 + (c.height + z) ^ 2 := by
    rw [← dist_zero_right, dist_sq_coordinates]
    simp only [Complex.zero_re, Complex.zero_im, sub_zero]
    have h₁ : |p.re| ≤ x + v := by
      dsimp [v]
      linarith [abs_sub_abs_le_abs_sub p.re x, abs_of_nonneg hx]
    have h₂ : |p.im| ≤ c.height + z := by
      dsimp [z]
      linarith [abs_sub_abs_le_abs_sub p.im c.height, abs_of_nonneg hh']
    linarith only [pow_le_pow_left₀ (abs_nonneg _) h₁ 2, pow_le_pow_left₀ (abs_nonneg _) h₂ 2,
      sq_abs p.re, sq_abs p.im]
  have hcut : 2 * R * s - 2 * c.height * y ≤ 3 * c.half + 2 := by
    have h₁ := pow_le_pow_left₀ hx hx' 2
    rw [hh] at hbound hnorm ⊢
    linarith only [hsep₂, hbound, hnorm, h₁, c.hsq, hy₂]
  have hmono : 2 * R * S - 2 * c.height * Y ≤ 2 * R * s - 2 * c.height * y := by
    have h₁ : (S - s) * (S + b) ≤ (Y - y) * (2 * Y) := by
      nlinarith [T.height, mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr hs₂),
        sq_nonneg (Y-y)]
    have h₂ := mul_le_mul_of_nonneg_right T.mono (sub_nonneg.mpr hy')
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ L * R by exact mul_nonneg T.hL.le hR'.le)
    have h₄ := mul_le_mul_of_nonneg_right hR₀ (show 0 ≤ τ by linarith [T.ht])
    have h₅ : R * (L-τ) ≤ L * c.height := by
      nlinarith [mul_le_mul_of_nonneg_left ht T.hL.le]
    have h₆ := mul_le_mul_of_nonneg_right h₅ (show 0 ≤ (Y-y)*(S+b) by
      exact mul_nonneg (sub_nonneg.mpr hy') (by linarith [T.hb]))
    apply le_of_mul_le_mul_left _ (show 0 < L * (S+b) by
      exact mul_pos T.hL (by linarith [T.hb]))
    linarith only [h₃, mul_le_mul_of_nonneg_left h₂ hR'.le, h₆]
  have htop : 3 * c.half - 2 * c.depth * Y ≤ 3 * R * P - 2 * τ * Y := by
    have h₁ : 2 * τ * c.half ≤ R * P * (τ + c.depth) := by
      have h₂ : (τ * c.half) ^ 2 ≤ (R * P * (τ + c.depth)/2) ^ 2 := by
        have h₃ := mul_le_mul_of_nonneg_right
          (show 2 * τ ≤ R * P ^ 2 by nlinarith [T.root, mul_le_mul_of_nonneg_right hR₀ (sq_nonneg P)])
          (show 0 ≤ R * (τ + c.depth)^2 by positivity)
        have h₄ := mul_le_mul_of_nonneg_left (sq_nonneg (τ - c.depth))
          (show 0 ≤ R * τ by exact mul_nonneg hR'.le T.ht.le)
        have h₅ := mul_le_mul_of_nonneg_left (show c.half^2 ≤ 2 * R * c.depth by
          nlinarith [c.hsq]) (sq_nonneg τ)
        linarith only [h₃, h₄, h₅]
      have h₆ : 0 ≤ R * P * (τ + c.depth)/2 := by
        have := T.hP
        have := T.ht
        have := c.hdepth
        positivity
      linarith [le_of_sq_le_sq h₂ h₆]
    have h₂ : 4 * τ * Y ≤ 3 * R * P := by
      linarith [T.increasing, mul_le_mul_of_nonneg_right hR₀ T.hP]
    apply le_of_mul_le_mul_left _ T.ht
    linarith only [h₁, mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr ht)]
  have hfinal : 3 * R * P + 2 < 2 * R * S - 2 * (R - τ) * Y := by
    apply lt_of_mul_lt_mul_left _ T.hL.le
    linarith only [mul_lt_mul_of_pos_left T.cut hR',
      mul_le_mul_of_nonneg_right hR₀ T.sign]
  linarith only [hcut, hmono, htop, hfinal, congrArg (fun v : ℝ => v * Y) hh]


private theorem Row.projected_bound (r : Row d) (i : ℕ) (h : d.size < ‖r.site i‖)
    {e K : ℝ} (he : ‖r.site i‖ ≤ d.size + e) (hk : 0 ≤ K) (hk₂ : 2 * e ≤ K ^ 2) :
    dist (radialProjection d.size (r.site i))
      (radialProjection d.size ((r.owner i).position - d.position)) ≤
      Real.sqrt (r.owner i).size * K := by
  let a := (r.owner i).size
  let c := (r.owner i).position - d.position
  let u := ‖c‖ - (d.size + a)
  have hR := A.radius_pos d.index
  have ha := A.radius_pos (r.owner i).index
  change 0 < d.size at hR
  change 0 < a at ha
  have hu : 0 ≤ u := sub_nonneg.mpr (r.sep i h)
  have he' : 0 ≤ e := by linarith
  have hdev := deviation hR ha.le hu h.le he
    (show ‖c‖ = d.size + a + u by dsimp [u]; ring) (r.covers i)
  have h₁ : a ^ 2 - max 0 (a + u - e) ^ 2 ≤ 2 * a * e := by
    by_cases h' : a ≤ e
    · nlinarith [sq_nonneg (max 0 (a+u-e)), mul_nonneg ha.le (sub_nonneg.mpr h')]
    · rw [max_eq_right (by linarith : 0 ≤ a + u - e)]
      nlinarith [mul_nonneg hu (show 0 ≤ a-e by linarith)]
  have h₂ : 1 ≤ 1 + a/d.size := by simp [div_nonneg ha.le hR.le]
  let D := dist (radialProjection d.size (r.site i)) (radialProjection d.size c)
  change D ≤ Real.sqrt a * K
  change (1 + a / d.size) * D ^ 2 ≤ _ at hdev
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt ha.le]
  linarith only [hdev, h₁, mul_le_mul_of_nonneg_left hk₂ ha.le,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg D)]

private theorem Row.growth (r : Row d) (n : ℕ) {L e f X Y a : ℝ}
    (hL : 0 < L) (hR : L ≤ d.size)
    (h₀ : d.size < ‖r.site 0‖) (hn : d.size < ‖r.site n‖)
    (he : ‖r.site 0‖ ≤ d.size + e) (hf : ‖r.site n‖ ≤ d.size + f)
    (he' : e ≤ f) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hX₂ : 2 * e ≤ X ^ 2) (hY₂ : 2 * f ≤ Y ^ 2)
    (hcut : a * ((1 + f / L) * (X + Y)) ^ 2 ≤ (n : ℝ) ^ 2 - f ^ 2)
    (hpos : 0 < X + Y) (heq : r.owner 0 = r.owner n) :
    a ≤ (r.owner n).size := by
  let R := d.size
  let x := r.site 0
  let y := r.site n
  let c := (r.owner n).position - d.position
  let T := (r.owner n).size
  have hR' : 0 < R := hL.trans_le hR
  have ht : 0 < T := A.radius_pos _
  have h₁ := r.projected_bound 0 h₀ he hX hX₂
  rw [heq] at h₁
  have h₂ := r.projected_bound n hn hf hY hY₂
  have hD : dist (radialProjection R x) (radialProjection R y) ≤ Real.sqrt T * (X + Y) := by
    dsimp [R, x, y, T, c]
    linarith only [h₁, h₂, dist_triangle (radialProjection d.size (r.site 0))
      (radialProjection d.size c) (radialProjection d.size (r.site n)),
      dist_comm (radialProjection d.size c) (radialProjection d.size (r.site n))]
  have hid := radial_projection_pair_identity R x y
    (hR'.trans (show R < ‖x‖ from h₀)) (hR'.trans (show R < ‖y‖ from hn))
  have hxy : dist x y ^ 2 = (n : ℝ) ^ 2 := by dsimp [x, y]; rw [r.span]; ring
  rw [hxy] at hid
  have hdiff : (‖x‖ - ‖y‖) ^ 2 ≤ f ^ 2 := by
    dsimp [x, y, R]
    nlinarith [mul_nonneg (show 0 ≤ f - (‖r.site 0‖ - ‖r.site n‖) by linarith)
      (show 0 ≤ f + (‖r.site 0‖ - ‖r.site n‖) by linarith)]
  have hfn : 0 ≤ f := by linarith
  have hB : R + f ≤ R * (1 + f / L) := by
    have h := div_le_div_of_nonneg_left hfn hL (show L ≤ R from hR)
    linarith [mul_le_mul_of_nonneg_right h hR'.le, div_mul_cancel₀ f hR'.ne']
  have hprod : ‖x‖ * ‖y‖ ≤ (R * (1 + f/L)) ^ 2 := by
    have hx : ‖x‖ ≤ R + f := by dsimp [x, R]; linarith
    have hy : ‖y‖ ≤ R + f := hf
    rw [sq]
    exact mul_le_mul (hx.trans hB) (hy.trans hB) (norm_nonneg _) (by positivity)
  have hD₂ := pow_le_pow_left₀ dist_nonneg hD 2
  rw [mul_pow, Real.sq_sqrt ht.le] at hD₂
  have hbad := mul_le_mul hprod hD₂ (sq_nonneg _) (sq_nonneg _)
  change a ≤ T
  apply le_of_mul_le_mul_right _ (show 0 < ((1 + f/L) * (X + Y)) ^ 2 by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR')
  linarith only [hid, hbad, mul_le_mul_of_nonneg_left hdiff (sq_nonneg R),
    mul_le_mul_of_nonneg_left hcut (sq_nonneg R)]


/-- A rational switch witness, with upper enclosures for the two errors
and the two radial scale factors. -/
structure SwitchData where
  E : ℚ
  F : ℚ
  U : ℚ
  V : ℚ

def SwitchData.valid (D : SwitchData) (L a b e f : ℚ) : Bool :=
  decide (0 < L ∧ b ≤ a ∧ 0 ≤ b ∧ e ≤ b ∧ f + 1/2 ≤ a ∧
    e * (2*a - e) ≤ D.E^2 ∧ b^2 - max 0 (b-f)^2 ≤ D.F^2 ∧
    0 ≤ D.E ∧ 0 ≤ D.F ∧ D.E ≤ a-e ∧ 1 ≤ D.U ∧ 1 ≤ D.V ∧
    1 + a/L ≤ D.U^2 ∧ 1 + b/L ≤ D.V^2 ∧
    (D.U*D.V*1 + D.V*D.E + D.U*D.F)^2 * (1 + (a+b)/L) ≤ L ∧
    (D.U*D.V*1 + D.V*D.E + D.U*D.F)^2 < 4*a*b)

theorem SwitchData.sound {D : SwitchData} {L a b e f : ℚ} (h : D.valid L a b e f = true) :
    Test L a b e f 1 D.E D.F D.U D.V := by
  unfold valid at h
  obtain ⟨hL, hab, hb, he, hf, hE₂, hF₂, hE, hF, hsl, hU, hV, hU₂, hV₂, hchg, hcut⟩ :=
    of_decide_eq_true h
  constructor
  · exact_mod_cast hL
  · exact_mod_cast hab
  · exact_mod_cast hb
  · exact_mod_cast he
  · have hf' := Rat.cast_le (K := ℝ) |>.mpr hf
    push_cast at hf'
    exact hf'
  · norm_num
  · exact_mod_cast hE₂
  · exact_mod_cast hF₂
  · exact_mod_cast hE
  · exact_mod_cast hF
  · exact_mod_cast hsl
  · exact_mod_cast hU
  · exact_mod_cast hV
  · exact_mod_cast hU₂
  · exact_mod_cast hV₂
  · exact_mod_cast hchg
  · exact_mod_cast hcut

/-- A list of steps certifies that a middle owner of the first site
must continue until the endpoint estimate exceeds the owner cap. -/
structure Step where
  test : SwitchData
  X : ℚ
  Y : ℚ
  next : ℚ

def height (L P : ℚ) (i : ℕ) : ℚ := P * (i + 1) + ((i : ℚ) + 1)^2/(2*L)

def Step.valid (T : Step) (L b P a : ℚ) (i : ℕ) : Bool :=
  let e := height L P 0
  let f := height L P (i+1)
  T.test.valid L a b (height L P i) f &&
    decide (e ≤ f ∧ 0 ≤ T.X ∧ 0 ≤ T.Y ∧ 2 * e ≤ T.X ^ 2 ∧ 2 * f ≤ T.Y ^ 2 ∧
      0 < T.X + T.Y ∧ T.next * ((1 + f / L) * (T.X + T.Y)) ^ 2 ≤ ((i:ℚ) + 1) ^ 2 - f ^ 2)

def chainValid (L b P cap a : ℚ) (i : ℕ) : List Step → Bool
  | [] => decide (cap < a ∧ height L P i ≤ 1.38)
  | step :: tail => step.valid L b P a i && chainValid L b P cap (max a step.next) (i+1) tail

private theorem Chord.bound (c : Chord d) {L t P : ℚ}
    (hR : (L:ℝ) ≤ d.size) (hL : 0 < (L:ℝ)) (ht : c.depth ≤ (t:ℝ))
    (hP : 0 ≤ (P:ℝ)) (hp : 2 * (t:ℝ) ≤ L * (P:ℝ) ^ 2) (i : ℕ) :
    ‖c.site i‖ ≤ d.size + (height L P i : ℝ) := by
  apply c.site_bound hR hL ht hP hp
  simp [height]

private theorem Chord.chain (c : Chord d) {L t P b cap : ℚ}
    (hR : (L:ℝ) ≤ d.size) (hL : 0 < (L:ℝ)) (ht : c.depth ≤ (t:ℝ))
    (hP : 0 ≤ (P:ℝ)) (hp : 2 * (t:ℝ) ≤ L * (P:ℝ) ^ 2)
    (hmin : ∀ i, (b:ℝ) ≤ (c.owner i).size)
    (hcap : ∀ i, ‖c.site i‖ - d.size ≤ 1.38 → (c.owner i).size ≤ (cap:ℝ))
    (steps : List Step) (a : ℚ) (i : ℕ)
    (h : chainValid L b P cap a i steps = true)
    (he : c.owner 0 = c.owner i) (ha : (a:ℝ) ≤ (c.owner i).size) : False := by
  induction steps generalizing a i with
  | nil =>
    obtain ⟨h₁, h₂⟩ := of_decide_eq_true h
    have h₃ := c.bound hR hL ht hP hp i
    have h₄ : (height L P i:ℝ) ≤ 1.38 := by
      have h := Rat.cast_le (K := ℝ) |>.mpr h₂
      norm_num at h ⊢
      exact h
    exact (Rat.cast_lt.mpr h₁).not_ge (ha.trans (hcap i (by linarith)))
  | cons step tail ih =>
    rw [chainValid, Bool.and_eq_true] at h
    have hstep := h.1
    simp only [Step.valid, Bool.and_eq_true] at hstep
    have T := SwitchData.sound hstep.1
    have hsame := c.toRow.same T hR i (i+1) (c.toRow.adj i) (c.outside i) (c.outside (i+1))
      (c.bound hR hL ht hP hp i) (c.bound hR hL ht hP hp (i+1)) ha (hmin _)
    have heq := he.trans hsame
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := of_decide_eq_true hstep.2
    apply ih (max a step.next) (i+1) h.2 heq
    rw [Rat.cast_max]
    refine max_le (by rwa [← hsame]) ?_
    apply c.toRow.growth (i+1) hL hR (c.outside 0) (c.outside (i+1))
      (c.bound hR hL ht hP hp 0) (c.bound hR hL ht hP hp (i+1))
      (X := (step.X:ℝ)) (Y := (step.Y:ℝ)) _ _ _ _ _ _ _ heq
    · exact_mod_cast h₁
    · exact_mod_cast h₂
    · exact_mod_cast h₃
    · exact_mod_cast h₄
    · exact_mod_cast h₅
    · exact_mod_cast h₇
    · exact_mod_cast h₆


private theorem Chord.small {L t P b a S cap : ℚ} (c : Chord d)
    (hR : (L:ℝ) ≤ d.size) (hL : 0 < (L:ℝ)) (ht : c.depth ≤ (t:ℝ))
    (hP : 0 ≤ (P:ℝ)) (hp : 2 * (t:ℝ) ≤ L * (P:ℝ) ^ 2)
    (hmin : ∀ i, (b:ℝ) ≤ (c.owner i).size)
    (hcap : ∀ i, ‖c.site i‖ - d.size ≤ 1.38 → (c.owner i).size ≤ (cap:ℝ))
    (hclass : ∀ i, (c.owner i).size ≤ (S:ℝ) ∨ (a:ℝ) ≤ (c.owner i).size)
    (steps : List Step) (h : chainValid L b P cap a 0 steps = true)
    (D₁ D₂ : SwitchData)
    (hc₁ : D₁.valid L a b (height L P 1) (height L P 0) = true)
    (hc₂ : D₂.valid L a b (height L P 2) (height L P 1) = true) :
    (c.owner 0).size ≤ (S:ℝ) ∧ (c.owner 1).size ≤ (S:ℝ) ∧ (c.owner 2).size ≤ (S:ℝ) := by
  have h₀ : ¬ (a:ℝ) ≤ (c.owner 0).size :=
    fun ha => c.chain hR hL ht hP hp hmin hcap steps a 0 h rfl ha
  have h₁ : ¬ (a:ℝ) ≤ (c.owner 1).size := by
    intro ha
    have he := c.toRow.same (SwitchData.sound hc₁) hR 1 0
      (by rw [dist_comm]; exact c.toRow.adj 0) (c.outside 1) (c.outside 0)
      (c.bound hR hL ht hP hp 1) (c.bound hR hL ht hP hp 0) ha (hmin 0)
    rw [he] at ha
    exact h₀ ha
  have h₂ : ¬ (a:ℝ) ≤ (c.owner 2).size := by
    intro ha
    have he := c.toRow.same (SwitchData.sound hc₂) hR 2 1
      (by rw [dist_comm]; exact c.toRow.adj 1) (c.outside 2) (c.outside 1)
      (c.bound hR hL ht hP hp 2) (c.bound hR hL ht hP hp 1) ha (hmin 1)
    rw [he] at ha
    exact h₁ ha
  exact ⟨(hclass 0).resolve_right h₀, (hclass 1).resolve_right h₁, (hclass 2).resolve_right h₂⟩

/-- The first chord site has to be small. For these rows, a common
owner is impossible by the lens bound or the midpoint constraint. -/
private theorem Chord.excludes {L t P b a S cap : ℚ} (c : Chord d)
    (hR : (L:ℝ) ≤ d.size) (hL : 0 < (L:ℝ)) (ht : c.depth ≤ (t:ℝ))
    (hP : 0 ≤ (P:ℝ)) (hp : 2 * (t:ℝ) ≤ L * (P:ℝ) ^ 2)
    (hmin : ∀ i, (b:ℝ) ≤ (c.owner i).size)
    (hcap : ∀ i, ‖c.site i‖ - d.size ≤ 1.38 → (c.owner i).size ≤ (cap:ℝ))
    (hclass : ∀ i, (c.owner i).size ≤ (S:ℝ) ∨ (a:ℝ) ≤ (c.owner i).size)
    (steps : List Step) (h : chainValid L b P cap a 0 steps = true)
    (D₁ D₂ F₁ : SwitchData)
    (hc₁ : D₁.valid L a b (height L P 1) (height L P 0) = true)
    (hc₂ : D₂.valid L a b (height L P 2) (height L P 1) = true)
    (hf₁ : F₁.valid L b b (height L P 0) (height L P 1) = true)
    (hf : (∃ Y : ℝ, Lens L b S t P Y) ∨
      (∃ F₂ : SwitchData, F₂.valid L b b (height L P 1) (height L P 2) = true ∧
        0 < (height L P 1 : ℝ) ∧ (height L P 1 : ℝ) ≤ b ∧
        2 * (S:ℝ) * (height L P 1 : ℝ) < 1 + (height L P 1:ℝ)^2)) : False := by
  have hs := c.small hR hL ht hP hp hmin hcap hclass steps h D₁ D₂ hc₁ hc₂
  have he₁ := c.toRow.same (SwitchData.sound hf₁) hR 0 1
    (c.toRow.adj 0) (c.outside 0) (c.outside 1)
    (c.bound hR hL ht hP hp 0) (c.bound hR hL ht hP hp 1) (hmin _) (hmin _)
  rcases hf with ⟨Y, hY⟩ | ⟨F₂, hF₂, h₁, h₂, h₃⟩
  · exact hY.excludes c hR ht (hmin 0) hs.1 he₁
  · have he₂ := c.toRow.same (SwitchData.sound hF₂) hR 1 2
      (c.toRow.adj 1) (c.outside 1) (c.outside 2)
      (c.bound hR hL ht hP hp 1) (c.bound hR hL ht hP hp 2) (hmin _) (hmin _)
    have hmid := c.mid_bound hR hL ht hP hp 2 (x := (height L P 1:ℝ))
      (by simp [height])
    have hbad : 2 * (c.owner 0).size * (height L P 1:ℝ) < 1 + (height L P 1:ℝ)^2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.1 (by norm_num))
        h₁.le).trans_lt h₃
    let x := (height L P 1:ℝ)
    let k := (1 + x^2) / (2*x)
    have hg := c.toRow.midpoint_bound 0 2 (c.outside 0) (he₁.trans he₂)
      hmid h₁ (h₂.trans (hmin 0)) (a := k) (by have hx : 0 < x := h₁; change 2 * k * x ≤ _; dsimp [k]; field_simp; norm_num; linarith)
    have hmul := mul_le_mul_of_nonneg_right hg h₁.le
    have hx : 0 < x := h₁
    have ht : 2 * k * x = 1 + x^2 := by dsimp [k]; field_simp
    change 2 * (c.owner 0).size * x < 1 + x^2 at hbad
    change k * x ≤ _ * x at hmul
    linarith


private structure Upper (d : DiscAddress A) (n : ℕ) extends Row d where
  gap : ℝ
  hgap : 0 < gap
  hheight : height = d.size + gap
  hstart : -((n : ℝ) + 1)/2 ≤ start
  hstart' : start ≤ -((n : ℝ) - 1)/2

private theorem upper_exists (d : DiscAddress A) (n : ℕ) :
    ∃ r : Upper d n, r.gap = 1 - (d.position.im + d.size - (⌊d.position.im + d.size⌋ : ℤ)) := by
  let Y := ⌊d.position.im + d.size⌋ + 1
  let X := ⌊d.position.re - (n:ℝ)/2 + 1/2⌋
  let g := 1 - (d.position.im + d.size - (⌊d.position.im + d.size⌋ : ℤ))
  obtain ⟨r,hx,hy⟩ := row_exists d X Y
  have hg : 0 < g := by
    unfold g
    linarith [Int.lt_floor_add_one (d.position.im + d.size)]
  have hh : r.height = d.size + g := by
    rw [hy]
    unfold Y g
    push_cast
    ring
  have h₁ : -((n:ℝ)+1)/2 ≤ r.start := by
    rw [hx]
    unfold X
    linarith [Int.lt_floor_add_one (d.position.re - (n:ℝ)/2 + 1/2)]
  have h₂ : r.start ≤ -((n:ℝ)-1)/2 := by
    rw [hx]
    unfold X
    linarith [Int.floor_le (d.position.re - (n:ℝ)/2 + 1/2)]
  exact ⟨⟨r,g,hg,hh,h₁,h₂⟩,rfl⟩

variable {n : ℕ}

private theorem Upper.outside (r : Upper d n) (i : ℕ) : d.size < ‖r.site i‖ := by
  have h := r.toRow.norm_sq i
  rw [r.hheight] at h
  have hR : 0 < d.size := A.radius_pos _
  by_contra! hn
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2, mul_pos hR r.hgap,
    sq_nonneg (r.start + (i : ℝ)), sq_nonneg r.gap]

private theorem Upper.width (r : Upper d n) (i : ℕ) (hi : i ≤ n) :
    |r.start + (i : ℝ)| ≤ ((n : ℝ)+1)/2 := by
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  apply abs_le.mpr
  constructor <;> linarith [r.hstart,r.hstart', Nat.cast_nonneg (α := ℝ) i]

private theorem Upper.bound (r : Upper d n) {L g e x w : ℝ}
    (hR : L ≤ d.size) (hL : 0 < L) (hg : r.gap ≤ g)
    (hw : |x| ≤ w) (he : g + w^2/(2*L) ≤ e) :
    ‖point x r.height‖ ≤ d.size + e := by
  have h := outer_row_height (x := x) (hL.trans_le hR) r.hgap.le
  rw [← r.hheight, dist_zero_right] at h
  have hx := pow_le_pow_left₀ (abs_nonneg x) hw 2
  rw [sq_abs] at hx
  have h₂ := div_le_div₀ (sq_nonneg _) hx (by positivity : 0 < 2*L)
    (show 2*L ≤ 2*d.size by linarith)
  linarith

private theorem Upper.site_bound (r : Upper d n) {L g e : ℝ}
    (hR : L ≤ d.size) (hL : 0 < L) (hg : r.gap ≤ g)
    (i : ℕ) (hi : i ≤ n) (he : g + ((n:ℝ)+1)^2/(8*L) ≤ e) :
    ‖r.site i‖ ≤ d.size + e := by
  have heq : r.site i = point (r.start + i) r.height := by
    apply Complex.ext
    · exact r.re i
    · exact r.im i
  rw [heq]
  apply r.bound hR hL hg (r.width i hi)
  convert he using 1
  ring

private theorem Upper.mid_bound (r : Upper d n) {L g e : ℝ}
    (hR : L ≤ d.size) (hL : 0 < L) (hg : r.gap ≤ g)
    (he : g + 1/(8*L) ≤ e) :
    ‖point (r.start + ((0:ℝ) + n) / 2) r.height‖ ≤ d.size + e := by
  apply r.bound hR hL hg (w := 1/2)
  · apply abs_le.mpr
    constructor <;> linarith [r.hstart, r.hstart']
  · convert he using 1
    ring

private theorem Upper.run (r : Upper d n) {L a b e f E F U V : ℝ}
    (T : Test L a b e f 1 E F U V) (hR : L ≤ d.size)
    (hmin : ∀ i, b ≤ (r.owner i).size)
    (hx : ∀ i ≤ n, ‖r.site i‖ ≤ d.size + e)
    (hy : ∀ i ≤ n, ‖r.site i‖ ≤ d.size + f)
    {k : ℕ} (hk : k ≤ n) (hsize : a ≤ (r.owner k).size) :
    r.owner 0 = r.owner n := by
  have hstep (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n)
      (hxy : dist (r.site i) (r.site j) ≤ 1)
      (h : r.owner k = r.owner i) : r.owner k = r.owner j := by
    apply h.trans
    exact r.toRow.same T hR i j hxy (r.outside i) (r.outside j) (hx i hi) (hy j hj)
      (h ▸ hsize) (hmin j)
  have hback (i : ℕ) (hi : i ≤ k) : r.owner k = r.owner (k - i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply hstep (k - i) (k - (i + 1)) (by omega) (by omega) _ (ih (by omega))
      rw [dist_comm, show k - i = k - (i + 1) + 1 by omega]
      exact r.toRow.adj _
  have hfwd (i : ℕ) (hi : k + i ≤ n) : r.owner k = r.owner (k + i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      exact hstep (k+i) (k+i+1) (by omega) (by omega) (r.toRow.adj _) (ih (by omega))
  have h0 := hback k le_rfl
  rw [Nat.sub_self] at h0
  have hn := hfwd (n - k) (by omega)
  rw [Nat.add_sub_of_le hk] at hn
  exact h0.symm.trans hn

private theorem Upper.middle_exclusion (r : Upper d n) {L a b e f E F U V g x cap : ℝ}
    (T : Test L a b e f 1 E F U V) (hR : L ≤ d.size)
    (hmin : ∀ i, b ≤ (r.owner i).size)
    (hcap : ∀ i, ‖r.site i‖ - d.size ≤ 1.38 → (r.owner i).size ≤ cap)
    (hg : r.gap ≤ g)
    (h₁ : g + ((n:ℝ)+1)^2/(8*L) ≤ e) (h₂ : g + ((n:ℝ)+1)^2/(8*L) ≤ f)
    (h₃ : g + 1/(8*L) ≤ x) (hx : 0 < x) (hx' : x ≤ b)
    (hc : e ≤ 1.38) (hcut : 2 * cap * x < (n:ℝ)^2 / 4 + x ^ 2) :
    ∀ i ≤ n, (r.owner i).size < a := by
  intro i hi
  by_contra! ha
  have hsite := fun j hj => r.site_bound hR T.positive hg j hj h₁
  have heq := r.run T hR hmin hsite (fun j hj => r.site_bound hR T.positive hg j hj h₂) hi ha
  have hc' := hcap 0 (by linarith [hsite 0 (Nat.zero_le _)])
  have hmid := r.mid_bound hR T.positive hg h₃
  let z := ((n:ℝ)^2/4 + x^2)/(2*x)
  have hz : 2*z*x = (n:ℝ)^2/4 + x^2 := by dsimp [z]; field_simp
  have hbound := r.toRow.midpoint_bound 0 n (r.outside 0) heq hmid hx (hx'.trans (hmin 0))
    (a := z) (by rw [hz]; ring_nf; exact le_rfl)
  linarith [mul_le_mul_of_nonneg_right (hbound.trans hc') hx.le]


private theorem Upper.no_three (r : Upper d n) {L g e b S : ℝ}
    (hR : L ≤ d.size) (hL : 0 < L) (hg : r.gap ≤ g)
    (he : g + ((n:ℝ)-1)^2/(8*L) ≤ e)
    (hx : 0 < e) (hx' : e ≤ b)
    (hcut : 2 * S * e < 1 + e^2)
    (i : ℕ) (hi : i+2 ≤ n)
    (hlo : b ≤ (r.owner i).size) (hhi : (r.owner i).size ≤ S) :
    r.owner i ≠ r.owner (i+2) := by
  intro heq
  have hi' : (i : ℝ) + 2 ≤ n := by exact_mod_cast hi
  have hmid := r.bound hR hL hg (x := r.start + ((i : ℝ) + ↑(i+2)) / 2)
    (w := ((n:ℝ)-1)/2) (by
      push_cast
      apply abs_le.mpr
      constructor <;> linarith [r.hstart, r.hstart', Nat.cast_nonneg (α := ℝ) i])
    (by convert he using 1; ring)
  let z := (1 + e^2)/(2*e)
  have hz : 2*z*e = 1 + e^2 := by dsimp [z]; field_simp
  have hbound := r.toRow.midpoint_bound i (i+2) (r.outside i) heq hmid hx
    (hx'.trans hlo) (a := z) (by rw [hz]; push_cast; ring_nf; exact le_rfl)
  linarith [mul_le_mul_of_nonneg_right (hbound.trans hhi) hx.le]

/-- If the owner's horizontal coordinate has absolute value at most B,
then the vertical shortfall from the tangency level is at most B²/(2L). -/
private theorem vertical {R s x y L B : ℝ}
    (hL : 75 ≤ L) (hR : L ≤ R) (hs : 1 ≤ s)
    (hy : 0 ≤ y) (hx : |x| ≤ B) (hB : B ≤ 10)
    (hsep : (R+s)^2 ≤ x^2+y^2) :
    R+s-B^2/(2*L) ≤ y := by
  have hB' : 0 ≤ B := (abs_nonneg _).trans hx
  have hsq := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hsq
  have hB₂ := pow_le_pow_left₀ hB' hB 2
  have hL' : 0 < L := by linarith
  let z := B^2/(2*L)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z ≤ 1 := by
    dsimp [z]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hzz : 2 * L * z = B^2 := by dsimp [z]; field_simp
  change R+s-z ≤ y
  have hh : 0 ≤ R+s-z := by linarith
  apply le_of_sq_le_sq _ hy
  nlinarith only [hsep, hsq, hzz, mul_nonneg hz (show 0 ≤ R-L by linarith),
    mul_nonneg hz (show 0 ≤ 2*s-z by linarith)]

private theorem Upper.coord_bound (r : Upper d n) {L g E F s B : ℝ}
    (hL : 75 ≤ L) (hR : L ≤ d.size) (hg : r.gap ≤ g)
    (hs : 1 ≤ s) (hs' : s ≤ 1.7) (i : ℕ) (hsize : (r.owner i).size = s)
    (hx : |((r.owner i).position - d.position).re| ≤ B) (hB : B ≤ 10)
    (he : g + B^2/(2*L) ≤ E) (he' : E ≤ 1)
    (hF : 0 ≤ F) (hF₂ : E * (2*s - E) ≤ F^2) :
    let p := (r.owner i).position - d.position
    |p.re - (r.start + i)| ≤ F ∧ s - E ≤ p.im - r.height ∧ p.im - r.height ≤ s := by
  intro p
  have hcov := r.covers i
  rw [hsize] at hcov
  have h := pow_le_pow_left₀ dist_nonneg hcov 2
  rw [dist_sq_coordinates, r.re, r.im] at h
  change (r.start + i - p.re)^2 + (r.height - p.im)^2 ≤ s^2 at h
  have hsep := r.sep i (r.outside i)
  rw [hsize, ← dist_zero_right] at hsep
  have hn := pow_le_pow_left₀ (by linarith : 0 ≤ d.size+s) hsep 2
  rw [dist_sq_coordinates] at hn
  simp only [Complex.zero_re, Complex.zero_im, sub_zero] at hn
  have hy : 0 ≤ p.im := by
    have h₁ : -s ≤ r.height - p.im := by nlinarith [sq_nonneg (r.start + i - p.re)]
    have h₂ : r.height - p.im ≤ s := by nlinarith [sq_nonneg (r.start + i - p.re)]
    linarith [r.hgap, r.hheight]
  have hv := vertical hL hR hs hy hx hB hn
  have hy' : s - E ≤ p.im - r.height := by linarith [r.hheight]
  refine ⟨?_, hy', by nlinarith [sq_nonneg (r.start + i - p.re)]⟩
  apply le_of_sq_le_sq _ hF
  rw [sq_abs]
  nlinarith [pow_le_pow_left₀ (show 0 ≤ s-E by linarith) hy' 2]

private theorem Upper.coord (r : Upper d n) {L g E F s S B : ℝ}
    (hL : 75 ≤ L) (hR : L ≤ d.size) (hg : r.gap ≤ g)
    (hs : 1 ≤ s) (hs' : s ≤ S) (hS : S ≤ 1.7)
    (i : ℕ) (hsize : (r.owner i).size = s)
    (hx : |((r.owner i).position - d.position).re| ≤ B) (hB : B ≤ 10)
    (he : g + B^2/(2*L) ≤ E) (he' : E ≤ 1)
    (hF : 0 ≤ F) (hF₂ : E * (2*S - E) ≤ F^2) :
    let p := (r.owner i).position - d.position
    |p.re - (r.start + i)| ≤ F ∧ s - E ≤ p.im - r.height ∧ p.im - r.height ≤ s := by
  have hE : 0 ≤ E := by
    have hl : 0 < L := by linarith
    exact le_trans (add_nonneg (r.hgap.le.trans hg) (by positivity)) he
  exact r.coord_bound hL hR hg hs (hs'.trans hS) i hsize hx hB he he' hF
    (by nlinarith [mul_le_mul_of_nonneg_left hs' hE])


private theorem Upper.gap_bound (r : Upper d n) {s b G F D : ℝ}
    (hs : b ≤ s) (hb : 0 ≤ b)
    (hF : 2*F < 1+D) (hcut : D^2+G^2 ≤ 4*b^2)
    (i : ℕ)
    (hi : (r.owner i).size = s) (hj : (r.owner (i+1)).size = s)
    (hxy : |((r.owner i).position - d.position).re - (r.start + i)| ≤ F)
    (hxy' : |((r.owner (i+1)).position - d.position).re - (r.start + ↑(i+1))| ≤ F)
    (hy : |(r.owner (i+1)).position.im - (r.owner i).position.im| ≤ G) :
    r.owner i = r.owner (i+1) ∨
      D ≤ (r.owner (i+1)).position.re - (r.owner i).position.re := by
  by_cases he : r.owner i = r.owner (i+1)
  · exact Or.inl he
  right
  have hsep := DiscAddress.separation he
  rw [hi, hj] at hsep
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ s+s) hsep 2
  rw [dist_sq_coordinates] at hsq
  have hy₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hy₂
  have hdx : D ≤ |(r.owner (i+1)).position.re - (r.owner i).position.re| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    nlinarith [pow_le_pow_left₀ hb hs 2]
  rw [Complex.sub_re] at hxy hxy'
  push_cast at hxy'
  have h₁ := (abs_le.mp hxy).2
  have h₂ := (abs_le.mp hxy').1
  rcases le_total 0 ((r.owner (i+1)).position.re - (r.owner i).position.re) with h | h
  · rwa [abs_of_nonneg h] at hdx
  · rw [abs_of_nonpos h] at hdx
    linarith

private theorem path_bound (z : ℕ → ℝ) {D : ℝ} (hD : 0 < D) (m : ℕ)
    (hgap : ∀ i < 2*m+1, z i = z (i+1) ∨ D ≤ z (i+1) - z i)
    (hspan : ∀ i, i+2 ≤ 2*m+1 → z i ≠ z (i+2)) :
    (m:ℝ) * D ≤ z (2*m+1) - z 0 ∧
      (((m:ℝ)+1) * D ≤ z (2*m+1) - z 0 ∨ ∀ i ≤ m, z (2*i) = z (2*i+1)) := by
  induction m with
  | zero =>
    have h := hgap 0 (by omega)
    norm_num at h ⊢
    rcases h with h | h
    · exact ⟨by linarith, Or.inr h⟩
    · exact ⟨by linarith, Or.inl h⟩
  | succ m ih =>
    obtain ⟨h₀, h₁⟩ := ih (fun i hi => hgap i (by omega)) (fun i hi => hspan i (by omega))
    have ha := hgap (2*m+1) (by omega)
    have hb := hgap (2*m+2) (by omega)
    have hne := hspan (2*m+1) (by omega)
    have h₃ : D ≤ z (2*m+3) - z (2*m+1) := by
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact (hne (ha.trans hb)).elim
      · linarith
      · linarith
      · linarith
    rw [show 2 * (m+1) + 1 = 2*m+3 by omega]
    push_cast
    refine ⟨by linarith, ?_⟩
    rcases h₁ with h | h
    · exact Or.inl (by linarith)
    · have h₄ := hspan (2*m) (by omega)
      have h₅ := h m le_rfl
      have ha' := ha.resolve_left (fun he => h₄ (h₅.trans he))
      rcases hb with hb | hb
      · right
        intro i hi
        by_cases he : i = m + 1
        · rw [he, show 2 * (m + 1) = 2*m+2 by omega]
          exact hb
        · exact h i (by omega)
      · left
        linarith



private theorem Upper.first_bounds (r : Upper d n) {L g E₀ F₀ E F s S : ℝ}
    (hL : 75 ≤ L) (hR : L ≤ d.size) (hg : r.gap ≤ g)
    (hs : 1 ≤ s) (hs' : s ≤ S) (hS : S ≤ 1.7)
    (hsize : ∀ i ≤ n, (r.owner i).size = s)
    (h₀ : ((n:ℝ)+1)/2 + S ≤ 10)
    (he₀ : g + (((n:ℝ)+1)/2 + S)^2/(2*L) ≤ E₀) (he₀' : E₀ ≤ 1)
    (hf₀ : 0 ≤ F₀) (hf₀' : E₀ * (2*S - E₀) ≤ F₀^2)
    (h₁ : ((n:ℝ)+1)/2 + F₀ ≤ 10)
    (he : g + (((n:ℝ)+1)/2 + F₀)^2/(2*L) ≤ E) (he' : E ≤ 1)
    (hf : 0 ≤ F) (hf' : E * (2*S - E) ≤ F^2)
    (i : ℕ) (hi : i ≤ n) :
    let p := (r.owner i).position - d.position
    |p.re - (r.start + i)| ≤ F ∧ s - E ≤ p.im - r.height ∧ p.im - r.height ≤ s := by
  intro p
  have hcov := r.covers i
  rw [hsize i hi] at hcov
  have hsq := pow_le_pow_left₀ dist_nonneg hcov 2
  rw [dist_sq_coordinates, r.re, r.im] at hsq
  change (r.start + i - p.re)^2 + (r.height - p.im)^2 ≤ s^2 at hsq
  have hp : |p.re| ≤ ((n:ℝ)+1)/2 + S := by
    have h := abs_le.mp (r.width i hi)
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (r.height - p.im)]
  have h₁' := (r.coord hL hR hg hs hs' hS i (hsize i hi) hp h₀ he₀ he₀' hf₀ hf₀').1
  have hp' : |p.re| ≤ ((n:ℝ)+1)/2 + F₀ := by
    have h := abs_le.mp (r.width i hi)
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp h₁').1,(abs_le.mp h₁').2]
  exact r.coord hL hR hg hs hs' hS i (hsize i hi) hp' h₁ he he' hf hf'

private theorem Upper.paired_bounds (r : Upper d n) {L g E F T Y s S : ℝ}
    (hL : 75 ≤ L) (hR : L ≤ d.size) (hg : r.gap ≤ g)
    (hs : 1 ≤ s) (hs' : s ≤ S) (hS : S ≤ 1.7)
    (hsize : ∀ i ≤ n, (r.owner i).size = s)
    (hxy : ∀ i ≤ n, |((r.owner i).position - d.position).re - (r.start + i)| ≤ F)
    (h₀ : ((n:ℝ)+1)/2 + F - 1 ≤ 10)
    (he : g + (((n:ℝ)+1)/2 + F - 1)^2/(2*L) ≤ E) (he' : E ≤ 1)
    (hf : 0 ≤ T) (hf' : E * (2*S - E) ≤ T^2)
    (hY : 0 ≤ Y) (hY' : S^2 - 1/4 ≤ Y^2) (hY₂ : Y ≤ S)
    (i : ℕ) (hi : i+1 ≤ n) (hi' : r.owner i = r.owner (i+1)) :
    let p := (r.owner i).position - d.position
    |p.re - (r.start + i)| ≤ T ∧ |p.re - (r.start + ↑(i+1))| ≤ T ∧
      s - E ≤ p.im - r.height ∧ p.im - r.height ≤ s - S + Y := by
  intro p
  have h₁ := abs_le.mp (hxy i (by omega))
  have h₂ := abs_le.mp (hxy (i+1) hi)
  rw [← hi'] at h₂
  push_cast at h₂
  have hp : |p.re| ≤ ((n:ℝ)+1)/2 + F - 1 := by
    have hx := abs_le.mp (r.width i (by omega))
    have hx' := abs_le.mp (r.width (i+1) hi)
    push_cast at hx'
    apply abs_le.mpr
    constructor <;> linarith
  have hA := r.coord hL hR hg hs hs' hS i (hsize i (by omega)) hp h₀ he he' hf hf'
  have hB := r.coord hL hR hg hs hs' hS (i+1) (hsize (i+1) hi) (by rw [← hi']; exact hp)
    h₀ he he' hf hf'
  rw [← hi'] at hB
  refine ⟨hA.1, hB.1, hA.2.1, ?_⟩
  have hc := r.covers i
  have hc' := r.covers (i+1)
  rw [hsize i (by omega)] at hc
  rw [← hi', hsize i (by omega)] at hc'
  have hsq := pow_le_pow_left₀ dist_nonneg hc 2
  have hsq' := pow_le_pow_left₀ dist_nonneg hc' 2
  rw [dist_sq_coordinates, r.re, r.im] at hsq hsq'
  push_cast at hsq'
  change (r.start + i - p.re)^2 + (r.height - p.im)^2 ≤ s^2 at hsq
  change (r.start + ((i:ℝ)+1) - p.re)^2 + (r.height - p.im)^2 ≤ s^2 at hsq'
  have hy : (p.im - r.height)^2 ≤ s^2 - 1/4 := by
    nlinarith [sq_nonneg (r.start + (i:ℝ) + 1/2 - p.re)]
  have hys : Y ≤ S := hY₂
  have hyy : p.im - r.height ≤ Y := by nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ s) hs' 2]
  have hys' : (S-s)*(S+s) ≤ (Y - (p.im-r.height)) * (Y + (p.im-r.height)) := by
    nlinarith only [hy, hY']
  have hys'' : (S-s)*(S+s) ≤ (Y - (p.im-r.height)) * (S+s) := by
    have hyy' : p.im - r.height ≤ s := by nlinarith [hsq]
    exact hys'.trans (mul_le_mul_of_nonneg_left (add_le_add hys hyy') (by linarith))
  linarith [le_of_mul_le_mul_right hys'' (show 0 < S+s by linarith)]


private theorem Upper.small_exclusion {m : ℕ} (r : Upper d (2*m+1))
    {L g b s S E₀ F₀ E F D E' T Y D' x : ℝ}
    (hL : 75 ≤ L) (hR : L ≤ d.size) (hg : r.gap ≤ g)
    (hb : 1 ≤ b) (hs : b ≤ s) (hs' : s ≤ S) (hS : S ≤ 1.7)
    (hsize : ∀ i ≤ 2*m+1, (r.owner i).size = s)
    (h₀ : (m:ℝ)+1 + S ≤ 10)
    (he₀ : g + ((m:ℝ)+1 + S)^2/(2*L) ≤ E₀) (he₀' : E₀ ≤ 1)
    (hf₀ : 0 ≤ F₀) (hf₀' : E₀ * (2*S - E₀) ≤ F₀^2)
    (h₁ : (m:ℝ)+1 + F₀ ≤ 10)
    (he : g + ((m:ℝ)+1 + F₀)^2/(2*L) ≤ E) (he' : E ≤ 1)
    (hf : 0 ≤ F) (hf' : E * (2*S - E) ≤ F^2)
    (hD : 0 < D) (hD₁ : 2*F < 1+D) (hD₂ : D^2+E^2 ≤ 4*b^2)
    (hcut : 2*(m:ℝ)+1 + 2*F < ((m:ℝ)+1)*D)
    (hx : g + (2*(m:ℝ))^2/(8*L) ≤ x) (hx₁ : 0 < x) (hx₂ : x ≤ b)
    (hx₃ : 2 * S * x < 1 + x^2)
    (h₂ : (m:ℝ)+F ≤ 10)
    (he₂ : g + ((m:ℝ)+F)^2/(2*L) ≤ E') (he₂' : E' ≤ 1)
    (ht : 0 ≤ T) (ht' : E' * (2*S - E') ≤ T^2)
    (hY : 0 ≤ Y) (hY' : S^2 - 1/4 ≤ Y^2) (hY₂ : Y ≤ S)
    (hD₁' : 2*T < 1+D') (hD₂' : D'^2+(E'-S+Y)^2 ≤ 4*b^2)
    (hcut' : 2*(m:ℝ)-1 + 2*T < (m:ℝ)*D') : False := by
  let z (i : ℕ) := (r.owner i).position.re
  have hs₀ : 1 ≤ s := hb.trans hs
  have hbn : 0 ≤ b := by linarith
  have heq : (((2*m+1 : ℕ):ℝ)+1)/2 = (m:ℝ)+1 := by push_cast; ring
  have hfirst (i : ℕ) (hi : i ≤ 2*m+1) :=
    r.first_bounds hL hR hg hs₀ hs' hS hsize
      (by rw [heq]; exact h₀) (by rw [heq]; exact he₀) he₀' hf₀ hf₀'
      (by rw [heq]; exact h₁) (by rw [heq]; exact he) he' hf hf' i hi
  have hgap (i : ℕ) (hi : i < 2*m+1) :
      r.owner i = r.owner (i+1) ∨ D ≤ z (i+1) - z i := by
    have ha := hfirst i hi.le
    have ha' := hfirst (i+1) hi
    apply r.gap_bound hs hbn hD₁ hD₂ i (hsize i hi.le) (hsize (i+1) hi) ha.1 ha'.1
    simp only [Complex.sub_im] at ha ha'
    apply abs_le.mpr
    constructor <;> linarith [ha.2.1, ha.2.2, ha'.2.1, ha'.2.2]
  have hspan (i : ℕ) (hi : i+2 ≤ 2*m+1) : z i ≠ z (i+2) := by
    intro h
    have hn := r.no_three hR (by linarith : 0 < L) hg
      (by push_cast; convert hx using 1; ring) hx₁ hx₂ hx₃ i hi
      (hs.trans_eq (hsize i (by omega)).symm) ((hsize i (by omega)).trans_le hs')
    have h₁ := hgap i (by omega)
    have h₂ := hgap (i+1) (by omega)
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact hn (h₁.trans h₂)
    · have h₃ : z i = z (i+1) := by dsimp [z]; rw [h₁]
      linarith
    · have h₃ : z (i+1) = z (i+2) := by dsimp [z]; rw [h₂]
      linarith
    · linarith
  have hz (i : ℕ) (hi : i < 2*m+1) : z i = z (i+1) ∨ D ≤ z (i+1) - z i :=
    (hgap i hi).imp (fun he => by dsimp [z]; rw [he]) id
  have h := (path_bound z hD m hz hspan).2
  rcases h with h | hp
  · have h₁ := (abs_le.mp (hfirst 0 (by omega)).1).1
    have h₂' := (abs_le.mp (hfirst (2*m+1) le_rfl).1).2
    simp only [Complex.sub_re] at h₁ h₂'
    push_cast at h₁ h₂'
    dsimp [z] at h
    linarith
  have hp' (i : ℕ) (hi : i ≤ m) : r.owner (2*i) = r.owner (2*i+1) :=
    (hgap (2*i) (by omega)).resolve_right (by linarith [hp i hi])
  have hpair (i : ℕ) (hi : i ≤ m) :=
    r.paired_bounds hL hR hg hs₀ hs' hS hsize (fun j hj => (hfirst j hj).1)
      (by rw [heq]; linarith) (by rw [heq]; convert he₂ using 1; ring) he₂'
      ht ht' hY hY' hY₂ (2*i) (by omega) (hp' i hi)
  have hstep (i : ℕ) (hi : i < m) : D' ≤ z (2*(i+1)) - z (2*i) := by
    have ha := hpair i hi.le
    have hp₂ := hpair (i+1) hi
    have he' := hp' i hi.le
    have hne : r.owner (2*i+1) ≠ r.owner (2*i+2) := by
      intro he''
      have heq' := he'.trans he''
      exact hspan (2*i) (by omega) (by dsimp [z]; rw [heq'])
    have hxy := ha.2.1
    rw [he'] at hxy
    rw [show 2*(i+1) = 2*i+2 by omega] at hp₂ ⊢
    have hbound : |(r.owner (2*i+2)).position.im - (r.owner (2*i+1)).position.im| ≤ E'-S+Y := by
      rw [← he']
      simp only [Complex.sub_im] at ha hp₂
      apply abs_le.mpr
      constructor <;> linarith [ha.2.2.1, ha.2.2.2, hp₂.2.2.1, hp₂.2.2.2]
    have hgap' := (r.gap_bound hs hbn hD₁' hD₂' (2*i+1) (hsize _ (by omega))
      (hsize _ (by omega)) hxy hp₂.1 hbound).resolve_left hne
    dsimp [z]
    rw [← he'] at hgap'
    exact hgap'
  have hsum (i : ℕ) (hi : i ≤ m) : (i:ℝ)*D' ≤ z (2*i) - z 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      linarith [ih (by omega), hstep i (by omega)]
  have h₁ := (abs_le.mp (hpair 0 (by omega)).2.1).1
  have h₂' := (abs_le.mp (hpair m le_rfl).1).2
  have h₃ := hsum m le_rfl
  simp only [Complex.sub_re] at h₁ h₂'
  push_cast at h₁ h₂'
  dsimp [z] at h₃
  linarith


/-- Two kinds of upper row. The first forces the entire run to have
a common owner. The second excludes a middle owner and then uses the
small-disc spacing bound on the central subrun. -/
private theorem upper_common (r : Upper d n) {L g b e f E F U V x S : ℝ}
    (hn : 2 ≤ n) (hR : L ≤ d.size) (hg : r.gap ≤ g) (hmin : ∀ i, b ≤ (r.owner i).size)
    (hsmall : ∀ i ≤ n, (r.owner i).size ≤ S)
    (T : Test L b b e f 1 E F U V)
    (h₁ : g + ((n:ℝ)+1)^2/(8*L) ≤ e)
    (h₂ : g + ((n:ℝ)-1)^2/(8*L) ≤ f)
    (h₃ : g + 1/(8*L) ≤ x) (hx : 0 < x) (hx' : x ≤ b)
    (hcut : 2 * S * x < (n:ℝ)^2 / 4 + x ^ 2) :
    False := by
  have hstep (i : ℕ) (hi : i < n) : r.owner i = r.owner (i+1) := by
    have hbound (j : ℕ) (hj : j ≤ n) : ‖r.site j‖ ≤ d.size + e :=
      r.site_bound hR T.positive hg j hj h₁
    have him (j : ℕ) (hj : 0 < j) (hj' : j < n) : ‖r.site j‖ ≤ d.size + f := by
      have hwidth : |r.start + j| ≤ ((n:ℝ)-1)/2 := by
        have hleft : 1 ≤ (j:ℝ) := by exact_mod_cast hj
        have hright : (j:ℝ) + 1 ≤ n := by exact_mod_cast hj'
        apply abs_le.mpr
        constructor <;> linarith [r.hstart, r.hstart']
      have heq : r.site j = point (r.start + j) r.height := by
        apply Complex.ext
        · exact r.re j
        · exact r.im j
      rw [heq]
      apply r.bound hR T.positive hg hwidth
      convert h₂ using 1
      ring
    by_cases h : i+1 < n
    · exact r.toRow.same T hR i (i+1) (r.toRow.adj i)
        (r.outside i) (r.outside (i+1)) (hbound i hi.le) (him _ (by omega) h) (hmin _) (hmin _)
    · by_cases h' : 0 < i
      · exact (r.toRow.same T hR (i+1) i (by rw [dist_comm]; exact r.toRow.adj i)
          (r.outside _) (r.outside _) (hbound _ hi) (him _ h' hi) (hmin _) (hmin _)).symm
      · omega
  have hchain (i : ℕ) (hi : i ≤ n) : r.owner 0 = r.owner i := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (hstep i (by omega))
  have hmid := r.mid_bound hR T.positive hg h₃
  let z := ((n:ℝ)^2/4 + x^2)/(2*x)
  have hz : 2*z*x = (n:ℝ)^2/4 + x^2 := by dsimp [z]; field_simp
  have hbound := r.toRow.midpoint_bound 0 n (r.outside 0) (hchain n le_rfl)
    hmid hx (hx'.trans (hmin 0)) (a := z) (by rw [hz]; ring_nf; exact le_rfl)
  linarith [mul_le_mul_of_nonneg_right (hbound.trans (hsmall 0 (by omega))) hx.le]


private def Upper.trim {n k : ℕ} (r : Upper d n) (j : ℕ) (hj : n = k + 2*j) : Upper d k where
  site i := r.site (i + j)
  owner i := r.owner (i + j)
  height := r.height
  start := r.start + j
  re i := by rw [r.re]; push_cast; ring
  im i := r.im _
  covers i := r.covers _
  gap := r.gap
  hgap := r.hgap
  hheight := r.hheight
  hstart := by
    have h := r.hstart
    rw [show (n:ℝ) = k + 2*(j:ℝ) by exact_mod_cast hj] at h
    linarith
  hstart' := by
    have h := r.hstart'
    rw [show (n:ℝ) = k + 2*(j:ℝ) by exact_mod_cast hj] at h
    linarith

/-- The radius cap for nearby owners comes either from a forbidden
triple or from the middle radius bound and the gap between large discs. -/
private theorem cap_bound (C : Candidate A) {L b cap : ℚ}
    (hR : (L:ℝ) ≤ A.radius C.largest)
    (hmin : ∀ e : DiscAddress A, (b:ℝ) ≤ e.size)
    (hc : forbiddenTriple (707107/1000000) L cap b = true ∨
      200 ≤ A.radius C.largest ∧ 0.707 ≤ (b:ℝ) ∧ A.radius C.middle ≤ (cap:ℝ))
    (d : DiscAddress A) (hd : d.size = A.radius C.largest)
    (r : Row d) (i : ℕ) (hi : d.size < ‖r.site i‖)
    (h : ‖r.site i‖ - d.size ≤ 1.38) :
    (r.owner i).size ≤ (cap:ℝ) := by
  rcases hc with hc | ⟨hL,hb,hc⟩
  · apply (A.nearby_owner_lt_of_forbidden hc (hR.trans_eq hd.symm) hmin (r.ne i hi)
      (r.site i + d.position) _ _).le
    · rw [add_sub_cancel_right]
      linarith
    · simpa [dist_eq_norm, sub_sub_eq_add_sub, add_comm] using r.covers i
  · rcases C.sizes (r.owner i).index with he | he | he
    · exact (le_of_eq he).trans (C.first.le.trans hc)
    · exact (le_of_eq he).trans hc
    · have hrad : (r.owner i).size = A.radius C.largest := he
      have hgap := A.large_gap hL (fun j => hb.trans (hmin ⟨j,0,0⟩)) hd hrad (r.ne i hi).symm
      have hnorm := norm_le_insert' ((r.owner i).position - d.position) (r.site i)
      rw [← dist_eq_norm ((r.owner i).position - d.position) (r.site i), dist_comm _ (r.site i)] at hnorm
      have hdist : dist d.position (r.owner i).position ≤ 2 * A.radius C.largest + 1.38 := by
        rw [dist_comm, dist_eq_norm]
        linarith [r.covers i]
      nlinarith [pow_le_pow_left₀ dist_nonneg hdist 2]

private theorem excludes (C : Candidate A) {L b S t a cap P : ℚ} {N : ℕ}
    (hR : (L:ℝ) ≤ A.radius C.largest) (hL : 75 ≤ (L:ℝ))
    (hb : (b:ℝ) ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ (S:ℝ))
    (ha : (a:ℝ) ≤ A.radius C.middle)
    (hc : forbiddenTriple (707107/1000000) L cap b = true ∨
      200 ≤ A.radius C.largest ∧ 0.707 ≤ (b:ℝ) ∧ A.radius C.middle ≤ (cap:ℝ))
    (hP : 0 ≤ (P:ℝ)) (hp : 2 * (t:ℝ) ≤ L * (P:ℝ)^2)
    (steps : List Step) (h : chainValid L b P cap a 0 steps = true)
    (D₁ D₂ F₁ : SwitchData)
    (hc₁ : D₁.valid L a b (height L P 1) (height L P 0) = true)
    (hc₂ : D₂.valid L a b (height L P 2) (height L P 1) = true)
    (hf₁ : F₁.valid L b b (height L P 0) (height L P 1) = true)
    (hf : (∃ Y : ℝ, Lens L b S t P Y) ∨
      (∃ F₂ : SwitchData, F₂.valid L b b (height L P 1) (height L P 2) = true ∧
        0 < (height L P 1 : ℝ) ∧ (height L P 1 : ℝ) ≤ b ∧
        2 * (S:ℝ) * (height L P 1 : ℝ) < 1 + (height L P 1:ℝ)^2))
    (hu : ∀ (d : DiscAddress A) (r : Upper d N), (L:ℝ) ≤ d.size →
      r.gap ≤ 1 - (t:ℝ) → (∀ i, (b:ℝ) ≤ (r.owner i).size) →
      (∀ i, ‖r.site i‖ - d.size ≤ 1.38 → (r.owner i).size ≤ (cap:ℝ)) →
      (∀ i, (r.owner i).size < (a:ℝ) → (r.owner i).size = A.radius C.smallest) → False) :
    False := by
  let d : DiscAddress A := ⟨C.largest,0,0⟩
  have hd : d.size = A.radius C.largest := rfl
  have hR' := hR.trans_eq hd.symm
  have hmin (e : DiscAddress A) : (b:ℝ) ≤ e.size := by
    rcases C.sizes e.index with he | he | he
    · exact hb.trans_eq he.symm
    · exact hb.trans (C.first.le.trans_eq he.symm)
    · exact hb.trans ((C.first.trans C.second).le.trans_eq he.symm)
  have hclass (e : DiscAddress A) (h' : e.size < (a:ℝ)) : e.size = A.radius C.smallest := by
    rcases C.sizes e.index with he | he | he
    · exact he
    · exact (h'.not_ge (ha.trans_eq he.symm)).elim
    · exact (h'.not_ge (ha.trans (C.second.le.trans_eq he.symm))).elim
  obtain ⟨c,ht⟩ := chord_exists d (by linarith)
  by_cases hdepth : c.depth ≤ (t:ℝ)
  · exact c.excludes hR' (by linarith) hdepth hP hp (fun i => hmin _) 
      (fun i => cap_bound C hR hmin hc d hd c.toRow i (c.outside i))
      (fun i => or_iff_not_imp_right.mpr (fun he => (hclass _ (lt_of_not_ge he)).trans_le hs))
      steps h D₁ D₂ F₁ hc₁ hc₂ hf₁ hf
  · obtain ⟨r,hgap⟩ := upper_exists d N
    exact hu d r hR' (by linarith) (fun i => hmin _)
      (fun i => cap_bound C hR hmin hc d hd r.toRow i (r.outside i)) (fun i => hclass _)

set_option maxHeartbeats 1000000 in
private theorem case_460_1000 (C : Candidate A) (hr : 460 ≤ A.radius C.largest)
    (hb : 1 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.1)
    (ha : 2.915 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 460) (a := 2.915) (b := 1) (S := 1.1) (t := 0.9)
    (P := 0.062555) (cap := 31) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.605791, 0.492094, 1.003164, 1.001087⟩, 0.356769, 0.508838, 1.311516⟩,
      ⟨⟨0.859058, 0.596582, 1.003164, 1.001087⟩, 0.356769, 0.628407, 4.077613⟩,
      ⟨⟨1.253493, 0.680887, 1.004423, 1.001087⟩, 0.356769, 0.73159, 7.528758⟩,
      ⟨⟨1.989459, 0.751221, 1.008151, 1.001087⟩, 0.356769, 0.82456, 11.365495⟩,
      ⟨⟨2.758951, 0.810644, 1.012279, 1.001087⟩, 0.356769, 0.910451, 15.433319⟩,
      ⟨⟨3.552637, 0.860853, 1.016637, 1.001087⟩, 0.356769, 0.991107, 19.640649⟩,
      ⟨⟨4.364817, 0.902832, 1.021126, 1.001087⟩, 0.356769, 1.067713, 23.928596⟩,
      ⟨⟨5.191719, 0.937138, 1.02568, 1.001087⟩, 0.356769, 1.141086, 28.257011⟩,
      ⟨⟨6.030668, 0.964041, 1.030257, 1.001087⟩, 0.356769, 1.211814, 32.597512⟩]
    (by decide +kernel) ⟨0.859058, 0.351047, 1.003164, 1.001087⟩ ⟨1.054578, 0.492094, 1.003164, 1.001087⟩ ⟨0.351047, 0.492094, 1.001087, 1.001087⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inl ⟨0.979796, by constructor <;> norm_num⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 460 2.915 1 0.117392 0.117392 1 0.818911 0.47011 1.003164 1.001087 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.100272)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 7 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 7) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    have ht' : Test 460 1 1 0.117392 0.109783 1 0.47011 0.455537 1.001087 1.001087 := by
      constructor <;> norm_num
    exact upper_common q (by decide) hR hg (fun i => by change 1 ≤ (r.owner (i+0)).size; linarith [hmin (i+0)])
      (fun i hi => (hq i hi).trans_le hs) ht' (x := 0.100272)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1000000 in
private theorem case_460_1100 (C : Candidate A) (hr : 460 ≤ A.radius C.largest)
    (hb : 1.1 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.25)
    (ha : 2.915 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 460) (a := 2.915) (b := 1.1) (S := 1.25) (t := 0.865)
    (P := 0.061326) (cap := 31) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.599977, 0.5131, 1.003164, 1.001195⟩, 0.353308, 0.503984, 1.337953⟩,
      ⟨⟨0.851047, 0.623483, 1.003164, 1.001195⟩, 0.353308, 0.622513, 4.15775⟩,
      ⟨⟨1.254462, 0.713387, 1.00451, 1.001195⟩, 0.353308, 0.724839, 7.674459⟩,
      ⟨⟨1.990749, 0.789268, 1.008308, 1.001195⟩, 0.353308, 0.817073, 11.582447⟩,
      ⟨⟨2.760636, 0.854325, 1.012512, 1.001195⟩, 0.353308, 0.902316, 15.724036⟩,
      ⟨⟨3.554767, 0.910356, 1.016948, 1.001195⟩, 0.353308, 0.982388, 20.005915⟩,
      ⟨⟨4.367445, 0.95843, 1.021515, 1.001195⟩, 0.353308, 1.058465, 24.367955⟩,
      ⟨⟨5.194879, 0.99919, 1.026146, 1.001195⟩, 0.353308, 1.131351, 28.769395⟩,
      ⟨⟨6.034398, 1.032997, 1.030797, 1.001195⟩, 0.353308, 1.201629, 33.181318⟩]
    (by decide +kernel) ⟨0.851047, 0.365258, 1.003164, 1.001195⟩ ⟨1.045027, 0.5131, 1.003164, 1.001195⟩ ⟨0.365258, 0.5131, 1.001195, 1.001195⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inl ⟨1.145644, by constructor <;> norm_num⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 460 2.915 1.1 0.152392 0.152392 1 0.930174 0.558605 1.003164 1.001195 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.135272)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 7 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 7) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    have ht' : Test 460 1.1 1.1 0.152392 0.144783 1 0.558605 0.545492 1.001195 1.001195 := by
      constructor <;> norm_num
    exact upper_common q (by decide) hR hg (fun i => by change 1.1 ≤ (r.owner (i+0)).size; linarith [hmin (i+0)])
      (fun i hi => (hq i hi).trans_le hs) ht' (x := 0.135272)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1000000 in
private theorem case_460_1250 (C : Candidate A) (hr : 460 ≤ A.radius C.largest)
    (hb : 1.25 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.7)
    (ha : 2.915 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 460) (a := 2.915) (b := 1.25) (S := 1.7) (t := 0.9)
    (P := 0.062555) (cap := 12) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.605791, 0.553973, 1.003164, 1.001358⟩, 0.356769, 0.508838, 1.311516⟩,
      ⟨⟨0.859058, 0.674266, 1.003164, 1.001358⟩, 0.356769, 0.628407, 4.077613⟩,
      ⟨⟨1.253493, 0.772925, 1.004423, 1.001358⟩, 0.356769, 0.73159, 7.528758⟩,
      ⟨⟨1.989459, 0.856918, 1.008151, 1.001358⟩, 0.356769, 0.82456, 11.365495⟩,
      ⟨⟨2.758951, 0.929717, 1.012279, 1.001358⟩, 0.356769, 0.910451, 15.433319⟩]
    (by decide +kernel) ⟨0.859058, 0.39377, 1.003164, 1.001358⟩ ⟨1.054578, 0.553973, 1.003164, 1.001358⟩ ⟨0.39377, 0.553973, 1.001358, 1.001358⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inr ⟨⟨0.553973, 0.674266, 1.001358, 1.001358⟩, by decide +kernel, by norm_num [height], by norm_num [height], by norm_num [height]⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 460 2.915 1.25 0.117392 0.117392 1 0.818911 0.528866 1.003164 1.001358 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.100272)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 7 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 7) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    have ht' : Test 460 1.25 1.25 0.117392 0.109783 1 0.528866 0.512256 1.001358 1.001358 := by
      constructor <;> norm_num
    exact upper_common q (by decide) hR hg (fun i => by change 1.25 ≤ (r.owner (i+0)).size; linarith [hmin (i+0)])
      (fun i hi => (hq i hi).trans_le hs) ht' (x := 0.100272)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1000000 in
private theorem case_235_1000 (C : Candidate A) (hr : 235 ≤ A.radius C.largest)
    (hb : 1 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.02)
    (ha : 2.915 ≤ A.radius C.middle) (hc : A.radius C.middle ≤ 20) : False := by
  refine excludes C (L := 235) (a := 2.915) (b := 1) (S := 1.02) (t := 0.878)
    (P := 0.086443) (cap := 20) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inr ⟨by linarith, by norm_num, by norm_num; exact hc⟩)
    (by norm_num) (by norm_num)
    [⟨⟨0.713108, 0.57436, 1.006184, 1.002126⟩, 0.420882, 0.602324, 0.922301⟩,
      ⟨⟨1.012244, 0.692392, 1.006184, 1.002126⟩, 0.420882, 0.746295, 2.872468⟩,
      ⟨⟨1.243373, 0.784456, 1.006184, 1.002126⟩, 0.420882, 0.871568, 5.284387⟩,
      ⟨⟨1.96721, 0.857435, 1.011181, 1.002126⟩, 0.420882, 0.985299, 7.939665⟩,
      ⟨⟨2.733553, 0.91443, 1.016753, 1.002126⟩, 0.420882, 1.091104, 10.726246⟩,
      ⟨⟨3.523543, 0.956832, 1.022568, 1.002126⟩, 0.420882, 1.191098, 13.578511⟩,
      ⟨⟨4.331377, 0.985048, 1.028485, 1.002126⟩, 0.420882, 1.286635, 16.454964⟩,
      ⟨⟨5.153146, 0.998766, 1.034419, 1.002126⟩, 0.420882, 1.378643, 19.327988⟩,
      ⟨⟨5.986044, 1, 1.040311, 1.002126⟩, 0.420882, 1.467785, 22.178669⟩]
    (by decide +kernel) ⟨1.012244, 0.411457, 1.006184, 1.002126⟩ ⟨1.243373, 0.57436, 1.006184, 1.002126⟩ ⟨0.411457, 0.57436, 1.002126, 1.002126⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inl ⟨0.889045, by constructor <;> norm_num⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 235 2.915 1 0.156043 0.156043 1 0.940948 0.536411 1.006184 1.002126 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.122532)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 3 := r.trim 2 (by decide)
    have hq (i : ℕ) (hi : i ≤ 3) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+2) (by omega)
    have ht' : Test 235 1 1 0.130511 0.124128 1 0.493953 0.482544 1.002126 1.002126 := by
      constructor <;> norm_num
    exact upper_common q (by decide) hR hg (fun i => by change 1 ≤ (r.owner (i+2)).size; linarith [hmin (i+2)])
      (fun i hi => (hq i hi).trans_le hs) ht' (x := 0.122532)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1000000 in
private theorem case_235_1020 (C : Candidate A) (hr : 235 ≤ A.radius C.largest)
    (hb : 1.02 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.025)
    (ha : 2.915 ≤ A.radius C.middle) (hc : A.radius C.middle ≤ 20) : False := by
  refine excludes C (L := 235) (a := 2.915) (b := 1.02) (S := 1.025) (t := 0.868)
    (P := 0.08595) (cap := 20) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inr ⟨by linarith, by norm_num, by norm_num; exact hc⟩)
    (by norm_num) (by norm_num)
    [⟨⟨0.711151, 0.579215, 1.006184, 1.002168⟩, 0.419709, 0.600685, 0.927741⟩,
      ⟨⟨1.009578, 0.698821, 1.006184, 1.002168⟩, 0.419709, 0.744311, 2.888712⟩,
      ⟨⟨1.240232, 0.792486, 1.006184, 1.002168⟩, 0.419709, 0.869302, 5.313607⟩,
      ⟨⟨1.967905, 0.867161, 1.011243, 1.002168⟩, 0.419709, 0.982794, 7.982738⟩,
      ⟨⟨2.73444, 0.925997, 1.016843, 1.002168⟩, 0.419709, 1.08839, 10.783417⟩,
      ⟨⟨3.524647, 0.970436, 1.022687, 1.002168⟩, 0.419709, 1.188197, 13.649684⟩,
      ⟨⟨4.332721, 1.000947, 1.028632, 1.002168⟩, 0.419709, 1.283566, 16.539811⟩,
      ⟨⟨5.154747, 1.017305, 1.034593, 1.002168⟩, 0.419709, 1.375421, 19.426065⟩,
      ⟨⟨5.987917, 1.02, 1.040512, 1.002168⟩, 0.419709, 1.464423, 22.289452⟩]
    (by decide +kernel) ⟨1.009578, 0.414634, 1.006184, 1.002168⟩ ⟨1.240232, 0.579215, 1.006184, 1.002168⟩ ⟨0.414634, 0.579215, 1.002168, 1.002168⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inl ⟨0.894777, by constructor <;> norm_num⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 235 2.915 1.02 0.166043 0.166043 1 0.969774 0.557815 1.006184 1.002168 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.132532)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 3 := r.trim 2 (by decide)
    have hq (i : ℕ) (hi : i ≤ 3) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+2) (by omega)
    have ht' : Test 235 1.02 1.02 0.140511 0.134128 1 0.516623 0.5056 1.002168 1.002168 := by
      constructor <;> norm_num
    exact upper_common q (by decide) hR hg (fun i => by change 1.02 ≤ (r.owner (i+2)).size; linarith [hmin (i+2)])
      (fun i hi => (hq i hi).trans_le hs) ht' (x := 0.132532)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1000000 in
private theorem case_235_1025 (C : Candidate A) (hr : 235 ≤ A.radius C.largest)
    (hb : 1.025 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.03)
    (ha : 2.915 ≤ A.radius C.middle) (hc : A.radius C.middle ≤ 20) : False := by
  refine excludes C (L := 235) (a := 2.915) (b := 1.025) (S := 1.03) (t := 0.861)
    (P := 0.085602) (cap := 20) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inr ⟨by linarith, by norm_num, by norm_num; exact hc⟩)
    (by norm_num) (by norm_num)
    [⟨⟨0.709766, 0.579757, 1.006184, 1.002179⟩, 0.418879, 0.599525, 0.931617⟩,
      ⟨⟨1.00769, 0.699684, 1.006184, 1.002179⟩, 0.418879, 0.742907, 2.900284⟩,
      ⟨⟨1.238009, 0.793731, 1.006184, 1.002179⟩, 0.418879, 0.867699, 5.334418⟩,
      ⟨⟨1.968394, 0.868855, 1.011287, 1.002179⟩, 0.418879, 0.981022, 8.013411⟩,
      ⟨⟨2.735065, 0.928214, 1.016907, 1.002179⟩, 0.418879, 1.08647, 10.824128⟩,
      ⟨⟨3.525426, 0.973265, 1.022771, 1.002179⟩, 0.418879, 1.186145, 13.700355⟩,
      ⟨⟨4.33367, 1.004492, 1.028737, 1.002179⟩, 0.418879, 1.281395, 16.600213⟩,
      ⟨⟨5.155878, 1.021696, 1.034717, 1.002179⟩, 0.418879, 1.373142, 19.495874⟩,
      ⟨⟨5.989241, 1.025, 1.040655, 1.002179⟩, 0.418879, 1.462044, 22.368318⟩]
    (by decide +kernel) ⟨1.00769, 0.414909, 1.006184, 1.002179⟩ ⟨1.238009, 0.579757, 1.006184, 1.002179⟩ ⟨0.414909, 0.579757, 1.002179, 1.002179⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inl ⟨0.9005, by constructor <;> norm_num⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 235 2.915 1.025 0.173043 0.173043 1 0.989393 0.569908 1.006184 1.002179 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.139532)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 5 := r.trim 1 (by decide)
    have hq (i : ℕ) (hi : i ≤ 5) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+1) (by omega)
    apply Upper.small_exclusion (m := 2) q (E₀ := 0.173556) (F₀ := 0.572192) (E := 0.166151)
      (F := 0.560951) (D := 2.043255) (E' := 0.152955) (T := 0.540086) (Y := 0.9005)
      (D' := 2.049865) (x := 0.147511) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_235_1030 (C : Candidate A) (hr : 235 ≤ A.radius C.largest)
    (hb : 1.03 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.035)
    (ha : 2.915 ≤ A.radius C.middle) (hc : A.radius C.middle ≤ 20) : False := by
  refine excludes C (L := 235) (a := 2.915) (b := 1.03) (S := 1.035) (t := 0.852)
    (P := 0.085154) (cap := 20) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inr ⟨by linarith, by norm_num, by norm_num; exact hc⟩)
    (by norm_num) (by norm_num)
    [⟨⟨0.707979, 0.579992, 1.006184, 1.00219⟩, 0.417808, 0.598028, 0.936651⟩,
      ⟨⟨1.005255, 0.700206, 1.006184, 1.00219⟩, 0.417808, 0.741096, 2.91531⟩,
      ⟨⟨1.235209, 0.794625, 1.006184, 1.00219⟩, 0.417808, 0.865632, 5.361432⟩,
      ⟨⟨1.969021, 0.870205, 1.011343, 1.00219⟩, 0.417808, 0.978736, 8.053234⟩,
      ⟨⟨2.735869, 0.930114, 1.016991, 1.00219⟩, 0.417808, 1.083993, 10.876977⟩,
      ⟨⟨3.526429, 0.975818, 1.022881, 1.00219⟩, 0.417808, 1.183498, 13.766122⟩,
      ⟨⟨4.334892, 1.007821, 1.028873, 1.00219⟩, 0.417808, 1.278595, 16.678592⟩,
      ⟨⟨5.157334, 1.025948, 1.034879, 1.00219⟩, 0.417808, 1.370202, 19.586464⟩,
      ⟨⟨5.990948, 1.03, 1.04084, 1.00219⟩, 0.417808, 1.458977, 22.470605⟩]
    (by decide +kernel) ⟨1.005255, 0.414949, 1.006184, 1.00219⟩ ⟨1.23514, 0.579992, 1.006184, 1.00219⟩ ⟨0.414949, 0.579992, 1.00219, 1.00219⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inl ⟨0.906215, by constructor <;> norm_num⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 235 2.915 1.03 0.182043 0.182043 1 1.013988 0.584696 1.006184 1.00219 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.148532)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 5 := r.trim 1 (by decide)
    have hq (i : ℕ) (hi : i ≤ 5) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+1) (by omega)
    apply Upper.small_exclusion (m := 2) q (E₀ := 0.182641) (F₀ := 0.58712) (E := 0.175378)
      (F := 0.576434) (D := 2.052521) (E' := 0.162124) (T := 0.556159) (Y := 0.906215)
      (D' := 2.05973) (x := 0.156511) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_235_1035 (C : Candidate A) (hr : 235 ≤ A.radius C.largest)
    (hb : 1.035 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.04)
    (ha : 2.915 ≤ A.radius C.middle) (hc : A.radius C.middle ≤ 20) : False := by
  refine excludes C (L := 235) (a := 2.915) (b := 1.035) (S := 1.04) (t := 0.842)
    (P := 0.084652) (cap := 20) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inr ⟨by linarith, by norm_num, by norm_num; exact hc⟩)
    (by norm_num) (by norm_num)
    [⟨⟨0.705971, 0.580051, 1.006184, 1.0022⟩, 0.416605, 0.596347, 0.942349⟩,
      ⟨⟨1.002518, 0.70053, 1.006184, 1.0022⟩, 0.416605, 0.739061, 2.932323⟩,
      ⟨⟨1.23575, 0.795311, 1.00622, 1.0022⟩, 0.416605, 0.863309, 5.392018⟩,
      ⟨⟨1.969723, 0.871349, 1.011408, 1.0022⟩, 0.416605, 0.976168, 8.098306⟩,
      ⟨⟨2.736768, 0.931817, 1.017085, 1.0022⟩, 0.416605, 1.081211, 10.936777⟩,
      ⟨⟨3.527551, 0.978192, 1.023006, 1.0022⟩, 0.416605, 1.180525, 13.84053⟩,
      ⟨⟨4.336259, 1.010996, 1.029027, 1.0022⟩, 0.416605, 1.27545, 16.767262⟩,
      ⟨⟨5.158966, 1.030081, 1.035061, 1.0022⟩, 0.416605, 1.366901, 19.688908⟩,
      ⟨⟨5.992858, 1.035, 1.041049, 1.0022⟩, 0.416605, 1.455532, 22.586295⟩]
    (by decide +kernel) ⟨1.002518, 0.414854, 1.006184, 1.0022⟩ ⟨1.231916, 0.580051, 1.006184, 1.0022⟩ ⟨0.414854, 0.580051, 1.0022, 1.0022⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inl ⟨0.911922, by constructor <;> norm_num⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 235 2.915 1.035 0.192043 0.192043 1 1.040544 0.600541 1.006184 1.0022 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.158532)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 7 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 7) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    apply Upper.small_exclusion (m := 3) q (E₀ := 0.212046) (F₀ := 0.629359) (E := 0.203598)
      (F := 0.618088) (D := 2.059963) (E' := 0.185853) (T := 0.593324) (Y := 0.911922)
      (D' := 2.069193) (x := 0.177149) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_235_1040 (C : Candidate A) (hr : 235 ≤ A.radius C.largest)
    (hb : 1.04 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.045)
    (ha : 2.915 ≤ A.radius C.middle) (hc : A.radius C.middle ≤ 20) : False := by
  refine excludes C (L := 235) (a := 2.915) (b := 1.04) (S := 1.045) (t := 0.833)
    (P := 0.084199) (cap := 20) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inr ⟨by linarith, by norm_num, by norm_num; exact hc⟩)
    (by norm_num) (by norm_num)
    [⟨⟨0.704154, 0.580236, 1.006184, 1.002211⟩, 0.415516, 0.594826, 0.947546⟩,
      ⟨⟨1.000041, 0.70099, 1.006184, 1.002211⟩, 0.415516, 0.73722, 2.947839⟩,
      ⟨⟨1.236237, 0.79613, 1.006253, 1.002211⟩, 0.415516, 0.861207, 5.419912⟩,
      ⟨⟨1.970357, 0.872614, 1.011466, 1.002211⟩, 0.415516, 0.973845, 8.139398⟩,
      ⟨⟨2.737578, 0.933619, 1.017171, 1.002211⟩, 0.415516, 1.078694, 10.991295⟩,
      ⟨⟨3.528565, 0.980633, 1.023119, 1.002211⟩, 0.415516, 1.177836, 13.908344⟩,
      ⟨⟨4.337494, 1.014195, 1.029167, 1.002211⟩, 0.415516, 1.272606, 16.84805⟩,
      ⟨⟨5.160438, 1.034181, 1.035227, 1.002211⟩, 0.415516, 1.363915, 19.782254⟩,
      ⟨⟨5.994585, 1.04, 1.04124, 1.002211⟩, 0.415516, 1.452416, 22.691691⟩]
    (by decide +kernel) ⟨1.000041, 0.414858, 1.006184, 1.002211⟩ ⟨1.228997, 0.580236, 1.006184, 1.002211⟩ ⟨0.414858, 0.580236, 1.002211, 1.002211⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inl ⟨0.91762, by constructor <;> norm_num⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 235 2.915 1.04 0.201043 0.201043 1 1.063797 0.614615 1.006184 1.002211 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.167532)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 7 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 7) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    apply Upper.small_exclusion (m := 3) q (E₀ := 0.221154) (F₀ := 0.642887) (E := 0.212865)
      (F := 0.632121) (D := 2.069079) (E' := 0.195069) (T := 0.607983) (Y := 0.91762)
      (D' := 2.078898) (x := 0.186149) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_235_1045 (C : Candidate A) (hr : 235 ≤ A.radius C.largest)
    (hb : 1.045 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.05)
    (ha : 2.915 ≤ A.radius C.middle) (hc : A.radius C.middle ≤ 20) : False := by
  refine excludes C (L := 235) (a := 2.915) (b := 1.045) (S := 1.05) (t := 0.82)
    (P := 0.083539) (cap := 20) (N := 9) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inr ⟨by linarith, by norm_num, by norm_num; exact hc⟩)
    (by norm_num) (by norm_num)
    [⟨⟨0.701497, 0.579784, 1.006184, 1.002221⟩, 0.413925, 0.592603, 0.95521⟩,
      ⟨⟨0.996419, 0.700741, 1.006184, 1.002221⟩, 0.413925, 0.734529, 2.970723⟩,
      ⟨⟨1.236943, 0.79622, 1.006301, 1.002221⟩, 0.413925, 0.858136, 5.461036⟩,
      ⟨⟨1.971274, 0.873166, 1.011553, 1.002221⟩, 0.413925, 0.97045, 8.199985⟩,
      ⟨⟨2.738758, 0.934761, 1.017298, 1.002221⟩, 0.413925, 1.075017, 11.071642⟩,
      ⟨⟨3.530037, 0.982502, 1.023286, 1.002221⟩, 0.413925, 1.173907, 14.008283⟩,
      ⟨⟨4.339292, 1.016945, 1.029374, 1.002221⟩, 0.413925, 1.26845, 16.967103⟩,
      ⟨⟨5.162584, 1.037994, 1.035472, 1.002221⟩, 0.413925, 1.359553, 19.91976⟩,
      ⟨⟨5.997101, 1.045, 1.041521, 1.002221⟩, 0.413925, 1.447865, 22.846902⟩]
    (by decide +kernel) ⟨0.996419, 0.414373, 1.006184, 1.002221⟩ ⟨1.22473, 0.579784, 1.006184, 1.002221⟩ ⟨0.414373, 0.579784, 1.002221, 1.002221⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inl ⟨0.92331, by constructor <;> norm_num⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 235 2.915 1.045 0.233192 0.233192 1 1.142424 0.658022 1.006184 1.002221 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.180532)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 9) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 9 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 9) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    apply Upper.small_exclusion (m := 4) q (E₀ := 0.257878) (F₀ := 0.689234) (E := 0.248867)
      (F := 0.678739) (D := 2.07513) (E' := 0.226576) (T := 0.651516) (Y := 0.92331)
      (D' := 2.087611) (x := 0.214043) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_235_1050 (C : Candidate A) (hr : 235 ≤ A.radius C.largest)
    (hb : 1.05 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.06)
    (ha : 2.915 ≤ A.radius C.middle) (hc : A.radius C.middle ≤ 20) : False := by
  refine excludes C (L := 235) (a := 2.915) (b := 1.05) (S := 1.06) (t := 0.804)
    (P := 0.08272) (cap := 20) (N := 9) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inr ⟨by linarith, by norm_num, by norm_num; exact hc⟩)
    (by norm_num) (by norm_num)
    [⟨⟨0.698186, 0.578825, 1.006184, 1.002232⟩, 0.411941, 0.589832, 0.964882⟩,
      ⟨⟨0.991904, 0.699925, 1.006184, 1.002232⟩, 0.411941, 0.731176, 2.999597⟩,
      ⟨⟨1.237815, 0.79572, 1.006362, 1.002232⟩, 0.411941, 0.85431, 5.512912⟩,
      ⟨⟨1.972411, 0.873137, 1.011662, 1.002232⟩, 0.411941, 0.966221, 8.276387⟩,
      ⟨⟨2.740219, 0.935356, 1.017457, 1.002232⟩, 0.411941, 1.070436, 11.172952⟩,
      ⟨⟨3.531868, 0.983884, 1.023497, 1.002232⟩, 0.411941, 1.169013, 14.134252⟩,
      ⟨⟨4.341526, 1.019295, 1.029634, 1.002232⟩, 0.411941, 1.263274, 17.117117⟩,
      ⟨⟨5.165253, 1.04152, 1.03578, 1.002232⟩, 0.411941, 1.35412, 20.093⟩]
    (by decide +kernel) ⟨0.991904, 0.413499, 1.006184, 1.002232⟩ ⟨1.219409, 0.578825, 1.006184, 1.002232⟩ ⟨0.413499, 0.578825, 1.002232, 1.002232⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inl ⟨0.934666, by constructor <;> norm_num⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 235 2.915 1.05 0.249192 0.249192 1 1.179277 0.679122 1.006184 1.002232 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.196532)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 9) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 9 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 9) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    apply Upper.small_exclusion (m := 4) q (E₀ := 0.274136) (F₀ := 0.71135) (E := 0.265404)
      (F := 0.701582) (D := 2.083161) (E' := 0.243032) (T := 0.675399) (Y := 0.934666)
      (D' := 2.096699) (x := 0.230043) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_235_1060 (C : Candidate A) (hr : 235 ≤ A.radius C.largest)
    (hb : 1.06 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.08)
    (ha : 2.915 ≤ A.radius C.middle) (hc : A.radius C.middle ≤ 20) : False := by
  refine excludes C (L := 235) (a := 2.915) (b := 1.06) (S := 1.08) (t := 0.768)
    (P := 0.080847) (cap := 20) (N := 11) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inr ⟨by linarith, by norm_num, by norm_num; exact hc⟩)
    (by norm_num) (by norm_num)
    [⟨⟨0.690549, 0.576077, 1.006184, 1.002253⟩, 0.407369, 0.583447, 0.987683⟩,
      ⟨⟨0.981491, 0.697353, 1.006184, 1.002253⟩, 0.407369, 0.72345, 3.067661⟩,
      ⟨⟨1.239787, 0.793723, 1.006506, 1.002253⟩, 0.407369, 0.845495, 5.63515⟩,
      ⟨⟨1.974992, 0.87207, 1.011919, 1.002253⟩, 0.407369, 0.95648, 8.45632⟩,
      ⟨⟨2.743548, 0.935562, 1.017834, 1.002253⟩, 0.407369, 1.059885, 11.411441⟩,
      ⟨⟨3.536047, 0.98572, 1.023992, 1.002253⟩, 0.407369, 1.157743, 14.430641⟩,
      ⟨⟨4.346635, 1.023153, 1.030247, 1.002253⟩, 0.407369, 1.251357, 17.469894⟩,
      ⟨⟨5.171361, 1.04785, 1.036504, 1.002253⟩, 0.407369, 1.341614, 20.500176⟩]
    (by decide +kernel) ⟨0.981491, 0.411123, 1.006184, 1.002253⟩ ⟨1.207134, 0.576077, 1.006184, 1.002253⟩ ⟨0.411123, 0.576077, 1.002253, 1.002253⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inl ⟨0.957288, by constructor <;> norm_num⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 235 2.915 1.06 0.308596 0.308596 1 1.305329 0.747658 1.006184 1.002253 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.232532)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 11) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 11 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 11) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    apply Upper.small_exclusion (m := 5) q (E₀ := 0.338652) (F₀ := 0.785369) (E := 0.329961)
      (F := 0.777073) (D := 2.094164) (E' := 0.30301) (T := 0.750125) (Y := 0.957288)
      (D' := 2.112319) (x := 0.285192) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_235_1080 (C : Candidate A) (hr : 235 ≤ A.radius C.largest)
    (hb : 1.08 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.118)
    (ha : 2.915 ≤ A.radius C.middle) (hc : A.radius C.middle ≤ 20) : False := by
  refine excludes C (L := 235) (a := 2.915) (b := 1.08) (S := 1.118) (t := 0.69)
    (P := 0.076632) (cap := 20) (N := 13) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inr ⟨by linarith, by norm_num, by norm_num; exact hc⟩)
    (by norm_num) (by norm_num)
    [⟨⟨0.673028, 0.568562, 1.006184, 1.002296⟩, 0.396888, 0.568814, 1.042794⟩,
      ⟨⟨0.957589, 0.689865, 1.006184, 1.002296⟩, 0.396888, 0.705755, 3.232088⟩,
      ⟨⟨1.244125, 0.787175, 1.006854, 1.002296⟩, 0.396888, 0.825313, 5.930154⟩,
      ⟨⟨1.980728, 0.867247, 1.012539, 1.002296⟩, 0.396888, 0.934186, 8.890068⟩,
      ⟨⟨2.750998, 0.933213, 1.01874, 1.002296⟩, 0.396888, 1.035749, 11.985615⟩,
      ⟨⟨3.545443, 0.98661, 1.025185, 1.002296⟩, 0.396888, 1.131972, 15.143351⟩,
      ⟨⟨4.358165, 1.0281, 1.031717, 1.002296⟩, 0.396888, 1.224113, 18.317269⟩,
      ⟨⟨5.185193, 1.057776, 1.038242, 1.002296⟩, 0.396888, 1.313034, 21.477069⟩]
    (by decide +kernel) ⟨0.957589, 0.404868, 1.006184, 1.002296⟩ ⟨1.178944, 0.568562, 1.006184, 1.002296⟩ ⟨0.404868, 0.568562, 1.002296, 1.002296⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inl ⟨0.999962, by constructor <;> norm_num⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 235 2.915 1.08 0.414256 0.414256 1 1.497834 0.850403 1.006184 1.002296 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.310532)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 13) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 13 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 13) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    apply Upper.small_exclusion (m := 6) q (E₀ := 0.450217) (F₀ := 0.896655) (E := 0.442675)
      (F := 0.890989) (D := 2.114152) (E' := 0.411034) (T := 0.866097) (Y := 0.999962)
      (D' := 2.140035) (x := 0.386596) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_235_1118 (C : Candidate A) (hr : 235 ≤ A.radius C.largest)
    (hb : 1.118 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.178)
    (ha : 2.915 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 235) (a := 2.915) (b := 1.118) (S := 1.178) (t := 0.6)
    (P := 0.071459) (cap := 19) (N := 11) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.650842, 0.56184, 1.006184, 1.002376⟩, 0.383632, 0.550325, 1.118696⟩,
      ⟨⟨0.927308, 0.683835, 1.006184, 1.002376⟩, 0.383632, 0.683412, 3.458365⟩,
      ⟨⟨1.249281, 0.782897, 1.007332, 1.002376⟩, 0.383632, 0.799849, 6.335378⟩,
      ⟨⟨1.987658, 0.86565, 1.01339, 1.002376⟩, 0.383632, 0.906076, 9.484696⟩,
      ⟨⟨2.760106, 0.935192, 1.019981, 1.002376⟩, 0.383632, 1.005336, 12.771164⟩,
      ⟨⟨3.557026, 0.993081, 1.026814, 1.002376⟩, 0.383632, 1.099517, 16.116518⟩,
      ⟨⟨4.372467, 1.040046, 1.033722, 1.002376⟩, 0.383632, 1.189826, 19.471964⟩]
    (by decide +kernel) ⟨0.927308, 0.398905, 1.006184, 1.002376⟩ ⟨1.143207, 0.56184, 1.006184, 1.002376⟩ ⟨0.398905, 0.56184, 1.002376, 1.002376⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inl ⟨1.066623, by constructor <;> norm_num⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 235 2.915 1.118 0.476596 0.476596 1 1.597314 0.915711 1.006184 1.002376 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.400532)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 11) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 11 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 11) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    apply Upper.small_exclusion (m := 5) q (E₀ := 0.509625) (F₀ := 0.970031) (E := 0.503365)
      (F := 0.965688) (D := 2.178604) (E' := 0.475723) (T := 0.945776) (Y := 1.066623)
      (D' := 2.206116) (x := 0.453192) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_235_1178 (C : Candidate A) (hr : 235 ≤ A.radius C.largest)
    (hb : 1.178 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.25)
    (ha : 2.915 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 235) (a := 2.915) (b := 1.178) (S := 1.25) (t := 0.6)
    (P := 0.071459) (cap := 15) (N := 9) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.650842, 0.577785, 1.006184, 1.002504⟩, 0.383632, 0.550325, 1.118696⟩,
      ⟨⟨0.927308, 0.704027, 1.006184, 1.002504⟩, 0.383632, 0.683412, 3.458365⟩,
      ⟨⟨1.249281, 0.807039, 1.007332, 1.002504⟩, 0.383632, 0.799849, 6.335378⟩,
      ⟨⟨1.987658, 0.893649, 1.01339, 1.002504⟩, 0.383632, 0.906076, 9.484696⟩,
      ⟨⟨2.760106, 0.967071, 1.019981, 1.002504⟩, 0.383632, 1.005336, 12.771164⟩,
      ⟨⟨3.557026, 1.028954, 1.026814, 1.002504⟩, 0.383632, 1.099517, 16.116518⟩]
    (by decide +kernel) ⟨0.927308, 0.409824, 1.006184, 1.002504⟩ ⟨1.143207, 0.577785, 1.006184, 1.002504⟩ ⟨0.409824, 0.577785, 1.002504, 1.002504⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inr ⟨⟨0.577785, 0.704027, 1.002504, 1.002504⟩, by decide +kernel, by norm_num [height], by norm_num [height], by norm_num [height]⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 235 2.915 1.178 0.453192 0.453192 1 1.561002 0.928622 1.006184 1.002504 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.400532)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 9) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 9 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 9) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    apply Upper.small_exclusion (m := 4) q (E₀ := 0.483112) (F₀ := 0.987109) (E := 0.476267)
      (F := 0.981753) (D := 2.307359) (E' := 0.452804) (T := 0.962798) (Y := 1.145644)
      (D' := 2.33009) (x := 0.434043) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_190_1118 (C : Candidate A) (hr : 190 ≤ A.radius C.largest)
    (hb : 1.118 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.13)
    (ha : 3.535 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 190) (a := 3.535) (b := 1.118) (S := 1.13) (t := 0.545)
    (P := 0.075742) (cap := 19) (N := 13) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.740243, 0.579662, 1.00926, 1.002938⟩, 0.395914, 0.569229, 1.043578⟩,
      ⟨⟨1.057907, 0.705748, 1.00926, 1.002938⟩, 0.395914, 0.708393, 3.219914⟩,
      ⟨⟨1.308045, 0.80778, 1.00926, 1.002938⟩, 0.395914, 0.830751, 5.880715⟩,
      ⟨⟨1.984813, 0.892369, 1.015358, 1.002938⟩, 0.395914, 0.942868, 8.775547⟩,
      ⟨⟨2.757512, 0.962486, 1.022833, 1.002938⟩, 0.395914, 1.048036, 11.777615⟩,
      ⟨⟨3.554527, 1.019497, 1.030528, 1.002938⟩, 0.395914, 1.148165, 14.814337⟩,
      ⟨⟨4.369785, 1.063877, 1.038254, 1.002938⟩, 0.395914, 1.244474, 17.841145⟩,
      ⟨⟨5.199155, 1.095501, 1.045898, 1.002938⟩, 0.395914, 1.337787, 20.829675⟩]
    (by decide +kernel) ⟨1.057907, 0.411219, 1.00926, 1.002938⟩ ⟨1.308045, 0.579662, 1.00926, 1.002938⟩ ⟨0.411219, 0.579662, 1.002938, 1.002938⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inl ⟨1.013361, by constructor <;> norm_num⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 190 3.535 1.118 0.583948 0.583948 1 1.946155 0.982198 1.00926 1.002938 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.455658)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 13) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 13 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 13) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    apply Upper.small_exclusion (m := 6) q (E₀ := 0.62894) (F₀ := 1.012838) (E := 0.623963)
      (F := 1.01036) (D := 2.147176) (E' := 0.58433) (T := 0.989518) (Y := 1.013361)
      (D' := 2.18654) (x := 0.549737) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_190_1130 (C : Candidate A) (hr : 190 ≤ A.radius C.largest)
    (hb : 1.13 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.158)
    (ha : 3.535 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 190) (a := 3.535) (b := 1.13) (S := 1.158) (t := 0.516)
    (P := 0.0737) (cap := 18) (N := 11) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.730643, 0.576171, 1.00926, 1.00297⟩, 0.390722, 0.562008, 1.072431⟩,
      ⟨⟨1.044796, 0.702349, 1.00926, 1.00297⟩, 0.390722, 0.699692, 3.305247⟩,
      ⟨⟨1.292558, 0.804923, 1.00926, 1.00297⟩, 0.390722, 0.82086, 6.032343⟩,
      ⟨⟨1.987751, 0.890442, 1.015751, 1.00297⟩, 0.390722, 0.931976, 8.996335⟩,
      ⟨⟨2.761417, 0.961861, 1.023401, 1.00297⟩, 0.390722, 1.036279, 12.067099⟩,
      ⟨⟨3.559528, 1.020553, 1.031267, 1.00297⟩, 0.390722, 1.135648, 15.170303⟩,
      ⟨⟨4.375984, 1.06702, 1.039156, 1.00297⟩, 0.390722, 1.231277, 18.260542⟩]
    (by decide +kernel) ⟨1.044796, 0.408269, 1.00926, 1.00297⟩ ⟨1.292558, 0.576171, 1.00926, 1.00297⟩ ⟨0.408269, 0.576171, 1.00297, 1.00297⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inl ⟨1.044493, by constructor <;> norm_num⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 190 3.535 1.13 0.578737 0.578737 1 1.93823 0.986413 1.00926 1.00297 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.484658)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 11) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 11 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 11) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    apply Upper.small_exclusion (m := 5) q (E₀ := 0.618835) (F₀ := 1.024825) (E := 0.613864)
      (F := 1.022194) (D := 2.175033) (E' := 0.57944) (T := 1.003112) (Y := 1.044493)
      (D' := 2.211448) (x := 0.54979) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_190_1158 (C : Candidate A) (hr : 190 ≤ A.radius C.largest)
    (hb : 1.158 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.2)
    (ha : 3.535 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 190) (a := 3.535) (b := 1.158) (S := 1.2) (t := 0.52)
    (P := 0.073985) (cap := 17) (N := 9) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.73199, 0.584771, 1.00926, 1.003043⟩, 0.391451, 0.563021, 1.068316⟩,
      ⟨⟨1.046637, 0.713136, 1.00926, 1.003043⟩, 0.391451, 0.700913, 3.293077⟩,
      ⟨⟨1.294732, 0.817704, 1.00926, 1.003043⟩, 0.391451, 0.822248, 6.010725⟩,
      ⟨⟨1.98734, 0.905135, 1.015695, 1.003043⟩, 0.391451, 0.933504, 8.964874⟩,
      ⟨⟨2.760871, 0.978451, 1.02332, 1.003043⟩, 0.391451, 1.037928, 12.02587⟩,
      ⟨⟨3.558828, 1.039078, 1.031162, 1.003043⟩, 0.391451, 1.137403, 15.119636⟩,
      ⟨⟨4.375116, 1.087566, 1.039027, 1.003043⟩, 0.391451, 1.233127, 18.200875⟩]
    (by decide +kernel) ⟨1.046637, 0.414215, 1.00926, 1.003043⟩ ⟨1.294732, 0.584771, 1.00926, 1.003043⟩ ⟨0.414215, 0.584771, 1.003043, 1.003043⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inr ⟨⟨0.584771, 0.713136, 1.003043, 1.003043⟩, by decide +kernel, by norm_num [height], by norm_num [height], by norm_num [height]⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 190 3.535 1.158 0.54579 0.54579 1 1.887022 0.982936 1.00926 1.003043 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.480658)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 9) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 9 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 9) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    apply Upper.small_exclusion (m := 4) q (E₀ := 0.581158) (F₀ := 1.028122) (E := 0.575627)
      (F := 1.024773) (D := 2.243325) (E' := 0.546444) (T := 1.006412) (Y := 1.090872)
      (D' := 2.274337) (x := 0.522106) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_190_1200 (C : Candidate A) (hr : 190 ≤ A.radius C.largest)
    (hb : 1.2 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.25)
    (ha : 3.535 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 190) (a := 3.535) (b := 1.2) (S := 1.25) (t := 0.57)
    (P := 0.07746) (cap := 15) (N := 9) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.74822, 0.608029, 1.00926, 1.003153⟩, 0.400229, 0.575233, 1.020398⟩,
      ⟨⟨1.0688, 0.740936, 1.00926, 1.003153⟩, 0.400229, 0.715632, 3.151315⟩,
      ⟨⟨1.320911, 0.849002, 1.00926, 1.003153⟩, 0.400229, 0.838982, 5.758719⟩,
      ⟨⟨1.982333, 0.939215, 1.015042, 1.003153⟩, 0.400229, 0.951935, 8.597735⟩,
      ⟨⟨2.754233, 1.014769, 1.022376, 1.003153⟩, 0.400229, 1.057825, 11.544269⟩,
      ⟨⟨3.550342, 1.077189, 1.029932, 1.003153⟩, 0.400229, 1.158592, 14.527088⟩,
      ⟨⟨4.364602, 1.127094, 1.037526, 1.003153⟩, 0.400229, 1.255469, 17.502429⟩]
    (by decide +kernel) ⟨1.0688, 0.431052, 1.00926, 1.003153⟩ ⟨1.320911, 0.608029, 1.00926, 1.003153⟩ ⟨0.431052, 0.608029, 1.003153, 1.003153⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inr ⟨⟨0.608029, 0.740936, 1.003153, 1.003153⟩, by decide +kernel, by norm_num [height], by norm_num [height], by norm_num [height]⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 190 3.535 1.2 0.49579 0.49579 1 1.805389 0.971643 1.00926 1.003153 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.430658)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 9) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 9 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 9) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    apply Upper.small_exclusion (m := 4) q (E₀ := 0.532797) (F₀ := 1.023778) (E := 0.52549)
      (F := 1.01862) (D := 2.341764) (E' := 0.496281) (T := 0.9972) (Y := 1.145644)
      (D' := 2.367782) (x := 0.472106) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_135_1250 (C : Candidate A) (hr : 135 ≤ A.radius C.largest)
    (hb : 1.25 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.26)
    (ha : 2.915 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 135) (a := 2.915) (b := 1.25) (S := 1.26) (t := 0.541)
    (P := 0.089526) (cap := 13) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.731326, 0.668643, 1.010739, 1.004619⟩, 0.43181, 0.622683, 0.863035⟩,
      ⟨⟨1.045304, 0.814634, 1.010739, 1.004619⟩, 0.43181, 0.777061, 2.662862⟩,
      ⟨⟨1.291895, 0.932318, 1.010739, 1.004619⟩, 0.43181, 0.913634, 4.845538⟩,
      ⟨⟨1.967361, 1.02894, 1.017789, 1.004619⟩, 0.43181, 1.039445, 7.199138⟩,
      ⟨⟨2.736135, 1.107551, 1.026318, 1.004619⟩, 0.43181, 1.158007, 9.617491⟩,
      ⟨⟨3.528073, 1.169308, 1.035008, 1.004619⟩, 0.43181, 1.271349, 12.040828⟩,
      ⟨⟨4.33691, 1.214264, 1.043644, 1.004619⟩, 0.43181, 1.380758, 14.433328⟩]
    (by decide +kernel) ⟨1.045304, 0.473691, 1.010739, 1.004619⟩ ⟨1.291895, 0.668643, 1.010739, 1.004619⟩ ⟨0.473691, 0.668643, 1.004619, 1.004619⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inr ⟨⟨0.668643, 0.814634, 1.004619, 1.004619⟩, by decide +kernel, by norm_num [height], by norm_num [height], by norm_num [height]⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 135 2.915 1.25 0.51826 0.51826 1 1.659176 1.013438 1.010739 1.004619 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.459926)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 7 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 7) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    apply Upper.small_exclusion (m := 3) q (E₀ := 0.561473) (F₀ := 1.048647) (E := 0.553404)
      (F := 1.043227) (D := 2.437979) (E' := 0.519547) (T := 1.019476) (Y := 1.156547)
      (D' := 2.465129) (x := 0.492334) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_135_1260 (C : Candidate A) (hr : 135 ≤ A.radius C.largest)
    (hb : 1.26 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.27)
    (ha : 2.915 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 135) (a := 2.915) (b := 1.26) (S := 1.27) (t := 0.555)
    (P := 0.090677) (cap := 13) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.735753, 0.675177, 1.010739, 1.004656⟩, 0.434467, 0.626369, 0.851921⟩,
      ⟨⟨1.051277, 0.822357, 1.010739, 1.004656⟩, 0.434467, 0.781492, 2.630362⟩,
      ⟨⟨1.298856, 0.940905, 1.010739, 1.004656⟩, 0.434467, 0.91866, 4.788246⟩,
      ⟨⟨1.965429, 1.038158, 1.01758, 1.004656⟩, 0.434467, 1.044967, 7.11632⟩,
      ⟨⟨2.733608, 1.117217, 1.026019, 1.004656⟩, 0.434467, 1.163955, 9.509644⟩,
      ⟨⟨3.524871, 1.179263, 1.034622, 1.004656⟩, 0.434467, 1.277671, 11.909043⟩,
      ⟨⟨4.332966, 1.224364, 1.043176, 1.004656⟩, 0.434467, 1.38741, 14.279034⟩]
    (by decide +kernel) ⟨1.051277, 0.478469, 1.010739, 1.004656⟩ ⟨1.298856, 0.675177, 1.010739, 1.004656⟩ ⟨0.478469, 0.675177, 1.004656, 1.004656⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inr ⟨⟨0.675177, 0.822357, 1.004656, 1.004656⟩, by decide +kernel, by norm_num [height], by norm_num [height], by norm_num [height]⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 135 2.915 1.26 0.50426 0.50426 1 1.638768 1.008195 1.010739 1.004656 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.445926)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 7 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 7) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    apply Upper.small_exclusion (m := 3) q (E₀ := 0.547863) (F₀ := 1.04471) (E := 0.539256)
      (F := 1.038708) (D := 2.461626) (E' := 0.505412) (T := 1.014054) (Y := 1.167434)
      (D' := 2.487592) (x := 0.478334) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_135_1270 (C : Candidate A) (hr : 135 ≤ A.radius C.largest)
    (hb : 1.27 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.28)
    (ha : 2.915 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 135) (a := 2.915) (b := 1.27) (S := 1.28) (t := 0.57)
    (P := 0.091894) (cap := 13) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.740403, 0.681916, 1.010739, 1.004693⟩, 0.437259, 0.630243, 0.840444⟩,
      ⟨⟨1.05755, 0.830307, 1.010739, 1.004693⟩, 0.437259, 0.78615, 2.596792⟩,
      ⟨⟨1.306166, 0.949723, 1.010739, 1.004693⟩, 0.437259, 0.923943, 4.729048⟩,
      ⟨⟨1.96338, 1.047601, 1.017365, 1.004693⟩, 0.437259, 1.050774, 7.030686⟩,
      ⟨⟨2.730932, 1.127086, 1.02571, 1.004693⟩, 0.437259, 1.170212, 9.398057⟩,
      ⟨⟨3.521483, 1.189388, 1.034223, 1.004693⟩, 0.437259, 1.284321, 11.772634⟩,
      ⟨⟨4.328801, 1.234589, 1.042692, 1.004693⟩, 0.437259, 1.39441, 14.119215⟩]
    (by decide +kernel) ⟨1.05755, 0.483404, 1.010739, 1.004693⟩ ⟨1.306166, 0.681916, 1.010739, 1.004693⟩ ⟨0.483404, 0.681916, 1.004693, 1.004693⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inr ⟨⟨0.681916, 0.830307, 1.004693, 1.004693⟩, by decide +kernel, by norm_num [height], by norm_num [height], by norm_num [height]⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 135 2.915 1.27 0.48926 0.48926 1 1.616481 1.001672 1.010739 1.004693 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.430926)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 7 := r.trim 0 (by decide)
    have hq (i : ℕ) (hi : i ≤ 7) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+0) (by omega)
    apply Upper.small_exclusion (m := 3) q (E₀ := 0.533254) (F₀ := 1.039602) (E := 0.524066)
      (F := 1.03294) (D := 2.485348) (E' := 0.49024) (T := 1.007313) (Y := 1.178304)
      (D' := 2.510106) (x := 0.463334) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_135_1280 (C : Candidate A) (hr : 135 ≤ A.radius C.largest)
    (hb : 1.28 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.408)
    (ha : 2.915 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 135) (a := 2.915) (b := 1.28) (S := 1.408) (t := 0.605)
    (P := 0.094673) (cap := 12) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.750905, 0.693521, 1.010739, 1.00473⟩, 0.443569, 0.639001, 0.815239⟩,
      ⟨⟨1.071717, 0.843629, 1.010739, 1.00473⟩, 0.443569, 0.796684, 2.523046⟩,
      ⟨⟨1.322669, 0.964031, 1.010739, 1.00473⟩, 0.443569, 0.935897, 4.598877⟩,
      ⟨⟨1.958665, 1.06233, 1.016891, 1.00473⟩, 0.443569, 1.063916, 6.842231⟩,
      ⟨⟨2.724797, 1.141749, 1.025029, 1.00473⟩, 0.443569, 1.184375, 9.152282⟩,
      ⟨⟨3.513741, 1.203525, 1.033342, 1.00473⟩, 0.443569, 1.299379, 11.471902⟩,
      ⟨⟨4.319297, 1.247736, 1.041623, 1.00473⟩, 0.443569, 1.410264, 13.766579⟩]
    (by decide +kernel) ⟨1.071717, 0.492105, 1.010739, 1.00473⟩ ⟨1.322669, 0.693521, 1.010739, 1.00473⟩ ⟨0.492105, 0.693521, 1.00473, 1.00473⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inr ⟨⟨0.693521, 0.843629, 1.00473, 1.00473⟩, by decide +kernel, by norm_num [height], by norm_num [height], by norm_num [height]⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 135 2.915 1.28 0.45426 0.45426 1 1.562685 0.978036 1.010739 1.00473 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.395926)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 5 := r.trim 1 (by decide)
    have hq (i : ℕ) (hi : i ≤ 5) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+1) (by omega)
    apply Upper.small_exclusion (m := 2) q (E₀ := 0.466965) (F₀ := 1.047339) (E := 0.455671)
      (F := 1.03708) (D := 2.519119) (E' := 0.429163) (T := 1.012098) (Y := 1.316231)
      (D' := 2.537669) (x := 0.409815) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_95_1408 (C : Candidate A) (hr : 95 ≤ A.radius C.largest)
    (hb : 1.408 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.48)
    (ha : 2.915 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 95) (a := 2.915) (b := 1.408) (S := 1.48) (t := 0.64)
    (P := 0.116077) (cap := 10) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.83228, 0.805554, 1.015227, 1.007384⟩, 0.492626, 0.711628, 0.641911⟩,
      ⟨⟨1.188311, 0.978524, 1.015227, 1.007384⟩, 0.492626, 0.889494, 1.995381⟩,
      ⟨⟨1.466236, 1.115238, 1.015227, 1.007384⟩, 0.492626, 1.047396, 3.625944⟩,
      ⟨⟨1.917531, 1.223928, 1.018906, 1.007384⟩, 0.492626, 1.193285, 5.37012⟩,
      ⟨⟨2.672035, 1.307637, 1.027876, 1.007384⟩, 0.492626, 1.331117, 7.146554⟩,
      ⟨⟨3.446432, 1.366936, 1.036932, 1.007384⟩, 0.492626, 1.463171, 8.909942⟩,
      ⟨⟨4.234286, 1.400767, 1.045844, 1.007384⟩, 0.492626, 1.590886, 10.633589⟩]
    (by decide +kernel) ⟨1.188311, 0.571814, 1.015227, 1.007384⟩ ⟨1.466236, 0.805554, 1.015227, 1.007384⟩ ⟨0.571814, 0.805554, 1.007384, 1.007384⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inr ⟨⟨0.805554, 0.978524, 1.007384, 1.007384⟩, by decide +kernel, by norm_num [height], by norm_num [height], by norm_num [height]⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 95 2.915 1.408 0.444211 0.444211 1 1.546748 1.026438 1.015227 1.007384 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.361316)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 5 := r.trim 1 (by decide)
    have hq (i : ℕ) (hi : i ≤ 5) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+1) (by omega)
    apply Upper.small_exclusion (m := 2) q (E₀ := 0.465634) (F₀ := 1.077712) (E := 0.447515)
      (F := 1.060366) (D := 2.780213) (E' := 0.409294) (T := 1.021758) (Y := 1.392983)
      (D' := 2.797497) (x := 0.381053) (by norm_num) hR hg (by norm_num) hb hs (by norm_num) hq <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem case_95_1480 (C : Candidate A) (hr : 95 ≤ A.radius C.largest)
    (hb : 1.48 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.578)
    (ha : 2.915 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 95) (a := 2.915) (b := 1.48) (S := 1.578) (t := 0.67)
    (P := 0.118766) (cap := 9) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.841254, 0.83579, 1.015227, 1.00776⟩, 0.498055, 0.719145, 0.62641⟩,
      ⟨⟨1.200285, 1.015828, 1.015227, 1.00776⟩, 0.498055, 0.898518, 1.950687⟩,
      ⟨⟨1.48001, 1.158735, 1.015227, 1.00776⟩, 0.498055, 1.057615, 3.5477⟩,
      ⟨⟨1.911934, 1.273182, 1.018501, 1.00776⟩, 0.498055, 1.2045, 5.257592⟩,
      ⟨⟨2.664881, 1.362497, 1.027299, 1.00776⟩, 0.498055, 1.343183, 7.000681⟩,
      ⟨⟨3.43751, 1.427488, 1.036191, 1.00776⟩, 0.498055, 1.475979, 8.732452⟩,
      ⟨⟨4.223421, 1.467358, 1.044951, 1.00776⟩, 0.498055, 1.604351, 10.426565⟩]
    (by decide +kernel) ⟨1.200285, 0.59308, 1.015227, 1.00776⟩ ⟨1.48001, 0.83579, 1.015227, 1.00776⟩ ⟨0.59308, 0.83579, 1.00776, 1.00776⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inr ⟨⟨0.83579, 1.015828, 1.00776, 1.00776⟩, by decide +kernel, by norm_num [height], by norm_num [height], by norm_num [height]⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 95 2.915 1.48 0.414211 0.414211 1 1.497759 1.026886 1.015227 1.00776 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.331316)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 3 := r.trim 2 (by decide)
    have hq (i : ℕ) (hi : i ≤ 3) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+2) (by omega)
    have ht' : Test 95 1.48 1.48 0.351053 0.335264 1 0.957016 0.938073 1.00776 1.00776 := by
      constructor <;> norm_num
    exact upper_common q (by decide) hR hg (fun i => by change 1.48 ≤ (r.owner (i+2)).size; linarith [hmin (i+2)])
      (fun i hi => (hq i hi).trans_le hs) ht' (x := 0.331316)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1000000 in
private theorem case_75_1578 (C : Candidate A) (hr : 75 ≤ A.radius C.largest)
    (hb : 1.578 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1.7)
    (ha : 2.915 ≤ A.radius C.middle) : False := by
  refine excludes C (L := 75) (a := 2.915) (b := 1.578) (S := 1.7) (t := 0.64)
    (P := 0.13064) (cap := 7.3) (N := 7) (by norm_num; exact hr) (by norm_num)
    (by norm_num at hb ⊢; exact hb) (by norm_num at hs ⊢; exact hs) (by norm_num at ha ⊢; exact ha)
    (Or.inl (by decide +kernel))
    (by norm_num) (by norm_num)
    [⟨⟨0.884107, 0.908761, 1.019249, 1.010466⟩, 0.524036, 0.758877, 0.552952⟩,
      ⟨⟨1.263257, 1.105454, 1.019249, 1.010466⟩, 0.524036, 0.950706, 1.724445⟩,
      ⟨⟨1.558994, 1.260918, 1.019249, 1.010466⟩, 0.524036, 1.121809, 3.123701⟩,
      ⟨⟨1.880188, 1.383951, 1.020613, 1.010466⟩, 0.524036, 1.280521, 4.605699⟩,
      ⟨⟨2.622964, 1.477495, 1.030248, 1.010466⟩, 0.524036, 1.430972, 6.099063⟩,
      ⟨⟨3.382408, 1.541628, 1.039866, 1.010466⟩, 0.524036, 1.57553, 7.564744⟩]
    (by decide +kernel) ⟨1.263257, 0.643807, 1.019249, 1.010466⟩ ⟨1.558994, 0.908761, 1.019249, 1.010466⟩ ⟨0.643807, 0.908761, 1.010466, 1.010466⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact Or.inr ⟨⟨0.908761, 1.105454, 1.010466, 1.010466⟩, by decide +kernel, by norm_num [height], by norm_num [height], by norm_num [height]⟩
  · intro d r hR hg hmin hcap hclass
    norm_num at hR hg hmin hcap hclass
    have ht : Test 75 2.915 1.578 0.466667 0.466667 1 1.582053 1.120279 1.019249 1.010466 := by
      constructor <;> norm_num
    have hmiddle := r.middle_exclusion ht hR (fun i => by linarith [hmin i]) (fun i hi => hcap i (by linarith)) hg (x := 0.361667)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsmall (i : ℕ) (hi : i ≤ 7) := hclass i (by linarith [hmiddle i hi])
    let q : Upper d 3 := r.trim 2 (by decide)
    have hq (i : ℕ) (hi : i ≤ 3) : (q.owner i).size = A.radius C.smallest :=
      hsmall (i+2) (by omega)
    have ht' : Test 75 1.578 1.578 0.386667 0.366667 1 1.0348 1.011315 1.010466 1.010466 := by
      constructor <;> norm_num
    exact upper_common q (by decide) hR hg (fun i => by change 1.578 ≤ (r.owner (i+2)).size; linarith [hmin (i+2)])
      (fun i hi => (hq i hi).trans_le hs) ht' (x := 0.361667)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## Horizontal and diagonal rows with distinct small discs

The two diagonal rows use the integer direction (1,1). Their coordinates
are measured in the orthonormal frame parallel and normal to that direction.
The stored sites and owners are actual, unrotated points of the arrangement.
-/

def wedge (x y : ℂ) : ℝ := x.im * y.re - x.re * y.im

structure Line (d : DiscAddress A) (w : ℝ) where
  site : ℕ → ℂ
  owner : ℕ → DiscAddress A
  x : ℝ
  y : ℝ
  norm_sq : ∀ i, ‖site i‖^2 = (x + (i:ℝ)*w)^2 + y^2
  span : ∀ i j, dist (site i) (site j)^2 = (((i:ℝ)-j)*w)^2
  direction : ∀ j i, wedge (site j) (site i) = ((i:ℝ)-j)*w*y
  covers : ∀ i, dist (site i) ((owner i).position - d.position) ≤ (owner i).size

variable {w : ℝ}

theorem line_exists (d : DiscAddress A) (k : ℤ) (hw : 0 < w)
    (hw₂ : w^2 = 1+(k:ℝ)^2) (Y : ℤ) (a : ℝ) :
    ∃ r : Line d w, a < r.x ∧ r.x ≤ a+w ∧ r.y = (Y - d.position.im + k*d.position.re)/w := by
  let X₀ := (a*w - (k:ℝ)*Y + d.position.re + (k:ℝ)*d.position.im)/w^2
  let X := ⌊X₀⌋+1
  let s (i : ℕ) := grid (X+i) (Y+k*(X+i)) - d.position
  let x := ((X:ℝ)*w^2 + (k:ℝ)*Y - d.position.re - (k:ℝ)*d.position.im)/w
  let y := (Y - d.position.im + k*d.position.re)/w
  choose own hcov using fun i : ℕ => A.covered_by_address (X+i) (Y+k*(X+i))
  have hx : a < x := by
    dsimp [x, X]
    push_cast
    apply (lt_div_iff₀ hw).mpr
    have h := (div_lt_iff₀ (sq_pos_of_pos hw)).mp (Int.lt_floor_add_one X₀)
    linarith
  have hx' : x ≤ a + w := by
    dsimp [x, X]
    push_cast
    apply (div_le_iff₀ hw).mpr
    have h := (le_div_iff₀ (sq_pos_of_pos hw)).mp (Int.floor_le X₀)
    linarith
  have hnorm (i : ℕ) : ‖s i‖^2 = (x + i*w)^2 + y^2 := by
    rw [← dist_zero_right, dist_sq_coordinates]
    simp [s, grid, point, x, y]
    field_simp
    rw [hw₂]
    ring
  have hspan (i j : ℕ) : dist (s i) (s j)^2 = (((i:ℝ)-j)*w)^2 := by
    rw [dist_sq_coordinates]
    simp [s, grid, point]
    rw [mul_pow, hw₂]
    ring
  have hdir (j i : ℕ) : wedge (s j) (s i) = ((i:ℝ)-j)*w*y := by
    simp [s, grid, point, y, wedge]
    field_simp
    ring
  have hcover (i : ℕ) : dist (s i) ((own i).position - d.position) ≤ (own i).size := by
    dsimp [s]
    rw [dist_sub_right]
    exact hcov i
  exact ⟨⟨s, own, x, y, hnorm, hspan, hdir, hcover⟩, hx, hx', rfl⟩

theorem Line.distance (r : Line d w) (hw : 0 < w) (i : ℕ) :
    dist (r.site 0) (r.site i) = (i:ℝ)*w := by
  apply le_antisymm
  · apply le_of_sq_le_sq _ (by positivity)
    rw [r.span]
    simp [neg_mul]
  · apply le_of_sq_le_sq _ dist_nonneg
    rw [r.span]
    simp [neg_mul]

theorem Line.adj (r : Line d w) (hw : 0 < w) (i : ℕ) :
    dist (r.site i) (r.site (i+1)) ≤ w := by
  apply le_of_sq_le_sq _ hw.le
  rw [r.span]
  push_cast
  ring_nf
  exact le_rfl

theorem Line.ne (r : Line d w) (i : ℕ) (hi : d.size < ‖r.site i‖) : r.owner i ≠ d := by
  intro he
  have h := r.covers i
  rw [he, sub_self, dist_zero_right] at h
  exact hi.not_ge h

theorem Line.sep (r : Line d w) (i : ℕ) (hi : d.size < ‖r.site i‖) :
    d.size + (r.owner i).size ≤ ‖(r.owner i).position - d.position‖ := by
  rw [← dist_eq_norm, add_comm]
  exact DiscAddress.separation (r.ne i hi)

theorem Line.shrink (r : Line d w) (i : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (hsize : a ≤ (r.owner i).size) (hi : d.size < ‖r.site i‖) :
    ∃ c : ℂ, dist c ((r.owner i).position - d.position) ≤ (r.owner i).size - a ∧
      dist (r.site i) c ≤ a ∧ d.size + a ≤ ‖c‖ := by
  obtain ⟨c, hc, hcov⟩ := shrink_toward ((r.owner i).position - d.position)
    (r.site i) ha hsize (le_refl (0:ℝ)) (by simpa using r.covers i)
  refine ⟨c, hc, by simpa using hcov, ?_⟩
  have h := norm_le_insert' ((r.owner i).position - d.position) c
  rw [← dist_eq_norm ((r.owner i).position - d.position) c, dist_comm _ c] at h
  linarith [r.sep i hi]

theorem Line.same (r : Line d w) {L a b e f E F U V : ℝ}
    (T : Test L a b e f w E F U V) (hR : L ≤ d.size)
    (i j : ℕ) (hxy : dist (r.site i) (r.site j) ≤ w)
    (hi : d.size < ‖r.site i‖) (hj : d.size < ‖r.site j‖)
    (hxe : ‖r.site i‖ ≤ d.size + e) (hyf : ‖r.site j‖ ≤ d.size + f)
    (ha : a ≤ (r.owner i).size) (hb : b ≤ (r.owner j).size) :
    r.owner i = r.owner j := by
  by_contra hne
  obtain ⟨c, hc, hxc, hcn⟩ := r.shrink i (T.hb.trans T.larger) ha hi
  obtain ⟨p, hp, hyp, hpn⟩ := r.shrink j T.hb hb hj
  have hsep := DiscAddress.separation hne
  have hsep' := shrink_preserves_separation (by rw [dist_sub_right]; exact hsep) hc hp
  exact switch T hR hi.le hj.le hxe hyf hxy hcn hpn hxc hyp hsep'


theorem Line.projected_bound (r : Line d w) (i : ℕ) (h : d.size < ‖r.site i‖)
    {e K : ℝ} (he : ‖r.site i‖ ≤ d.size + e) (hk : 0 ≤ K) (hk₂ : 2 * e ≤ K ^ 2) :
    dist (radialProjection d.size (r.site i))
      (radialProjection d.size ((r.owner i).position - d.position)) ≤
      Real.sqrt (r.owner i).size * K := by
  let a := (r.owner i).size
  let c := (r.owner i).position - d.position
  let u := ‖c‖ - (d.size + a)
  have hR := A.radius_pos d.index
  have ha := A.radius_pos (r.owner i).index
  change 0 < d.size at hR
  change 0 < a at ha
  have hu : 0 ≤ u := sub_nonneg.mpr (r.sep i h)
  have he' : 0 ≤ e := by linarith
  have hdev := deviation hR ha.le hu h.le he
    (show ‖c‖ = d.size + a + u by dsimp [u]; ring) (r.covers i)
  have h₁ : a ^ 2 - max 0 (a + u - e) ^ 2 ≤ 2 * a * e := by
    by_cases h' : a ≤ e
    · nlinarith [sq_nonneg (max 0 (a+u-e)), mul_nonneg ha.le (sub_nonneg.mpr h')]
    · rw [max_eq_right (by linarith : 0 ≤ a + u - e)]
      nlinarith [mul_nonneg hu (show 0 ≤ a-e by linarith)]
  have h₂ : 1 ≤ 1 + a/d.size := by simp [div_nonneg ha.le hR.le]
  let D := dist (radialProjection d.size (r.site i)) (radialProjection d.size c)
  change D ≤ Real.sqrt a * K
  change (1 + a / d.size) * D ^ 2 ≤ _ at hdev
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt ha.le]
  linarith only [hdev, h₁, mul_le_mul_of_nonneg_left hk₂ ha.le,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg D)]

theorem Line.growth (r : Line d w) (n : ℕ) {L e f X Y a : ℝ}
    (hL : 0 < L) (hR : L ≤ d.size)
    (h₀ : d.size < ‖r.site 0‖) (hn : d.size < ‖r.site n‖)
    (he : ‖r.site 0‖ ≤ d.size + e) (hf : ‖r.site n‖ ≤ d.size + f)
    (he' : e ≤ f) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hX₂ : 2 * e ≤ X ^ 2) (hY₂ : 2 * f ≤ Y ^ 2)
    (hcut : a * ((1 + f / L) * (X + Y)) ^ 2 ≤ ((n : ℝ)*w) ^ 2 - f ^ 2)
    (hpos : 0 < X + Y) (heq : r.owner 0 = r.owner n) :
    a ≤ (r.owner n).size := by
  let R := d.size
  let x := r.site 0
  let y := r.site n
  let c := (r.owner n).position - d.position
  let T := (r.owner n).size
  have hR' : 0 < R := hL.trans_le hR
  have ht : 0 < T := A.radius_pos _
  have h₁ := r.projected_bound 0 h₀ he hX hX₂
  rw [heq] at h₁
  have h₂ := r.projected_bound n hn hf hY hY₂
  have hD : dist (radialProjection R x) (radialProjection R y) ≤ Real.sqrt T * (X + Y) := by
    dsimp [R, x, y, T, c]
    linarith only [h₁, h₂, dist_triangle (radialProjection d.size (r.site 0))
      (radialProjection d.size c) (radialProjection d.size (r.site n)),
      dist_comm (radialProjection d.size c) (radialProjection d.size (r.site n))]
  have hid := radial_projection_pair_identity R x y
    (hR'.trans (show R < ‖x‖ from h₀)) (hR'.trans (show R < ‖y‖ from hn))
  have hxy : dist x y ^ 2 = ((n : ℝ)*w) ^ 2 := by dsimp [x, y]; rw [r.span]; ring
  rw [hxy] at hid
  have hdiff : (‖x‖ - ‖y‖) ^ 2 ≤ f ^ 2 := by
    dsimp [x, y, R]
    nlinarith [mul_nonneg (show 0 ≤ f - (‖r.site 0‖ - ‖r.site n‖) by linarith)
      (show 0 ≤ f + (‖r.site 0‖ - ‖r.site n‖) by linarith)]
  have hfn : 0 ≤ f := by linarith
  have hB : R + f ≤ R * (1 + f / L) := by
    have h := div_le_div_of_nonneg_left hfn hL (show L ≤ R from hR)
    linarith [mul_le_mul_of_nonneg_right h hR'.le, div_mul_cancel₀ f hR'.ne']
  have hprod : ‖x‖ * ‖y‖ ≤ (R * (1 + f/L)) ^ 2 := by
    have hx : ‖x‖ ≤ R + f := by dsimp [x, R]; linarith
    have hy : ‖y‖ ≤ R + f := hf
    rw [sq]
    exact mul_le_mul (hx.trans hB) (hy.trans hB) (norm_nonneg _) (by positivity)
  have hD₂ := pow_le_pow_left₀ dist_nonneg hD 2
  rw [mul_pow, Real.sq_sqrt ht.le] at hD₂
  have hbad := mul_le_mul hprod hD₂ (sq_nonneg _) (sq_nonneg _)
  change a ≤ T
  apply le_of_mul_le_mul_right _ (show 0 < ((1 + f/L) * (X + Y)) ^ 2 by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR')
  linarith only [hid, hbad, mul_le_mul_of_nonneg_left hdiff (sq_nonneg R),
    mul_le_mul_of_nonneg_left hcut (sq_nonneg R)]


theorem Line.midpoint (r : Line d w) (i j : ℕ) {x : ℝ}
    (hi : d.size < ‖r.site i‖) (heq : r.owner i = r.owner j)
    (hm : (r.x + ((i:ℝ)+j)*w/2)^2 + r.y^2 ≤ (d.size + x)^2)
    (hx : 0 < x) (hle : x ≤ (r.owner i).size) :
    ((i:ℝ)-j)^2*w^2/4 + x^2 ≤ 2 * (r.owner i).size * x := by
  let p := (r.owner i).position - d.position
  let mid := point (((r.site i).re + (r.site j).re) / 2) (((r.site i).im + (r.site j).im) / 2)
  have h := r.covers j
  rw [← heq] at h
  have hp := endpoint_midpoint_sq (r.covers i) h
  rw [r.span] at hp
  have hmid : ‖mid‖^2 = (r.x + ((i:ℝ)+j)*w/2)^2 + r.y^2 := by
    have h₁ := r.norm_sq i
    have h₂ := r.norm_sq j
    have h₃ := r.span i j
    rw [← dist_zero_right, dist_sq_coordinates] at h₁ h₂ ⊢
    rw [dist_sq_coordinates] at h₃
    simp [mid, point]
    simp at h₁ h₂
    linarith
  have hd : 0 < d.size := A.radius_pos _
  have hdist : (r.owner i).size - x ≤ dist mid p := by
    have hnorm : d.size + (r.owner i).size ≤ dist p 0 := by
      rw [dist_zero_right]
      exact r.sep i hi
    have hmid' := le_of_sq_le_sq (hmid.trans_le hm) (by linarith : 0 ≤ d.size + x)
    rw [← dist_zero_right] at hmid'
    linarith [dist_triangle p mid 0, dist_comm p mid]
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hle) hdist 2
  change dist mid p ^ 2 + _ ≤ _ at hp
  nlinarith only [hp, hsq]

theorem proj_norm {R : ℝ} {x : ℂ} (hR : 0 < R) (hx : 0 < ‖x‖) :
    ‖radialProjection R x‖ = R := by
  rw [radialProjection, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hR hx), div_mul_cancel₀ _ hx.ne']

noncomputable def tangent (u x : ℂ) : ℝ := wedge u x / ‖u‖

theorem tangent_bound {u : ℂ} (hu : 0 < ‖u‖) (x y : ℂ) :
    |tangent u x - tangent u y| ≤ dist x y := by
  have h : (wedge u x - wedge u y)^2 ≤ ‖u‖^2 * dist x y ^ 2 := by
    rw [← dist_zero_right u, dist_sq_coordinates, dist_sq_coordinates]
    simp [wedge]
    nlinarith [sq_nonneg (u.re*(x.re-y.re)+u.im*(x.im-y.im))]
  unfold tangent
  rw [← sub_div, abs_div, abs_of_pos hu, div_le_iff₀ hu]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_comm]
  exact h

private theorem dot_algebra {a b c d x y D : ℝ}
    (he : a^2+b^2 = c^2+d^2)
    (hd : |((x-a)^2+(y-b)^2) - ((x-c)^2+(y-d)^2)| ≤ 20*D) :
    |x*(a-c) + y*(b-d)| ≤ 10*D := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith only [h₂, he], by linarith only [h₁, he]⟩

private theorem dist_diff {u x y : ℂ} (hux : dist u x ≤ 10) (huy : dist u y ≤ 10) :
    |dist u x^2 - dist u y^2| ≤ 20 * dist x y := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  exact mul_le_mul (by linarith) (abs_dist_sub_le x y u |> fun h => by rw [dist_comm x u, dist_comm y u] at h; exact h) (abs_nonneg _) (by norm_num)

theorem dot_bound {R : ℝ} {u x y : ℂ} (hx : ‖x‖ = R) (hy : ‖y‖ = R)
    (hux : dist u x ≤ 10) (huy : dist u y ≤ 10) :
    |u.re * (x.re-y.re) + u.im * (x.im-y.im)| ≤ 10 * dist x y := by
  apply dot_algebra
  · have h := congrArg (fun t : ℝ => t^2) (hx.trans hy.symm)
    rw [← dist_zero_right x, ← dist_zero_right y, dist_sq_coordinates, dist_sq_coordinates] at h
    simpa using h
  · rw [← dist_sq_coordinates, ← dist_sq_coordinates]
    exact dist_diff hux huy

set_option maxHeartbeats 400000 in
/-- The tangent coordinate of a short projected gap loses at most
five ten-thousandths of its length, uniformly for R ≥ 345. -/
theorem tangent_lower {R : ℝ} {u x y : ℂ} (hR : 345 ≤ R)
    (hu : ‖u‖ = R) (hx : ‖x‖ = R) (hy : ‖y‖ = R)
    (hux : dist u x ≤ 10) (huy : dist u y ≤ 10) :
    0.9995 * dist x y ≤ |tangent u x - tangent u y| := by
  let D := dist x y
  have hdot := dot_bound hx hy hux huy
  have hid : (wedge u x - wedge u y)^2 + (u.re * (x.re-y.re) + u.im * (x.im-y.im))^2 =
      R^2 * D^2 := by
    rw [← hu, ← dist_zero_right u, dist_sq_coordinates]
    dsimp [D]
    rw [dist_sq_coordinates]
    simp [wedge]
    ring
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdot 2
  rw [sq_abs] at hsq
  have hlim : 100 ≤ (1-0.9995^2)*R^2 := by nlinarith only [hR, sq_nonneg (R-345)]
  unfold tangent
  rw [← sub_div, hu, abs_div, abs_of_nonneg (by linarith : 0 ≤ R), le_div_iff₀ (by linarith)]
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  change (0.9995 * D * R)^2 ≤ _
  linarith only [hsq,hid,mul_le_mul_of_nonneg_right hlim (sq_nonneg D)]


theorem Line.tangent_stable (r : Line d w) (hw : 0 < w)
    (hr : 345 ≤ d.size) (hy : 0 < r.y) (h₀ : d.size < ‖r.site 0‖)
    (i : ℕ) (hi : d.size < ‖r.site i‖) (hj : d.size < ‖r.site (i+1)‖)
    (hspan : (i:ℝ)*w ≤ 8) :
    let u := radialProjection d.size (r.site 0)
    tangent u (radialProjection d.size (r.site i)) ≤
      tangent u (radialProjection d.size (r.site (i+1))) := by
  intro u
  have hR : 0 < d.size := by linarith
  have h₀' := hR.trans h₀
  have hu : ‖u‖ = d.size := proj_norm hR h₀'
  have hcoord (j : ℕ) (hj : 0 < ‖r.site j‖) :
      tangent u (radialProjection d.size (r.site j)) =
        (d.size / ‖r.site 0‖) * w * r.y * ((j:ℝ) / ‖r.site j‖) := by
    unfold tangent
    rw [hu]
    have h : wedge u (radialProjection d.size (r.site j)) =
        (d.size / ‖r.site 0‖) * (d.size / ‖r.site j‖) * wedge (r.site 0) (r.site j) := by
      simp [u, wedge, radialProjection, Complex.mul_re, Complex.mul_im]
      ring
    rw [h, r.direction]
    simp only [Nat.cast_zero, sub_zero]
    field_simp
  rw [hcoord i (hR.trans hi), hcoord (i+1) (hR.trans hj)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (hR.trans hi) (hR.trans hj)]
  push_cast
  have hnorm : ‖r.site (i+1)‖ ≤ ‖r.site i‖ + w := by
    linarith [norm_le_insert' (r.site (i+1)) (r.site i), dist_eq_norm (r.site (i+1)) (r.site i),
      dist_comm (r.site (i+1)) (r.site i), r.adj hw i]
  linarith [mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg (α:=ℝ) i)]

theorem Line.tangent_span (r : Line d w) (hw : 0 < w)
    (hr : 345 ≤ d.size) (h₀ : d.size < ‖r.site 0‖) (i : ℕ) (hi : d.size < ‖r.site i‖) :
    dist (radialProjection d.size (r.site 0)) (radialProjection d.size (r.site i)) ≤ (i:ℝ)*w := by
  have hR : 0 < d.size := by linarith
  have h := radial_projection_dist_le hR hR.le h₀.le hi.le
  rw [div_self hR.ne', one_mul, r.distance hw] at h
  exact h

private theorem gap_bound {L R a b e f D : ℝ} {x y : ℂ}
    (hL : 345 ≤ L) (hR : L ≤ R) (hab : b ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hef : e ≤ f)
    (hx : R+b ≤ ‖x‖) (hx' : ‖x‖ ≤ R+b+e) (hy : R+a ≤ ‖y‖) (hy' : ‖y‖ ≤ R+a+f)
    (hsep : a+b ≤ dist x y) (_hD : 0 ≤ D)
    (hcut : D^2 * (1 + (b+e)/L) * (1 + (a+f)/L) ≤ 4*a*b - 2*(a-b)*f - f^2) :
    D ≤ dist (radialProjection R x) (radialProjection R y) := by
  have hR' : 0 < R := by linarith
  have hL' : 0 < L := by linarith
  have hxy : (‖x‖ - ‖y‖)^2 ≤ (a-b+f)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
  have hx'' : ‖x‖ ≤ R * (1 + (b+e)/L) := by
    rw [mul_add, mul_one, ← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hL']
    nlinarith [mul_nonneg (show 0 ≤ R-L by linarith) (add_nonneg hb he)]
  have hy'' : ‖y‖ ≤ R * (1 + (a+f)/L) := by
    rw [mul_add, mul_one, ← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hL']
    nlinarith [mul_nonneg (show 0 ≤ R-L by linarith) (add_nonneg (hb.trans hab) (he.trans hef))]
  have hp := mul_le_mul hx'' hy'' (norm_nonneg _) ((norm_nonneg _).trans hx'')
  have hid := radial_projection_pair_identity R x y (by linarith) (by linarith)
  have hsep₂ := pow_le_pow_left₀ (add_nonneg (hb.trans hab) hb) hsep 2
  apply le_of_sq_le_sq _ dist_nonneg
  apply le_of_mul_le_mul_left _ (show 0 < ‖x‖*‖y‖ by exact mul_pos (by linarith) (by linarith))
  linarith only [hid, mul_le_mul_of_nonneg_right hp (sq_nonneg D),
    mul_le_mul_of_nonneg_left hcut (sq_nonneg R), mul_le_mul_of_nonneg_left hxy (sq_nonneg R),
    mul_le_mul_of_nonneg_left hsep₂ (sq_nonneg R)]


structure GapTest (L w a b e₀ e f E₀ E F D H : ℝ) (m : ℕ) : Prop where
  hw : 0 < w
  hm : 1 ≤ m
  hl : (m:ℝ)*w ≤ 8
  hb : 0 ≤ b
  hab : b ≤ a
  he₀ : 0 ≤ e₀
  he₁ : e₀ ≤ e
  he₂ : e ≤ f
  hf : f ≤ b
  hE₀ : 0 ≤ E₀
  hE : 0 ≤ E
  hF : 0 ≤ F
  err₀ : e₀*(2*b-e₀) ≤ E₀^2
  err : e*(2*b-e) ≤ E^2
  err' : f*(2*a-f) ≤ F^2
  bound : E ≤ 2
  bound' : F ≤ 2
  hD : 0 ≤ D
  hH : 0 ≤ H
  sep : D^2 * (1 + (b+e)/L) * (1 + (b+e)/L) ≤ 4*b*b - 2*(b-b)*e - e^2
  sep' : H^2 * (1 + (b+e)/L) * (1 + (a+f)/L) ≤ 4*a*b - 2*(a-b)*f - f^2
  order : 2*E < 0.9995*D
  order' : E+F < 0.9995*H
  cut : ((m:ℝ)-1)*0.9995*D + 0.9995*H > (m:ℝ)*w + E₀ + F

private theorem projected_error {R b e E : ℝ} {x p : ℂ}
    (hR : 0 < R) (hb : 0 ≤ b) (hx : R ≤ ‖x‖) (hxe : ‖x‖ ≤ R+e)
    (hxe' : e ≤ b) (hp : R+b ≤ ‖p‖) (hcov : dist x p ≤ b)
    (hE : 0 ≤ E) (he : e*(2*b-e) ≤ E^2) :
    dist (radialProjection R x) (radialProjection R p) ≤ E := by
  let u := ‖p‖ - (R+b)
  have hu : 0 ≤ u := sub_nonneg.mpr hp
  have h := deviation hR hb hu hx hxe (show ‖p‖ = R+b+u by dsimp [u]; ring) hcov
  rw [max_eq_right (by linarith : 0 ≤ b+u-e)] at h
  apply le_of_sq_le_sq _ hE
  have h₁ := mul_nonneg (div_nonneg hb hR.le)
    (sq_nonneg (dist (radialProjection R x) (radialProjection R p)))
  nlinarith only [h,h₁,he,sq_nonneg u,mul_nonneg hu (sub_nonneg.mpr hxe')]


set_option maxHeartbeats 900000 in
theorem Line.spacing (r : Line d w) {L a b e₀ e f E₀ E F D H : ℝ} {m : ℕ}
    (T : GapTest L w a b e₀ e f E₀ E F D H m)
    (hL : 345 ≤ L) (hr' : L ≤ d.size) (hy : 0 < r.y) (hout : ∀ i, d.size < ‖r.site i‖)
    (hmin : ∀ i, b ≤ (r.owner i).size) (hlast : a ≤ (r.owner m).size)
    (hfirst : ‖r.site 0‖ ≤ d.size + e₀)
    (hpre : ∀ i < m, ‖r.site i‖ ≤ d.size + e)
    (hfin : ‖r.site m‖ ≤ d.size + f)
    (hne : ∀ i < m, r.owner i ≠ r.owner (i+1)) : False := by
  have hr := hL.trans hr'
  have hR : 0 < d.size := by linarith
  let s (i : ℕ) := if i = m then a else b
  have hs (i : ℕ) : 0 ≤ s i := by unfold s; split <;> linarith [T.hb, T.hab]
  have hs' (i : ℕ) : s i ≤ (r.owner i).size := by
    unfold s
    split
    · subst i; exact hlast
    · exact hmin i
  choose c hc hcov hnorm using fun i => r.shrink i (hs i) (hs' i) (hout i)
  let u := radialProjection d.size (r.site 0)
  let p (i : ℕ) := radialProjection d.size (r.site i)
  let q (i : ℕ) := radialProjection d.size (c i)
  let v (i : ℕ) := tangent u (q i)
  have hu : ‖u‖ = d.size := proj_norm hR (hR.trans (hout 0))
  have hc₀ (i : ℕ) : 0 < ‖c i‖ := by linarith [hnorm i, hs i]
  have hq (i : ℕ) : ‖q i‖ = d.size := proj_norm hR (hc₀ i)
  have hsmall (i : ℕ) (hi : i < m) : s i = b := ite_eq_right (by omega)
  have hl : s m = a := ite_eq_left rfl
  have hsep (i : ℕ) (hi : i < m) : s i + s (i+1) ≤ dist (c i) (c (i+1)) := by
    have h := DiscAddress.separation (hne i hi)
    exact shrink_preserves_separation (by rw [dist_sub_right]; exact h) (hc i) (hc (i+1))
  have herr (i : ℕ) (hi : i < m) : dist (p i) (q i) ≤ E := by
    apply projected_error hR T.hb (hout i).le (hpre i hi) (T.he₂.trans T.hf)
      (by rw [← hsmall i hi]; exact hnorm i) (by rw [← hsmall i hi]; exact hcov i)
      T.hE T.err
  have hlast' : dist (p m) (q m) ≤ F :=
    projected_error hR (T.hb.trans T.hab) (hout m).le hfin (T.hf.trans T.hab)
      (by rw [← hl]; exact hnorm m) (by rw [← hl]; exact hcov m) T.hF T.err'
  have hfirst' : dist (p 0) (q 0) ≤ E₀ :=
    projected_error hR T.hb (hout 0).le hfirst (T.he₁.trans (T.he₂.trans T.hf))
      (by rw [← hsmall 0 T.hm]; exact hnorm 0) (by rw [← hsmall 0 T.hm]; exact hcov 0)
      T.hE₀ T.err₀
  have hspan (i : ℕ) (hi : i ≤ m) : dist u (p i) ≤ 8 := by
    have h := r.tangent_span T.hw hr (hout 0) i (hout i)
    have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
    exact h.trans ((mul_le_mul_of_nonneg_right hi' T.hw.le).trans T.hl)
  have hnear (i : ℕ) (hi : i ≤ m) : dist u (q i) ≤ 10 := by
    have h := dist_triangle u (p i) (q i)
    have h' := hspan i hi
    rcases hi.eq_or_lt with he | he
    · subst i; linarith [hlast', T.bound']
    · linarith [herr i he, T.bound]
  have hbound (i : ℕ) : |tangent u (p i) - v i| ≤ dist (p i) (q i) :=
    tangent_bound (hu.symm ▸ hR) _ _
  have hgap (i : ℕ) (hi : i < m) :
      (if i+1 = m then H else D) * 0.9995 ≤ v (i+1) - v i := by
    have h₁ := tangent_lower hr hu (hq (i+1)) (hq i) (hnear (i+1) hi) (hnear i hi.le)
    have h₂ := r.tangent_stable T.hw hr hy (hout 0) i (hout i) (hout (i+1))
      (by exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) T.hw.le).trans T.hl)
    change tangent u (p i) ≤ tangent u (p (i+1)) at h₂
    have h₃ := abs_le.mp ((hbound i).trans (herr i hi))
    have h₄ := hsep i hi
    rw [hsmall i hi] at h₄
    have h₅ := excess (hcov i) (hpre i hi)
    rw [hsmall i hi] at h₅
    have h₆ := hnorm i
    rw [hsmall i hi] at h₆
    rw [dist_comm (q (i+1)) (q i)] at h₁
    change _ ≤ |v (i+1) - v i| at h₁
    split
    · rename_i he
      rw [he, hl, add_comm] at h₄
      have hy₁ := excess (hcov m) hfin
      rw [hl] at hy₁
      have h₇ := gap_bound hL hr' T.hab T.hb (T.he₀.trans T.he₁) T.he₂ h₆ (by linarith)
        (by rw [← hl]; exact hnorm m)
        (by linarith) h₄ T.hH T.sep'
      have h₈ := abs_le.mp ((hbound m).trans hlast')
      rw [he] at h₁ h₂ ⊢
      have h₉ : 0.9995 * H ≤ |v m - v i| := (mul_le_mul_of_nonneg_left h₇ (by norm_num)).trans h₁
      rcases le_total (v i) (v m) with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₉; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₉; linarith [T.order']
    · rename_i he
      have hi' : i+1 < m := by omega
      rw [hsmall (i+1) hi'] at h₄
      have h₇ := gap_bound hL hr' le_rfl T.hb (T.he₀.trans T.he₁) le_rfl h₆ (by linarith)
        (by rw [← hsmall (i+1) hi']; exact hnorm (i+1))
        (by have h := excess (hcov (i+1)) (hpre (i+1) hi')
            rw [hsmall (i+1) hi'] at h
            linarith) h₄ T.hD T.sep
      have h₈ := abs_le.mp ((hbound (i+1)).trans (herr (i+1) hi'))
      have h₉ : 0.9995 * D ≤ |v (i+1) - v i| := (mul_le_mul_of_nonneg_left h₇ (by norm_num)).trans h₁
      rcases le_total (v i) (v (i+1)) with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₉; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₉; linarith [T.order]
  have hsum (i : ℕ) (hi : i < m) : (i:ℝ)*0.9995*D ≤ v i - v 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := hgap i (by omega)
      rw [ite_eq_right (by omega)] at h
      push_cast
      linarith [ih (by omega)]
  have hm := hgap (m-1) (by have := T.hm; omega)
  have hm' := hsum (m-1) (by have := T.hm; omega)
  rw [Nat.sub_add_cancel T.hm, ite_eq_left rfl] at hm
  rw [Nat.cast_sub T.hm, Nat.cast_one] at hm'
  have hend := tangent_bound (u := u) (hu.symm ▸ hR) (p 0) (p m)
  have hsite : dist (p 0) (p m) ≤ (m:ℝ)*w := r.tangent_span T.hw hr (hout 0) m (hout m)
  linarith [T.cut, (abs_le.mp ((hbound 0).trans hfirst')).2,
    (abs_le.mp ((hbound m).trans hlast')).1, (abs_le.mp (hend.trans hsite)).1]


private theorem Line.height_bound (r : Line d w) {x e : ℝ}
    (_he : 0 ≤ e) (hb : x^2 + r.y^2 ≤ d.size^2 + 2 * d.size * e) :
    x^2 + r.y^2 ≤ (d.size+e)^2 := by nlinarith [sq_nonneg e]

theorem Line.below (r : Line d w) {L p t P q e x : ℝ}
    (hL : 345 ≤ L) (hr : L ≤ d.size) (hp : 0 ≤ p) (_ht : 0 ≤ t) (hP : 0 ≤ P)
    (hq : 0 ≤ q) (hw : 0 < w) (hroot : 2*t*w^2 ≤ L*P^2)
    (hsq : p^2+r.y^2 = d.size^2) (hp' : p^2 ≤ 2*d.size*t)
    (hx : p ≤ x) (hx' : x ≤ p+q*w)
    (he : q*P + q^2*w^2/(2*L) ≤ e) :
    x^2+r.y^2 ≤ (d.size+e)^2 := by
  have hL' : 0 < L := by linarith
  have hR : 0 < d.size := by linarith
  have h : p*w ≤ d.size*P := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hp' (sq_nonneg w),
      mul_le_mul_of_nonneg_left hroot hR.le, mul_le_mul_of_nonneg_right hr (sq_nonneg P),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (sq_nonneg P)) hR.le]
  have h₀ := pow_le_pow_left₀ (hp.trans hx) hx' 2
  have h₁ : 0 ≤ e := by exact (by positivity : 0 ≤ q*P + q^2*w^2/(2*L)).trans he
  apply r.height_bound h₁
  have hprod : q^2*w^2 ≤ 2*d.size*(q^2*w^2/(2*L)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ q^2*w^2 by positivity)]
  linarith only [h₀,hsq,mul_le_mul_of_nonneg_right h hq,
    mul_le_mul_of_nonneg_left he hR.le, hprod]

private theorem Line.above (r : Line d w) {L g x e : ℝ} (hL : 345 ≤ L) (hr : L ≤ d.size)
    (hy : d.size < r.y) (hy' : r.y ≤ d.size+g)
    (he : g + x^2/(2*L) ≤ e) : x^2 + r.y^2 ≤ (d.size+e)^2 := by
  have hL' : 0 < L := by linarith
  have hprod : x^2 ≤ 2*d.size*(x^2/(2*L)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hr (sq_nonneg x)]
  have h₀ : 0 ≤ g := by linarith
  have h₁ : 0 ≤ e := (by positivity : 0 ≤ g+x^2/(2*L)).trans he
  have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ r.y) hy' 2
  have h₃ := pow_le_pow_left₀ h₀ (show g ≤ e by linarith [show 0 ≤ x^2/(2*L) by positivity]) 2
  nlinarith only [h₂,h₃,mul_le_mul_of_nonneg_left he (show 0 ≤ d.size by linarith),
    hprod]


def Line.shift (r : Line d w) (j : ℕ) : Line d w where
  site i := r.site (i+j)
  owner i := r.owner (i+j)
  x := r.x + (j:ℝ)*w
  y := r.y
  norm_sq i := by rw [r.norm_sq]; push_cast; ring
  span i k := by rw [r.span]; push_cast; ring
  direction k i := by rw [r.direction]; push_cast; ring
  covers i := r.covers _

theorem Line.upper {L a cap b S e z z₁ G g E F U V D H : ℝ} {m k : ℕ} (r : Line d w)
    (hL : 345 ≤ L) (hr : L ≤ d.size) (hw : 0 < w) (hy : d.size < r.y) (hy' : r.y ≤ d.size+g)
    (hx : -4*w < r.x) (hx' : r.x ≤ -3*w)
    (hmin : ∀ i, b ≤ (r.owner i).size)
    (hcap : ∀ i, ‖r.site i‖ - d.size ≤ 1.38 → (r.owner i).size ≤ cap)
    (hclass : ∀ i, (r.owner i).size < a → (r.owner i).size ≤ S)
    (T : Test L a b G G w E F U V)
    (hG : g + 16*w^2/(2*L) ≤ G) (hG' : G ≤ 1.38)
    (hz : g + w^2/(8*L) ≤ z) (hz₀ : 0 < z) (hz₁ : z ≤ b)
    (hcut : 2*cap*z < 49*w^2/4+z^2)
    (hm : m + 2*k = 7)
    (hgap : GapTest L w b b e e e D D D H H m)
    (he : g + ((m:ℝ)+1)^2*w^2/(8*L) ≤ e)
    (hmid : g + (m:ℝ)^2*w^2/(8*L) ≤ z₁) (hz₂ : 0 < z₁) (hz₃ : z₁ ≤ b)
    (hpair : 2*S*z₁ < w^2/4+z₁^2) : False := by
  have hL' : 0 < L := by linarith
  have hg₀ : 0 ≤ g := by linarith
  have hout (i : ℕ) : d.size < ‖r.site i‖ := by
    by_contra! h
    nlinarith [r.norm_sq i, pow_le_pow_left₀ (norm_nonneg _) h 2,
      sq_nonneg (r.x+(i:ℝ)*w)]
  have hsite (i : ℕ) (hi : i ≤ 7) : ‖r.site i‖ ≤ d.size + G := by
    have hi' : (i:ℝ) ≤ 7 := by exact_mod_cast hi
    have h₁ : |r.x + (i:ℝ)*w| ≤ 4*w := by
      apply abs_le.mpr
      constructor <;> linarith [mul_le_mul_of_nonneg_right hi' hw.le,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hw.le]
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs] at h₂
    apply le_of_sq_le_sq _ (by linarith [show 0 ≤ 16*w^2/(2*L) by positivity])
    rw [r.norm_sq]
    exact r.above hL hr hy hy' (by linarith [div_le_div_of_nonneg_right h₂ (show 0 ≤ 2*L by positivity), show (4*w)^2/(2*L) = 16*w^2/(2*L) by ring])
  have hsmall (i : ℕ) (hi : i ≤ 7) : (r.owner i).size ≤ S := by
    apply hclass
    by_contra! ha
    have hstep (j l : ℕ) (hj : j ≤ 7) (hl : l ≤ 7)
        (hd : dist (r.site j) (r.site l) ≤ w) (heq : r.owner i = r.owner j) :
        r.owner i = r.owner l :=
      heq.trans (r.same T hr j l hd (hout j) (hout l) (hsite j hj) (hsite l hl)
        (heq ▸ ha) (hmin l))
    have hback (j : ℕ) (hj : j ≤ i) : r.owner i = r.owner (i-j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        apply hstep (i-j) (i-(j+1)) (by omega) (by omega) _ (ih (by omega))
        rw [dist_comm, show i-j = i-(j+1)+1 by omega]
        exact r.adj hw _
    have hforward (j : ℕ) (hj : i+j ≤ 7) : r.owner i = r.owner (i+j) := by
      induction j with
      | zero => simp
      | succ j ih => exact hstep (i+j) (i+j+1) (by omega) (by omega) (r.adj hw _) (ih (by omega))
    have heq : r.owner 0 = r.owner 7 := by
      have h := hback i le_rfl
      have h' := hforward (7-i) (by omega)
      rw [Nat.sub_self] at h
      rw [Nat.add_sub_of_le hi] at h'
      exact h.symm.trans h'
    have hmid₀ : |r.x + ((0:ℝ)+↑(7:ℕ))*w/2| ≤ w/2 := by
      apply abs_le.mpr
      norm_num
      constructor <;> linarith
    have hmid₁ := pow_le_pow_left₀ (abs_nonneg _) hmid₀ 2
    rw [sq_abs] at hmid₁
    have h := r.midpoint 0 7 (hout 0) heq (r.above hL hr hy hy' (by linarith [div_le_div_of_nonneg_right hmid₁ (show 0 ≤ 2*L by positivity), show (w/2)^2/(2*L) = w^2/(8*L) by ring])) hz₀ (hz₁.trans (hmin 0))
    have hc := hcap 0 (by linarith [hsite 0 (by decide)])
    norm_num at h
    linarith [mul_le_mul_of_nonneg_right hc hz₀.le]
  let q := r.shift k
  have hq (i : ℕ) : d.size < ‖q.site i‖ := hout _
  have hm' : (m:ℝ) + 2*(k:ℝ) = 7 := by exact_mod_cast hm
  have hq₀ : -((m:ℝ)+1)*w/2 ≤ q.x := by
    change _ ≤ r.x + (k:ℝ)*w
    linarith [congrArg (fun x : ℝ => x*w) hm']
  have hq₁ : q.x ≤ -((m:ℝ)-1)*w/2 := by
    change r.x + (k:ℝ)*w ≤ _
    linarith [congrArg (fun x : ℝ => x*w) hm']
  have hsite' (i : ℕ) (hi : i ≤ m) : ‖q.site i‖ ≤ d.size+e := by
    have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
    have h₁ : |q.x + (i:ℝ)*w| ≤ ((m:ℝ)+1)*w/2 := by
      apply abs_le.mpr
      constructor <;> linarith [mul_le_mul_of_nonneg_right hi' hw.le,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hw.le]
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs] at h₂
    apply le_of_sq_le_sq _ (by linarith [show 0 ≤ ((m:ℝ)+1)^2*w^2/(8*L) by positivity])
    rw [q.norm_sq]
    exact q.above hL hr hy hy' (by linarith [div_le_div_of_nonneg_right h₂ (show 0 ≤ 2*L by positivity), show (((m:ℝ)+1)*w/2)^2/(2*L) = ((m:ℝ)+1)^2*w^2/(8*L) by ring])
  apply q.spacing hgap hL hr (by change 0 < r.y; linarith) hq (fun i => hmin _) (hmin _)
    (hsite' 0 (by omega)) (fun i hi => hsite' i hi.le) (hsite' m le_rfl)
  intro i hi heq
  have hi' : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
  have h₁ : |q.x + ((i:ℝ)+↑(i+1))*w/2| ≤ (m:ℝ)*w/2 := by
    apply abs_le.mpr
    push_cast
    constructor <;> linarith [mul_le_mul_of_nonneg_right hi' hw.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hw.le]
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at h₂
  have h := q.midpoint i (i+1) (hq i) heq (q.above hL hr hy hy' (by linarith [div_le_div_of_nonneg_right h₂ (show 0 ≤ 2*L by positivity), show ((m:ℝ)*w/2)^2/(2*L) = (m:ℝ)^2*w^2/(8*L) by ring]))
    hz₂ (hz₃.trans (hmin _))
  have hc : (q.owner i).size ≤ S := hsmall (i+k) (by omega)
  push_cast at h
  linarith [mul_le_mul_of_nonneg_right hc hz₂.le]


theorem Test.shrink_pitch {L a b e f W E F U V : ℝ}
    (T : Test L a b e f W E F U V) (hw : 1 ≤ w) (hw' : w ≤ W) :
    Test L a b e f w E F U V := by
  have hU : 0 ≤ U := by linarith [T.hU]
  have hV : 0 ≤ V := by linarith [T.hV]
  have h := mul_le_mul_of_nonneg_left hw' (mul_nonneg hU hV)
  have h₀ : 0 ≤ U*V*w + V*E + U*F := by
    have := T.hE
    have := T.hF
    have hw₀ : 0 ≤ w := by linarith
    positivity
  have h₁ := pow_le_pow_left₀ h₀ (show U*V*w + V*E + U*F ≤ U*V*W + V*E + U*F by linarith) 2
  refine { T with pitch := hw, change := ?_, check := h₁.trans_lt T.check }
  have ha := T.hb.trans T.larger
  have hb := T.hb
  have hL := T.positive
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans T.change

theorem GapTest.shrink_pitch {L W a b e₀ e f E₀ E F D H : ℝ} {m : ℕ}
    (T : GapTest L W a b e₀ e f E₀ E F D H m) (hw : 0 < w) (hw' : w ≤ W) :
    GapTest L w a b e₀ e f E₀ E F D H m := by
  have h := mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α:=ℝ) m)
  refine { T with hw := hw, hl := h.trans T.hl, cut := ?_ }
  exact (add_le_add_left (add_le_add_left h E₀) F).trans_lt T.cut

theorem Line.forward (r : Line d w) {L a b e₀ e f E F U V X Y next : ℝ} (i : ℕ)
    (hr : L ≤ d.size) (hw : 0 < w) (hout : ∀ i, d.size < ‖r.site i‖)
    (hmin : ∀ i, b ≤ (r.owner i).size)
    (he₀ : ‖r.site 0‖ ≤ d.size+e₀) (he : ‖r.site i‖ ≤ d.size+e)
    (hf : ‖r.site (i+1)‖ ≤ d.size+f) (T : Test L a b e f w E F U V)
    (h₁ : e₀ ≤ f) (h₂ : 0 ≤ X) (h₃ : 0 ≤ Y) (h₄ : 2*e₀ ≤ X^2) (h₅ : 2*f ≤ Y^2)
    (h₆ : next*((1+f/L)*(X+Y))^2 ≤ (((i:ℝ)+1)*w)^2-f^2)
    (h₇ : 0 < X+Y)
    (h : r.owner 0 = r.owner i ∧ a ≤ (r.owner i).size) :
    r.owner 0 = r.owner (i+1) ∧ next ≤ (r.owner (i+1)).size := by
  have heq := r.same T hr i (i+1) (r.adj hw i) (hout _) (hout _) he hf h.2 (hmin _)
  refine ⟨h.1.trans heq, ?_⟩
  apply r.growth (i+1) T.positive hr (hout 0) (hout _) he₀ hf h₁ h₂ h₃ h₄ h₅ _ h₇ (h.1.trans heq)
  push_cast
  exact h₆

theorem Line.distinct_owners (r : Line d w) {S b z : ℝ} {m : ℕ}
    (hout : ∀ i, d.size < ‖r.site i‖)
    (hmin : ∀ i, b ≤ (r.owner i).size)
    (hmid : ∀ i < m, (r.x + ((i:ℝ)+↑(i+1))*w/2)^2 + r.y^2 ≤ (d.size+z)^2)
    (hz : 0 < z) (hz' : z ≤ b) (hcut : 2*S*z < w^2/4+z^2)
    (i : ℕ) (hi : i < m) (hs : (r.owner i).size ≤ S) :
    r.owner i ≠ r.owner (i+1) := by
  intro heq
  have h := r.midpoint i (i+1) (hout i) heq (hmid i hi) hz (hz'.trans (hmin i))
  push_cast at h
  linarith [mul_le_mul_of_nonneg_right hs hz.le]

theorem Line.middle_step (r : Line d w) {L a b e f E F U V : ℝ} (i : ℕ)
    (hr : L ≤ d.size) (hw : 0 < w) (hout : ∀ i, d.size < ‖r.site i‖)
    (hmin : ∀ i, b ≤ (r.owner i).size)
    (he : ‖r.site (i+1)‖ ≤ d.size+e) (hf : ‖r.site i‖ ≤ d.size+f)
    (T : Test L a b e f w E F U V)
    (h : (r.owner i).size < a) : (r.owner (i+1)).size < a := by
  by_contra! h'
  have heq := r.same T hr (i+1) i (by rw [dist_comm]; exact r.adj hw i) (hout _) (hout _)
    he hf h' (hmin _)
  rw [heq] at h'
  exact h.not_ge h'


theorem line_excludes (C : Candidate A) {L a cap b S t g P : ℝ} (k : ℤ)
    (hL : 345 ≤ L) (hr : L ≤ A.radius C.largest) (hc : A.radius C.middle ≤ cap)
    (ha : a ≤ A.radius C.middle) (hmin : b ≤ A.radius C.smallest)
    (hs : A.radius C.smallest ≤ S) (hb : 0.707 ≤ b)
    (hw : 0 < w) (hw₂ : w^2 = 1+(k:ℝ)^2)
    (ht : 0 ≤ t) (ht' : t < 1) (hP : 0 ≤ P)
    (hroot : 2*t*w^2 ≤ L*P^2) (hg : 1 ≤ w*(g+t))
    (hbelow : ∀ (d : DiscAddress A) (r : Line d w), L ≤ d.size → 0 < r.y →
      (∀ i, d.size < ‖r.site i‖) → (∀ i, b ≤ (r.owner i).size) →
      (∀ i, ‖r.site i‖ - d.size ≤ 1.38 → (r.owner i).size ≤ cap) →
      (∀ i, (r.owner i).size < a → (r.owner i).size ≤ S) →
      (∀ i : ℕ, ‖r.site i‖ ≤ d.size + ((i:ℝ)+1)*P + ((i:ℝ)+1)^2*w^2/(2*L)) →
      (∀ i : ℕ, (r.x + ((i:ℝ)+↑(i+1))*w/2)^2 + r.y^2 ≤
        (d.size + (((i:ℝ)+1.5)*P + ((i:ℝ)+1.5)^2*w^2/(2*L)))^2) → False)
    (habove : ∀ (d : DiscAddress A) (r : Line d w), L ≤ d.size →
      d.size < r.y → r.y ≤ d.size+g → -4*w < r.x → r.x ≤ -3*w →
      (∀ i, b ≤ (r.owner i).size) →
      (∀ i, ‖r.site i‖ - d.size ≤ 1.38 → (r.owner i).size ≤ cap) →
      (∀ i, (r.owner i).size < a → (r.owner i).size ≤ S) → False) : False := by
  have hL' : 0 < L := by linarith
  let d : DiscAddress A := ⟨C.largest,0,0⟩
  have hd : d.size = A.radius C.largest := rfl
  have hR := hr.trans_eq hd.symm
  have hRpos : 0 < d.size := by linarith
  have hsize (i : Fin A.orbitCount) : b ≤ A.radius i := by
    rcases C.sizes i with he | he | he
    · exact hmin.trans_eq he.symm
    · exact hmin.trans (C.first.le.trans_eq he.symm)
    · exact hmin.trans ((C.first.trans C.second).le.trans_eq he.symm)
  have hclass (r : Line d w) (i : ℕ) (hi : (r.owner i).size < a) :
      (r.owner i).size ≤ S := by
    rcases C.sizes (r.owner i).index with he | he | he
    · exact (le_of_eq he).trans hs
    · exact (hi.not_ge (ha.trans_eq he.symm)).elim
    · exact (hi.not_ge (ha.trans (C.second.le.trans_eq he.symm))).elim
  have hcap (r : Line d w) (hout : ∀ i, d.size < ‖r.site i‖)
      (i : ℕ) (hi : ‖r.site i‖ - d.size ≤ 1.38) : (r.owner i).size ≤ cap := by
    rcases C.sizes (r.owner i).index with he | he | he
    · exact (le_of_eq he).trans (C.first.le.trans hc)
    · exact (le_of_eq he).trans hc
    · have hrad : (r.owner i).size = A.radius C.largest := he
      have hgap := A.large_gap (by linarith : 200 ≤ A.radius C.largest)
        (fun j => hb.trans (hsize j)) hd hrad (r.ne i (hout i)).symm
      have hnorm := norm_le_insert' ((r.owner i).position - d.position) (r.site i)
      rw [← dist_eq_norm ((r.owner i).position - d.position) (r.site i), dist_comm _ (r.site i)] at hnorm
      have hdist : dist d.position (r.owner i).position ≤ 2 * A.radius C.largest + 1.38 := by
        rw [dist_comm, dist_eq_norm]
        linarith [r.covers i]
      nlinarith [pow_le_pow_left₀ dist_nonneg hdist 2]
  let z := d.size*w + d.position.im - (k:ℝ)*d.position.re
  let Y := ⌊z⌋
  let v := (z-(Y:ℝ))/w
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr (Int.floor_le _)) hw.le
  have hv' : v*w = z-Y := div_mul_cancel₀ _ hw.ne'
  by_cases h : v ≤ t
  · let p := Real.sqrt (d.size^2-(d.size-v)^2)
    have hp : 0 ≤ p := Real.sqrt_nonneg _
    have hp₂ : p^2 = d.size^2-(d.size-v)^2 :=
      Real.sq_sqrt (by nlinarith [mul_nonneg hv (show 0 ≤ 2*d.size-v by linarith)])
    obtain ⟨r,hx,hx',hy⟩ := line_exists d k hw hw₂ Y p
    have hy' : r.y = d.size - v := by
      rw [hy, div_eq_iff hw.ne']
      dsimp [z] at hv'
      linarith
    have hsq : p^2 + r.y^2 = d.size^2 := by rw [hy']; linarith
    have hsq' : p^2 ≤ 2*d.size*t := by
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ d.size by linarith)]
    have hout (i : ℕ) : d.size < ‖r.site i‖ := by
      have h₁ : p < r.x+(i:ℝ)*w := by
        linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hw.le]
      by_contra! h₂
      have h₃ := pow_lt_pow_left₀ h₁ hp (by decide : 2 ≠ 0)
      linarith [r.norm_sq i, pow_le_pow_left₀ (norm_nonneg _) h₂ 2]
    apply hbelow d r hR (by linarith) hout (fun i => hsize _) (hcap r hout) (hclass r)
    · intro i
      have he := r.below hL hR hp ht hP (q := (i:ℝ)+1) (by positivity) hw hroot hsq hsq'
        (x := r.x+(i:ℝ)*w) (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hw.le])
        (by linarith) le_rfl
      rw [← r.norm_sq] at he
      have hi := le_of_sq_le_sq he (by positivity)
      linarith
    · intro i
      apply r.below hL hR hp ht hP (q := (i:ℝ)+1.5) (by positivity) hw hroot hsq hsq'
      · push_cast
        linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hw.le]
      · push_cast
        linarith
      · exact le_rfl
  · obtain ⟨r,hx,hx',hy⟩ := line_exists d k hw hw₂ (Y+1) (-4*w)
    have hy' : r.y * w = d.size*w + 1 - v*w := by
      rw [hy, div_mul_cancel₀ _ hw.ne']
      push_cast
      dsimp [z] at hv'
      linarith
    have hY : d.size < r.y := by
      have h₁ : z < Y + 1 := Int.lt_floor_add_one _
      apply lt_of_mul_lt_mul_right _ hw.le
      linarith
    have hY' : r.y ≤ d.size+g := by
      apply le_of_mul_le_mul_right _ hw
      linarith [mul_le_mul_of_nonneg_right (le_of_not_ge h) hw.le]
    have hout (i : ℕ) : d.size < ‖r.site i‖ := by
      by_contra! h'
      nlinarith [r.norm_sq i, sq_nonneg (r.x+(i:ℝ)*w), pow_le_pow_left₀ (norm_nonneg _) h' 2]
    exact habove d r hR hY hY' hx (by linarith) (fun i => hsize _) (hcap r hout) (hclass r)

set_option maxHeartbeats 1000000 in
private theorem singleton_707 (C : Candidate A) (hr : 460 ≤ A.radius C.largest)
    (hc : A.radius C.middle ≤ 25) (ha : 2.915 ≤ A.radius C.middle)
    (hb : 0.707 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 0.865) : False := by
  let w : ℝ := 1
  have hw₀ : w^2 = 1 := by norm_num [w]
  have hw : 0 < w := by unfold w; positivity
  have hw₁ : 1 ≤ w := by nlinarith
  have hw₂ : w ≤ 1 := by nlinarith
  refine line_excludes C (w := w) (t := 0.85) (P := 0.060792) (g := 0.150001) 0
    (by norm_num) hr hc ha hb hs (by norm_num) hw (by rw [hw₀]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hw₀]; norm_num) (by nlinarith) ?_ ?_
  · intro d r hR hy hout hmin hcap hclass hsite hmid
    have hsite' (i : ℕ) {x : ℝ} (h : ((i:ℝ)+1)*0.060792 + ((i:ℝ)+1)^2*1/920 ≤ x) :
        ‖r.site i‖ ≤ d.size + x := by
      have h' := hsite i
      rw [hw₀] at h'
      linarith
    have hfirst : (r.owner 0).size < 2.915 := by
      by_contra! he
      have h0 : r.owner 0 = r.owner 0 ∧ 2.915 ≤ (r.owner 0).size := ⟨rfl,he⟩
      have h1 := r.forward 0 hR hw hout hmin (hsite' 0 (x := 0.061879) (by norm_num))
        (hsite' 0 (by norm_num)) (hsite' 1 (by norm_num))
        ((show Test 460 2.915 0.707 0.061879 0.125932 1 0.597433 0.402752 1.003164 1.000769 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.351793) (Y := 0.501861) (next := 1.349757) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(0:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h0
      have h1 : r.owner 0 = r.owner 1 ∧ 2.915 ≤ (r.owner 1).size := ⟨h1.1, h1.1 ▸ he⟩
      have h2 := r.forward 1 hR hw hout hmin (hsite' 0 (x := 0.061879) (by norm_num))
        (hsite' 1 (by norm_num)) (hsite' 2 (by norm_num))
        ((show Test 460 2.915 0.707 0.125932 0.192159 1 0.847541 0.48455 1.003164 1.000769 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.351793) (Y := 0.619934) (next := 4.193541) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(1:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h1
      have h3 := r.forward 2 hR hw hout hmin (hsite' 0 (x := 0.061879) (by norm_num))
        (hsite' 2 (by norm_num)) (hsite' 3 (by norm_num))
        ((show Test 460 4.193541 0.707 0.192159 0.26056 1 1.254882 0.548216 1.004548 1.000769 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.351793) (Y := 0.721887) (next := 7.739491) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(2:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h2
      have h4 := r.forward 3 hR hw hout hmin (hsite' 0 (x := 0.061879) (by norm_num))
        (hsite' 3 (by norm_num)) (hsite' 4 (by norm_num))
        ((show Test 460 7.739491 0.707 0.26056 0.331134 1 1.99131 0.598811 1.008378 1.000769 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.351793) (Y := 0.813799) (next := 11.679259) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(3:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h3
      have h5 := r.forward 4 hR hw hout hmin (hsite' 0 (x := 0.061879) (by norm_num))
        (hsite' 4 (by norm_num)) (hsite' 5 (by norm_num))
        ((show Test 460 11.679259 0.707 0.331134 0.403883 1 2.761368 0.638725 1.012616 1.000769 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.351793) (Y := 0.898759) (next := 15.85372) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(4:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h4
      have h6 := r.forward 5 hR hw hout hmin (hsite' 0 (x := 0.061879) (by norm_num))
        (hsite' 5 (by norm_num)) (hsite' 6 (by norm_num))
        ((show Test 460 15.85372 0.707 0.403883 0.478805 1 3.555697 0.669161 1.017087 1.000769 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.351793) (Y := 0.978576) (next := 20.168803) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(5:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h5
      have h7 := r.forward 6 hR hw hout hmin (hsite' 0 (x := 0.061879) (by norm_num))
        (hsite' 6 (by norm_num)) (hsite' 7 (by norm_num))
        ((show Test 460 20.168803 0.707 0.478805 0.555902 1 4.368592 0.690666 1.021688 1.000769 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.351793) (Y := 1.054422) (next := 24.563823) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(6:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h6
      have h8 := r.forward 7 hR hw hout hmin (hsite' 0 (x := 0.061879) (by norm_num))
        (hsite' 7 (by norm_num)) (hsite' 8 (by norm_num))
        ((show Test 460 24.563823 0.707 0.555902 0.635172 1 5.196262 0.703342 1.026353 1.000769 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.351793) (Y := 1.127096) (next := 28.997724) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(7:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h7
      have h := hcap 8 (by linarith [hsite' 8 (x := 0.635172) (by norm_num)])
      linarith [h8.2]
    have hsmall0 := hfirst
    have hsmall1 := r.middle_step 0 hR hw hout hmin
      (hsite' 1 (by norm_num)) (hsite' 0 (by norm_num))
      ((show Test 460 2.915 0.707 0.125932 0.061879 1 0.847541 0.289255 1.003164 1.000769 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂) hsmall0
    have hsmall2 := r.middle_step 1 hR hw hout hmin
      (hsite' 2 (by norm_num)) (hsite' 1 (by norm_num))
      ((show Test 460 2.915 0.707 0.192159 0.125932 1 1.040847 0.402752 1.003164 1.000769 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂) hsmall1
    have hmid' : ∀ (i : ℕ), i < 2 → (r.x + ((i:ℝ)+↑(i+1))*w/2)^2 + r.y^2 ≤ (d.size+0.158774)^2 := by
      intro i hi
      apply (hmid i).trans
      rw [hw₀]
      apply pow_le_pow_left₀ (by positivity) _ 2
      interval_cases i <;> norm_num
    have hne (i : ℕ) (hi : i < 2) (h : (r.owner i).size < 2.915) :
        r.owner i ≠ r.owner (i+1) :=
      r.distinct_owners hout hmin hmid' (by norm_num) (by norm_num)
        (by rw [hw₀]; norm_num) i hi (hclass i h)
    refine r.spacing ((show GapTest 460 1 0.707 0.707 0.061879 0.192159 0.192159 0.289255 0.48455 0.48455 1.398149 1.398149 2 from by constructor <;> norm_num).shrink_pitch hw hw₂)
      (by norm_num) hR hy hout hmin (hmin _) (hsite' 0 (by norm_num)) ?_ (hsite' 2 (by norm_num)) ?_
    · intro k hk
      apply hsite'
      interval_cases k <;> norm_num
    · intro k hk
      apply hne k hk
      interval_cases k
      · exact hsmall0
      · exact hsmall1
  · intro d r hR hy hy' hx hx' hmin hcap hclass
    apply r.upper (by norm_num) hR hw hy hy' hx hx' hmin hcap hclass
      ((show Test 460 2.915 0.707 0.167393 0.167393 1 0.973592 0.456808 1.003164 1.000769 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂) (z := 0.150273) (z₁ := 0.152447)
      (by rw [hw₀]; norm_num) (by norm_num) (by rw [hw₀]; norm_num) (by norm_num)
      (by norm_num) (by rw [hw₀]; norm_num) (k := 2) (by decide)
      ((show GapTest 460 1 0.707 0.707 0.154349 0.154349 0.154349 0.440938 0.440938 0.440938 1.402923 1.402923 3 from by constructor <;> norm_num).shrink_pitch hw hw₂) (by rw [hw₀]; norm_num)
      (by rw [hw₀]; norm_num) (by norm_num) (by norm_num) (by rw [hw₀]; norm_num)

set_option maxHeartbeats 1000000 in
private theorem singleton_865 (C : Candidate A) (hr : 460 ≤ A.radius C.largest)
    (hc : A.radius C.middle ≤ 25) (ha : 2.915 ≤ A.radius C.middle)
    (hb : 0.865 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 0.89) : False := by
  let w : ℝ := Real.sqrt 2
  have hw₀ : w^2 = 2 := by exact Real.sq_sqrt (by norm_num)
  have hw : 0 < w := by unfold w; positivity
  have hw₁ : 1 ≤ w := by nlinarith
  have hw₂ : w ≤ 1.414214 := by nlinarith
  refine line_excludes C (w := w) (t := 0.51) (P := 0.066595) (g := 0.197107) 1
    (by norm_num) hr hc ha hb hs (by norm_num) hw (by rw [hw₀]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hw₀]; norm_num) (by nlinarith) ?_ ?_
  · intro d r hR hy hout hmin hcap hclass hsite hmid
    have hsite' (i : ℕ) {x : ℝ} (h : ((i:ℝ)+1)*0.066595 + ((i:ℝ)+1)^2*2/920 ≤ x) :
        ‖r.site i‖ ≤ d.size + x := by
      have h' := hsite i
      rw [hw₀] at h'
      linarith
    have hfirst : (r.owner 0).size < 2.915 := by
      by_contra! he
      have h0 : r.owner 0 = r.owner 0 ∧ 2.915 ≤ (r.owner 0).size := ⟨rfl,he⟩
      have h1 := r.forward 0 hR hw hout hmin (hsite' 0 (x := 0.068769) (by norm_num))
        (hsite' 0 (by norm_num)) (hsite' 1 (by norm_num))
        ((show Test 460 2.915 0.865 0.068769 0.141886 1.414214 0.62944 0.474691 1.003164 1.00094 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.370862) (Y := 0.532703) (next := 2.423536) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(0:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h0
      have h1 : r.owner 0 = r.owner 1 ∧ 2.915 ≤ (r.owner 1).size := ⟨h1.1, h1.1 ▸ he⟩
      have h2 := r.forward 1 hR hw hout hmin (hsite' 0 (x := 0.068769) (by norm_num))
        (hsite' 1 (by norm_num)) (hsite' 2 (by norm_num))
        ((show Test 460 2.915 0.865 0.141886 0.219351 1.414214 0.898368 0.575641 1.003164 1.00094 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.370862) (Y := 0.662346) (next := 7.441842) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(1:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h1
      have h3 := r.forward 2 hR hw hout hmin (hsite' 0 (x := 0.068769) (by norm_num))
        (hsite' 2 (by norm_num)) (hsite' 3 (by norm_num))
        ((show Test 460 7.441842 0.865 0.219351 0.301163 1.414214 1.793499 0.655983 1.008057 1.00094 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.370862) (Y := 0.776097) (next := 13.5961) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(2:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h2
      have h4 := r.forward 3 hR hw hout hmin (hsite' 0 (x := 0.068769) (by norm_num))
        (hsite' 3 (by norm_num)) (hsite' 4 (by norm_num))
        ((show Test 460 13.5961 0.865 0.301163 0.387323 1.414214 2.845802 0.721145 1.014671 1.00094 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.370862) (Y := 0.88014) (next := 20.317118) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(3:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h3
      have h5 := r.forward 4 hR hw hout hmin (hsite' 0 (x := 0.068769) (by norm_num))
        (hsite' 4 (by norm_num)) (hsite' 5 (by norm_num))
        ((show Test 460 20.317118 0.865 0.387323 0.477831 1.414214 3.948235 0.773515 1.021846 1.00094 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.370862) (Y := 0.97758) (next := 27.315927) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(4:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h4
      have h := hcap 5 (by linarith [hsite' 5 (x := 0.477831) (by norm_num)])
      linarith [h5.2]
    have hsmall0 := hfirst
    have hsmall1 := r.middle_step 0 hR hw hout hmin
      (hsite' 1 (by norm_num)) (hsite' 0 (by norm_num))
      ((show Test 460 2.915 0.865 0.141886 0.068769 1.414214 0.898368 0.337996 1.003164 1.00094 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂) hsmall0
    have hsmall2 := r.middle_step 1 hR hw hout hmin
      (hsite' 2 (by norm_num)) (hsite' 1 (by norm_num))
      ((show Test 460 2.915 0.865 0.219351 0.141886 1.414214 1.10937 0.474691 1.003164 1.00094 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂) hsmall1
    have hmid' : ∀ (i : ℕ), i < 4 → (r.x + ((i:ℝ)+↑(i+1))*w/2)^2 + r.y^2 ≤ (d.size+0.3437)^2 := by
      intro i hi
      apply (hmid i).trans
      rw [hw₀]
      apply pow_le_pow_left₀ (by positivity) _ 2
      interval_cases i <;> norm_num
    have hne (i : ℕ) (hi : i < 4) (h : (r.owner i).size < 2.915) :
        r.owner i ≠ r.owner (i+1) :=
      r.distinct_owners hout hmin hmid' (by norm_num) (by norm_num)
        (by rw [hw₀]; norm_num) i hi (hclass i h)
    have hsmall3 : (r.owner 3).size < 2.915 := by
      by_contra! h
      refine r.spacing ((show GapTest 460 1.414214 2.915 0.865 0.068769 0.219351 0.301163 0.337996 0.575641 1.290381 1.712001 2.946039 3 from by constructor <;> norm_num).shrink_pitch hw hw₂)
        (by norm_num) hR hy hout hmin h (hsite' 0 (by norm_num)) ?_ (hsite' 3 (by norm_num)) ?_
      · intro k hk
        apply hsite'
        interval_cases k <;> norm_num
      · intro k hk
        apply hne k (by omega)
        interval_cases k
        · exact hsmall0
        · exact hsmall1
        · exact hsmall2
    have hsmall4 : (r.owner 4).size < 2.915 := by
      by_contra! h
      refine r.spacing ((show GapTest 460 1.414214 2.915 0.865 0.068769 0.301163 0.387323 0.337996 0.655983 1.451921 1.699276 2.875307 4 from by constructor <;> norm_num).shrink_pitch hw hw₂)
        (by norm_num) hR hy hout hmin h (hsite' 0 (by norm_num)) ?_ (hsite' 4 (by norm_num)) ?_
      · intro k hk
        apply hsite'
        interval_cases k <;> norm_num
      · intro k hk
        apply hne k (by omega)
        interval_cases k
        · exact hsmall0
        · exact hsmall1
        · exact hsmall2
        · exact hsmall3
    refine r.spacing ((show GapTest 460 1.414214 0.865 0.865 0.068769 0.387323 0.387323 0.337996 0.721145 0.721145 1.681506 1.681506 4 from by constructor <;> norm_num).shrink_pitch hw hw₂)
      (by norm_num) hR hy hout hmin (hmin _) (hsite' 0 (by norm_num)) ?_ (hsite' 4 (by norm_num)) ?_
    · intro k hk
      apply hsite'
      interval_cases k <;> norm_num
    · intro k hk
      apply hne k hk
      interval_cases k
      · exact hsmall0
      · exact hsmall1
      · exact hsmall2
      · exact hsmall3
  · intro d r hR hy hy' hx hx' hmin hcap hclass
    apply r.upper (by norm_num) hR hw hy hy' hx hx' hmin hcap hclass
      ((show Test 460 2.915 0.865 0.23189 0.23189 1.414214 1.139362 0.589404 1.003164 1.00094 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂) (z := 0.197651) (z₁ := 0.210694)
      (by rw [hw₀]; norm_num) (by norm_num) (by rw [hw₀]; norm_num) (by norm_num)
      (by norm_num) (by rw [hw₀]; norm_num) (k := 1) (by decide)
      ((show GapTest 460 1.414214 0.865 0.865 0.216673 0.216673 0.216673 0.572624 0.572624 0.572624 1.712351 1.712351 5 from by constructor <;> norm_num).shrink_pitch hw hw₂) (by rw [hw₀]; norm_num)
      (by rw [hw₀]; norm_num) (by norm_num) (by norm_num) (by rw [hw₀]; norm_num)

set_option maxHeartbeats 1000000 in
private theorem singleton_890 (C : Candidate A) (hr : 460 ≤ A.radius C.largest)
    (hc : A.radius C.middle ≤ 25) (ha : 2.915 ≤ A.radius C.middle)
    (hb : 0.89 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1) : False := by
  let w : ℝ := Real.sqrt 2
  have hw₀ : w^2 = 2 := by exact Real.sq_sqrt (by norm_num)
  have hw : 0 < w := by unfold w; positivity
  have hw₁ : 1 ≤ w := by nlinarith
  have hw₂ : w ≤ 1.414214 := by nlinarith
  refine line_excludes C (w := w) (t := 0.495) (P := 0.065608) (g := 0.212107) 1
    (by norm_num) hr hc ha hb hs (by norm_num) hw (by rw [hw₀]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hw₀]; norm_num) (by nlinarith) ?_ ?_
  · intro d r hR hy hout hmin hcap hclass hsite hmid
    have hsite' (i : ℕ) {x : ℝ} (h : ((i:ℝ)+1)*0.065608 + ((i:ℝ)+1)^2*2/920 ≤ x) :
        ‖r.site i‖ ≤ d.size + x := by
      have h' := hsite i
      rw [hw₀] at h'
      linarith
    have hfirst : (r.owner 0).size < 2.915 := by
      by_contra! he
      have h0 : r.owner 0 = r.owner 0 ∧ 2.915 ≤ (r.owner 0).size := ⟨rfl,he⟩
      have h1 := r.forward 0 hR hw hout hmin (hsite' 0 (x := 0.067782) (by norm_num))
        (hsite' 0 (by norm_num)) (hsite' 1 (by norm_num))
        ((show Test 460 2.915 0.89 0.067782 0.139912 1.414214 0.62496 0.479029 1.003164 1.000967 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.368191) (Y := 0.528984) (next := 2.458894) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(0:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h0
      have h1 : r.owner 0 = r.owner 1 ∧ 2.915 ≤ (r.owner 1).size := ⟨h1.1, h1.1 ▸ he⟩
      have h2 := r.forward 1 hR hw hout hmin (hsite' 0 (x := 0.067782) (by norm_num))
        (hsite' 1 (by norm_num)) (hsite' 2 (by norm_num))
        ((show Test 460 2.915 0.89 0.139912 0.21639 1.414214 0.892251 0.581679 1.003164 1.000967 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.368191) (Y := 0.657861) (next := 7.547329) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(1:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h1
      have h3 := r.forward 2 hR hw hout hmin (hsite' 0 (x := 0.067782) (by norm_num))
        (hsite' 2 (by norm_num)) (hsite' 3 (by norm_num))
        ((show Test 460 7.547329 0.89 0.21639 0.297215 1.414214 1.794299 0.663857 1.008171 1.000967 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.368191) (Y := 0.770993) (next := 13.784376) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(2:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h2
      have h4 := r.forward 3 hR hw hout hmin (hsite' 0 (x := 0.067782) (by norm_num))
        (hsite' 3 (by norm_num)) (hsite' 4 (by norm_num))
        ((show Test 460 13.784376 0.89 0.297215 0.382388 1.414214 2.847018 0.731048 1.014873 1.000967 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.368191) (Y := 0.874515) (next := 20.592185) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(3:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h3
      have h5 := r.forward 4 hR hw hout hmin (hsite' 0 (x := 0.067782) (by norm_num))
        (hsite' 4 (by norm_num)) (hsite' 5 (by norm_num))
        ((show Test 460 20.592185 0.89 0.382388 0.471909 1.414214 3.949961 0.785685 1.022138 1.000967 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.368191) (Y := 0.971503) (next := 27.677668) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(4:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h4
      have h := hcap 5 (by linarith [hsite' 5 (x := 0.471909) (by norm_num)])
      linarith [h5.2]
    have hsmall0 := hfirst
    have hsmall1 := r.middle_step 0 hR hw hout hmin
      (hsite' 1 (by norm_num)) (hsite' 0 (by norm_num))
      ((show Test 460 2.915 0.89 0.139912 0.067782 1.414214 0.892251 0.340673 1.003164 1.000967 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂) hsmall0
    have hsmall2 := r.middle_step 1 hR hw hout hmin
      (hsite' 2 (by norm_num)) (hsite' 1 (by norm_num))
      ((show Test 460 2.915 0.89 0.21639 0.139912 1.414214 1.102148 0.479029 1.003164 1.000967 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂) hsmall1
    have hmid' : ∀ (i : ℕ), i < 3 → (r.x + ((i:ℝ)+↑(i+1))*w/2)^2 + r.y^2 ≤ (d.size+0.256259)^2 := by
      intro i hi
      apply (hmid i).trans
      rw [hw₀]
      apply pow_le_pow_left₀ (by positivity) _ 2
      interval_cases i <;> norm_num
    have hne (i : ℕ) (hi : i < 3) (h : (r.owner i).size < 2.915) :
        r.owner i ≠ r.owner (i+1) :=
      r.distinct_owners hout hmin hmid' (by norm_num) (by norm_num)
        (by rw [hw₀]; norm_num) i hi (hclass i h)
    have hsmall3 : (r.owner 3).size < 2.915 := by
      by_contra! h
      refine r.spacing ((show GapTest 460 1.414214 2.915 0.89 0.067782 0.21639 0.297215 0.340673 0.581679 1.282353 1.762558 3.000115 3 from by constructor <;> norm_num).shrink_pitch hw hw₂)
        (by norm_num) hR hy hout hmin h (hsite' 0 (by norm_num)) ?_ (hsite' 3 (by norm_num)) ?_
      · intro k hk
        apply hsite'
        interval_cases k <;> norm_num
      · intro k hk
        apply hne k (by omega)
        interval_cases k
        · exact hsmall0
        · exact hsmall1
        · exact hsmall2
    refine r.spacing ((show GapTest 460 1.414214 0.89 0.89 0.067782 0.297215 0.297215 0.340673 0.663857 0.663857 1.750493 1.750493 3 from by constructor <;> norm_num).shrink_pitch hw hw₂)
      (by norm_num) hR hy hout hmin (hmin _) (hsite' 0 (by norm_num)) ?_ (hsite' 3 (by norm_num)) ?_
    · intro k hk
      apply hsite'
      interval_cases k <;> norm_num
    · intro k hk
      apply hne k hk
      interval_cases k
      · exact hsmall0
      · exact hsmall1
      · exact hsmall2
  · intro d r hR hy hy' hx hx' hmin hcap hclass
    apply r.upper (by norm_num) hR hw hy hy' hx hx' hmin hcap hclass
      ((show Test 460 2.915 0.89 0.24689 0.24689 1.414214 1.174059 0.615232 1.003164 1.000967 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂) (z := 0.212651) (z₁ := 0.225694)
      (by rw [hw₀]; norm_num) (by norm_num) (by rw [hw₀]; norm_num) (by norm_num)
      (by norm_num) (by rw [hw₀]; norm_num) (k := 1) (by decide)
      ((show GapTest 460 1.414214 0.89 0.89 0.231673 0.231673 0.231673 0.598921 0.598921 0.598921 1.760566 1.760566 5 from by constructor <;> norm_num).shrink_pitch hw hw₂) (by rw [hw₀]; norm_num)
      (by rw [hw₀]; norm_num) (by norm_num) (by norm_num) (by rw [hw₀]; norm_num)






end StraightRows

namespace Candidate
variable {A : Arrangement} (C : Candidate A)

private theorem straight_middle (hR : 215 ≤ A.radius C.largest) : 2.915 ≤ A.radius C.middle := by
  nlinarith [C.middle_lower hR, A.radius_pos C.middle]

/-- The horizontal rows above radius 460 exclude all small radii at least one. -/
theorem straight_small_460 (hR : 460 ≤ A.radius C.largest) :
    A.radius C.smallest < 1 := by
  by_contra! hb
  have hs := C.small.le
  have ha := C.straight_middle (by linarith)
  rcases le_total (A.radius C.smallest) 1.1 with h | hb
  · exact StraightRows.case_460_1000 C hR hb h ha
  rcases le_total (A.radius C.smallest) 1.25 with h | hb
  · exact StraightRows.case_460_1100 C hR hb h ha
  exact StraightRows.case_460_1250 C hR hb hs ha

/-- The last row of the certificate. -/
theorem straight_small_75 (hR : 75 ≤ A.radius C.largest) (ha : 2.915 ≤ A.radius C.middle) :
    A.radius C.smallest < 1.578 := by
  by_contra! hb
  have hs := C.small.le
  exact StraightRows.case_75_1578 C hR hb hs ha

/-- The horizontal obstruction starting at 95. -/
theorem straight_small_95 (hR : 95 ≤ A.radius C.largest) (ha : 2.915 ≤ A.radius C.middle) :
    A.radius C.smallest < 1.408 := by
  by_contra! hb
  have hs := (C.straight_small_75 (by linarith) ha).le
  rcases le_total (A.radius C.smallest) 1.48 with h | hb
  · exact StraightRows.case_95_1408 C hR hb h ha
  exact StraightRows.case_95_1480 C hR hb hs ha

/-- The horizontal obstruction starting at 135. -/
theorem straight_small_135 (hR : 135 ≤ A.radius C.largest) (ha : 2.915 ≤ A.radius C.middle) :
    A.radius C.smallest < 1.25 := by
  by_contra! hb
  have hs := (C.straight_small_95 (by linarith) ha).le
  rcases le_total (A.radius C.smallest) 1.26 with h | hb
  · exact StraightRows.case_135_1250 C hR hb h ha
  rcases le_total (A.radius C.smallest) 1.27 with h | hb
  · exact StraightRows.case_135_1260 C hR hb h ha
  rcases le_total (A.radius C.smallest) 1.28 with h | hb
  · exact StraightRows.case_135_1270 C hR hb h ha
  exact StraightRows.case_135_1280 C hR hb hs ha

/-- For the intermediate range the stronger middle radius bound is used. -/
theorem straight_small_190 (hR : 190 ≤ A.radius C.largest) (ha : 3.535 ≤ A.radius C.middle) :
    A.radius C.smallest < 1.118 := by
  by_contra! hb
  have hs := (C.straight_small_135 (by linarith) (by linarith)).le
  rcases le_total (A.radius C.smallest) 1.13 with h | hb
  · exact StraightRows.case_190_1118 C hR hb h ha
  rcases le_total (A.radius C.smallest) 1.158 with h | hb
  · exact StraightRows.case_190_1130 C hR hb h ha
  rcases le_total (A.radius C.smallest) 1.2 with h | hb
  · exact StraightRows.case_190_1158 C hR hb h ha
  exact StraightRows.case_190_1200 C hR hb hs ha

/-- The preliminary middle radius cap suffices for the rows at 235. -/
theorem straight_small_235 (hR : 235 ≤ A.radius C.largest) (hc : A.radius C.middle ≤ 20) :
    A.radius C.smallest < 1 := by
  by_contra! hb
  have ha := C.straight_middle (by linarith)
  have hs := (C.straight_small_135 (by linarith) ha).le
  rcases le_total (A.radius C.smallest) 1.02 with h | hb
  · exact StraightRows.case_235_1000 C hR hb h ha hc
  rcases le_total (A.radius C.smallest) 1.025 with h | hb
  · exact StraightRows.case_235_1020 C hR hb h ha hc
  rcases le_total (A.radius C.smallest) 1.03 with h | hb
  · exact StraightRows.case_235_1025 C hR hb h ha hc
  rcases le_total (A.radius C.smallest) 1.035 with h | hb
  · exact StraightRows.case_235_1030 C hR hb h ha hc
  rcases le_total (A.radius C.smallest) 1.04 with h | hb
  · exact StraightRows.case_235_1035 C hR hb h ha hc
  rcases le_total (A.radius C.smallest) 1.045 with h | hb
  · exact StraightRows.case_235_1040 C hR hb h ha hc
  rcases le_total (A.radius C.smallest) 1.05 with h | hb
  · exact StraightRows.case_235_1045 C hR hb h ha hc
  rcases le_total (A.radius C.smallest) 1.06 with h | hb
  · exact StraightRows.case_235_1050 C hR hb h ha hc
  rcases le_total (A.radius C.smallest) 1.08 with h | hb
  · exact StraightRows.case_235_1060 C hR hb h ha hc
  rcases le_total (A.radius C.smallest) 1.118 with h | hb
  · exact StraightRows.case_235_1080 C hR hb h ha hc
  rcases le_total (A.radius C.smallest) 1.178 with h | hb
  · exact StraightRows.case_235_1118 C hR hb h ha
  exact StraightRows.case_235_1178 C hR hb hs ha


/-- The horizontal and diagonal singleton rows finish the large-radius
obstruction with the preliminary cap on the middle radius. -/
theorem straight_small_of_large (hR : 460 ≤ A.radius C.largest)
    (hc : A.radius C.middle ≤ 25) : A.radius C.smallest < 0.707 := by
  by_contra! hb
  have hs := (C.straight_small_460 hR).le
  have ha := C.straight_middle (by linarith)
  rcases le_total (A.radius C.smallest) 0.865 with h | hb
  · exact StraightRows.singleton_707 C hR hc ha hb h
  rcases le_total (A.radius C.smallest) 0.89 with h | hb
  · exact StraightRows.singleton_865 C hR hc ha hb h
  exact StraightRows.singleton_890 C hR hc ha hb hs

end Candidate
end GlobalOptimality

