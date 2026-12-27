import GlobalOptimality.OwnerCap
import GlobalOptimality.OuterRow

/-! # Six lattice sites near a large disc

The two horizontal rows in Section 5 of the paper give a radius restriction for
any admissible arrangement. For the chord row we bound squared distances
between radial projections. The outward displacement of each shrunken owner
reduces its possible angular deviation, which pays for the corresponding loss
in the projected separation of the owners.
-/

namespace GlobalOptimality

namespace SixSites

/-- A linear upper bound for the projected deviation of a radius-a owner.
Here u is the centre's excess above the tangency distance R + a. -/
private theorem deviation {R a e E k u : ℝ} {x c : ℂ}
    (hR : 0 < R) (he : 0 ≤ e) (hea : e ≤ a)
    (hk : 0 ≤ k) (hke : k * e ≤ E)
    (hE₂ : e * (2 * a - e) ≤ E ^ 2) (hkE : k * E ≤ a - e)
    (hu : 0 ≤ u) (hue : u ≤ e)
    (hx : R ≤ ‖x‖) (hxe : ‖x‖ ≤ R + e)
    (hc : ‖c‖ = R + a + u) (hcov : dist x c ≤ a) :
    dist (radialProjection R x) (radialProjection R c) ≤ E - k * u := by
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
  have hD : 0 ≤ D := dist_nonneg
  have hbound : D ^ 2 ≤ a ^ 2 - (a + u - e) ^ 2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
    have hmul := mul_le_mul_of_nonneg_right hscale (sq_nonneg D)
    have hsub : dist x c ^ 2 - (‖x‖ - ‖c‖) ^ 2 ≤ a ^ 2 - (a + u - e) ^ 2 := by
      nlinarith only [hds, hcs]
    change (‖x‖ * ‖c‖) * D ^ 2 = _ at hid
    linarith only [hid, hmul, mul_le_mul_of_nonneg_left hsub (sq_nonneg R)]
  have hpos : 0 ≤ E - k * u := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left hue hk).trans hke)
  have hsq : D ^ 2 ≤ (E - k * u) ^ 2 := by
    nlinarith only [hbound, hE₂, mul_le_mul_of_nonneg_right hkE hu,
      sq_nonneg u, sq_nonneg (k * u)]
  exact le_of_sq_le_sq hsq hpos

/-- Upper bound on the change in the radial scaling factor. -/
private theorem scale_bound {R a b u v : ℝ} (hR : 75 ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha' : a + u ≤ 6) (hb' : b + v ≤ 6) :
    (R + a + u) * (R + b + v) ≤
      R ^ 2 * ((1 + a / 75) * (1 + b / 75) + (u + v) / 60) := by
  have hR' : 0 < R := by linarith
  have h₁ : R + a ≤ R * (1 + a / 75) := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) ha]
  have h₂ : R + b ≤ R * (1 + b / 75) := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) hb]
  have hbase := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have h₃ : R + b + v ≤ R ^ 2 / 60 := by nlinarith
  have h₄ : R + a ≤ R ^ 2 / 60 := by nlinarith
  nlinarith only [hbase, mul_le_mul_of_nonneg_left h₃ hu, mul_le_mul_of_nonneg_left h₄ hv]

private theorem pay_displacements {a b e f k l W B D u v z : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hB : 1 ≤ B)
    (hD : D ^ 2 ≤ 30) (hDW : D ^ 2 ≤ W ^ 2)
    (hdiff : D ^ 2 ≤ W ^ 2 - (W + 1) * (k * u + l * v))
    (hrad : z ≤ (a - b) ^ 2 + (2 * (a - b) + e) * u + f * v)
    (hleft : 2 * (a - b) + e + 1 / 2 ≤ (W + 1) * k)
    (hright : f + 1 / 2 ≤ (W + 1) * l)
    (hcut : B * W ^ 2 < 4 * a * b) :
    (B + (u + v) / 60) * D ^ 2 + z < (a + b) ^ 2 := by
  have h₁ := mul_le_mul_of_nonneg_left hD (add_nonneg hu hv)
  have h₂ := mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hDW)
  have h₃ := mul_le_mul_of_nonneg_right hleft hu
  have h₄ := mul_le_mul_of_nonneg_right hright hv
  linarith only [h₁, h₂, h₃, h₄, hrad, hdiff, hcut]

/-- A rational test for a change of owner. The heights e,f are upper
bounds, and a,b lower bounds on the respective radii. -/
private theorem switch {R a b e f E F k l : ℝ} {x y c d : ℂ}
    (hR : 75 ≤ R) (hab : b ≤ a)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hea : e ≤ a) (hfb : f ≤ b)
    (ha' : a + e ≤ 6) (hb' : b + f ≤ 6)
    (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hke : k * e ≤ E) (hlf : l * f ≤ F)
    (hE₂ : e * (2 * a - e) ≤ E ^ 2) (hF₂ : f * (2 * b - f) ≤ F ^ 2)
    (hkE : k * E ≤ a - e) (hlF : l * F ≤ b - f)
    (hW : (1 + E + F) ^ 2 ≤ 30)
    (hleft : 2 * (a - b) + e + 1 / 2 ≤ (2 + E + F) * k)
    (hright : f + 1 / 2 ≤ (2 + E + F) * l)
    (hcut : (1 + a / 75) * (1 + b / 75) * (1 + E + F) ^ 2 < 4 * a * b)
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
  have hxc' := deviation hR' he hea hk hke hE₂ hkE hu hue hx hxe hcu hxc
  have hyd' := deviation hR' hf hfb hl hlf hF₂ hlF hv hvf hy hyf hdv hyd
  have hxy' := radial_projection_dist_le hR' hR'.le hx hy
  rw [div_self hR'.ne', one_mul] at hxy'
  let D := dist (radialProjection R c) (radialProjection R d)
  let W := 1 + E + F
  let B := (1 + a / 75) * (1 + b / 75)
  let T := W - (k * u + l * v)
  have hD : 0 ≤ D := dist_nonneg
  have hD' : D ≤ T := by
    dsimp [D, T, W]
    rw [dist_comm] at hxc'
    linarith only [hxc', hyd', hxy, hxy',
      dist_triangle (radialProjection R c) (radialProjection R x) (radialProjection R d),
      dist_triangle (radialProjection R x) (radialProjection R y) (radialProjection R d)]
  have hT : 1 ≤ T := by
    dsimp [T, W]
    linarith [mul_le_mul_of_nonneg_left hue hk, mul_le_mul_of_nonneg_left hvf hl]
  have hT' : T ≤ W := sub_le_self _ (by positivity)
  have hW₂ : W ^ 2 ≤ 30 := hW
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [mul_nonneg ha hb]
  have hD₂ : D ^ 2 ≤ 30 :=
    (pow_le_pow_left₀ hD (hD'.trans hT') 2).trans hW₂
  have hdiff : D ^ 2 ≤ W ^ 2 - (W + 1) * (k * u + l * v) := by
    have h₁ := pow_le_pow_left₀ hD hD' 2
    have h₂ := mul_nonneg (sub_nonneg.mpr hT') (sub_nonneg.mpr hT)
    have h₃ : W - T = k * u + l * v := by dsimp [T]; ring
    nlinarith only [h₁, h₂, h₃, congrArg (fun z : ℝ => z * (W + 1)) h₃]
  have hscale := scale_bound hR ha hb hu hv (by linarith) (by linarith)
  have hrad : (‖c‖ - ‖d‖) ^ 2 ≤
      (a - b) ^ 2 + (2 * (a - b) + e) * u + f * v := by
    rw [hcu, hdv]
    nlinarith only [mul_nonneg hu (sub_nonneg.mpr hue), mul_nonneg hv (sub_nonneg.mpr hvf),
      mul_nonneg (sub_nonneg.mpr hab) hv, mul_nonneg hu hv]
  have hpay := pay_displacements hu hv hB hD₂
    (pow_le_pow_left₀ hD (hD'.trans hT') 2) hdiff hrad
    (by dsimp [W]; linarith only [hleft]) (by dsimp [W]; linarith only [hright]) hcut
  have hid := radial_projection_pair_identity R c d (by linarith) (by linarith)
  change (‖c‖ * ‖d‖) * D ^ 2 = _ at hid
  rw [← hcu, ← hdv] at hscale
  change ‖c‖ * ‖d‖ ≤ R ^ 2 * (B + (u + v) / 60) at hscale
  have hmul := mul_le_mul_of_nonneg_right hscale (sq_nonneg D)
  have hsq := pow_le_pow_left₀ (add_nonneg ha hb) hsep 2
  have hbad : dist c d ^ 2 ≤ (B + (u + v) / 60) * D ^ 2 + (‖c‖ - ‖d‖) ^ 2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR')
    linarith only [hid, hmul]
  exact (hpay.trans_le hsq).not_ge hbad

/-- The upper bounds on the heights of a site and of a run midpoint. -/
private noncomputable def heightBound (j : ℝ) : ℝ := 0.1266 * j + j ^ 2 / 150

private theorem chord_height {r t j : ℝ} (hr : 75 ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 0.601)
    (hj : 0 ≤ j) :
    dist (point (Real.sqrt (2 * r * t - t ^ 2) + j) (r - t)) 0 - r ≤ heightBound j := by
  have hr' : 0 < r := by linarith
  have h := inner_row_height hr' ht (by linarith : t ≤ r) hj
  have hroot : Real.sqrt (2 * t / r) ≤ 0.1266 := by
    apply sqrt_le_of_upper_square (by norm_num)
    rw [div_le_iff₀ hr']
    linarith
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg j)
    (by norm_num : (0:ℝ) < 150) (by linarith : (150:ℝ) ≤ 2 * r)
  unfold heightBound
  linarith [mul_le_mul_of_nonneg_left hroot hj]

/-- Choose consecutive lattice sites strictly beyond the right end of the
chord, including the case in which the chord has length zero. -/
private theorem chord_sites (c : ℂ) (r : ℝ) (hr : 75 ≤ r)
    (ht' : c.im + r - (⌊c.im + r⌋ : ℤ) ≤ 0.601) :
    ∃ X Y : ℤ,
      let z (i : ℕ) := grid (X + (i : ℤ)) Y - c
      (∀ i, r < ‖z i‖ ∧ ‖z i‖ - r ≤ heightBound (i + 1)) ∧
      (∀ i, dist (z i) (z (i+1)) = 1) ∧
      (∀ i, dist (z 0) (z i) = i) ∧
      (∀ i, dist (point (((z 0).re + (z i).re) / 2) (((z 0).im + (z i).im) / 2)) 0
        ≤ r + heightBound (1 + (i : ℝ) / 2)) := by
  let Y := ⌊c.im + r⌋
  let t := c.im + r - (Y : ℝ)
  let w := Real.sqrt (2 * r * t - t ^ 2)
  let X := ⌊c.re + w⌋ + 1
  let u := (X : ℝ) - c.re - w
  let z (i : ℕ) := grid (X + (i : ℤ)) Y - c
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
  have ht₀ : t ≤ 0.601 := ht'
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hw₂ : w ^ 2 = 2 * r * t - t ^ 2 :=
    Real.sq_sqrt (by nlinarith [mul_nonneg ht (show 0 ≤ r - t by linarith)])
  have hu : 0 < u := by
    dsimp [u, X]
    push_cast
    linarith [Int.lt_floor_add_one (c.re + w)]
  have hu' : u ≤ 1 := by
    dsimp [u, X]
    push_cast
    linarith [Int.floor_le (c.re + w)]
  have hz (i : ℕ) : z i = point (w + (u + i)) (r - t) := by
    apply Complex.ext
    · simp [z, grid, point, u]
      ring
    · change (Y : ℝ) - c.im = r - t
      dsimp [t]
      ring
  have hdist (i j : ℕ) : dist (z i) (z j) ^ 2 = ((i : ℝ) - j) ^ 2 := by
    rw [hz, hz, dist_point_sq]
    ring
  have hmono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : heightBound a ≤ heightBound b := by
    unfold heightBound
    nlinarith [pow_le_pow_left₀ ha hab 2]
  refine ⟨X, Y, ?_, ?_, ?_, ?_⟩
  · intro i
    change r < ‖z i‖ ∧ ‖z i‖ - r ≤ _
    rw [hz]
    have hi : 0 < u + (i : ℝ) := by positivity
    constructor
    · have hs := dist_sq_coordinates (point (w + (u + i)) (r - t)) 0
      rw [dist_zero_right] at hs
      change _ = (w + (u + i) - 0) ^ 2 + (r - t - 0) ^ 2 at hs
      by_contra! h
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, mul_nonneg hw hi.le, sq_pos_of_pos hi]
    · rw [← dist_zero_right]
      exact (chord_height hr ht ht₀ hi.le).trans (hmono hi.le (by linarith))
  · intro i
    change dist (z i) (z (i+1)) = 1
    have hs := hdist i (i+1)
    push_cast at hs
    nlinarith [dist_nonneg (x := z i) (y := z (i+1))]
  · intro i
    change dist (z 0) (z i) = i
    have hs := hdist 0 i
    norm_num at hs
    nlinarith [dist_nonneg (x := z 0) (y := z i), Nat.cast_nonneg (α := ℝ) i]
  · intro i
    change dist (point (((z 0).re + (z i).re) / 2) (((z 0).im + (z i).im) / 2)) 0 ≤ _
    rw [hz, hz]
    have hmid : point (((point (w + (u + (0 : ℕ))) (r - t)).re +
          (point (w + (u + i)) (r - t)).re) / 2)
        (((point (w + (u + (0 : ℕ))) (r - t)).im + (point (w + (u + i)) (r - t)).im) / 2) =
        point (w + (u + i / 2)) (r - t) := by
      apply Complex.ext <;> simp [point]; ring
    rw [hmid]
    have hi : 0 ≤ u + (i : ℝ) / 2 := by positivity
    linarith [chord_height hr ht ht₀ hi, hmono hi (by linarith : u + (i : ℝ) / 2 ≤ 1 + i / 2)]

/-- Data available from the first six sites of a chord row. -/
private structure Row (A : Arrangement) (d : DiscAddress A) where
  site : ℕ → ℂ
  owner : ℕ → DiscAddress A
  large : 75 ≤ d.size
  minimum : ∀ i, 1.7 ≤ (owner i).size
  exterior : ∀ i, d.size < ‖site i‖
  height : ∀ i, ‖site i‖ - d.size ≤ heightBound (i + 1)
  adjacent : ∀ i, dist (site i) (site (i+1)) = 1
  span : ∀ i, dist (site 0) (site i) = i
  midpoint : ∀ i, dist (point (((site 0).re + (site i).re) / 2)
    (((site 0).im + (site i).im) / 2)) 0 ≤ d.size + heightBound (1 + (i : ℝ) / 2)
  covers : ∀ i, dist (site i) ((owner i).position - d.position) ≤ (owner i).size
  distinct : ∀ i, owner i ≠ d

variable {A : Arrangement} {d : DiscAddress A}

private theorem Row.shrink (row : Row A d) (i : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hsize : a ≤ (row.owner i).size) :
    ∃ c : ℂ, dist c ((row.owner i).position - d.position) ≤ (row.owner i).size - a ∧
      dist (row.site i) c ≤ a ∧ d.size + a ≤ ‖c‖ := by
  obtain ⟨c, hc, hcov⟩ := shrink_toward ((row.owner i).position - d.position)
    (row.site i) ha hsize (le_refl (0:ℝ)) (by simpa using row.covers i)
  refine ⟨c, hc, by simpa using hcov, ?_⟩
  have hsep := DiscAddress.separation (row.distinct i)
  rw [dist_eq_norm] at hsep
  have h := norm_le_insert' ((row.owner i).position - d.position) c
  rw [← dist_eq_norm ((row.owner i).position - d.position) c, dist_comm _ c] at h
  linarith

private theorem Row.extend (row : Row A d) (i : ℕ) {a e f E F k : ℝ}
    (ha : 1.7 ≤ a) (hsize : a ≤ (row.owner i).size)
    (he : heightBound (i + 1) ≤ e) (hf : heightBound ((↑(i+1) : ℝ) + 1) ≤ f)
    (he' : 0 ≤ e) (hf' : 0 ≤ f) (hea : e ≤ a) (hfb : f ≤ 1.7)
    (ha' : a + e ≤ 6) (hb' : 1.7 + f ≤ 6)
    (hk : 0 ≤ k) (hke : k * e ≤ E) (hlf : 0.4 * f ≤ F)
    (hE₂ : e * (2 * a - e) ≤ E ^ 2) (hF₂ : f * (2 * 1.7 - f) ≤ F ^ 2)
    (hkE : k * E ≤ a - e) (hlF : 0.4 * F ≤ 1.7 - f)
    (hW : (1 + E + F) ^ 2 ≤ 30)
    (hleft : 2 * (a - 1.7) + e + 1 / 2 ≤ (2 + E + F) * k)
    (hright : f + 1 / 2 ≤ (2 + E + F) * 0.4)
    (hcut : (1 + a / 75) * (1 + 1.7 / 75) * (1 + E + F) ^ 2 < 4 * a * 1.7) :
    row.owner i = row.owner (i+1) := by
  by_contra hne
  obtain ⟨c, hc, hxc, hcn⟩ := row.shrink i (by linarith) hsize
  obtain ⟨p, hp, hyp, hpn⟩ := row.shrink (i+1) (by norm_num) (row.minimum _)
  have hsep := DiscAddress.separation hne
  have hsep' := shrink_preserves_separation (by rw [dist_sub_right]; exact hsep) hc hp
  exact switch row.large ha he' hf' hea hfb ha' hb' hk (by norm_num)
    hke hlf hE₂ hF₂ hkE hlF hW hleft hright hcut
    (row.exterior i).le (row.exterior (i+1)).le
    (by linarith [row.height i]) (by linarith [row.height (i+1)])
    (row.adjacent i).le hcn hpn hxc hyp hsep'

/-- One owner at both ends of the run gives a lower bound for its radius. -/
private theorem Row.radius_bound (row : Row A d) (i : ℕ) {a : ℝ}
    (howner : row.owner 0 = row.owner i)
    (hm : heightBound (1 + (i : ℝ) / 2) ≤ 1.7)
    (ha : 2 * heightBound (1 + (i : ℝ) / 2) * a ≤
      (i : ℝ) ^ 2 / 4 + heightBound (1 + (i : ℝ) / 2) ^ 2)
    (ht' : 0 < heightBound (1 + (i : ℝ) / 2)) :
    a ≤ (row.owner i).size := by
  let m := heightBound (1 + (i : ℝ) / 2)
  let p := (row.owner i).position - d.position
  let mid := point (((row.site 0).re + (row.site i).re) / 2)
    (((row.site 0).im + (row.site i).im) / 2)
  have hfirst := row.covers 0
  rw [howner] at hfirst
  have h := endpoint_midpoint_sq hfirst (row.covers i)
  rw [row.span i] at h
  change dist mid p ^ 2 + (i : ℝ) ^ 2 / 4 ≤ (row.owner i).size ^ 2 at h
  have hsep := DiscAddress.separation (row.distinct i)
  rw [dist_eq_norm] at hsep
  have hdist : (row.owner i).size - m ≤ dist mid p := by
    have hmid : dist mid 0 ≤ d.size + m := row.midpoint i
    have hnorm : (row.owner i).size + d.size ≤ dist p 0 := by
      rw [dist_zero_right]
      exact hsep
    linarith [dist_triangle p mid 0, dist_comm p mid]
  have hpos : 0 ≤ (row.owner i).size - m := sub_nonneg.mpr (hm.trans (row.minimum i))
  have hsq := pow_le_pow_left₀ hpos hdist 2
  change 2 * m * a ≤ (i : ℝ) ^ 2 / 4 + m ^ 2 at ha
  apply le_of_mul_le_mul_left _ (show 0 < 2 * m by linarith)
  nlinarith only [ha, hsq, h]

private theorem Row.sixth_radius (row : Row A d) : 6.217 ≤ (row.owner 5).size := by
  have h₁ : row.owner 0 = row.owner 1 := by
    apply row.extend 0 (a := 1.7) (e := 0.1333) (f := 0.2799)
      (E := 0.661) (F := 0.935) (k := 1) le_rfl (row.minimum 0) <;> norm_num [heightBound]
  have h₂ : row.owner 0 = row.owner 2 := h₁.trans (by
    apply row.extend 1 (a := 1.7) (e := 0.2799) (f := 0.4398)
      (E := 0.935) (F := 1.142) (k := 1) le_rfl (row.minimum 1) <;> norm_num [heightBound])
  have h₂' : 1.926 ≤ (row.owner 2).size := by
    apply row.radius_bound 2 h₂ <;> norm_num [heightBound]
  have h₃ : row.owner 0 = row.owner 3 := h₂.trans (by
    apply row.extend 2 (a := 1.926) (e := 0.4398) (f := 0.6131)
      (E := 1.2254) (F := 1.3075) (k := 1) (by norm_num) h₂' <;> norm_num [heightBound])
  have h₃' : 3.320 ≤ (row.owner 3).size := by
    apply row.radius_bound 3 h₃ <;> norm_num [heightBound]
  have h₄ : row.owner 0 = row.owner 4 := h₃.trans (by
    apply row.extend 3 (a := 3.320) (e := 0.6131) (f := 0.7997)
      (E := 1.923) (F := 1.443) (k := 1.4) (by norm_num) h₃' <;> norm_num [heightBound])
  have h₄' : 4.767 ≤ (row.owner 4).size := by
    apply row.radius_bound 4 h₄ <;> norm_num [heightBound]
  have h₅ : row.owner 0 = row.owner 5 := h₄.trans (by
    apply row.extend 4 (a := 4.767) (e := 0.7997) (f := 1)
      (E := 2.644) (F := 1.55) (k := 1.4) (by norm_num) h₄' <;> norm_num [heightBound])
  apply row.radius_bound 5 h₅ <;> norm_num [heightBound]

private def upperWitness : OuterRowWitness :=
  ⟨75, 1.7, 6.18, 0.399, 0.459, 0.401, 1.176, 5⟩

private theorem chord_impossible (A : Arrangement) (d : DiscAddress A) (hd : 75 ≤ d.size)
    (hsmall : ∀ i, 1.7 ≤ A.radius i)
    (ht : d.position.im + d.size - (⌊d.position.im + d.size⌋ : ℤ) ≤ 0.601) : False := by
  obtain ⟨X, Y, hsite, hadj, hspan, hmid⟩ := chord_sites d.position d.size hd ht
  choose owner howner using fun i : ℕ => A.covered_by_address (X + (i : ℤ)) Y
  have hne (i : ℕ) : owner i ≠ d := by
    intro he
    have h := howner i
    rw [he, dist_eq_norm] at h
    exact (hsite i).1.not_ge h
  let row : Row A d :=
    { site := fun i => grid (X + (i : ℤ)) Y - d.position
      owner := owner
      large := hd
      minimum := fun i => hsmall (owner i).index
      exterior := fun i => (hsite i).1
      height := fun i => (hsite i).2
      adjacent := hadj
      span := hspan
      midpoint := hmid
      covers := fun i => by rw [dist_sub_right]; exact howner i
      distinct := hne }
  have hlast : 6.217 ≤ (owner 5).size := row.sixth_radius
  have hcap := A.nearby_owner_lt_of_forbidden (R := 75) (t := 6.18) (b := 1.7)
    (by decide +kernel) (by norm_num; exact hd)
    (fun e => by
      have h := hsmall e.index
      norm_num at h ⊢
      exact h)
    (hne 5) _ (by
      have h := (hsite 5).2
      norm_num [heightBound] at h
      linarith) (howner 5)
  norm_num at hcap
  linarith

end SixSites

/-- Every periodic covering with a disc of radius at least 75 has a
disc of radius strictly below 1.7. The periods may be arbitrary real vectors. -/
theorem Arrangement.small_radius (A : Arrangement) (d : DiscAddress A) (hd : 75 ≤ d.size) :
    ∃ i, A.radius i < 1.7 := by
  by_contra! hsmall
  by_cases ht : d.position.im + d.size - (⌊d.position.im + d.size⌋ : ℤ) ≤ 0.601
  · exact SixSites.chord_impossible A d hd hsmall ht
  · apply SixSites.upperWitness.excludes_of_forbidden (by decide +kernel) (by decide +kernel) _ A d
    · norm_num [SixSites.upperWitness]
      exact hd
    · intro e
      norm_num [SixSites.upperWitness]
      have h := hsmall e.index
      norm_num at h
      exact h
    · norm_num [SixSites.upperWitness]
      linarith
    · norm_num [SixSites.upperWitness]

end GlobalOptimality

