module

public import GlobalOptimality.ArcBands
public import GlobalOptimality.ArcTicks
public import GlobalOptimality.ArctanEnclosures

@[expose] public section

namespace GlobalOptimality.MovingArc

open Real Set

noncomputable section

/-- Squared distance between polar points whose rays differ by θ. -/
def polarSq (a b θ : ℝ) : ℝ := (a-b)^2 + 2*a*b*(1-cos θ)

def deviation (u : ℝ) : ℝ := √(u*(6.03-u))

theorem deviation_mono {u v : ℝ} (huv : u ≤ v) (hv : v ≤ 0.97) :
    deviation u ≤ deviation v := by
  apply Real.sqrt_le_sqrt
  nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ 6.03-u-v by linarith)]

/-- The angular displacement of a middle owner is measured in units
of arc length on the large circle. -/
theorem middle_deviation {R r u c θ : ℝ}
    (hR : 75 ≤ R) (hr : 2.915 ≤ r) (hr' : r ≤ 3.015)
    (hu : 0 ≤ u) (hu' : u ≤ 0.97) (hc : R+r ≤ c)
    (hθ : |θ| ≤ π) (hd : polarSq c (R+u) θ ≤ r^2) :
    R*|θ| ≤ deviation u := by
  let z := |θ|/2
  have hz : 0 ≤ z := by unfold z; positivity
  have hr0 : 0 < R := by linarith
  have hc0 : 0 < c := by linarith
  have hru : 0 < R+u := by linarith
  have hcos : cos θ = 1 - 2*sin z^2 := by
    rw [← cos_abs, show |θ| = 2*z by unfold z; ring, cos_two_mul]
    linarith [sin_sq_add_cos_sq z]
  unfold polarSq at hd
  rw [hcos] at hd
  have hd' : 4*c*(R+u)*sin z^2 ≤ u*(2*r-u) := by
    nlinarith [pow_le_pow_left₀ (show 0 ≤ r-u by linarith)
      (show r-u ≤ c-(R+u) by linarith) 2]
  have hcc : R^2 ≤ c*(R+u)*cos z^2 := by
    have hprod : R*(R+r) ≤ c*(R+u) := by
      nlinarith [mul_nonneg hc0.le hu, mul_le_mul_of_nonneg_left hc hr0.le]
    nlinarith [sin_sq_add_cos_sq z, mul_le_mul_of_nonneg_left
      (sin_sq_add_cos_sq z).le (show 0 ≤ c*(R+u) by positivity)]
  have hz' : z < π/2 := by
    have hle : z ≤ π/2 := by unfold z; linarith
    refine lt_of_le_of_ne hle ?_
    intro he
    rw [he, cos_pi_div_two] at hcc
    nlinarith
  have hcosz := cos_pos_of_mem_Ioo (show z ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos], hz'⟩)
  have ht := le_tan hz hz'
  rw [tan_eq_sin_div_cos, le_div_iff₀ hcosz] at ht
  have hs := pow_le_pow_left₀ (mul_nonneg hz hcosz.le) ht 2
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ c*(R+u) by positivity)
  have hmul' := mul_le_mul_of_nonneg_right hcc (sq_nonneg z)
  unfold deviation
  rw [Real.le_sqrt (by positivity) (mul_nonneg hu (by linarith))]
  have he : |θ| = 2*z := by unfold z; ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hr' hu]

/-- The rounded indices represent coordinates in units of 1/20,
with the origin at index 350. -/
def tickCoord (j : ℕ) : ℝ := ((j:ℝ)-350)/20

theorem round_tick {x : ℝ} (hx : |x| < 16) :
    ∃ j < 700, |tickCoord j - x| ≤ 0.025 := by
  let y := 20*x + 350 + 0.5
  have h := abs_lt.mp hx
  have hy : 0 ≤ y := by unfold y; linarith
  have h0 := Nat.floor_le hy
  have h1 := Nat.lt_floor_add_one y
  refine ⟨⌊y⌋₊, ?_, ?_⟩
  · rw [Nat.floor_lt hy]
    unfold y
    norm_num
    linarith
  · unfold tickCoord
    apply abs_le.mpr
    unfold y at h0 h1 ⊢
    constructor <;> linarith

/-- The cosine rule and the spacing in the table guarantee the gap
even when both endpoints are rounded toward one another. -/
theorem Band.separated_ticks (b : Band) {R r c d α β t₀ : ℝ} {i j : ℕ}
    (hR : (b.A:ℝ) ≤ R) (hr : 2.915 ≤ r) (hr' : r ≤ 3.015)
    (hc : R+r ≤ c) (hc' : c ≤ R+r+0.97) (hd : R+r ≤ d) (hd' : d ≤ R+r+0.97)
    (hsep : (2*r)^2 ≤ polarSq c d (α-β))
    (hi : |tickCoord i - (R*α+t₀)| ≤ 0.025)
    (hj : |tickCoord j - (R*β+t₀)| ≤ 0.025) :
    i+b.gap ≤ j ∨ j+b.gap ≤ i := by
  have hA := b.lower_radius
  have hR0 : 0 < R := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have hc'': c*d ≤ (R+4)^2 := by
    nlinarith [mul_le_mul (show c ≤ R+4 by linarith) (show d ≤ R+4 by linarith) hd0.le
      (show 0 ≤ R+4 by linarith)]
  have hcos : 2*(1-cos (α-β)) ≤ (α-β)^2 := by
    have h := sin_sq_le_sq (x := (α-β)/2)
    rw [sin_sq_eq_half_sub, show 2*((α-β)/2) = α-β by ring] at h
    linarith
  have hdiff : (c-d)^2 ≤ 0.97^2 := by
    rw [← sq_abs, sq_le_sq₀ (abs_nonneg _) (by norm_num)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlow : 4*2.915^2-0.97^2 ≤ (R+4)^2*(α-β)^2 := by
    unfold polarSq at hsep
    nlinarith [mul_le_mul_of_nonneg_left hcos (mul_nonneg hc0.le hd0.le),
      mul_le_mul_of_nonneg_right hc'' (sq_nonneg (α-β))]
  have hratio : (b.A:ℝ)/(b.A+4) ≤ R/(R+4) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hp := b.spacing_sq.trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) hratio 2) hlow (by norm_num) (sq_nonneg _))
  have hgap : ((b.gap:ℝ)+1)/20 ≤ R*|α-β| := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, sq_abs]
    field_simp at hp
    linarith
  have ht : (b.gap:ℝ)/20 ≤ |tickCoord i-tickCoord j| := by
    have hn := abs_sub_le (R*α+t₀) (tickCoord i) (R*β+t₀)
    have hn' := abs_sub_le (tickCoord i) (tickCoord j) (R*β+t₀)
    rw [abs_sub_comm (R*α+t₀) (tickCoord i), show R*α+t₀-(R*β+t₀) = R*(α-β) by ring,
      abs_mul, abs_of_pos hR0] at hn
    linarith
  unfold tickCoord at ht
  rcases le_total (j:ℝ) i with h|h
  · rw [abs_of_nonneg (by linarith)] at ht
    right
    exact_mod_cast (show (j:ℝ)+b.gap ≤ i by linarith)
  · rw [abs_of_nonpos (by linarith)] at ht
    left
    exact_mod_cast (show (i:ℝ)+b.gap ≤ j by linarith)


/-- Radial height and central angle in local tangent coordinates. -/
theorem tangent_projection {R z a : ℝ} (hR : 75 ≤ R) (hz : 0 < z) :
    let u := √((R+z)^2+a^2)-R
    0 < u ∧ u ≤ z+a^2/(2*R) ∧ |R * arctan (a/(R+z))| ≤ |a| := by
  have hR0 : 0 < R := by linarith
  have hRz : 0 < R+z := by positivity
  have h1 : R+z ≤ √((R+z)^2+a^2) := by
    rw [Real.le_sqrt hRz.le (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h2 : √((R+z)^2+a^2) ≤ R+z+a^2/(2*R) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h3 : a^2 = 2*R*(a^2/(2*R)) := by field_simp
    nlinarith [mul_nonneg hz.le (show 0 ≤ a^2/(2*R) by positivity),
      sq_nonneg (a^2/(2*R))]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_mul, abs_of_pos hR0]
  have hat : |arctan (a/(R+z))| ≤ |a|/(R+z) := by
    rw [show |a|/(R+z) = |a/(R+z)| by rw [abs_div, abs_of_pos hRz]]
    rcases le_total 0 (a/(R+z)) with h|h
    · rw [abs_of_nonneg h, abs_of_nonneg (arctan_nonneg.mpr h)]
      exact arctan_le_self h
    · rw [abs_of_nonpos h, abs_of_nonpos (show arctan (a/(R+z)) ≤ 0 by simpa using arctan_mono h), ← arctan_neg]
      exact arctan_le_self (neg_nonneg.mpr h)
  apply (mul_le_mul_of_nonneg_left hat hR0.le).trans
  rw [← mul_div_assoc, div_le_iff₀ hRz]
  nlinarith [mul_nonneg (abs_nonneg a) hz.le]

theorem tangent_error {R z a : ℝ} (hR : 75 ≤ R) (hz : 0 < z) :
    |R*arctan (a/(R+z))-a| ≤ |a| * z/R + |a|^3/(3*R^2) := by
  have hR0 : 0 < R := by linarith
  have hRz : 0 < R+z := by positivity
  have hp (x : ℝ) (hx : 0 ≤ x) :
      |R*arctan (x/(R+z))-x| ≤ x*z/R+x^3/(3*R^2) := by
    have hi := arctan_lower_cubic (show 0 ≤ x/(R+z) by positivity)
    have h0 : R*arctan (x/(R+z)) ≤ x := by
      apply (mul_le_mul_of_nonneg_left (arctan_le_self (by positivity)) hR0.le).trans
      rw [← mul_div_assoc, div_le_iff₀ hRz]
      nlinarith [mul_nonneg hx hz.le]
    rw [abs_of_nonpos (sub_nonpos.mpr h0)]
    have h1 : x - R*(x/(R+z)) = x*z/(R+z) := by field_simp; ring
    have h2 : x*z/(R+z) ≤ x*z/R :=
      div_le_div_of_nonneg_left (by positivity) hR0 (by linarith)
    have h3 : R*((x/(R+z))^3/3) ≤ x^3/(3*R^2) := by
      have h4 := pow_le_pow_left₀ (show 0 ≤ x/(R+z) by positivity)
        (div_le_div_of_nonneg_left hx hR0 (show R ≤ R+z by linarith)) 3
      apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 (by norm_num : (0:ℝ) ≤ 3))
        hR0.le).trans
      exact le_of_eq (by field_simp)
    linarith [mul_le_mul_of_nonneg_left hi hR0.le]
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]
    exact hp a ha
  · rw [abs_of_nonpos ha]
    simpa [neg_div, arctan_neg, mul_neg, neg_sub, neg_add_eq_sub, abs_sub_comm] using hp (-a) (neg_nonneg.mpr ha)

/-- The tangent-coordinate test gives an exterior site of height at most
the rounded bound. It also controls the displacement of the central arc. -/
theorem Band.site_bounds (b : Band) {R z t t₀ : ℝ}
    (hR : (b.A:ℝ) ≤ R) (hz : 0 < z) (ht₀ : |t₀| ≤ 0.708)
    (ht : |t|+0.708 < b.ell) (hu : z+(|t|+0.708)^2/(2*b.A) ≤ 0.97) :
    let a := t-t₀
    let u := √((R+z)^2+a^2)-R
    let α := arctan (a/(R+z))
    0 < u ∧ u ≤ z+(|t|+0.708)^2/(2*b.A) ∧ |R*α| < b.ell ∧
      |R*α-a| ≤ b.slack-0.025 := by
  have hA : 0 < (b.A:ℝ) := by linarith [b.lower_radius]
  have hR0 : 0 < R := hA.trans_le hR
  have ha : 75 ≤ R := b.lower_radius.trans hR
  have hd : |t-t₀| ≤ |t|+0.708 := (abs_sub _ _).trans (by linarith)
  have ht' := (hd.trans_lt ht).le
  have hz' : z ≤ 0.97 := by
    have h : 0 ≤ (|t|+0.708)^2/(2*b.A) := by positivity
    linarith
  obtain ⟨h1,h2,h3⟩ := tangent_projection ha hz (a := t-t₀)
  refine ⟨h1, h2.trans (add_le_add_right ?_ _), h3.trans_lt (hd.trans_lt ht), ?_⟩
  · rw [← sq_abs]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hd 2)
      (by positivity) (by gcongr)
  · apply (tangent_error ha hz).trans
    have h4 : |t-t₀| * z/R ≤ b.ell*0.97/(b.A:ℝ) :=
      div_le_div₀ (by positivity) (mul_le_mul ht' hz' hz.le b.ell_pos.le) hA hR
    have h5 : |t-t₀|^3/(3*R^2) ≤ (b.ell:ℝ)^3/(3*(b.A:ℝ)^2) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) ht' 3) (by positivity) (by gcongr)
    linarith [b.slack_bound]

/-- The rounded centre appears in the test interval at the site. -/
theorem Band.tick_interval (b : Band) {R α β t t₀ u U : ℝ} {j : ℕ}
    (hu : u ≤ U) (hU : U ≤ 0.97)
    (hdev : |R*β-R*α| ≤ deviation u)
    (herr : |R*α-(t-t₀)| ≤ b.slack-0.025)
    (hround : |tickCoord j - (R*β+t₀)| ≤ 0.025) :
    t-deviation U-b.slack ≤ tickCoord j ∧ tickCoord j ≤ t+deviation U+b.slack := by
  have H := hdev.trans (deviation_mono hu hU)
  rw [abs_le] at H herr hround
  constructor <;> linarith

/-- Every centre capable of reaching such a site has a tick in range. -/
theorem Band.tick_exists (b : Band) {R α β t₀ u : ℝ}
    (ht₀ : |t₀| ≤ 0.708) (hu : u ≤ 0.97)
    (ha : |R*α| < b.ell) (hdev : |R*β-R*α| ≤ deviation u) :
    ∃ j < 700, |tickCoord j - (R*β+t₀)| ≤ 0.025 := by
  apply round_tick
  have h1 := hdev.trans (deviation_mono hu le_rfl)
  have h2 := b.span
  unfold deviation at h1
  rw [abs_lt]
  rw [abs_le] at ht₀ h1
  rw [abs_lt] at ha
  constructor <;> linarith

end
end GlobalOptimality.MovingArc
