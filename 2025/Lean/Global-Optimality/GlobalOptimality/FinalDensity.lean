import GlobalOptimality.FinalDensity.Certificates

/-! # Geometric quantities in the final density estimate

This module converts the raw count and area inequalities to the normalized
quantities used by the endpoint comparison. The count is expressed in sites
per unit area, and K is the number of large discs per unit area.
-/

namespace GlobalOptimality.FinalDensity

theorem triangular_fraction_le : Real.pi / (2 * Real.sqrt 3) ≤ 0.9069 := by
  have hs : (1.7320508075 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt 3)]
  linarith [Real.pi_lt_d20]

/-- Convert packing at the larger radius R + d to a bound for the original
large-disc area fraction. The right hand side H may include an edge credit. -/
theorem packing_bound {K R d U H : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hU : R ≤ U) (hd : 0 ≤ d)
    (h : 2 * Real.sqrt 3 * (R + d) ^ 2 * K ≤ H) :
    Real.pi * R ^ 2 * K ≤ 0.9069 * (U / (U + d)) ^ 2 * H := by
  have hU' := hR.trans_le hU
  have hab : R / (R + d) ≤ U / (U + d) := by
    rw [div_le_div_iff₀ (by positivity : 0 < R + d) (by positivity : 0 < U + d)]
    nlinarith [mul_le_mul_of_nonneg_right hU hd]
  have hratio := pow_le_pow_left₀ (by positivity : 0 ≤ R / (R + d)) hab 2
  have hh : 0 ≤ H := le_trans (by positivity) h
  have hfrac : 0 ≤ Real.pi / (2 * Real.sqrt 3) := by positivity
  calc
    Real.pi * R ^ 2 * K =
        Real.pi / (2 * Real.sqrt 3) * (R / (R + d)) ^ 2 *
        (2 * Real.sqrt 3 * (R + d) ^ 2 * K) := by
      have hne : R + d ≠ 0 := by positivity
      have hs : Real.sqrt 3 ≠ 0 := by positivity
      field_simp
    _ ≤ 0.9069 * (U / (U + d)) ^ 2 * H :=
      mul_le_mul (mul_le_mul triangular_fraction_le hratio (by positivity) (by norm_num))
        h (by positivity) (by positivity)

theorem count_bound {R K P N T : ℝ} {γ : ℕ}
    (hR : 0 < R) (hK : 0 ≤ K)
    (hcap : N ≤ 3.141592 * R ^ 2 + (γ : ℝ) / 1000 * R)
    (hcount : 1 ≤ N * K + 4 * (1 / P - K) + T) :
    1 ≤ 4 / P + (1 + (γ : ℝ) / (1000 * Real.pi * R) - 4 / (Real.pi * R ^ 2)) *
      (Real.pi * R ^ 2 * K) + T := by
  have hN : N ≤ Real.pi * R ^ 2 + (γ : ℝ) / 1000 * R :=
    hcap.trans (add_le_add_left (mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (sq_nonneg R)) _)
  have hmul := mul_le_mul_of_nonneg_right hN hK
  calc
    1 ≤ N * K + 4 * (1 / P - K) + T := hcount
    _ ≤ (Real.pi * R ^ 2 + (γ : ℝ) / 1000 * R)*K + 4 * (1 / P - K) + T := by linarith
    _ = _ := by
      have hπ := Real.pi_pos
      field_simp
      ring

/-- The two unscaled area inequalities and the site count. N is a
translated-disc site cap. T is the middle contribution beyond the allowance
of four sites per disc, after accounting for the loss in short faces. -/
structure RawEstimates (r : Row) (γ g : ℕ) (R P K E T v N : ℝ) : Prop where
  large_density : 0 ≤ K
  edge_credit : 0 ≤ E
  comparison_radius : 0 ≤ v
  comparison_radius_sq : (r.low : ℝ) ≤ 262144 * v ^ 2
  sites : 1 ≤ N * K + 4 * (1 / P - K) + T
  cap : N ≤ 3.141592 * R ^ 2 + (γ : ℝ) / 1000 * R
  equal_packing : 2 * Real.sqrt 3 * (R + (g : ℝ) / 1000) ^ 2 * K ≤ 1
  voronoi : 2 * Real.sqrt 3 * (R + (r.uLower : ℝ) * v) ^ 2 * K ≤ 1 + E
  weighted_area : T / (r.rate : ℝ) + (1 + 2 * (r.cLower : ℝ) * v / R) *
    (Real.pi * R ^ 2 * K) + (r.credit : ℝ) * E ≤ 1

theorem RawEstimates.normalize {r : Row} {U γ g : ℕ} {R P K E T v N : ℝ}
    (he : RawEstimates r γ g R P K E T v N)
    (hcheck : r.check U γ g = true) (hR : 0 < R) (hU : R ≤ U) :
    Estimates r U γ g R P (Real.pi * R ^ 2 * K) E T v := by
  unfold Row.check at hcheck
  obtain ⟨_, _, hv, _⟩ := of_decide_eq_true hcheck
  have hv' : (r.vLower : ℝ) ^ 2 ≤ (r.low : ℝ) / 262144 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hv
    push_cast at h
    exact h
  have hvv : (r.vLower : ℝ) ≤ v := by
    have hs : (r.vLower : ℝ) ^ 2 ≤ v ^ 2 := by linarith [he.comparison_radius_sq]
    nlinarith [he.comparison_radius]
  have hu : 0 ≤ (r.uLower : ℝ) := by unfold Row.uLower; positivity
  have hk := he.large_density
  have h0 := packing_bound hk hR hU (by positivity) he.equal_packing
  have h1 := packing_bound hk hR hU
    (mul_nonneg hu (show 0 ≤ (r.vLower : ℝ) by unfold Row.vLower; positivity))
    (show 2 * Real.sqrt 3 * (R + (r.uLower : ℝ) * r.vLower) ^ 2 * K ≤ 1 + E by
      have hv0 : 0 ≤ (r.vLower : ℝ) := by unfold Row.vLower; positivity
      have hb := add_le_add_right (mul_le_mul_of_nonneg_left hvv hu) R
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2)
          (by positivity : 0 ≤ 2 * Real.sqrt 3)) hk).trans he.voronoi)
  refine ⟨hR, hU, by positivity, he.edge_credit, hvv,
    count_bound hR hk he.cap he.sites, ?_, ?_, he.weighted_area⟩
  · unfold q₀
    push_cast
    simpa using h0
  · unfold q₁
    push_cast
    exact h1

/-- The geometric estimates before normalizing the large-disc density. -/
def RawGeometricEstimates (R q P : ℝ) : Prop :=
  ∀ b ∈ bands, b.Contains R → ∀ r ∈ b.rows, r.Contains q →
    ∃ K E T v N, RawEstimates r b.gamma b.gap R P K E T v N

theorem score_lt_of_raw_estimates {R q P : ℝ}
    (hR : 200 ≤ R) (hR' : R < 345) (hq : 25 / 2 ≤ q) (hq' : q < 196)
    (he : RawGeometricEstimates R q P) : P < 322.23 := by
  obtain ⟨b, hb, hbound, hcheck⟩ := bands_cover hR hR'
  obtain ⟨r, hr, hrow, htest⟩ := b.select hcheck hq hq'
  obtain ⟨K, E, T, v, N, hraw⟩ := he b hb hbound r hr hrow
  exact Row.excludes htest (hraw.normalize htest (by linarith) hbound.2.le)

end GlobalOptimality.FinalDensity
