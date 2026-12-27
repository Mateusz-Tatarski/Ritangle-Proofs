import GlobalOptimality.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The endpoint comparison

The finite checker uses rational arithmetic. The soundness theorem compares
those rational bounds with area and density inequalities over the reals.
-/

namespace GlobalOptimality.FinalDensity

/-- A single interval of squared middle radii. The rate is a rational
number, specified by its numerator and denominator. -/
structure Row where
  low : ℕ
  high : ℕ
  cap : ℕ
  rateNum : ℕ
  rateDen : ℕ
  v : ℕ
  u : ℕ
  c : ℕ
  alpha : ℕ

def Row.rate (r : Row) : ℚ := r.rateNum / (r.rateDen : ℚ)
def Row.vLower (r : Row) : ℚ := r.v / (100000000 : ℚ)
def Row.uLower (r : Row) : ℚ := r.u / (1000000 : ℚ)
def Row.cLower (r : Row) : ℚ := r.c / (1000000 : ℚ)
def Row.credit (r : Row) : ℚ := r.alpha / (1000000 : ℚ)

def excess (γ : ℕ) : ℚ := γ / (3141.592 : ℚ)
def q₀ (U g : ℕ) : ℚ := 0.9069 * ((U : ℚ) / (U + g/1000 : ℚ))^2
def q₁ (r : Row) (U : ℕ) : ℚ := 0.9069 * ((U : ℚ) / (U + r.uLower * r.vLower))^2
def slope (r : Row) (U γ : ℕ) : ℚ :=
  1 - r.rate + (excess γ - 2 * r.cLower * r.rate * r.vLower) / U -
    4 / (3.141593 * (U : ℚ)^2)

def Row.check (r : Row) (U γ g : ℕ) : Bool :=
  decide (0 < r.rate ∧ 0 < r.vLower ∧ r.vLower^2 ≤ r.low / (262144 : ℚ) ∧
    excess γ ≤ 2*r.cLower*r.rate*r.vLower ∧ 0 < q₁ r U ∧ q₁ r U ≤ q₀ U g ∧
    400/32223 + r.rate < 1 ∧
    400/32223 + r.rate + slope r U γ * q₁ r U < 1 ∧
    400/32223 + r.rate + slope r U γ * q₀ U g -
      r.rate * r.credit * (q₀ U g / q₁ r U - 1) < 1)

/-- The endpoint reduction for a piecewise affine upper bound. -/
theorem endpoint_bound {Q E p m q₀ q₁ : ℝ} (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hm : 0 ≤ m)
    (hq : 0 < q₁) (hl : Q ≤ q₀) (hs : Q ≤ q₁ * (1 + E)) :
    p * Q - m * E ≤ max 0 (max (p * q₁) (p * q₀ - m * (q₀ / q₁ - 1))) := by
  by_cases h : Q ≤ q₁
  · have hme := mul_nonneg hm hE
    rcases le_total p 0 with hp | hp
    · exact le_max_of_le_left (by linarith [mul_nonpos_of_nonpos_of_nonneg hp hQ])
    · exact le_max_of_le_right (le_max_of_le_left (by linarith [mul_le_mul_of_nonneg_left h hp]))
  · have he : Q/q₁ - 1 ≤ E := by
      rw [sub_le_iff_le_add', div_le_iff₀ hq]
      exact hs.trans_eq (mul_comm _ _)
    have hme := mul_le_mul_of_nonneg_left he hm
    have hlin (x : ℝ) : p * x - m * (x/q₁ - 1) = (p - m/q₁) * x + m := by ring
    apply le_max_of_le_right
    refine le_trans (show p * Q - m * E ≤ p * Q - m * (Q/q₁ - 1) by linarith) ?_
    rw [hlin Q, hlin q₀]
    rcases le_total (p - m/q₁) 0 with hp | hp
    · apply le_max_of_le_left
      have he := mul_le_mul_of_nonpos_left (le_of_not_ge h) hp
      have hh := hlin q₁
      rw [div_self hq.ne'] at hh
      linarith
    · exact le_max_of_le_right (add_le_add_left (mul_le_mul_of_nonneg_left hl hp) _)

/-- The geometric inputs in §13.5. The signed density T is the net site
count after subtracting four per middle disc and any losses. The parameter v
is the radius used for the packing estimate, possibly reduced to the lower
endpoint of the interval. -/
structure Estimates (r : Row) (U γ g : ℕ) (R P Q E T v : ℝ) : Prop where
  radius_pos : 0 < R
  radius_le : R ≤ U
  q_nonneg : 0 ≤ Q
  e_nonneg : 0 ≤ E
  v_lower : (r.vLower : ℝ) ≤ v
  count : 1 ≤ 4/P + (1 + (γ : ℝ)/(1000*Real.pi*R) - 4/(Real.pi*R^2)) * Q + T
  packing : Q ≤ (q₀ U g : ℝ)
  short_edges : Q ≤ (q₁ r U : ℝ) * (1 + E)
  area : T / (r.rate : ℝ) + (1 + 2*(r.cLower : ℝ)*v/R)*Q +
    (r.credit : ℝ)*E ≤ 1

private theorem slope_bound {R v μ c a : ℝ} {U γ : ℕ}
    (hR : 0 < R) (hU : R ≤ U) (hμ : 0 < μ) (hc : 0 ≤ c)
    (hv : a ≤ v) (hd : (excess γ : ℝ) ≤ 2 * c * μ * a) :
    1 - μ + ((γ : ℝ)/(1000*Real.pi) - 2*c*μ*v)/R - 4/(Real.pi*R^2) ≤
    1 - μ + ((excess γ : ℝ) - 2*c*μ*a)/U - 4/(3.141593*(U : ℝ)^2) := by
  have hγ : (γ : ℝ)/(1000*Real.pi) ≤ (excess γ : ℝ) := by
    unfold excess
    push_cast
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg γ) (by norm_num)
    linarith [Real.pi_gt_d6]
  have hca := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*c*μ by positivity)
  have hneg : (excess γ : ℝ) - 2*c*μ*a ≤ 0 := sub_nonpos.mpr hd
  have hpos : 0 < (U : ℝ) := hR.trans_le hU
  have hfrac : ((γ : ℝ)/(1000*Real.pi) - 2*c*μ*v)/R ≤ ((excess γ : ℝ) - 2*c*μ*a)/U := by
    apply le_trans (div_le_div_of_nonneg_right (sub_le_sub hγ hca) hR.le)
    have hh := div_le_div_of_nonneg_left (neg_nonneg.mpr hneg) hR hU
    simpa only [neg_div, neg_le_neg_iff] using hh
  have hπ : 4/(3.141593*(U : ℝ)^2) ≤ 4/(Real.pi*R^2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul Real.pi_lt_d6.le (pow_le_pow_left₀ hR.le hU 2) (sq_nonneg _) (by norm_num))
  linarith

/-- A checked comparison excludes the entire interval whenever the geometric
estimates above hold. No assumption of a common period with the grid is used. -/
theorem Row.excludes {r : Row} {U γ g : ℕ} (h : r.check U γ g = true)
    {R P Q E T v : ℝ} (he : Estimates r U γ g R P Q E T v) :
    P < 322.23 := by
  unfold Row.check at h
  obtain ⟨hm, _, _, hd, hq, _, hzero, hfirst, hlast⟩ := of_decide_eq_true h
  have hm' : 0 < (r.rate : ℝ) := by exact_mod_cast hm
  have hc : 0 ≤ (r.cLower : ℝ) := by unfold Row.cLower; positivity
  have ha : 0 ≤ (r.credit : ℝ) := by unfold Row.credit; positivity
  have hq' : 0 < (q₁ r U : ℝ) := by exact_mod_cast hq
  have hd' : (excess γ : ℝ) ≤ 2*(r.cLower : ℝ)*r.rate*r.vLower := by exact_mod_cast hd
  have hb := slope_bound he.radius_pos he.radius_le hm' hc he.v_lower hd'
  have hsl : 1 - (r.rate : ℝ) + ((excess γ : ℝ) - 2*r.cLower*r.rate*r.vLower)/U -
      4/(3.141593*(U : ℝ)^2) = (slope r U γ : ℝ) := by unfold slope; push_cast; rfl
  rw [hsl] at hb
  by_contra! hp
  have hP : 4/P ≤ 400/32223 := by
    apply (div_le_iff₀ (show 0 < P by linarith)).2
    linarith
  have harea := he.area
  have hT : T ≤ (r.rate : ℝ) *
      (1 - (1 + 2*(r.cLower : ℝ)*v/R)*Q - (r.credit : ℝ)*E) := by
    rw [mul_comm, ← div_le_iff₀ hm']
    linarith
  have hmult := mul_le_mul_of_nonneg_right hb he.q_nonneg
  have hbound : 1 ≤ 400/32223 + (r.rate : ℝ) + (slope r U γ : ℝ)*Q -
      (r.rate : ℝ)*r.credit*E := by
    have hcount := he.count
    rw [show (γ : ℝ)/(1000*Real.pi*R) = (γ : ℝ)/(1000*Real.pi)/R by ring] at hcount
    rw [sub_div, show 2*(r.cLower : ℝ)*r.rate*v/R = r.rate*(2*(r.cLower : ℝ)*v/R) by ring] at hmult
    linarith only [hcount, hP, hT, hmult]
  have hend := endpoint_bound he.q_nonneg he.e_nonneg (mul_nonneg hm'.le ha) hq'
    (p := (slope r U γ : ℝ)) he.packing he.short_edges
  have h0 : 400/32223 + (r.rate : ℝ) < 1 := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
      (Rat.cast_lt (K := ℝ)).mpr hzero
  have h1 : 400/32223 + (r.rate : ℝ) + (slope r U γ : ℝ)*q₁ r U < 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hfirst
    push_cast at h
    exact h
  have h2 : 400/32223 + (r.rate : ℝ) + (slope r U γ : ℝ)*q₀ U g -
      (r.rate : ℝ)*r.credit*((q₀ U g : ℝ)/q₁ r U - 1) < 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hlast
    push_cast at h
    exact h
  rcases max_choice 0 (max ((slope r U γ : ℝ)*q₁ r U)
      ((slope r U γ : ℝ)*q₀ U g - (r.rate : ℝ)*r.credit*((q₀ U g : ℝ)/q₁ r U - 1))) with h | h
  · rw [h] at hend
    linarith
  · rw [h] at hend
    rcases max_choice ((slope r U γ : ℝ)*q₁ r U)
      ((slope r U γ : ℝ)*q₀ U g - (r.rate : ℝ)*r.credit*((q₀ U g : ℝ)/q₁ r U - 1)) with h | h
    · rw [h] at hend; linarith
    · rw [h] at hend; linarith


/-- The endpoints are integer multiples of 1/512². -/
def Row.Contains (r : Row) (q : ℝ) : Prop :=
  r.low ≤ 262144 * q ∧ 262144 * q < r.high

/-- A chain of overlapping half-open intervals covers its full range.
The initial and final endpoints are encoded in the same units as the rows. -/
def checkCover : ℕ → List Row → Bool
  | a, [] => decide (196 * 262144 ≤ a)
  | a, r :: rs => decide (r.low ≤ a) && checkCover r.high rs

theorem checkCover_sound {rs : List Row} {a : ℕ} (h : checkCover a rs = true)
    {q : ℝ} (ha : a ≤ 262144 * q) (hq : q < 196) :
    ∃ r ∈ rs, r.Contains q := by
  induction rs generalizing a with
  | nil =>
    have hlast : 196 * 262144 ≤ a := of_decide_eq_true h
    have hlast' : (196 : ℝ) * 262144 ≤ a := by exact_mod_cast hlast
    linarith
  | cons r rs ih =>
    simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hnext : 262144 * q < r.high
    · exact ⟨r, List.mem_cons_self, (Nat.cast_le.mpr h.1).trans ha, hnext⟩
    · obtain ⟨w, hw, hwq⟩ := ih h.2 (le_of_not_gt hnext)
      exact ⟨w, List.mem_cons_of_mem _ hw, hwq⟩

/-- A band uses a common upper bound on translated-disc discrepancy. -/
structure Band where
  lower : ℕ
  upper : ℕ
  gamma : ℕ
  gap : ℕ
  rows : List Row

def Band.check (b : Band) : Bool :=
  checkCover (25 * 131072) b.rows &&
    b.rows.all fun r => r.check b.upper b.gamma b.gap

def Band.Contains (b : Band) (R : ℝ) : Prop := b.lower ≤ R ∧ R < b.upper

theorem Band.select {b : Band} (h : b.check = true) {q : ℝ}
    (hlo : 25 / 2 ≤ q) (hhi : q < 196) :
    ∃ r ∈ b.rows, r.Contains q ∧ r.check b.upper b.gamma b.gap = true := by
  simp only [Band.check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨r, hr, hq⟩ := checkCover_sound h.1 (by norm_num; linarith) hhi
  exact ⟨r, hr, hq, h.2 _ hr⟩

/-- If all the geometric estimates hold, the density comparison rules
out the score. Only one row containing the actual squared radius is needed. -/
theorem Band.excludes {b : Band} (h : b.check = true) {q R P : ℝ}
    (hlo : 25 / 2 ≤ q) (hhi : q < 196)
    (hgeom : ∀ r ∈ b.rows, r.Contains q →
      ∃ Q E T v, Estimates r b.upper b.gamma b.gap R P Q E T v) :
    P < 322.23 := by
  obtain ⟨r, hr, hq, hcheck⟩ := b.select h hlo hhi
  obtain ⟨Q, E, T, v, he⟩ := hgeom r hr hq
  exact Row.excludes hcheck he

end GlobalOptimality.FinalDensity
