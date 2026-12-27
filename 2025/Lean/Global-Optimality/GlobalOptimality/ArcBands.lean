module

public import GlobalOptimality.ArcIntegration
public import GlobalOptimality.ArcArithmetic

@[expose] public section

namespace GlobalOptimality.MovingArc

open Real Set MeasureTheory

noncomputable section

namespace Band

def eta (b : Band) : ℝ := b.angleMilli / 1000

def h (b : Band) : ℝ := b.targetMilli / 1000

def slack (b : Band) : ℝ := b.slackMicro / 1000000


def lowerTerm (b : Band) (i : ℕ) : ℕ :=
  (10^8 * b.m i * 256) / (256^2 + (i+1)^2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem score_eq (b : Band) :
    (∑ i ∈ Finset.range 256, b.lowerTerm i) = b.score := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  cases b <;> decide +kernel

theorem score_lower (b : Band) :
    (b.score:ℝ)/10^8 ≤ ∑ i ∈ Finset.range 256, (b.m i:ℝ)*256/(256^2+(i+1:ℝ)^2) := by
  rw [← b.score_eq, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  unfold lowerTerm
  apply le_trans (div_le_div_of_nonneg_right Nat.cast_div_le (by norm_num))
  push_cast
  apply le_of_eq
  field_simp
  ring


theorem lower_radius (b : Band) : (75:ℝ) ≤ b.A := by cases b <;> norm_num [A]

theorem ell_pos (b : Band) : (0:ℝ) < b.ell := by cases b <;> norm_num [ell]

theorem gap_pos (b : Band) : 0 < b.gap := by cases b <;> decide

theorem h_pos (b : Band) : 0 < b.h := by cases b <;> norm_num [h, targetMilli]

theorem eta_pos (b : Band) : 0 < b.eta := by cases b <;> norm_num [eta, angleMilli]

theorem eta_bound (b : Band) : cos b.eta < b.A / (b.A + 0.97 : ℝ) := by
  apply lt_of_le_of_lt (cos_le_one_sub_sq_div_two_add_pow_four _)
  cases b <;> norm_num [A, eta, angleMilli]

theorem delta_pos (b : Band) : 0 < b.eta + (b.ell:ℝ)/b.A :=
  add_pos b.eta_pos (div_pos b.ell_pos (by linarith [b.lower_radius]))

theorem delta_upper (b : Band) : b.eta + (b.ell:ℝ)/b.A < π := by
  apply lt_trans _ pi_gt_d6
  cases b <;> norm_num [A, eta, angleMilli, ell]

theorem slack_bound (b : Band) :
    0.025 + b.ell*0.97/(b.A:ℝ) + (b.ell:ℝ)^3/(3*(b.A:ℝ)^2) ≤ b.slack := by
  cases b <;> norm_num [A, ell, slack, slackMicro]

theorem span (b : Band) : (b.ell:ℝ) + √(0.97*(6.03-0.97)) < 15 := by
  have h : √(0.97*(6.03-0.97)) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hb : (b.ell:ℝ) ≤ 12 := by cases b <;> norm_num [ell]
  linarith

theorem spacing_sq (b : Band) :
    (((b.gap:ℝ)+1)/20)^2 ≤
      ((b.A:ℝ)/(b.A+4))^2 * (4*2.915^2-0.97^2) := by
  cases b <;> norm_num [A, gap]

theorem checked_mean (b : Band) :
    (2*(b.ell:ℝ))*b.h <
      4*(b.score:ℝ)/10^8/(22/7) - 6*b.clip*(b.eta + (b.ell:ℝ)/b.A)/3.14159 := by
  cases b <;> norm_num [A, ell, clip, h, targetMilli, eta, angleMilli, score]

theorem table_mean (b : Band) :
    (2*(b.ell:ℝ))*b.h <
      4*(b.score:ℝ)/10^8/π - 6*b.clip*(b.eta + (b.ell:ℝ)/b.A)/π := by
  have hπ₁ : π ≤ 22/7 := by linarith [pi_lt_d6]
  have hπ₂ : 3.14159 ≤ π := by linarith [pi_gt_d6]
  apply b.checked_mean.trans_le
  apply sub_le_sub
  · exact div_le_div_of_nonneg_left (by positivity) pi_pos hπ₁
  · exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) b.delta_pos.le) (by norm_num) hπ₂

theorem small_endpoint (b : Band) (hb : 0 < b.upper ∧ b.upper ≤ 250) :
    (15-30/32)*b.h+15/(π*b.upper) >
      (1-30/32)*0.0514*b.upper + 0.086*(30/32) := by
  have hπ : π ≤ 22/7 := by linarith [pi_lt_d6]
  have hc : 0 < (b.upper:ℝ) := by cases b <;> norm_num [upper] at hb <;> norm_num [upper]
  apply lt_of_lt_of_le _ (add_le_add_right
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 15) (mul_pos pi_pos hc)
      (mul_le_mul_of_nonneg_right hπ hc.le)) _)
  cases b <;> norm_num [upper] at hb <;> norm_num [h, targetMilli, upper]

theorem large_endpoint (b : Band) (hb : 250 ≤ b.A) :
    0.086 + 4*(1 + 8/(b.A:ℝ))/4.33 < 14*b.h := by
  cases b <;> norm_num [A] at hb <;> norm_num [A, h, targetMilli]

/-- Per-disc result of the octant integration and the union bound for
bad midpoints. The angular integrals are with respect to radians. -/
theorem retained_mean (b : Band) {ι : Type*} (s : Finset ι) (direction : ι → ℝ)
    (hs : s.card ≤ 6) (f g : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 (2*π))
    (hg : IntervalIntegrable g volume 0 (2*π))
    (hclip : ∀ θ, f θ ≤ b.clip) (hnonneg : ∀ θ, 0 ≤ g θ)
    (hgood : ∀ θ ∈ Icc 0 (2*π),
      (∀ i ∈ s, ¬ inWindow (direction i) (b.eta + b.ell/(b.A:ℝ)) θ) → f θ ≤ g θ)
    (hbin : ∀ j < 8, ∀ i < 256, ∀ α ∈ Icc (slopeAngle i) (slopeAngle (i+1)),
      (b.m i : ℝ) ≤ f (octant j α)) :
    2*π*(2*b.ell)*b.h < ∫ θ in 0..2*π, g θ := by
  have h1 := slope_integral f b.m hf hbin
  have h2 := angular_loss s direction b.delta_pos.le b.delta_upper
    (Nat.cast_nonneg _) hs f g hf hg hclip hnonneg hgood
  have h3 := mul_lt_mul_of_pos_left b.table_mean (show 0 < 2*π by positivity)
  have h4 := mul_le_mul_of_nonneg_left b.score_lower (show (0:ℝ) ≤ 8 by norm_num)
  field_simp at h3
  linarith

/-- A site can be tested over at most 2ℓ units of arc. The sum of
the indicators of near misses bounds the retained count pointwise. -/
theorem near_miss_count (b : Band) {Site : Type*} (test : Finset Site)
    (direction : Site → ℝ) (g : ℝ → ℝ) {R : ℝ} (hR : (b.A:ℝ) ≤ R)
    (hg : IntervalIntegrable g volume 0 (2*π))
    (hretained : 2*π*(2*b.ell)*b.h < ∫ θ in 0..2*π, g θ)
    (hcount : ∀ θ ∈ Icc 0 (2*π),
      g θ ≤ ∑ x ∈ test, window (direction x) (b.ell/R) θ) :
    2*π*R*b.h < test.card := by
  have hR' : 0 < R := by linarith [b.lower_radius]
  have hδ : 0 ≤ (b.ell:ℝ)/R := div_nonneg b.ell_pos.le hR'.le
  have hπ : (b.ell:ℝ)/R < π := by
    apply lt_of_le_of_lt _ b.delta_upper
    exact (div_le_div_of_nonneg_left b.ell_pos.le (by linarith [b.lower_radius]) hR).trans
      (le_add_of_nonneg_left b.eta_pos.le)
  have hw (x : Site) : IntervalIntegrable (window (direction x) (b.ell/R)) volume 0 (2*π) :=
    window_integrable _ _ (by positivity)
  have hw' : IntervalIntegrable (fun θ => ∑ x ∈ test, window (direction x) (b.ell/R) θ)
      volume 0 (2*π) := by
    rw [show (fun θ => ∑ x ∈ test, window (direction x) (b.ell/R) θ) =
      ∑ x ∈ test, window (direction x) (b.ell/R) by ext θ; exact (Finset.sum_apply _ _ _).symm]
    exact IntervalIntegrable.sum test (fun x _ => hw x)
  have hi := hretained.trans_le
    (intervalIntegral.integral_mono_on (by positivity) hg hw' hcount)
  rw [intervalIntegral.integral_finsetSum (fun x _ => hw x)] at hi
  simp only [window_integral _ hδ hπ, Finset.sum_const, nsmul_eq_mul] at hi
  have he := b.ell_pos
  field_simp at hi
  linarith

end Band
end
end GlobalOptimality.MovingArc
