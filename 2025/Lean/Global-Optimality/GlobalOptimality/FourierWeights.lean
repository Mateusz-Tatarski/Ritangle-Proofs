import GlobalOptimality.FourierTail

/-! # Summation over integer frequencies

Each nonzero integer pair has a unique representative in the quadrant
i > 0, j ≥ 0 under a rotation by a multiple of a right angle.
-/

namespace GlobalOptimality.DiscFourier
open Finset

noncomputable def frequencyWeight (p : ℤ × ℤ) : ℝ := termWeight p.1.natAbs p.2.natAbs

private def encode (p : ℤ × ℤ) : ℕ × ℕ × ℕ :=
  if 0 < p.1 ∧ 0 ≤ p.2 then (p.1.natAbs - 1, p.2.natAbs, 0)
  else if 0 < p.2 ∧ p.1 ≤ 0 then (p.2.natAbs - 1, p.1.natAbs, 1)
  else if p.1 < 0 ∧ p.2 ≤ 0 then (p.1.natAbs - 1, p.2.natAbs, 2)
  else (p.2.natAbs - 1, p.1.natAbs, 3)

private def decode (e : ℕ × ℕ × ℕ) : ℤ × ℤ :=
  match e.2.2 with
  | 0 => (e.1 + 1, e.2.1)
  | 1 => (-(e.2.1 : ℤ), e.1 + 1)
  | 2 => (-(e.1 : ℤ) - 1, -(e.2.1 : ℤ))
  | _ => (e.2.1, -(e.1 : ℤ) - 1)

private theorem decode_encode {p : ℤ × ℤ} (hp : p ≠ 0) : decode (encode p) = p := by
  obtain ⟨a,b⟩ := p
  have hp' : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hn
    exact hp (Prod.ext hn.1 hn.2)
  unfold encode
  split_ifs <;> simp only [decode] <;> apply Prod.ext <;> dsimp <;> omega

private theorem encoded_bounds {p : ℤ × ℤ} (hp : p ≠ 0) {n : ℕ}
    (h₁ : p.1.natAbs ≤ n) (h₂ : p.2.natAbs ≤ n) :
    encode p ∈ range n ×ˢ range (n+1) ×ˢ range 4 ∧
      frequencyWeight p = termWeight ((encode p).1+1) (encode p).2.1 := by
  obtain ⟨a,b⟩ := p
  have hp' : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hn
    exact hp (Prod.ext hn.1 hn.2)
  simp only [encode, frequencyWeight, mem_product, mem_range]
  split_ifs <;> dsimp
  · refine ⟨by omega, ?_⟩
    rw [show a.natAbs - 1 + 1 = a.natAbs by omega]
  · refine ⟨by omega, ?_⟩
    rw [show b.natAbs - 1 + 1 = b.natAbs by omega, term_symm]
  · refine ⟨by omega, ?_⟩
    rw [show a.natAbs - 1 + 1 = a.natAbs by omega]
  · refine ⟨by omega, ?_⟩
    rw [show b.natAbs - 1 + 1 = b.natAbs by omega, term_symm]

theorem frequency_nonneg (p : ℤ × ℤ) : 0 ≤ frequencyWeight p := by
  unfold frequencyWeight termWeight radial
  exact div_nonneg (mul_nonneg (weight_nonneg _) (weight_nonneg _)) (by positivity)

theorem finite_sum_bound (s : Finset (ℤ × ℤ)) : ∑ p ∈ s, frequencyWeight p ≤ 39.6742 := by
  let t := s.erase 0
  let n := t.sup fun p => max p.1.natAbs p.2.natAbs
  let g := fun e : ℕ × ℕ × ℕ => termWeight (e.1+1) e.2.1
  have hf : ∀ p ∈ t, encode p ∈ range n ×ˢ range (n+1) ×ˢ range 4 ∧
      frequencyWeight p = g (encode p) := by
    intro p hp
    have hmax : max p.1.natAbs p.2.natAbs ≤ n := Finset.le_sup (f := fun p => max p.1.natAbs p.2.natAbs) hp
    exact encoded_bounds (mem_erase.mp hp).1 (le_max_left _ _ |>.trans hmax)
      (le_max_right _ _ |>.trans hmax)
  have hbound : (∑ p ∈ t, frequencyWeight p) ≤ squareSum n := by
    calc
      _ ≤ ∑ e ∈ range n ×ˢ range (n+1) ×ˢ range 4, g e := by
        apply sum_le_sum_of_injOn encode
        · intro a ha b hb he
          exact (decode_encode (mem_erase.mp ha).1).symm.trans
            ((congrArg decode he).trans (decode_encode (mem_erase.mp hb).1))
        · intro p hp
          obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
          exact (hf q hq).1
        · exact fun p hp => (hf p hp).2.le
        · intro a _ _
          unfold g termWeight radial
          exact div_nonneg (mul_nonneg (weight_nonneg _) (weight_nonneg _)) (by positivity)
      _ = squareSum n := by
        unfold squareSum
        rw [sum_product]
        apply sum_congr rfl
        intro i _
        rw [sum_product]
        apply sum_congr rfl
        intro j _
        simp [g, sum_const, nsmul_eq_mul]
  have hzero : frequencyWeight 0 = 0 := by simp [frequencyWeight, termWeight, radial]
  have he : ∑ p ∈ s, frequencyWeight p = ∑ p ∈ t, frequencyWeight p := by
    by_cases h : 0 ∈ s
    · rw [← add_sum_erase _ _ h, hzero, zero_add]
    · rw [show t = s from erase_eq_of_notMem h]
  exact he.trans_le (hbound.trans (total_bound n))

theorem frequency_summable : Summable frequencyWeight :=
  summable_of_sum_le frequency_nonneg finite_sum_bound

theorem full_coefficient_bound :
    0.321 / (2*Real.pi) * (∑' p, frequencyWeight p) ≤ 2.028631 := by
  have h := frequency_summable.tsum_le_of_sum_le finite_sum_bound
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [Real.pi_gt_d6]


theorem frequencyWeight_eq (i j : ℤ) :
    frequencyWeight (i,j) = Real.sinc (Real.pi * (width : ℝ) * i)^2 *
      Real.sinc (Real.pi * (width : ℝ) * j)^2 /
        ‖((i : ℂ) + (j : ℂ) * Complex.I)‖ ^ (3/2 : ℝ) := by
  have hk (k : ℤ) : weight k.natAbs = Real.sinc (Real.pi * (width : ℝ) * k)^2 := by
    unfold weight
    rcases Int.natAbs_eq k with h | h
    · rw [show (k : ℝ) = (k.natAbs : ℝ) by rw [h, Int.cast_natCast]; simp]
    · rw [show (k : ℝ) = -(k.natAbs : ℝ) by rw [h, Int.cast_neg, Int.cast_natCast]; simp]
      rw [mul_neg, Real.sinc_neg]
  have hs (k : ℤ) : (k.natAbs : ℝ)^2 = (k : ℝ)^2 := by
    rcases Int.natAbs_eq k with h | h
    · rw [show (k : ℝ) = (k.natAbs : ℝ) by rw [h, Int.cast_natCast]; simp]
    · rw [show (k : ℝ) = -(k.natAbs : ℝ) by rw [h, Int.cast_neg, Int.cast_natCast]; simp]
      rw [neg_sq]
  have hnorm : ‖((i : ℂ) + (j : ℂ) * Complex.I)‖ ^ 2 = (i : ℝ)^2 + (j : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  unfold frequencyWeight termWeight radial
  dsimp
  rw [hk, hk, hs, hs, ← hnorm, ← pow_mul, show 2*3 = 3*2 by decide, pow_mul,
    Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity)]
  norm_num

end GlobalOptimality.DiscFourier
