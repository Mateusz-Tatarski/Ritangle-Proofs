import GlobalOptimality.ContactEstimates

/-! # A polynomial comparison of the two contact angles

After the endpoint factors are removed, the difference has positive
Bernstein coefficients in 2t. Only rational bounds on π and √3 are
needed to check their signs.
-/

namespace GlobalOptimality.Florian
open Real Set
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def cosUpper (t : ℝ) := 1-(8-13*√3/3)*t^2-(28*√3/3-16)*t^4

def sinLower (t : ℝ) := t*(1-t)*(1+(1-2*t)^2/3)

def asinPrice (t : ℝ) := (1-2*t)*(1+0.162*t^2+lowerCoeff*t^4)+π*t/2

def ratioPrice (w : ℝ) := 1-0.326*w-upperCoeff*w^2

theorem cos_upper {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) : √(1-t^2) ≤ cosUpper t := by
  have hq : t^2 ≤ 1/4 := by nlinarith [ht.1,ht.2]
  have ht4 : t^4 ≤ 1/16 := by nlinarith [sq_nonneg (t^2-1/4)]
  rw [Real.sqrt_le_iff]
  constructor
  · unfold cosUpper
    linarith only [hq,ht4, mul_le_mul_of_nonneg_right root3.1 (sq_nonneg t),
      mul_le_mul_of_nonneg_right root3.2 (show 0 ≤ t^4 by positivity)]
  have hh : 0 ≤ 26*√3-45+(97-56*√3)*t^2 := by
    have : 0 ≤ 97-56*√3 := by linarith [root3.2]
    linarith [root3.1, mul_nonneg this (sq_nonneg t)]
  rw [← sub_nonneg]
  calc
    0 ≤ t^2 * (2*t-1)^2 * (2*t+1)^2 * (26*√3-45+(97-56*√3)*t^2)/3 := by positivity
    _ = _ := by
      unfold cosUpper
      ring_nf
      rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      ring

theorem polynomial_contact {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    ratioPrice (sinLower t) * cosUpper t ≤ asinPrice t := by
  have h0 := ht.1
  have h1 : 0 ≤ 1-2*t := by linarith [ht.2]
  let c0 : ℝ := π/2 - 587/375
  have h2 : 0 ≤ c0 := by
    unfold c0
    linarith only [pi_gt_d6, root3.2, pi_root3.2]
  let c1 : ℝ := -64*π*√3/243 + 11*π/18 - 13*√3/54 - 4583/81000
  have h3 : 0 ≤ c1 := by
    unfold c1
    linarith only [pi_gt_d6, root3.2, pi_root3.2]
  let c2 : ℝ := -128*π*√3/243 + 55*π/72 - 95381*√3/162000 + 487277/324000
  have h4 : 0 ≤ c2 := by
    unfold c2
    linarith only [pi_gt_d6, root3.2, pi_root3.2]
  let c3 : ℝ := -16*π*√3/21 + 4075*π/4536 - 37807*√3/40500 + 41441/14000
  have h5 : 0 ≤ c3 := by
    unfold c3
    linarith only [pi_gt_d6, root3.2, pi_root3.2]
  let c4 : ℝ := -232*π*√3/243 + 1111*π/1134 - 457769*√3/378000 + 4801661/1134000
  have h6 : 0 ≤ c4 := by
    unfold c4
    linarith only [pi_gt_d6, root3.2, pi_root3.2]
  let c5 : ℝ := -1880*π*√3/1701 + 1133*π/1134 - 910741*√3/648000 + 6041023/1134000
  have h7 : 0 ≤ c5 := by
    unfold c5
    linarith only [pi_gt_d6, root3.2, pi_root3.2]
  let c6 : ℝ := -230*π*√3/189 + 2167*π/2268 - 6872543*√3/4536000 + 175249/28000
  have h8 : 0 ≤ c6 := by
    unfold c6
    linarith only [pi_gt_d6, root3.2, pi_root3.2]
  let c7 : ℝ := -419*π*√3/324 + 275*π/324 - 498973*√3/324000 + 28193/4000
  have h9 : 0 ≤ c7 := by
    unfold c7
    linarith only [pi_gt_d6, root3.2, pi_root3.2]
  let c8 : ℝ := -4*π*√3/3 + 109*π/162 - 39649*√3/27000 + 13843/1800
  have h10 : 0 ≤ c8 := by
    unfold c8
    linarith only [pi_gt_d6, root3.2, pi_root3.2]
  let c9 : ℝ := -4*π*√3/3 + 5*π/12 - 1279*√3/1000 + 4081/500
  have h11 : 0 ≤ c9 := by
    unfold c9
    linarith only [pi_gt_d6, root3.2, pi_root3.2]
  rw [← sub_nonneg]
  calc
    0 ≤ t*(1-2*t)^2 * (
      1 * c0 * (1-2*t)^9 +
      9 * c1 * (2*t) * (1-2*t)^8 +
      36 * c2 * (2*t)^2 * (1-2*t)^7 +
      84 * c3 * (2*t)^3 * (1-2*t)^6 +
      126 * c4 * (2*t)^4 * (1-2*t)^5 +
      126 * c5 * (2*t)^5 * (1-2*t)^4 +
      84 * c6 * (2*t)^6 * (1-2*t)^3 +
      36 * c7 * (2*t)^7 * (1-2*t)^2 +
      9 * c8 * (2*t)^8 * (1-2*t) +
      1 * c9 * (2*t)^9) := by positivity
    _ = _ := by
      unfold asinPrice ratioPrice sinLower cosUpper lowerCoeff upperCoeff
      dsimp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]
      ring_nf
      rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      ring

end
end GlobalOptimality.Florian
