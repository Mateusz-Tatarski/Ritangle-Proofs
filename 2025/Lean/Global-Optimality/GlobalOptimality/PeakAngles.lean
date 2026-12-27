import GlobalOptimality.Interior
import GlobalOptimality.PeakTriangle

/-! # A sharper large-area comparison for two lattice peaks -/
namespace GlobalOptimality.Cells.Peak
open Real Interior
noncomputable section
set_option maxHeartbeats 900000

private theorem sin_mul_sin (a b : ℝ) : sin a*sin b = (cos (a-b)-cos (a+b))/2 := by
  rw [cos_add,cos_sub]
  ring

private theorem trig {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b) (hc : 0 < c)
    (hs : a+b+c = π) : sin c*sin (2*c) ≤ sin a*sin b := by
  have h₁ := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ha) (show a-c ≤ π by linarith)
  have h₂ := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hb) (show b-c ≤ π by linarith)
  have ht := mul_nonneg h₁ h₂
  rw [sin_mul_sin,show a-c-(b-c)=a-b by ring,show a-c+(b-c)=π-3*c by linarith,
    cos_pi_sub] at ht
  rw [sin_mul_sin,sin_mul_sin,show c-2*c= -c by ring,cos_neg,show c+2*c=3*c by ring,
    show a+b=π-c by linarith,cos_pi_sub]
  linarith only [ht]

private theorem width {a b c x y z D l : ℝ}
    (ha : α ≤ a) (hb : α ≤ b) (hc : α ≤ c) (hs : a+b+c = π)
    (hx : l ≤ x) (hy : l ≤ y) (hz : l ≤ z) (hl : 0 < l) (hD : 0 < D)
    (h₁ : D = x*y*sin a) (h₂ : D = x*z*sin b) (h₃ : D = y*z*sin c)
    (hu : D < 0.931*x*l) : 0.29 ≤ c/π := by
  have hx' := hl.trans_le hx
  have h₄ : a < 73*π/180 := by
    by_contra! h
    have hh := sine_far h (by linarith)
    linarith only [hu,h₁,mul_le_mul (mul_le_mul_of_nonneg_left hy hx'.le)
      hh (by norm_num) (by linarith [mul_pos hx' (hl.trans_le hy)])]
  have h₅ : b < 73*π/180 := by
    by_contra! h
    have hh := sine_far h (by linarith)
    linarith only [hu,h₂,mul_le_mul (mul_le_mul_of_nonneg_left hz hx'.le)
      hh (by norm_num) (by linarith [mul_pos hx' (hl.trans_le hz)])]
  rw [le_div_iff₀ pi_pos]
  by_contra! hn
  have hs' := sine_far (show 73*π/180 ≤ π-2*c by linarith [pi_pos]) (by linarith)
  rw [sin_pi_sub] at hs'
  have hc' := α_pos.trans_le hc
  have hsin := sin_pos_of_pos_of_lt_pi hc' (show c < π by linarith [pi_pos])
  have h₆ := trig (show c ≤ a by linarith [pi_pos]) (show c ≤ b by linarith [pi_pos]) hc' hs
  have he : D*sin c = x^2*(sin a*sin b) := by
    apply mul_left_cancel₀ hD.ne'
    linear_combination (D*sin c)*h₁ + (x*y*sin a*sin c)*h₂ - (x^2*sin a*sin b)*h₃
  have hd : 0.931*x*l*sin c ≤ D*sin c := by
    rw [he]
    apply le_trans _ (mul_le_mul_of_nonneg_left h₆ (sq_nonneg _))
    have h₇ := mul_le_mul (mul_le_mul_of_nonneg_left hx hx'.le) hs' (by norm_num) (mul_nonneg hx'.le hx'.le)
    linarith only [mul_le_mul_of_nonneg_right h₇ hsin.le]
  exact (mul_lt_mul_of_pos_right hu hsin).not_ge hd

def Range (d l : ℝ) : Prop :=
  d ≤ 1/64 ∧ ((d ≤ 1/128 ∧ 6.3245 ≤ l) ∨ 6.3393 ≤ l)

theorem Range.lower {d l : ℝ} (h : Range d l) : 6.3245 ≤ l := by
  rcases h.2 with h | h
  · exact h.2
  linarith

theorem angle {A B : Pt} {S T : Finset Lattice} {d : ℝ}
    (P : Peak A S d) (Q : Peak B T d) (he : 41 ≤ norm2 (P.z-Q.z))
    {a b c x y z D l : ℝ}
    (ha : α ≤ a) (hb : α ≤ b) (hc : α ≤ c) (hs : a+b+c = π)
    (hx : l ≤ x) (hy : l ≤ y) (hz : l ≤ z) (hl : Range d l) (hD : 0 < D)
    (h₁ : D = x*y*sin a) (h₂ : D = x*z*sin b) (h₃ : D = y*z*sin c)
    (hu : D ≤ 37.52) (hA : x^2 = sqdist A B) : 0.29 ≤ c/π := by
  apply width ha hb hc hs hx hy hz (by linarith [hl.lower]) hD h₁ h₂ h₃
  have hx' : 0 < x := by linarith [hl.lower]
  rcases hl.2 with ⟨hd,h⟩|h
  · have h₀ : 6.375 ≤ x := by nlinarith only [hx',hA,P.stronger Q hd he]
    linarith only [hu,mul_le_mul h₀ h (by norm_num) hx'.le]
  have h₀ : 6.358 ≤ x := by nlinarith only [hx',hA,P.strong Q hl.1 he]
  linarith only [hu,mul_le_mul h₀ h (by norm_num) hx'.le]

theorem short {a b c x y D : ℝ}
    (ha : 0.29 ≤ a/π) (hb : 0.29 ≤ b/π) (hc : 0.29 ≤ c/π)
    (hs : a+b+c = π) (hx : 0 ≤ x) (hy : 6.3245 ≤ y)
    (he : D = x*y*sin a) (hu : D ≤ 37.52) : x^2 ≤ 8.5^2 := by
  rw [le_div_iff₀ pi_pos] at ha hb hc
  have h₁ : 0.7 ≤ sin a := by
    apply le_trans _ (sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2) ≤ π/4 by linarith [pi_pos]) (show a ≤ π/2 by linarith [pi_pos])
      (by linarith [pi_pos]))
    rw [sin_pi_div_four]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul hy h₁ (by norm_num) (by linarith)) hx
  have h : x ≤ 8.5 := by linarith only [hh,hu,he,hx]
  exact pow_le_pow_left₀ hx h 2

end
end GlobalOptimality.Cells.Peak
