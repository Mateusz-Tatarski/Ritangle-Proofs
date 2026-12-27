import GlobalOptimality.MixedSurplus
import GlobalOptimality.FlorianMixed

/-! # Half-width restrictions from a supporting circle -/

namespace GlobalOptimality.Mixed
open Real
noncomputable section
set_option maxHeartbeats 800000

theorem Scale.bounds (a : Scale) :
    0.885 ≤ (a.base:ℝ) ∧ (a.base:ℝ) ≤ 0.98 ∧ (a.top:ℝ) ≤ 3.81 ∧
    0.17 ≤ (a.loss:ℝ) ∧ (a.loss:ℝ) ≤ 0.18 := by
  cases a <;> norm_num [base,top,loss]

theorem coefficients (a : Scale) (j : Mode) :
    (j.info a).b = a.base ∧ (j.info a).W = a.top ∧ (j.info a).e = a.loss ∧
    0.885 ≤ ((j.info a).x:ℝ) ∧ 0.885 ≤ ((j.info a).m:ℝ) ∧
    0 ≤ ((j.info a).k:ℝ) ∧ ((j.info a).k:ℝ) ≤ 1.733 ∧
    4*(a.base:ℝ)^2 ≤ (1+((j.info a).k:ℝ)^2)*((j.info a).m:ℝ)^2 := by
  cases a <;> cases j <;> norm_num [Mode.info,Scale.base,Scale.transverse]

structure Projection (b A p t L q Q ρ : ℝ) : Prop where
  large : 7.5 ≤ A
  t₀ : 0 ≤ t
  t₁ : t ≤ 1
  q₀ : 0 ≤ q
  q₁ : q ≤ 2
  pos : 0 < Q
  width : L^2 = q^2+t^2
  height : Q^2 = p^2-L^2
  radial : 0 ≤ ρ
  bound : ρ ≤ b
  equation : (p^2-q^2+(b+ρ)^2-L^2-(A+ρ)^2)^2 * L^2 =
    4*q^2*Q^2*((b+ρ)^2-L^2)

namespace Projection

variable {a : Scale} {b A p t L q Q ρ : ℝ}

theorem constraint {x m k : ℝ} (h : Projection b A p t L q Q ρ)
    (hb : b ≤ 1) (hx : 0.885 ≤ x) (hm : 0.885 ≤ m) (hk : 0 ≤ k)
    (hk' : k ≤ 1.733) (hw : 4*b^2 ≤ (1+k^2)*m^2)
    (hp : A+x+t ≤ p) (hl : m ≤ L) :
    gap b x k t q (1/A) ≤ 0 := by
  have hA := h.large
  have hL : 0 < L := by linarith
  have hp' : 0 < p := by linarith [h.t₀]
  have hq := h.q₀
  have hsq : (b+ρ)^2-L^2 ≤ k^2*L^2 := by
    have hb' : 0 ≤ b := h.radial.trans h.bound
    have h₁ := pow_le_pow_left₀ (add_nonneg hb' h.radial)
      (show b+ρ ≤ 2*b by linarith [h.bound]) 2
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ m) hl 2)
      (show 0 ≤ 1+k^2 by positivity)
    linarith only [h₁,h₂,hw]
  have h₀ : p^2-q^2+(b+ρ)^2-L^2-(A+ρ)^2 ≤ 2*k*q*p := by
    apply le_of_sq_le_sq _ (by positivity)
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hL)).mp
    rw [h.equation]
    have h₂ := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Q^2)
    have h₃ := mul_le_mul_of_nonneg_right (show Q^2 ≤ p^2 by nlinarith [h.height])
      (by positivity : 0 ≤ k^2*L^2)
    linarith only [mul_le_mul_of_nonneg_left (h₂.trans h₃) (sq_nonneg q)]
  have h₁ : 0 ≤ p+(A+x+t)-2*k*q := by
    linarith [h.t₀,mul_le_mul hk' h.q₁ h.q₀ (by norm_num)]
  have h₂ := mul_nonneg (sub_nonneg.mpr hp) h₁
  have h₃ := mul_nonneg (sub_nonneg.mpr h.bound) (show 0 ≤ A-b by linarith)
  unfold gap
  have hAp : 0 < A := by linarith
  field_simp
  linarith only [h₀,h₂,h₃,h.width]

theorem budget (j : Mode) {c W : ℝ} (h : Projection a.base A p t L q Q ρ)
    (hW : 3.46 ≤ W) (hW' : W ≤ a.top) (hc : c ≤ 1-W/4-(a.loss:ℝ)/A)
    (hp : A+(↑(j.info a).x:ℝ)+t ≤ p) (hl : ((j.info a).m:ℝ) ≤ L)
    (hclose : j = .close → t ≤ 1/5) (hnear : j = .near → 1/5 ≤ t) :
    (↑(j.info a).T:ℝ)*W+(A^2+2*c*A-(↑(j.info a).z:ℝ)*W/π)*(2*arctan (q/Q)) ≤ 2*q*Q := by
  obtain ⟨h₁,h₂,h₃,hx,hm,hk,hk',hw⟩ := coefficients a j
  have hA := h.large
  have hAp : 0 < A := by linarith
  have hv : 0 ≤ 1/A := by positivity
  have hv' : 1/A ≤ 2/15 := by rw [div_le_iff₀ hAp]; linarith
  have hr : (j.info a).InBox W (1/A) q :=
    ⟨valid a j,hW,by rwa [h₂],hv,hv',h.q₀,h.q₁⟩
  have hg := h.constraint (by linarith [a.bounds.2.1]) hx hm hk hk' hw hp hl
  rw [← h₁] at hg
  have hm' : ((j.info a).m:ℝ)^2 ≤ q^2+t^2 := by
    rw [← h.width]
    exact pow_le_pow_left₀ (by linarith) hl 2
  have H := compare a j hW hW' hv hv' h.t₀ h.t₁ h.q₀ h.q₁ hclose hnear hm' hg
  apply one_surplus hr.ranges hA (one_div_mul_cancel hAp.ne') h.t₀ h.t₁ h.q₀ h.q₁ hm'
    h.pos _ (by rwa [h₃]) H
  rw [h.height,h.width]
  linarith only [pow_le_pow_left₀ (by linarith [h.t₀] : 0 ≤ A+((j.info a).x:ℝ)+t) hp 2]

theorem near_ratio (h : Projection a.base A p t L q Q ρ)
    (hp : A+1+t ≤ p) (hl : (a.base:ℝ) ≤ L) : t ≤ √3*q := by
  have hb := a.bounds
  have hg := h.constraint (x := 1) (m := a.base) (k := 1.732051)
    (by linarith [hb.2.1]) (by norm_num) hb.1 (by norm_num) (by norm_num)
    (by linarith only [sq_nonneg (a.base:ℝ)]) hp hl
  have hA := h.large
  have hAp : 0 < A := by linarith
  unfold gap at hg
  field_simp at hg
  by_contra! hn
  have hq : 0 ≤ q := h.q₀
  have h₁ : 1.73205*q ≤ t := (mul_le_mul_of_nonneg_right Collar.sqrt_bounds.1 hq).trans hn.le
  have h₂ : q ≤ 0.58 := by linarith [h.t₁]
  have h₃ : 1.732051*q ≤ t+0.000001 := by linarith
  have h₄ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ A+(1+t) by linarith [h.t₀])
  have h₅ := mul_le_mul_of_nonneg_right hb.2.1 hAp.le
  nlinarith only [hg,h₄,h₅,hA,h.t₁,h.t₀,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.885) hb.1 2,
    pow_le_pow_left₀ hq h₂ 2,pow_le_pow_left₀ h.t₀ h.t₁ 2]

end Projection
end
end GlobalOptimality.Mixed
