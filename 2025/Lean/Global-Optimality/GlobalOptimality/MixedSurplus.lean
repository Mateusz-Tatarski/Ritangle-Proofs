import GlobalOptimality.MixedData

/-! # From the transverse polynomial to the angle charge -/

namespace GlobalOptimality.Mixed
open Real
noncomputable section

set_option maxHeartbeats 1200000

private theorem estimate_atan {q H C u : ℝ} (hq : 0 ≤ q) (hH : 0 < H)
    (hC : 0 ≤ C) (hu : u*(H^2+q^2) ≤ C) :
    C*arctan (q/H)*H ≤ C*q-u*q^3/3 := by
  have ha := Collar.atan_upper (div_nonneg hq hH.le)
  have hb : q/H-(q/H)^3/(3+1.8*(q/H)^2) ≤ q/H-(q/H)^3/(3+3*(q/H)^2) :=
    sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [sq_nonneg (q/H)])) _
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha.trans hb) hC) hH.le).trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg hq 3)]

private theorem coefficient {A c e W z : ℝ} (hA : 0 < A) (hz : 0 ≤ z) (hW : 0 ≤ W)
    (hc : c ≤ 1-W/4-e/A) :
    A^2+2*c*A-z*W/π ≤ A^2+(2-W/2)*A-2*e-0.3183*z*W := by
  have hh : 0.3183*z*W ≤ z*W/π := by
    rw [le_div_iff₀ pi_pos]
    linarith only [mul_le_mul_of_nonneg_left (show 0.3183*π ≤ 1 by linarith [pi_lt_d6])
      (mul_nonneg hz hW)]
  have hp := mul_le_mul_of_nonneg_right hc hA.le
  rw [sub_mul,div_mul_cancel₀ _ hA.ne'] at hp
  linarith only [hh,hp]

variable {x m e z T W v t q A Q c : ℝ}

private theorem radical_upper (h : Ranges x m e z T W v)
    (hA : 7.5 ≤ A) (hv : v*A = 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hm : m^2 ≤ q^2+t^2) {H : ℝ} (hH : 0 < H)
    (hs : H^2 = (A+x+t)^2-q^2-t^2) :
    H ≤ A+x+t-0.39*v*m^2 := by
  have h₁ : H ≤ A+x+t := by nlinarith [sq_nonneg q,sq_nonneg t,h.x₀]
  have h₂ : 0.39*v*(A+x+t+H) ≤ 1 := by
    linarith only [hv,h.v₁,mul_le_mul_of_nonneg_left
      (show x+t+H ≤ A+4 by linarith [h.x₁]) h.v₀]
  have hh := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr h₁)
  have h₃ : m^2 ≤ (A+x+t+H)*(A+x+t-H) := by linarith only [hs,hm]
  linarith only [hh,mul_le_mul_of_nonneg_left h₃ h.v₀]

private theorem cost_nonneg (h : Ranges x m e z T W v) (hA : 7.5 ≤ A) :
    0 ≤ A^2+(2-W/2)*A-2*e-0.3183*z*W := by
  have hW : 0 ≤ W := by linarith [h.W₀]
  nlinarith only [h.e₁,h.W₁,mul_le_mul_of_nonneg_right h.z₁ hW,
    mul_nonneg (show 0 ≤ 2-W/2 by linarith [h.W₁]) (show 0 ≤ A by linarith),
    pow_le_pow_left₀ (by norm_num) hA 2]

private theorem ratio_lower (h : Ranges x m e z T W v)
    (hv : v*A = 1) (ht : 0 ≤ t) {H : ℝ}
    (hs : H^2 = (A+x+t)^2-q^2-t^2) :
    (1-(2*x-2+2*t+W/2)*v)*(H^2+q^2) ≤ A^2+(2-W/2)*A-2*e-0.3183*z*W := by
  let S := 2*x-2+2*t+W/2
  have hx : 0 ≤ x := by linarith [h.x₀]
  have hW : 0 ≤ W := by linarith [h.W₀]
  have hS : 1.5 ≤ S := by unfold S; linarith [h.W₀,h.x₀]
  have he : x^2+2*x*t+2*e+0.3183*z*W ≤ 2*(x+t)*S := by
    have hx' := pow_le_pow_left₀ hx h.x₁ 2
    have ht' := mul_le_mul_of_nonneg_right h.x₁ ht
    have h₁ := mul_le_mul_of_nonneg_left hS (add_nonneg hx ht)
    linarith only [hx',ht',h₁,h.x₀,ht,h.e₁,mul_le_mul_of_nonneg_right h.z₁ hW,h.W₁]
  have hp : 0 ≤ S*v*(x^2+2*x*t) :=
    mul_nonneg (mul_nonneg (by linarith) h.v₀) (by positivity)
  rw [hs]
  change (1-S*v)*_ ≤ _
  have eq : S*v*A = S := by rw [mul_assoc,hv,mul_one]
  linarith only [hp,he,congrArg (fun y => y*(A+2*(x+t))) eq,
    show S*A = (2*x-2+2*t+W/2)*A from rfl]

theorem one_surplus (h : Ranges x m e z T W v)
    (hA : 7.5 ≤ A) (hv : v*A = 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 2) (hm : m^2 ≤ q^2+t^2) (hQ : 0 < Q)
    (hQ' : (A+x+t)^2-q^2-t^2 ≤ Q^2) (hc : c ≤ 1-W/4-e/A)
    (hg : 0 ≤ G x m e z T W v t q) :
    T*W+(A^2+2*c*A-z*W/π)*(2*arctan (q/Q)) ≤ 2*q*Q := by
  let H := √((A+x+t)^2-q^2-t^2)
  have hp : 0 < (A+x+t)^2-q^2-t^2 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num) (show 8 ≤ A+x+t by linarith [h.x₀]) 2,
      pow_le_pow_left₀ hq hq' 2,pow_le_pow_left₀ ht ht' 2]
  have hH : 0 < H := sqrt_pos.mpr hp
  have hs : H^2 = (A+x+t)^2-q^2-t^2 := sq_sqrt hp.le
  have hHQ := le_of_sq_le_sq (hs.le.trans hQ') hQ.le
  have h₁ := radical_upper h hA hv ht ht' hm hH hs
  let C := A^2+(2-W/2)*A-2*e-0.3183*z*W
  have hC : 0 ≤ C := cost_nonneg h hA
  have ha := estimate_atan hq hH hC (ratio_lower h hv ht hs)
  have hW : 0 ≤ W := by linarith [h.W₀]
  have hc' : A^2+2*c*A-z*W/π ≤ C := coefficient (by linarith) h.z₀ hW hc
  have hm' := mul_le_mul_of_nonneg_right hc'
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (arctan_nonneg.mpr (div_nonneg hq hQ.le)))
  have hu := mul_le_mul_of_nonneg_left (arctan_mono (div_le_div_of_nonneg_left hq hH hHQ)) hC
  suffices T*W+C*(2*arctan (q/H)) ≤ 2*q*H by
    linarith only [this,hm',hu,mul_le_mul_of_nonneg_left hHQ hq]
  apply le_of_mul_le_mul_right _ hH
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg h.T₀ hW)
  have h₃ := mul_nonneg hg (show 0 ≤ A by linarith)
  have hv' : v^2*A = v := by rw [sq,mul_assoc,hv,mul_one]
  unfold G at h₃
  unfold C at ha ⊢
  simp only [mul_add,add_mul,mul_sub,sub_mul] at h₃
  linear_combination 2*ha + h₂ + h₃ - 2*q*hs +
    (2*q*(x^2+2*x*t+2*e+3183/10000*z*W-2*q^2/3)-T*W*(x+t))*hv +
    (39/100*T*W*m^2-2*q^3*(2*x-2+2*t+W/2)/3)*hv'

end
end GlobalOptimality.Mixed
