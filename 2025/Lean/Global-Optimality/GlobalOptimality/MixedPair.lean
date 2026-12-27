import GlobalOptimality.MixedFee

/-! # Short-edge charges and the two large corners -/

namespace GlobalOptimality.Mixed
open Real FaceCharges
noncomputable section

namespace Fee
set_option maxHeartbeats 800000
variable {d : Fee} {A H : ℝ} {a Z : ℚ}

def Third (d : Fee) (a Z : ℚ) := (a = 1 ∧ Z = d.W) ∨ (a = d.scale.base ∧ Z = 0)

private theorem Third.bounds (h : d.Applies A) (j : d.Third a Z) :
    (d.scale.base:ℝ) ≤ a ∧ (a:ℝ) ≤ 1 ∧ 0 ≤ (Z:ℝ) ∧ (Z:ℝ) ≤ 3.81 := by
  have hb := d.scale.bounds
  rcases j with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [Rat.cast_one]
    exact ⟨by linarith [hb.2.1],le_rfl,by linarith [h.main.2.1],h.main.2.2.1.trans hb.2.2.1⟩
  · norm_num
    linarith [hb.2.1]

private theorem initial_endpoints (h : d.Applies A) (j : d.Third a Z) :
    0 ≤ surplus (A+a) (A^2+2*d.c*A-Z/π) Z d.cost 1 (A+d.u) (A+d.t) ∧
    0 ≤ surplus (A+a) (A^2+2*d.c*A-Z/π) Z 0 1 (A+d.u) (A+d.u) := by
  obtain ⟨_,_,_,hc,_,_,ht,hu,_,hb,_⟩ := h.main
  obtain ⟨ha,_,hz,hz'⟩ := j.bounds h
  have h₀ := h.test
  simp only [certified,Bool.and_eq_true] at h₀
  have h₁ : d.atEnd a Z d.t d.cost = true ∧ d.atEnd a Z d.u 0 = true := by
    rcases j with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨h₀.1.1.1.1.2,h₀.1.1.2⟩
    exact ⟨h₀.1.1.1.2,h₀.1.2⟩
  have hm := ht.trans hu
  have hb' := hb.trans_le ha
  refine ⟨Endpoint.bound (e := ⟨a,d.c,Z,d.t,d.u,d.cost⟩) h₁.1 h.box h.large hc hz hz'
      ht (hu.trans_lt hb'),?_⟩
  simpa only [Rat.cast_zero] using Endpoint.bound (e := ⟨a,d.c,Z,d.u,d.u,0⟩)
    h₁.2 h.box h.large hc hz hz' hm hb'

private theorem base_endpoint (h : d.Applies A) :
    0 ≤ surplus (A+(1:ℝ)) (A^2+2*d.c*A-d.W/π) d.W 0 1 (A+d.u) (A+d.scale.base) := by
  obtain ⟨_,h₀,h₁,hc,_⟩ := h.main
  have hb := d.scale.bounds
  have ht := h.test
  simp only [certified,Bool.and_eq_true] at ht
  simpa only [Rat.cast_zero,Rat.cast_one] using Endpoint.bound
    (e := ⟨1,d.c,d.W,d.scale.base,d.u,0⟩) ht.2 h.box h.large hc
    (by linarith) (h₁.trans hb.2.2.1) (by linarith [hb.1]) (by norm_num; linarith [hb.2.1])

private theorem allowance (h : d.Applies A) (j : d.Third a Z)
    (hl : A+d.t ≤ H) (hu : H ≤ A+d.scale.base)
    (hD : 0 < (A+a)^2-(A^2+2*d.c*A-Z/π)) :
    Z+2*d.cost*max 0 ((A+d.u)^2-H^2)+
      2*(A^2+2*d.c*A-Z/π)*arctan (√((A+a)^2-H^2)/H) ≤ 2*H*√((A+a)^2-H^2) := by
  obtain ⟨_,_,_,hc,hc',_,ht,ht',hcu,hb,hp,hp',_⟩ := h.main
  obtain ⟨ha,ha',hz,hz'⟩ := j.bounds h
  obtain ⟨he,he'⟩ := initial_endpoints h j
  have hA := h.large
  have h₀ : 0 < A+d.t := by linarith
  have h₁ : (A+d.u)^2 < (A+a)^2 := by nlinarith
  have h₂ : (A+a)^2 < 2*(A+d.t)^2 := by
    have h₃ := pow_le_pow_left₀ (by linarith : 0 ≤ A+(a:ℝ))
      (show A+(a:ℝ) ≤ A+1 by linarith) 2
    nlinarith
  rcases le_total H (A+(d.u:ℝ)) with hh|hh
  · let F := surplus (A+a) (A^2+2*d.c*A-Z/π) Z ((d.cost:ℝ)*100/73) 0.73 (A+d.u)
    have hs : 0 ≤ F (A+d.t) := by
      unfold F surplus
      unfold surplus at he
      linarith only [he]
    have hs' : 0 ≤ F (A+d.u) := by
      simpa only [F,surplus,sub_self,mul_zero,sub_zero] using he'
    have H' := surplus_nonneg hD (by linarith only [hp'] : (d.cost:ℝ)*100/73 ≤ 0.18)
      (by norm_num : (0:ℝ) ≤ 0.73) (by norm_num) h₀ h₁ h₂ hs hs' ⟨hl,hh⟩
    rw [max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ (h₀.le.trans hl) hh 2))]
    unfold surplus at H'
    linarith only [H']
  rw [max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ (by linarith) hh 2)),mul_zero,add_zero]
  rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [Rat.cast_one] at hD he' ⊢
    have hs : (A+(d.scale.base:ℝ))^2 < (A+1)^2 := by nlinarith [d.scale.bounds.2.1]
    have hs' : (A+1)^2 < 2*(A+d.u)^2 := by nlinarith
    have H' := surplus_nonneg (u := A+d.u) (Z := (d.W:ℝ)) hD (by norm_num : (0:ℝ) ≤ 0.18)
      (by norm_num : (0:ℝ) ≤ 0.73) (by norm_num) (show 0 < A+d.u by linarith)
      hs hs' (by simpa [surplus] using he') (by simpa [surplus] using base_endpoint h) ⟨hh,hu⟩
    unfold surplus at H'
    linarith only [H']
  rw [Rat.cast_zero,zero_div,sub_zero,zero_add]
  have hH : 0 < H := h₀.trans_le hl
  have hH' : A^2+2*d.c*A ≤ H^2 := by nlinarith
  let Y := √((A+(d.scale.base:ℝ))^2-H^2)
  have hy : 0 ≤ Y := sqrt_nonneg _
  have hs := mul_le_mul hH' (arctan_le_self (div_nonneg hy hH.le))
    (arctan_nonneg.mpr (div_nonneg hy hH.le)) (sq_nonneg H)
  have hid : H^2*(Y/H) = H*Y := by field_simp
  change 2*(A^2+2*d.c*A)*arctan (Y/H) ≤ 2*H*Y
  linarith only [hs,hid]

theorem scalar_pair (h : d.Applies A) (j : d.Third a Z) {x y : ℝ}
    (hl : A+d.t ≤ H) (hu : H < A+d.scale.base)
    (hx : 0 ≤ x) (hx' : x ≤ 2) (hy : 0 < y)
    (hd : (A+a)^2 ≤ (H-x)^2+y^2) :
    Z+2*d.cost*max 0 ((A+d.u)^2-H^2)+
      (A^2+2*d.c*A-Z/π)*(arctan (y/(H-x))+arctan (y/(H+x))) ≤ 2*H*y := by
  obtain ⟨_,_,_,hc,hc',_,ht,_⟩ := h.main
  obtain ⟨ha,ha',hz,hz'⟩ := j.bounds h
  have hA := h.large
  have h₁ := d.scale.bounds.1
  have hp : 0 < H := by linarith
  have h₂ : 0 ≤ (Z:ℝ)/π := div_nonneg hz pi_pos.le
  have h₃ : (Z:ℝ)/π ≤ 2 := (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])
  let C := A^2+2*d.c*A-Z/π
  have hC : 0 ≤ C := by unfold C; nlinarith
  have hD : C < (A+a)^2 := by unfold C; nlinarith
  have he : C ≤ 2*H*(H-x) := by unfold C; nlinarith [show A ≤ H by linarith]
  have hm := projection hp hx (by linarith) hy (hu.trans_le (by linarith)) hC hD he hd
  have hn := allowance h j hl hu.le (sub_pos.mpr hD)
  unfold remainder C at hm
  linarith only [hm,hn]

end Fee
end
end GlobalOptimality.Mixed
