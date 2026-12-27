import GlobalOptimality.Interior

/-! # Angular error in terms of the squared sides

Let L be the minimum allowed squared side. With the two adjacent
sides fixed, first set the opposite squared side to L. A double-angle
comparison controls the loss from π/3. Increasing the opposite side
then restores at least its increment divided by twice the doubled area.
-/

namespace GlobalOptimality.Interior
open Real Set
noncomputable section
set_option maxHeartbeats 1000000

private theorem cos_difference {x y : ℝ} (h : x < y) :
    ∃ t ∈ Ioo x y, cos x-cos y = sin t*(y-x) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope cos (fun x => -sin x)
    h continuous_cos.continuousOn (fun x _ => hasDerivAt_cos x)
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  exact ⟨t,ht,by linarith⟩

private theorem base_estimate {w L u : ℝ} (hL : 0 < L) (hu : 0 ≤ u)
    (hw : 0 ≤ w) (_hw' : w ≤ π/2) (hc : 4*L*cos w^2 ≤ L+u) (hu' : u ≤ L) :
    L*(π/3-w) ≤ 0.092*π*u := by
  have h : π/4 ≤ w := by
    by_contra! hn
    have he := strictAntiOn_cos (show w ∈ Icc 0 π from ⟨hw,by linarith [pi_pos]⟩)
      (show π/4 ∈ Icc 0 π from ⟨by positivity,by linarith [pi_pos]⟩) hn
    rw [cos_pi_div_four] at he
    have hh := pow_lt_pow_left₀ he (by positivity) (by decide : (2:ℕ) ≠ 0)
    rw [div_pow,sq_sqrt (by norm_num)] at hh
    linarith only [mul_lt_mul_of_pos_left hh hL,hc,hu']
  rcases lt_or_ge w (π/3) with ha|ha
  · obtain ⟨t,ht,he⟩ := cos_difference (show 2*w < 2*(π/3) by linarith)
    have ht' : 0.866 ≤ sin t := by
      rw [← sin_pi_sub]
      exact (show (0.866:ℝ) ≤ sin (π/3) by linarith [sin_60]).trans
        (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
          (by linarith [ht.1]) (by linarith [ht.2]))
    rw [cos_two_mul,cos_two_mul,cos_pi_div_three] at he
    have h₁ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ht' (show 0 ≤ 2*(π/3)-2*w by linarith)) hL.le
    linarith only [congrArg (fun z => L*z) he,h₁,hc,
      mul_le_mul_of_nonneg_right pi_gt_d4.le hu,hu]
  exact (mul_nonpos_of_nonneg_of_nonpos hL.le (sub_nonpos.mpr ha)).trans (by positivity)

private theorem adjacent {U V L : ℝ} (hL : 0 < L) (hU : 0 < U) (hV : 0 < V)
    (hu : L ≤ U^2) (hv : L ≤ V^2) (he : U^2+V^2 ≤ 3*L) :
    ∃ w ∈ Icc 0 (π/2), 2*(U*V)*cos w = U^2+V^2-L ∧
      L*(π/3-w) ≤ 0.092*π*(U^2+V^2-2*L) := by
  let A := U^2+V^2-L
  let f := A/(2*(U*V))
  have hA : 0 < A := by unfold A;linarith
  have h₁ : 4*L*f^2 ≤ A := by
    have hk : L*A ≤ (U*V)^2 := by
      unfold A
      linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
    unfold f
    field_simp
    linarith only [hk]
  have hf : 0 ≤ f := by unfold f;positivity
  have hf' : f ≤ 1 := by
    by_contra! h
    have ha : A ≤ 2*L := by unfold A;linarith
    nlinarith only [ha,h₁,mul_lt_mul_of_pos_left
      (show 1 < f^2 by nlinarith) hL,hL]
  let w := arccos f
  have hw : 0 ≤ w := arccos_nonneg _
  have hw' : w ≤ π/2 := arccos_le_pi_div_two.mpr hf
  have hcos : cos w = f := cos_arccos (by linarith) hf'
  refine ⟨w,⟨hw,hw'⟩,?_,base_estimate hL (by linarith) hw hw' ?_ (by linarith)⟩
  · rw [hcos]
    exact mul_div_cancel₀ _ (by positivity : 2*(U*V) ≠ 0)
  rw [hcos]
  unfold A at h₁
  linarith

theorem angular_excess {U V L x θ : ℝ} (hL : 0 < L) (hU : 0 < U) (hV : 0 < V)
    (hu : L ≤ U^2) (hv : L ≤ V^2) (hx : L ≤ x) (he : U^2+V^2 ≤ 3*L)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ π/2)
    (hc : 2*(U*V)*cos θ = U^2+V^2-x)
    (hD : U*V*sin θ ≤ 0.931*L) :
    L/3-0.092*(U^2+V^2+x-3*L)+0.262*(x-L) ≤ L*(θ/π) := by
  obtain ⟨w,hw,hcos,hw'⟩ := adjacent hL hU hV hu hv he
  have hwθ : w ≤ θ := by
    by_contra! h
    have ht := strictAntiOn_cos (show θ ∈ Icc 0 π from ⟨hθ,by linarith [pi_pos]⟩)
      (show w ∈ Icc 0 π from ⟨hw.1,by linarith [hw.2,pi_pos]⟩) h
    linarith only [mul_lt_mul_of_pos_left ht (by positivity : 0 < 2*(U*V)),hcos,hc,hx]
  have hb : x-L ≤ 2*(0.931*L)*(θ-w) := by
    rcases hwθ.eq_or_lt with ha|ha
    · rw [ha] at hcos ⊢
      linarith
    obtain ⟨t,ht,ht'⟩ := cos_difference ha
    have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1,pi_pos,hw.1]) hθ' ht.2.le
    have hd := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ U*V)).trans hD
    linarith only [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hwθ),hcos,hc,
      congrArg (fun t => U*V*t) ht']
  apply (mul_le_mul_iff_left₀ pi_pos).mp
  rw [mul_assoc L,div_mul_cancel₀ _ pi_pos.ne']
  linarith only [hw',hb,mul_le_mul_of_nonneg_right pi_lt_d4.le (sub_nonneg.mpr hx),
    mul_nonneg hL.le (sub_nonneg.mpr hwθ)]

end
end GlobalOptimality.Interior
