import GlobalOptimality.FaceCharges
import GlobalOptimality.MixedOne

/-! # Reducing the two-large face to its symmetric position

First decrease the altitude with horizontal coordinate fixed. Then
keep the nearer distance fixed and decrease the horizontal offset.
-/

namespace GlobalOptimality.Mixed
open Real Set
noncomputable section
set_option maxHeartbeats 1200000

def remainder (H C x y : ℝ) :=
  2*H*y-C*(arctan (y/(H-x))+arctan (y/(H+x)))

private theorem positive_slope {a C y : ℝ} (ha : 0 < a) (_hC : 0 ≤ C)
    (hd : C ≤ a^2+y^2) : C*(1/(1+(y/a)^2)*(1/a)) ≤ a := by
  field_simp
  exact hd

private theorem vertical {H C x l y : ℝ} (hx : 0 ≤ x) (hx' : x < H) (hC : 0 ≤ C)
    (hl : 0 < l) (hy : l ≤ y) (hd : C ≤ (H-x)^2+l^2) :
    remainder H C x l ≤ remainder H C x y := by
  let f := remainder H C x
  have h₁ := sub_pos.mpr hx'
  have h₂ : 0 < H+x := by linarith
  have hder (z : ℝ) : HasDerivAt f
      (2*H-C*(1/(1+(z/(H-x))^2)*(1/(H-x))+1/(1+(z/(H+x))^2)*(1/(H+x)))) z := by
    have d₁ := (hasDerivAt_arctan _).comp z ((hasDerivAt_id' z).div_const (H-x))
    have d₂ := (hasDerivAt_arctan _).comp z ((hasDerivAt_id' z).div_const (H+x))
    convert ((hasDerivAt_id' z).const_mul (2*H)).sub ((d₁.add d₂).const_mul C) using 1
    · rfl
    · simp
  have hm : MonotoneOn f (Ici l) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun z _ => (hder z).continuousAt.continuousWithinAt
    · exact fun z _ => (hder z).differentiableAt.differentiableWithinAt
    intro z hz
    rw [(hder z).deriv]
    have hz' : l ≤ z := interior_subset hz
    have h₃ : C ≤ (H-x)^2+z^2 := hd.trans (by nlinarith)
    have h₄ : C ≤ (H+x)^2+z^2 := by nlinarith
    linarith only [positive_slope h₁ hC h₃, positive_slope h₂ hC h₄]
  exact hm (mem_Ici.mpr le_rfl) hy hy

private theorem slope {H B C x : ℝ} (hh : 0 < H)
    (hx : 0 ≤ x) (hx' : x < H) (hB : H < B) :
    let Y := √(B^2-(H-x)^2)
    HasDerivAt (fun t => remainder H C t (√(B^2-(H-t)^2)))
      (2*H*((H-x)*((H+x)^2+Y^2)-C*(H+x))/(Y*((H+x)^2+Y^2))) x := by
  intro Y
  have hm := sub_pos.mpr hx'
  have hp : 0 < H+x := by linarith
  have hY : 0 < B^2-(H-x)^2 := by nlinarith
  have hY' : 0 < Y := sqrt_pos.mpr hY
  let f := fun t => √(B^2-(H-t)^2)
  have dy : HasDerivAt f ((H-x)/Y) x := by
    convert ((((hasDerivAt_id' x).const_sub H).pow 2).const_sub (B^2)).sqrt hY.ne' using 1
    simp only [Y,Pi.pow_apply]
    ring
  have da : HasDerivAt (fun t => arctan (f t/(H-t))) (1/Y) x := by
    have hd := (hasDerivAt_arctan _).comp x (dy.fun_div ((hasDerivAt_id' x).const_sub H) hm.ne')
    convert hd using 1 <;> try rfl
    change 1/Y = 1/(1+(Y/(H-x))^2)*(((H-x)/Y*(H-x)-Y*(-1))/(H-x)^2)
    field_simp
    ring
  have db : HasDerivAt (fun t => arctan (f t/(H+t)))
      (((H-x)*(H+x)-Y^2)/(Y*((H+x)^2+Y^2))) x := by
    have hd := (hasDerivAt_arctan _).comp x (dy.fun_div ((hasDerivAt_id' x).const_add H) hp.ne')
    convert hd using 1 <;> try rfl
    change _ = 1/(1+(Y/(H+x))^2)*(((H-x)/Y*(H+x)-Y*1)/(H+x)^2)
    field_simp
  convert (dy.const_mul (2*H)).sub ((da.add db).const_mul C) using 1
  · rfl
  · field_simp
    ring

theorem projection {H B C x y : ℝ} (hh : 0 < H) (hx : 0 ≤ x) (hx' : x < H)
    (hy : 0 < y) (hB : H < B) (hC : 0 ≤ C) (hD : C < B^2)
    (hc : C ≤ 2*H*(H-x)) (hd : B^2 ≤ (H-x)^2+y^2) :
    2*H*√(B^2-H^2)-2*C*arctan (√(B^2-H^2)/H) ≤ remainder H C x y := by
  let f := fun t => remainder H C t (√(B^2-(H-t)^2))
  have hd' (t : ℝ) (ht : t ∈ Icc 0 x) := slope (C := C) hh ht.1 (ht.2.trans_lt hx') hB
  have hm : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd' t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd' t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have ht' : t ∈ Icc 0 x := interior_subset ht
    obtain ⟨hl,hu⟩ := ht'
    rw [(hd' t ⟨hl,hu⟩).deriv]
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (by positivity)
    have hp : 0 < B^2-(H-t)^2 := by nlinarith
    rw [sq_sqrt hp.le]
    have he : C ≤ 2*H*(H-t) := by nlinarith
    linarith only [mul_nonneg (sub_nonneg.mpr he) hl,
      mul_nonneg (sub_nonneg.mpr hD.le) (sub_nonneg.mpr (hu.trans hx'.le))]
  have hY : 0 < B^2-(H-x)^2 := by nlinarith
  have hv := vertical hx hx' hC (sqrt_pos.mpr hY)
    ((sqrt_le_iff).mpr ⟨hy.le,by linarith⟩) (by rw [sq_sqrt hY.le]; linarith)
  have hu : f 0 ≤ _ := (hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx).trans hv
  simp only [f,remainder,sub_zero,add_zero] at hu ⊢
  linarith only [hu]

end
end GlobalOptimality.Mixed
