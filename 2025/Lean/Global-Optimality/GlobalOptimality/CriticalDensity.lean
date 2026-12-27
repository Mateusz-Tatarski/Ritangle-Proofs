import GlobalOptimality.RadiusCases
import GlobalOptimality.ArcBands

/-! # Critical-radius density estimates -/

namespace GlobalOptimality
noncomputable section
namespace Classes
variable {A : Arrangement} (C : Classes A)

def perimeter := 2*Real.pi*C.R*C.K

theorem perimeter_nonneg : 0 ≤ C.perimeter := by
  have h := C.hR
  exact mul_nonneg (by positivity) C.nonneg.2.2

theorem perimeter_eq : C.R*C.perimeter = 2*C.Q := by
  unfold perimeter Q
  ring

theorem perimeter_le {U : ℝ} (hU : C.R ≤ U) : 2*C.Q ≤ U*C.perimeter := by
  rw [← C.perimeter_eq]
  exact mul_le_mul_of_nonneg_right hU C.perimeter_nonneg

theorem exterior_cost {e : ℝ} (hN : SiteCap C.R (Real.pi*C.R^2+2*e*Real.pi*C.R))
    (hs : C.s < 1/Real.sqrt 2) (hr : C.r^2 ≤ 581/64) :
    1 - C.Q - e*C.perimeter ≤ 2*C.S+32*C.J := by
  have h := C.coverage (SiteCap.two hs) (SiteCap.critical hr) hN
  unfold Q perimeter
  linarith only [h]

/-- Endpoint comparison for the five intervals ending at radius 250. -/
theorem critical_short {U h : ℝ} (hscore : bound ≤ A.score)
    (hs : C.s < 1/Real.sqrt 2) (hr : C.r^2 ≤ 581/64)
    (hN : SiteCap C.R (Real.pi*C.R^2+2*0.086*Real.pi*C.R))
    (hU : C.R ≤ U) (hrepair : h*C.perimeter ≤ 2*C.S)
    (hcheck : (15-30/32)*h + 15/((22/7)*U) > (1-30/32)*0.0514*U+0.086*(30/32)) :
    False := by
  have hU' := C.hR.trans_le hU
  have hK := C.nonneg.2.2
  have hD := C.density_bound hscore
  have hE := C.exterior_cost hN hs hr
  have hQ := C.packing
  have hP := C.perimeter_nonneg
  have hK' : 15/((22/7)*U)*C.perimeter ≤ 30*C.K := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), perimeter]
    have hp : Real.pi*C.R ≤ (22/7)*U :=
      mul_le_mul (by linarith [Real.pi_lt_d6]) hU C.hR.le (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right hp hK]
  have h₁ := mul_le_mul_of_nonneg_right hcheck.le hP
  have h₂ := C.perimeter_le hU
  linarith [delta_bounds.1]

theorem incidence_cost {I : ℝ} (hR : 250 ≤ C.R)
    (hI : I ≤ ((1+5.24/C.R)/5.38)*C.perimeter) :
    4.5*I ≤ 0.855*C.perimeter := by
  have h : 4.5*((1+5.24/C.R)/5.38) ≤ 0.855 := by
    have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5.24) (by norm_num) hR
    calc
      _ ≤ (4.5*((1+5.24/250)/5.38):ℝ) := by gcongr
      _ ≤ _ := by norm_num
  linarith only [hI, mul_le_mul_of_nonneg_right h C.perimeter_nonneg]

/-- The critical-shell incidence argument. U is the density reached by
middle discs and Hf and Hn are the two densities of misses. -/
theorem critical_long {e h I U Hf Hn : ℝ} (hscore : bound ≤ A.score)
    (hR : 250 ≤ C.R) (hI : I ≤ ((1+5.24/C.R)/5.38)*C.perimeter)
    (houter : 1-C.Q-e*C.perimeter ≤ U+Hf+Hn)
    (hfar : 0 ≤ Hf) (hnear : h*C.perimeter ≤ Hn)
    (hsmall : Hn+Hf ≤ 2*C.S)
    (hgrant : 2*U ≤ 60*C.J+27*Hf+9*I) (hm : 0 < 14*h-e-0.855) : False := by
  have hD := C.density_bound hscore
  have hQ := C.packing
  have hcost := C.incidence_cost hR hI
  have hK := C.nonneg.2.2
  have hP : 0 < C.perimeter := by
    by_contra! hp
    have hP := le_antisymm hp C.perimeter_nonneg
    rw [hP] at hnear houter hcost
    have hq := C.perimeter_eq
    rw [hP] at hq
    linarith [delta_bounds.1]
  linarith only [hD, hQ, hcost, hK, houter, hfar, hnear, hsmall, hgrant,
    mul_pos hm hP]

end Classes

theorem arc_margin (b : MovingArc.Band) (h : (b.A:ℝ) < 250) :
    (15-30/32)*b.h + 15/((22/7)*b.upper) >
      (1-30/32)*0.0514*b.upper+0.086*(30/32) := by
  cases b <;> norm_num [MovingArc.Band.A] at h <;>
    norm_num [MovingArc.Band.h, MovingArc.Band.targetMilli, MovingArc.Band.upper]

end
end GlobalOptimality
