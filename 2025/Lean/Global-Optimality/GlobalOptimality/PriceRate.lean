import GlobalOptimality.PriceGeometry

/-! # Rational endpoint tests imply the real density comparison -/
namespace GlobalOptimality.Prices
open Cells Mixed Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {A : Arrangement} {C : Candidate A} {b : Band} {q : Terms} {v : Column}

namespace Window
variable (w : Window C b q v)
include w

theorem endpoint_bounds :
    let h := (b.k:ℝ)/322.23+q.mu
    0 ≤ (v.γ:ℝ) ∧ (v.coeff q:ℝ) ≤ 0 ∧ 0 < (v.reduced:ℝ) ∧ h < 1 ∧
      h+(v.slope q:ℝ)*v.reduced < 1 ∧
      h+(v.slope q:ℝ)*v.base-(q.mu:ℝ)*v.alpha*((v.base:ℝ)/v.reduced-1) < 1 := by
  have ht := w.prices
  simp only [Column.endpoints,decide_eq_true_eq] at ht
  obtain ⟨hg,hs,hr,hh,hf,hl⟩ := ht
  exact ⟨by exact_mod_cast hg,by exact_mod_cast hs,by exact_mod_cast hr,
    by simpa using (Rat.cast_lt (K := ℝ)).mpr hh,by simpa using (Rat.cast_lt (K := ℝ)).mpr hf,
    by simpa using (Rat.cast_lt (K := ℝ)).mpr hl⟩

theorem slope_bound :
    1 - (q.mu:ℝ) + (v.γ/π-2*v.d.c*q.mu*C.classes.r)/C.classes.R -
      4/(π*C.classes.R^2) ≤ (v.slope q:ℝ) := by
  have ⟨hg,hs,_⟩ := w.endpoint_bounds
  obtain ⟨_,_,_,hc,_⟩ := w.applies.main
  have hp := w.mu_pos
  have hR := C.classes.hR
  have hU := hR.trans w.right
  have ha : (v.γ:ℝ)/π-2*v.d.c*q.mu*C.classes.r ≤ v.coeff q := by
    unfold Column.coeff
    push_cast
    exact sub_le_sub (div_le_div_of_nonneg_left hg (by norm_num) pi_gt_d6.le)
      (mul_le_mul_of_nonneg_left w.radius.2 (by positivity))
  have hb : ((v.γ:ℝ)/π-2*v.d.c*q.mu*C.classes.r)/C.classes.R ≤ (v.coeff q:ℝ)/v.U := by
    apply (div_le_div_of_nonneg_right ha hR.le).trans
    rw [div_le_div_iff₀ hR hU]
    exact mul_le_mul_of_nonpos_left w.right.le hs
  have hd : 4/(3.141593*(v.U:ℝ)^2) ≤ 4/(π*C.classes.R^2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul pi_lt_d6.le (pow_le_pow_left₀ hR.le w.right.le 2) (sq_nonneg _) (by norm_num))
  unfold Column.slope
  push_cast
  exact sub_le_sub (add_le_add le_rfl hb) hd

theorem q_bound :
    0.9069*((v.U:ℝ)/(v.U+v.d.u*C.classes.r))^2 ≤ v.reduced := by
  have hu := w.nonneg.1
  have ha := w.radius.1
  have hU := C.classes.hR.trans w.right
  unfold Column.reduced
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by have := C.classes.hs'; positivity)
    (div_le_div_of_nonneg_left hU.le (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left w.radius.2 hu))) 2) (by norm_num)

def rate (w : Window C b q v) : Pricing.Rate C.classes.R b.k v.g where
  v := C.classes.r
  μ := q.mu
  u := v.d.u
  c := v.d.c
  α := v.alpha
  γ := v.γ
  high := v.U
  p := v.slope q
  q₀ := v.base
  q₁ := v.reduced
  v_pos := C.classes.hs'
  μ_pos := w.mu_pos
  u_nonneg := w.nonneg.1
  α_nonneg := w.nonneg.2
  upper := w.right.le
  q₀_bound := by simp [Column.base]
  q₁_bound := w.q_bound
  q₁_pos := w.endpoint_bounds.2.2.1
  slope := w.slope_bound
  zero := w.endpoint_bounds.2.2.2.1
  first := w.endpoint_bounds.2.2.2.2.1
  last := w.endpoint_bounds.2.2.2.2.2

end Window
end
end GlobalOptimality.Prices
