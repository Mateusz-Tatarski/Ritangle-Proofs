import GlobalOptimality.PriceSelect
import GlobalOptimality.MixedPacking

/-! # Validity of the comparison radii and the short-edge coefficient -/
namespace GlobalOptimality.Prices
open Cells Mixed Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {A : Arrangement} {C : Candidate A} {b : Band} {q : Terms} {v : Column}

namespace Window
variable (w : Window C b q v)
include w

theorem parameters :
    0 < (v.L:ℝ) ∧ (v.L:ℝ) < v.U ∧ 0 < (v.a:ℝ) ∧ (v.a:ℝ)^2 ≤ q.low ∧
    ((v.d.domain.i:ℝ) ≤ 8 ∨ (v.d.domain.i:ℝ)^2*q.high ≤ (v.L:ℝ)^2) ∧
    0 < (v.d.domain.j:ℝ) ∧ (v.U:ℝ) ≤ v.d.domain.j*(v.a:ℝ) ∧
    (v.d.t:ℝ)^2*q.high ≤ (v.g:ℝ)^2 ∧
    3*(v.d.scale.base:ℝ)^2+(v.d.u:ℝ)^2 ≤
      2*(v.d.domain.i:ℝ)*(v.d.scale.base-v.d.u) ∧ q.W = v.d.W := by
  have h := w.geometry
  simp only [Column.geometry,decide_eq_true_eq] at h
  obtain ⟨hl,hu,ha,ha',hi,hj,hj',ht,hm,he⟩ := h
  refine ⟨by exact_mod_cast hl,by exact_mod_cast hu,by exact_mod_cast ha,?_,?_,
    by exact_mod_cast hj,?_,?_,?_,he⟩
  · simpa using (Rat.cast_le (K := ℝ)).mpr ha'
  · rcases hi with hi | hi
    · exact Or.inl (by exact_mod_cast hi)
    exact Or.inr (by simpa using (Rat.cast_le (K := ℝ)).mpr hi)
  · simpa using (Rat.cast_le (K := ℝ)).mpr hj'
  · simpa using (Rat.cast_le (K := ℝ)).mpr ht
  simpa using (Rat.cast_le (K := ℝ)).mpr hm

theorem radius : 0 < (v.a:ℝ) ∧ (v.a:ℝ) ≤ C.classes.r :=
  ⟨w.parameters.2.2.1,le_of_sq_le_sq (w.parameters.2.2.2.1.trans w.lo) C.classes.hs'.le⟩

theorem applies : v.d.Applies (C.classes.R/C.classes.r) := by
  obtain ⟨_,_,_,_,hi,hj,hj',_⟩ := w.parameters
  refine ⟨w.fee,?_,Or.inr ?_⟩
  · rw [le_div_iff₀ C.classes.hs']
    rcases hi with hi|hi
    · exact (mul_le_mul_of_nonneg_right hi C.classes.hs'.le).trans w.setup.ratio
    apply le_trans _ w.left
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left w.hi.le (sq_nonneg _)).trans hi
  rw [div_lt_iff₀ C.classes.hs']
  exact w.right.trans_le (hj'.trans (mul_le_mul_of_nonneg_left w.radius.2 hj.le))

theorem sep : Gap C v.d.t := by
  obtain ⟨_,_,_,_,_,_,_,ht,_⟩ := w.parameters
  have hb : (v.d.t:ℝ)*C.classes.r ≤ v.g := by
    apply le_of_sq_le_sq _ w.clearance.1
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left w.hi.le (sq_nonneg _)).trans ht
  intro a d ha hd hn
  exact le_trans (by gcongr) (w.clearance.2 a d ha hd hn)

theorem short :
    let y := (v.d.scale.base:ℝ)*C.classes.r
    (C.classes.R+v.d.u*C.classes.r)^2 ≤ C.classes.R^2+2*C.classes.R*y-3*y^2 := by
  obtain ⟨_,_,_,_,_,_,_,_,hm,_⟩ := w.parameters
  obtain ⟨_,_,_,_,_,_,_,_,_,hu,_⟩ := w.applies.main
  have hi := (le_div_iff₀ C.classes.hs').mp w.applies.box.1
  have h₁ := mul_le_mul_of_nonneg_right hi
    (mul_nonneg (sub_nonneg.mpr hu.le) C.classes.hs'.le)
  dsimp only
  linarith only [h₁,mul_le_mul_of_nonneg_right hm (sq_nonneg C.classes.r)]

theorem nonneg : 0 ≤ (v.d.u:ℝ) ∧ 0 ≤ (v.alpha:ℝ) := by
  obtain ⟨_,_,_,_,_,_,ht,hu,_,_,hc,_⟩ := w.applies.main
  refine ⟨ht.trans hu,?_⟩
  unfold Column.alpha
  push_cast
  positivity

theorem coefficient :
    (v.alpha:ℝ)*((C.classes.R+v.d.u*C.classes.r)^2/C.classes.R^2/√3) ≤ v.d.cost := by
  obtain ⟨hi,_,_,_,_,_,ht,hu,_,_,hc,_⟩ := w.applies.main
  have hi₀ : 0 < (v.d.domain.i:ℝ) := by linarith only [hi]
  have hu₀ := ht.trans hu
  have hR := C.classes.hR
  have hr := C.classes.hs'
  have h₁ : (C.classes.R+v.d.u*C.classes.r)^2/C.classes.R^2 ≤
      (1+(v.d.u:ℝ)/v.d.domain.i)^2 := by
    rw [← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [add_div,div_self hR.ne']
    apply add_le_add le_rfl
    rw [div_le_div_iff₀ hR hi₀]
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mp w.applies.box.1) hu₀]
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h₁ (sqrt_nonneg _)) w.nonneg.2)
  unfold Column.alpha
  push_cast
  have hd : 0 < (1+(v.d.u:ℝ)/v.d.domain.i)^2 := by positivity
  rw [← mul_div_assoc,div_mul_cancel₀ _ hd.ne',div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left Collar.sqrt_bounds.1 hc

end Window
end
end GlobalOptimality.Prices
