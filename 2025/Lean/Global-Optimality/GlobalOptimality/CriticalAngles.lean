import GlobalOptimality.ArcNeighbours
import GlobalOptimality.ArcOwners

/-! # Angular comparison for two sites near a middle disc

Distances in this module are measured in units of the middle radius.
The two angle functions correspond to deviation towards a site and
the separation of two neighbouring disc centres. -/

namespace GlobalOptimality.Critical

open Real Set MovingArc

noncomputable section

def cosine (a b p : ℝ) : ℝ := (a^2 + b^2 - p^2)/(2*a*b)
def angle (a b p : ℝ) : ℝ := arccos (cosine a b p)
def φ (a d : ℝ) : ℝ := angle a d 1
def Γ (a b : ℝ) : ℝ := angle a b 2

theorem angle_symm (a b p : ℝ) : angle a b p = angle b a p := by
  unfold angle cosine
  congr 1
  ring

theorem cosine_bounds {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |a-b| ≤ p) (h' : p < a+b) :
    -1 < cosine a b p ∧ cosine a b p ≤ 1 := by
  have h0 : 0 ≤ p := (abs_nonneg _).trans h
  have h1 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h1
  have h2 := pow_lt_pow_left₀ h' h0 (by decide : 2 ≠ 0)
  unfold cosine
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

set_option maxHeartbeats 600000 in
theorem angle_deriv {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |a-b| < p) (h' : p < a+b) :
    HasDerivAt (fun t => angle t b p)
      (-(a^2+p^2-b^2)/(2*a^2*b*√(1-cosine a b p ^ 2))) a := by
  obtain ⟨hl,_⟩ := cosine_bounds ha hb h.le h'
  have hu : cosine a b p < 1 := by
    unfold cosine
    rw [div_lt_iff₀ (by positivity)]
    have h0 := pow_lt_pow_left₀ h (abs_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs] at h0
    nlinarith
  have hp : 0 < 1-cosine a b p ^ 2 := by nlinarith
  have h1 := (((hasDerivAt_id' a).pow 2).add_const (b^2)).sub_const (p^2)
  have h2 := ((hasDerivAt_id' a).const_mul 2).mul_const b
  have h3 := h1.fun_div h2 (by positivity)
  have h4 := (hasDerivAt_arccos hl.ne' hu.ne).comp a h3
  convert h4 using 1
  · rfl
  · norm_num [Pi.pow_apply]
    unfold cosine at hp ⊢
    field_simp
    ring

theorem phi_deriv {a d : ℝ} (ha : 2 ≤ a) (hd : 1 < d) (hd' : d^2 ≤ 2)
    (hac : a < d+1) : deriv (fun t => φ t d) a ≤ -(1/2) := by
  have ha0 : 0 < a := by linarith
  have hd0 : 0 < d := by linarith
  have hdu : d ≤ 1.415 := by nlinarith
  have h1 : |a-d| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have h2 : 1 < a+d := by linarith
  have h3 := angle_deriv ha0 hd0 h1 h2
  change deriv (fun t => angle t d 1) a ≤ _
  rw [h3.deriv]
  have hp : 0 < 1-cosine a d 1 ^ 2 := by
    obtain ⟨hl,_⟩ := cosine_bounds ha0 hd0 h1.le h2
    have hu : cosine a d 1 < 1 := by
      unfold cosine
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have h4 : a*√(1-cosine a d 1 ^ 2) ≤ 1 := by
    rw [← sq_le_sq₀ (by positivity) (by norm_num), mul_pow, Real.sq_sqrt hp.le]
    unfold cosine
    field_simp
    nlinarith [sq_nonneg (a^2-d^2-1)]
  have h5 : a^2*d*√(1-cosine a d 1 ^ 2) ≤ a*d := by
    nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ a*d by positivity)]
  have h6 : a*d ≤ a^2-1 := by
    nlinarith [mul_nonneg (show 0 ≤ a-2 by linarith) (show 0 ≤ a+2-d by linarith)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem gamma_cos {a b : ℝ} (ha : 2 ≤ a) (ha' : a ≤ 2.5) (hb : 2 ≤ b) (hb' : b ≤ 2.5) :
    0 ≤ cosine a b 2 ∧ cosine a b 2 ≤ 0.68 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  unfold cosine
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have h1 : 0 ≤ (2.5-a)*(2.5+a-1.36*b) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (2.5-b)*(2.5+b-1.36*2.5) := mul_nonneg (by linarith) (by linarith)
    nlinarith

theorem gamma_deriv {a b : ℝ} (ha : 2 ≤ a) (ha' : a ≤ 2.5) (hb : 2 ≤ b) (hb' : b ≤ 2.5) :
    -(1/2) ≤ deriv (fun t => Γ t b) a := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : |a-b| < 2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have h2 : 2 < a+b := by linarith
  have h3 := angle_deriv ha0 hb0 h1 h2
  change _ ≤ deriv (fun t => angle t b 2) a
  rw [h3.deriv]
  obtain ⟨hl,hu⟩ := gamma_cos ha ha' hb hb'
  have h4 : 0.7 ≤ √(1-cosine a b 2 ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by nlinarith)]
    nlinarith
  have h5 : 1 ≤ b*√(1-cosine a b 2 ^ 2) := by
    nlinarith [mul_le_mul ha h4 (by norm_num) ha0.le,
      mul_le_mul hb h4 (by norm_num) hb0.le]
  have h6 : 0 < √(1-cosine a b 2 ^ 2) := by linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg a)]


set_option maxHeartbeats 800000 in
theorem shrink {a b d : ℝ} (ha : 2 ≤ a) (ha' : a ≤ d+1) (hb : 2 ≤ b) (hb' : b ≤ 2.5)
    (hd : 1 < d) (hd' : d^2 ≤ 2) :
    Γ 2 b - φ 2 d ≤ Γ a b - φ a d := by
  have hdu : d ≤ 1.415 := by nlinarith
  let f := fun t => Γ t b - φ t d
  have hd₀ : 0 < d := by linarith
  have hb₀ : 0 < b := by linarith
  have hc : ContinuousOn f (Icc 2 a) := by
    unfold f Γ φ angle cosine
    have h₁ : ContinuousOn (fun t => (t^2+b^2-2^2)/(2*t*b)) (Icc 2 a) := by
      apply ContinuousOn.div
      · exact (((continuous_id.pow 2).add continuous_const).sub continuous_const).continuousOn
      · exact ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      · intro t ht
        have h : 0 < t := by linarith [ht.1]
        change 2*t*b ≠ 0
        positivity
    have h₂ : ContinuousOn (fun t => (t^2+d^2-1^2)/(2*t*d)) (Icc 2 a) := by
      apply ContinuousOn.div
      · exact (((continuous_id.pow 2).add continuous_const).sub continuous_const).continuousOn
      · exact ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      · intro t ht
        have h : 0 < t := by linarith [ht.1]
        change 2*t*d ≠ 0
        positivity
    exact (continuous_arccos.comp_continuousOn h₁).sub (continuous_arccos.comp_continuousOn h₂)
  have hmono : MonotoneOn f (Icc 2 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have h₁ : |t-b| < 2 := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have h₂ : |t-d| < 1 := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
      exact ((angle_deriv ht0 hb₀ h₁ (by linarith [ht.1])).sub
        (angle_deriv ht0 hd₀ h₂ (by linarith [ht.1]))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have h₁ : |t-b| < 2 := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have h₂ : |t-d| < 1 := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have hg : DifferentiableAt ℝ (fun t => Γ t b) t :=
        (angle_deriv ht0 hb₀ h₁ (by linarith [ht.1])).differentiableAt
      have hf : DifferentiableAt ℝ (fun t => φ t d) t :=
        (angle_deriv ht0 hd₀ h₂ (by linarith [ht.1])).differentiableAt
      change 0 ≤ deriv ((fun t => Γ t b) - (fun t => φ t d)) t
      rw [deriv_sub hg hf]
      exact sub_nonneg.mpr ((phi_deriv ht.1.le hd hd' (by linarith [ht.2])).trans
        (gamma_deriv ht.1.le (by linarith [ht.2]) hb hb'))
  exact hmono ⟨le_rfl,ha⟩ ⟨ha,le_rfl⟩ ha

theorem pair_angle {a b d e γ : ℝ} (ha : 2 ≤ a) (ha' : a ≤ d+1)
    (hb : 2 ≤ b) (hb' : b ≤ e+1)
    (hd : 1 < d) (hd' : d^2 ≤ 2) (he : 1 < e) (he' : e^2 ≤ 2)
    (h : Γ a b ≤ γ+φ a d+φ b e) :
    π/3 ≤ γ+φ 2 d+φ 2 e := by
  have h1 := shrink ha ha' hb (by nlinarith) hd hd'
  have h2 := shrink hb hb' (show (2:ℝ) ≤ 2 by norm_num) (by norm_num) he he'
  have h3 : Γ 2 2 = π/3 := by
    unfold Γ angle cosine
    rw [show ((2:ℝ)^2+2^2-2^2)/(2*2*2) = 1/2 by norm_num, ← cos_pi_div_three,
      arccos_cos (by positivity) (by linarith [pi_pos])]
  have h4 : Γ b 2 = Γ 2 b := angle_symm _ _ _
  linarith

/-- Conversion of an actual distance to a bound on the angular difference. -/
theorem cos_distance {r : ℝ} (hr : 0 < r) {x y : ℂ} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (p : ℝ) :
    cosine (‖x‖/r) (‖y‖/r) p - cos (x.arg-y.arg) =
      (dist x y ^ 2-(p*r)^2)/(2*‖x‖*‖y‖) := by
  rw [polar_sq,polarSq,cosine]
  field_simp
  ring

theorem pair_necessary {r : ℝ} (hr : 0 < r) {P Q x y : ℂ}
    (hP : r < ‖P‖) (hQ : r < ‖Q‖)
    (hP' : ‖P‖^2 ≤ 2*r^2) (hQ' : ‖Q‖^2 ≤ 2*r^2)
    (hx : 2*r ≤ ‖x‖) (hy : 2*r ≤ ‖y‖)
    (hxp : dist x P ≤ r) (hyq : dist y Q ≤ r) (hxy : 2*r ≤ dist x y) :
    π/3 ≤ arccos (cos (P.arg-Q.arg)) + φ 2 (‖P‖/r) + φ 2 (‖Q‖/r) := by
  have hx0 : 0 < ‖x‖ := by linarith
  have hy0 : 0 < ‖y‖ := by linarith
  have hp0 := hr.trans hP
  have hq0 := hr.trans hQ
  have h₁ : 2 ≤ ‖x‖/r := (le_div_iff₀ hr).mpr hx
  have h₂ : 2 ≤ ‖y‖/r := (le_div_iff₀ hr).mpr hy
  have h₃ : ‖x‖/r ≤ ‖P‖/r+1 := by
    rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
    linarith [norm_sub_norm_le x P, dist_eq_norm x P]
  have h₄ : ‖y‖/r ≤ ‖Q‖/r+1 := by
    rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
    linarith [norm_sub_norm_le y Q, dist_eq_norm y Q]
  have h₅ : (‖P‖/r)^2 ≤ 2 := by rw [div_pow,div_le_iff₀ (by positivity)]; exact hP'
  have h₆ : (‖Q‖/r)^2 ≤ 2 := by rw [div_pow,div_le_iff₀ (by positivity)]; exact hQ'
  apply pair_angle h₁ h₃ h₂ h₄ ((lt_div_iff₀ hr).mpr (by linarith)) h₅
    ((lt_div_iff₀ hr).mpr (by linarith)) h₆
  have h7 : Γ (‖x‖/r) (‖y‖/r) ≤ arccos (cos (x.arg-y.arg)) := by
    apply arccos_le_arccos
    have h := cos_distance hr hx0 hy0 2
    have h' : 0 ≤ (dist x y ^ 2-(2*r)^2)/(2*‖x‖*‖y‖) :=
      div_nonneg (by nlinarith) (by positivity)
    linarith
  have h8 : arccos (cos (x.arg-P.arg)) ≤ φ (‖x‖/r) (‖P‖/r) := by
    apply arccos_le_arccos
    have h := cos_distance hr hx0 hp0 1
    have h' : (dist x P ^ 2-(1*r)^2)/(2*‖x‖*‖P‖) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [dist_nonneg (x := x) (y := P)]) (by positivity)
    linarith
  have h9 : arccos (cos (y.arg-Q.arg)) ≤ φ (‖y‖/r) (‖Q‖/r) := by
    apply arccos_le_arccos
    have h := cos_distance hr hy0 hq0 1
    have h' : (dist y Q ^ 2-(1*r)^2)/(2*‖y‖*‖Q‖) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [dist_nonneg (x := y) (y := Q)]) (by positivity)
    linarith
  have ht := angle_triangle (x.arg-P.arg) (P.arg-y.arg)
  have ht' := angle_triangle (P.arg-Q.arg) (Q.arg-y.arg)
  rw [show x.arg-P.arg+(P.arg-y.arg) = x.arg-y.arg by ring] at ht
  rw [show P.arg-Q.arg+(Q.arg-y.arg) = P.arg-y.arg by ring, show Q.arg-y.arg = -(y.arg-Q.arg) by ring, cos_neg] at ht'
  linarith

end
end GlobalOptimality.Critical
