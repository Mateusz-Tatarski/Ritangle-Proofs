import GlobalOptimality.FlorianVerified

/-! # Rational upper enclosures of the two-radius density -/

namespace GlobalOptimality.Initial
open Real
noncomputable section

def factor {α : Type} [Field α] (y : α) :=
  (1-y^2)/(1+2*y)*(1-y^2/(3*(1+2*y))+y^4/(5*(1+2*y)^2))

def testF (y c : ℚ) : Bool :=
  decide (0 < y ∧ y ≤ 1 ∧ factor y ≤ c ∧
    (3.141593/2*y)^2 ≤ (c-factor y)^2*(1+2*y))

private theorem atan_change {x : ℝ} (hx : 0 < x) :
    arcsin (x/(1+x)) = arctan (x/√(1+2*x)) := by
  rw [arctan_eq_arcsin]
  congr 1
  have he : (x/(1+x))^2 = ((x/√(1+2*x))/√(1+(x/√(1+2*x))^2))^2 := by
    rw [div_pow,div_pow,Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp he

private theorem poly_identity {x : ℝ} (hx : 0 < x) :
    let z := x/√(1+2*x)
    (1-x^2)*(z-z^3/3+z^5/5)/(x*√(1+2*x)) = factor x := by
  intro z
  have hz : z^2 = x^2/(1+2*x) := by
    unfold z
    rw [div_pow,Real.sq_sqrt (by positivity)]
  have hz' : z/(x*√(1+2*x)) = 1/(1+2*x) := by
    unfold z
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  unfold factor
  rw [show z-z^3/3+z^5/5 = z*(1-z^2/3+(z^2)^2/5) by ring,hz]
  calc
    _ = (1-x^2)*(z/(x*√(1+2*x)))*(1-x^2/(1+2*x)/3+(x^2/(1+2*x))^2/5) := by ring
    _ = _ := by rw [hz']; field_simp

theorem testF_bound {y c : ℚ} (h : testF y c = true) : florian y ≤ (c:ℝ) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := of_decide_eq_true h
  have hx : 0 < (y:ℝ) := by exact_mod_cast h₁
  have hx' : (y:ℝ) ≤ 1 := by exact_mod_cast h₂
  have he : (↑(factor y):ℝ) = factor (y:ℝ) := by unfold factor; push_cast; rfl
  have hp : factor (y:ℝ) ≤ (c:ℝ) := by rw [← he]; exact_mod_cast h₃
  have ht : 3.141593/2*(y:ℝ) ≤ ((c:ℝ)-factor (y:ℝ))*√(1+2*(y:ℝ)) := by
    apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr hp) (sqrt_nonneg _))
    rw [mul_pow (_-_) (√_),Real.sq_sqrt (by positivity),← he]
    have hh := Rat.cast_le (K := ℝ) |>.mpr h₄
    norm_num at hh ⊢
    exact hh
  have hsq : 0 ≤ 1-(y:ℝ)^2 := by nlinarith
  have ha := arctan_upper_quintic (show 0 ≤ (y:ℝ)/√(1+2*(y:ℝ)) by positivity)
  have hi := poly_identity hx
  dsimp only at hi
  rw [div_eq_iff (by positivity)] at hi
  unfold florian
  rw [atan_change hx,div_le_iff₀ (by positivity)]
  linarith only [hi, mul_le_mul_of_nonneg_left ha hsq, mul_le_mul_of_nonneg_left ht hx.le,
    mul_le_mul_of_nonneg_right pi_lt_d6.le (sq_nonneg (y:ℝ))]

theorem testF_sound {y c : ℚ} (h : testF y c = true) {x : ℝ}
    (h₁ : (y:ℝ) ≤ x) (h₂ : x ≤ 1) : florian x ≤ (c:ℝ) := by
  have hp : 0 < (y:ℝ) := by exact_mod_cast (of_decide_eq_true h).1
  exact (Florian.antitone ⟨hp,h₁.trans h₂⟩ ⟨hp.trans_le h₁,h₂⟩ h₁).trans (testF_bound h)

end
end GlobalOptimality.Initial
