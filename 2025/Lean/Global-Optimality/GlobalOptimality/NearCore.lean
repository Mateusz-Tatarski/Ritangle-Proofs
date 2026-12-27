import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # The scaled hypotheses used in the interior calculation -/
namespace GlobalOptimality.Interior
open Real
noncomputable section

structure Near (L x y z D a b c : ℝ) : Prop where
  pos : 0 < L
  x₀ : 0 ≤ x
  y₀ : 0 ≤ y
  z₀ : 0 ≤ z
  short : x+y+z ≤ 0.28*L
  area_eq : 4*D^2 = 2*(L+x)*(L+y)+2*(L+y)*(L+z)+2*(L+z)*(L+x) -
    (L+x)^2-(L+y)^2-(L+z)^2
  lower : √3/2*L ≤ D
  upper : D < 0.931*L
  sum : a+b+c = 1
  first : L/3-0.092*(x+y+z)+0.262*x ≤ L*a
  second : L/3-0.092*(x+y+z)+0.262*y ≤ L*b
  third : L/3-0.092*(x+y+z)+0.262*z ≤ L*c

theorem Near.scale {L x y z D a b c m : ℝ} (F : Near L x y z D a b c) (hm : 0 < m) :
    Near (m*L) (m*x) (m*y) (m*z) (m*D) a b c := by
  refine ⟨mul_pos hm F.pos,mul_nonneg hm.le F.x₀,mul_nonneg hm.le F.y₀,mul_nonneg hm.le F.z₀,
    ?_,?_,?_,?_,F.sum,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left F.short hm.le]
  · have h := F.area_eq
    linear_combination m^2*h
  · linarith only [mul_le_mul_of_nonneg_left F.lower hm.le]
  · linarith only [mul_lt_mul_of_pos_left F.upper hm]
  · linarith only [mul_le_mul_of_nonneg_left F.first hm.le]
  · linarith only [mul_le_mul_of_nonneg_left F.second hm.le]
  · linarith only [mul_le_mul_of_nonneg_left F.third hm.le]

end
end GlobalOptimality.Interior
