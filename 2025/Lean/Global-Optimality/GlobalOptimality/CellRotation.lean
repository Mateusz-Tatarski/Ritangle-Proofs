import GlobalOptimality.CellIntervals
import Mathlib.Analysis.Real.Sqrt

/-! # The equilateral projection on integer displacement intervals -/

namespace GlobalOptimality.Cells
open Real
noncomputable section
set_option maxHeartbeats 800000

def sign (p : Bool) : ℝ := if p then 1 else -1

theorem sign_sq (p : Bool) : sign p ^ 2 = 1 := by cases p <;> norm_num [sign]

theorem sign_neg (p : Bool) : sign (!p) = -sign p := by cases p <;> norm_num [sign]

def Tracks (p : Bool) (x y z : ℤ) (e : ℝ) : Prop :=
  |z-(x:ℝ)/2-sign p*(√3/2)*y| ≤ e+1.867

theorem sqrt_coeff : 866025 ≤ 500000*√3 ∧ 500000*√3 ≤ 866026 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  apply le_of_sq_le_sq _ (by norm_num)
  nlinarith

namespace Span

def rot (p : Bool) (s t : Span) (R : ℕ) : Span :=
  let D := R+1867000
  if p then
    ⟨(500000*s.lo + 866025*t.lo + 999999 - (366025*shift+D))/1000000,
     (500000*s.hi + 866026*t.hi + D - 366026*shift)/1000000⟩
  else
    ⟨(500000*s.lo + 1366026*shift + 999999 - (866026*t.hi+D))/1000000,
     (500000*s.hi + 1366025*shift + D - 866025*t.lo)/1000000⟩

private theorem pos_test {x y z : ℤ} {e : ℝ} {R : ℕ} (he : 1000000*e ≤ R)
    (hy : 0 ≤ y) (h : Tracks true x y z e) :
    500000*x+866025*y ≤ 1000000*z+R+1867000 ∧
    1000000*z ≤ 500000*x+866026*y+R+1867000 := by
  have h₁ := mul_le_mul_of_nonneg_right sqrt_coeff.1 (by exact_mod_cast hy : 0 ≤ (y:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right sqrt_coeff.2 (by exact_mod_cast hy : 0 ≤ (y:ℝ))
  unfold Tracks at h
  rw [show sign true = 1 by rfl,one_mul,abs_le] at h
  constructor
  · exact_mod_cast (show 500000*(x:ℝ)+866025*y ≤ 1000000*z+R+1867000 by linarith)
  exact_mod_cast (show 1000000*(z:ℝ) ≤ 500000*x+866026*y+R+1867000 by linarith)

private theorem neg_test {x y z : ℤ} {e : ℝ} {R : ℕ} (he : 1000000*e ≤ R)
    (hy : 0 ≤ y) (h : Tracks false x y z e) :
    500000*x ≤ 1000000*z+866026*y+R+1867000 ∧
    1000000*z+866025*y ≤ 500000*x+R+1867000 := by
  have h₁ := mul_le_mul_of_nonneg_right sqrt_coeff.1 (by exact_mod_cast hy : 0 ≤ (y:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right sqrt_coeff.2 (by exact_mod_cast hy : 0 ≤ (y:ℝ))
  unfold Tracks at h
  rw [show sign false = -1 by rfl,neg_one_mul,abs_le] at h
  constructor
  · exact_mod_cast (show 500000*(x:ℝ) ≤ 1000000*z+866026*y+R+1867000 by linarith)
  exact_mod_cast (show 1000000*(z:ℝ)+866025*y ≤ 500000*x+R+1867000 by linarith)

theorem rot_step {x y z : ℤ} {e : ℝ} {R : ℕ} {p : Bool} {s t : Span}
    (he : 1000000*e ≤ R) (hy : 0 ≤ y) (hz : 0 ≤ z+shift)
    (h : Tracks p x y z e) (hs : s.Step x) (ht : t.Step y) :
    (rot p s t R).Step z := by
  cases p
  · have h' := neg_test he hy h
    simp only [rot,Bool.false_eq_true,ite_false,Step,Holds] at *
    omega
  have h' := pos_test he hy h
  simp only [rot,ite_true,Step,Holds] at *
  omega

end Span

structure Alignment (p : Bool) (L : ℕ) (u v : ℤ × ℤ) (E : ℝ) : Prop where
  flat : 0 ≤ u.2
  diagonal : u.2 ≤ u.1
  x : Tracks (!p) u.1 u.2 v.1 (E/√(3072*L))
  y : Tracks p u.2 u.1 v.2 (E/√(3072*L))

def Box.rotate (s : Box) (p : Bool) (R : ℕ) : Box :=
  ⟨Span.rot (!p) s.x s.y R,Span.rot p s.y s.x R⟩

def Box.project (s t : Box) (p : Bool) (L M R : ℕ) : Box :=
  if 1000000000000*M*M ≤ R*R*(3072*L) then t.cut (s.rotate p R) else t

theorem Alignment.project {p : Bool} {L M R : ℕ} {u v : ℤ × ℤ} {E : ℝ} {s t : Box}
    (h : Alignment p L u v E) (hl : 0 < L) (he : E ≤ M)
    (hs : s.Step u) (ht : t.Step v) :
    (s.project t p L M R).Step v := by
  unfold Box.project
  split
  · next hh =>
    have hh' : 1000000000000*(M:ℝ)*M ≤ (R:ℝ)*R*(3072*L) := by exact_mod_cast hh
    have hm : 1000000*(E/√(3072*L)) ≤ R := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      apply le_trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1000000))
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
      linarith
    exact ht.cut ⟨Span.rot_step hm h.flat (Span.Holds.zero ht.1) h.x hs.1 hs.2,
      Span.rot_step hm (h.flat.trans h.diagonal) (Span.Holds.zero ht.2) h.y hs.2 hs.1⟩
  exact ht

end
end GlobalOptimality.Cells
