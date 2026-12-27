import GlobalOptimality.Basic
import Mathlib.Tactic

/-! # Nonnegative univariate polynomials and bounded intervals

For i ≤ A < j substitute A = (i+jz)/(1+z) with z nonnegative.
For a half-line use A = i+z. Clearing positive denominators leaves
a polynomial whose coefficients can be checked by the kernel.
-/

namespace GlobalOptimality.Positive
noncomputable section

structure Poly where
  coeff : List ℚ

namespace Poly
def val : List ℚ → ℝ → ℝ
  | [], _ => 0
  | x::xs, t => x+t*val xs t

def atPoint (t : ℝ) (p : Poly) := val p.coeff t

def zip : List ℚ → List ℚ → List ℚ
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::zip xs ys

def scale (x : ℚ) (p : List ℚ) := p.map (x*·)

def mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | x::xs, ys => zip (scale x ys) (0::mul xs ys)

instance : Add Poly := ⟨fun p q => ⟨zip p.coeff q.coeff⟩⟩
instance : Sub Poly := ⟨fun p q => ⟨zip p.coeff (scale (-1) q.coeff)⟩⟩
instance : Mul Poly := ⟨fun p q => ⟨mul p.coeff q.coeff⟩⟩
instance : HMul ℚ Poly Poly := ⟨fun x p => ⟨scale x p.coeff⟩⟩

def sq (p : Poly) := p*p

def nonneg (p : Poly) : Bool := p.coeff.all (fun x => decide (0 ≤ x))

theorem ok {p : Poly} {z : ℝ} (hz : 0 ≤ z) (h : p.nonneg = true) :
    0 ≤ p.atPoint z := by
  unfold nonneg at h
  unfold atPoint
  generalize p.coeff = cs at *
  induction cs with
  | nil => simp [val]
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hz (ih h.2))

private theorem val_zip (x y : List ℚ) (z : ℝ) :
    val (zip x y) z = val x z+val y z := by
  induction x generalizing y with
  | nil => simp [zip,val]
  | cons c cs ih =>
    cases y with
    | nil => simp [zip,val]
    | cons => simp only [zip,val,ih,Rat.cast_add]; ring

private theorem val_scale (a : ℚ) (x : List ℚ) (z : ℝ) :
    val (scale a x) z = a*val x z := by
  induction x with
  | nil => simp [scale,val]
  | cons c cs ih =>
    rw [show scale a (c::cs) = a*c::scale a cs from rfl,val,val,ih,Rat.cast_mul]
    ring

private theorem val_mul (x y : List ℚ) (z : ℝ) :
    val (mul x y) z = val x z*val y z := by
  induction x with
  | nil => simp [mul,val]
  | cons c cs ih =>
    rw [mul,val_zip,val,val,val_scale,ih,Rat.cast_zero]
    ring

@[simp] theorem at_add (p q : Poly) (z : ℝ) :
    (p+q).atPoint z = p.atPoint z+q.atPoint z := val_zip _ _ z

@[simp] theorem at_sub (p q : Poly) (z : ℝ) :
    (p-q).atPoint z = p.atPoint z-q.atPoint z := by
  unfold atPoint
  change val (zip _ (scale (-1) _)) _ = _
  rw [val_zip,val_scale]
  norm_num
  ring

@[simp] theorem at_scale (x : ℚ) (p : Poly) (z : ℝ) :
    (x*p).atPoint z = x*p.atPoint z := val_scale _ _ z

@[simp] theorem at_mul (p q : Poly) (z : ℝ) :
    (p*q).atPoint z = p.atPoint z*q.atPoint z := val_mul _ _ z

@[simp] theorem at_sq (p : Poly) (z : ℝ) :
    p.sq.atPoint z = (p.atPoint z)^2 := by rw [sq,at_mul,pow_two]

end Poly

structure Domain where
  i : ℚ
  j : ℚ

def Domain.contains (d : Domain) (A : ℝ) := (d.i:ℝ) ≤ A ∧ (d.j = 0 ∨ A < d.j)
def Domain.den (d : Domain) : Poly := ⟨[1,if d.j = 0 then 0 else 1]⟩
def Domain.num (d : Domain) : Poly := ⟨[d.i,if d.j = 0 then 1 else d.j]⟩

theorem Domain.param {d : Domain} {A : ℝ} (h : d.contains A) :
    ∃ z : ℝ, 0 ≤ z ∧ 0 < d.den.atPoint z ∧ d.num.atPoint z = A*d.den.atPoint z := by
  obtain ⟨ha,hb⟩ := h
  by_cases h₀ : d.j = 0
  · refine ⟨A-d.i,sub_nonneg.mpr ha,?_⟩
    simp [num,den,h₀,Poly.atPoint,Poly.val]
  have hp := sub_pos.mpr (hb.resolve_left h₀)
  let z := (A-d.i)/(d.j-A)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr ha) hp.le
  refine ⟨z,hz,?_⟩
  simp only [num,den,ite_eq_right h₀,Poly.atPoint,Poly.val,Rat.cast_one,mul_zero,add_zero,mul_one]
  refine ⟨by positivity,?_⟩
  unfold z
  field_simp
  ring

end
end GlobalOptimality.Positive
