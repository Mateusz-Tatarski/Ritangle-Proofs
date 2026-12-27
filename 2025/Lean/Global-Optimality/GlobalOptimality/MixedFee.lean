import GlobalOptimality.PairPrice

/-! # Simultaneous charges for mixed faces

The coefficient cost bounds the product of the short-edge rate
and its geometric factor. Each face meeting a short edge pays its
own share of the Voronoi correction.
-/

namespace GlobalOptimality.Mixed
open Real GlobalOptimality.Positive
noncomputable section

structure Fee where
  scale : Scale
  domain : Domain
  W : ℚ
  c : ℚ
  t : ℚ
  u : ℚ
  cost : ℚ

namespace Fee

def limit (d : Fee) : Bool :=
  let i := d.domain.i
  decide (7.5 ≤ i ∧ 3.46 ≤ d.W ∧ d.W ≤ d.scale.top ∧ 0 ≤ d.c ∧ d.c ≤ 0.14 ∧
    d.c ≤ 1-d.W/4-d.scale.loss/i ∧ 0 ≤ d.t ∧ d.t ≤ d.u ∧
    d.c ≤ d.u ∧ d.u < d.scale.base ∧ 0 ≤ d.cost ∧ d.cost ≤ 0.13 ∧
    3.141593*(1+2*d.c/i)+6*d.cost*(2*d.u/i+(d.u/i)^2) ≤ 3.4641)

def atEnd (d : Fee) (a Z l p : ℚ) : Bool :=
  Endpoint.surplusCheck d.domain ⟨a,d.c,Z,l,d.u,p⟩

def certified (d : Fee) : Bool :=
  d.limit && d.atEnd 1 d.W d.t d.cost && d.atEnd d.scale.base 0 d.t d.cost &&
    d.atEnd 1 d.W d.u 0 && d.atEnd d.scale.base 0 d.u 0 &&
    d.atEnd 1 d.W d.scale.base 0

structure Applies (d : Fee) (A : ℝ) : Prop where
  test : d.certified = true
  box : d.domain.contains A

variable {d : Fee} {A : ℝ}

theorem Applies.main (h : d.Applies A) :
    7.5 ≤ (d.domain.i:ℝ) ∧ 3.46 ≤ (d.W:ℝ) ∧ (d.W:ℝ) ≤ d.scale.top ∧
    0 ≤ (d.c:ℝ) ∧ (d.c:ℝ) ≤ 0.14 ∧
    (d.c:ℝ) ≤ 1-(d.W:ℝ)/4-(d.scale.loss:ℝ)/d.domain.i ∧
    0 ≤ (d.t:ℝ) ∧ (d.t:ℝ) ≤ d.u ∧ (d.c:ℝ) ≤ d.u ∧ (d.u:ℝ) < d.scale.base ∧
    0 ≤ (d.cost:ℝ) ∧ (d.cost:ℝ) ≤ 0.13 ∧
    3.141593*(1+2*(d.c:ℝ)/d.domain.i)+
      6*(d.cost:ℝ)*(2*(d.u:ℝ)/d.domain.i+((d.u:ℝ)/d.domain.i)^2) ≤ 3.4641 := by
  have ht := h.test
  simp only [certified,Bool.and_eq_true] at ht
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ :=
    of_decide_eq_true ht.1.1.1.1.1
  exact ⟨(Rat.cast_le (K := ℝ)).mpr h₀, (Rat.cast_le (K := ℝ)).mpr h₁,
    Rat.cast_le.mpr h₂,by exact_mod_cast h₃,(Rat.cast_le (K := ℝ)).mpr h₄,
    by simpa using (Rat.cast_le (K := ℝ)).mpr h₅,
    by exact_mod_cast h₆,Rat.cast_le.mpr h₇,Rat.cast_le.mpr h₈,Rat.cast_lt.mpr h₉,
    by exact_mod_cast h₁₀,(Rat.cast_le (K := ℝ)).mpr h₁₁,
    by simpa using (Rat.cast_le (K := ℝ)).mpr h₁₂⟩

theorem Applies.large (h : d.Applies A) : 7.5 ≤ A := h.main.1.trans h.box.1

theorem Applies.price (h : d.Applies A) :
    (d.c:ℝ) ≤ 1-(d.W:ℝ)/4-(d.scale.loss:ℝ)/A := by
  obtain ⟨hi,_,_,_,_,hc,_⟩ := h.main
  apply hc.trans
  exact sub_le_sub_left (div_le_div_of_nonneg_left
    (by linarith [d.scale.bounds.2.2.2.1]) (by linarith) h.box.1) _

theorem Applies.triple (h : d.Applies A) :
    (A^2+2*d.c*A)*π+6*d.cost*((A+d.u)^2-A^2) ≤ 2*√3*A^2 := by
  obtain ⟨hi,_,_,hc,_,_,ht,hu,_,_,hp,_,hb⟩ := h.main
  have hi' : 0 < (d.domain.i:ℝ) := by linarith
  have hA := hi'.trans_le h.box.1
  have hu₀ := ht.trans hu
  have h₁ : π*(1+2*(d.c:ℝ)/A) ≤ 3.141593*(1+2*(d.c:ℝ)/d.domain.i) :=
    mul_le_mul pi_lt_d6.le (add_le_add_right
      (div_le_div_of_nonneg_left (by positivity) hi' h.box.1) _) (by positivity) (by norm_num)
  have h₂ : 2*(d.u:ℝ)/A+((d.u:ℝ)/A)^2 ≤ 2*d.u/(d.domain.i:ℝ)+((d.u:ℝ)/d.domain.i)^2 :=
    add_le_add (div_le_div_of_nonneg_left (by positivity) hi' h.box.1)
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hu₀ hi' h.box.1) 2)
  have h₃ : π*(1+2*(d.c:ℝ)/A)+6*d.cost*(2*(d.u:ℝ)/A+((d.u:ℝ)/A)^2) ≤ 2*√3 := by
    linarith only [hb,h₁,mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hp),
      Collar.sqrt_bounds.1]
  convert mul_le_mul_of_nonneg_right h₃ (sq_nonneg A) using 1
  field_simp
  ring

end Fee
end
end GlobalOptimality.Mixed
