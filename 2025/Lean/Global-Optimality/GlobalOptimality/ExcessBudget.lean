import GlobalOptimality.NearCore

/-! # An integer test for the possible excess of squared side lengths

The minimum excess in a box may use independent lower bounds on
all three sides. Retaining their pairwise products in Heron's formula
makes the bound exact when those lower bounds are attained together.
-/

namespace GlobalOptimality.Interior
open Real
noncomputable section
set_option maxHeartbeats 1200000

namespace Near

variable {L x y z D a b c : ℝ} (F : Near L x y z D a b c)

include F

theorem minimum :
    0.30 ≤ a ∧ 0.30 ≤ b ∧ 0.30 ≤ c := by
  have ha (t u : ℝ) (hu : 0 ≤ u)
      (h : L/3-0.092*(x+y+z)+0.262*u ≤ L*t) : 0.30 ≤ t := by
    apply le_of_mul_le_mul_left _ F.pos
    linarith only [h,F.short,hu,F.pos]
  exact ⟨ha _ _ F.x₀ F.first,ha _ _ F.y₀ F.second,ha _ _ F.z₀ F.third⟩

/-- Removing a surplus of squared side length costs at least 0.19
per unit. The estimate holds all the way to the end of the short range. -/
theorem area_at {u v w m : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hu' : u ≤ x) (hv' : v ≤ y) (hw' : w ≤ z)
    (hm : 0 ≤ m) (h : m ≤ x+y+z) :
    3*L^2+2*L*m-m^2+4*(u*v+v*w+w*u) ≤ 4*(D-0.19*(x+y+z-m))^2 ∧
      0 ≤ D-0.19*(x+y+z-m) := by
  have h₁ := mul_le_mul hu' hv' hv F.x₀
  have h₂ := mul_le_mul hv' hw' hw F.y₀
  have h₃ := mul_le_mul hw' hu' hu F.z₀
  have h₄ : 0 ≤ (x+y+z-m)*(2*L-(x+y+z)-m-1.52*D) :=
    mul_nonneg (sub_nonneg.mpr h) (by linarith [F.short,F.upper,F.pos])
  have hd := F.area_eq
  constructor
  · linarith only [h₁,h₂,h₃,hd,h₄,sq_nonneg (x+y+z-m)]
  · have ha : 0.86 ≤ √(3:ℝ)/2 := by
      have hb : 1.72 ≤ √(3:ℝ) := by rw [le_sqrt (by norm_num) (by norm_num)];norm_num
      linarith
    linarith only [F.lower,F.short,hm,F.pos,mul_le_mul_of_nonneg_right ha F.pos.le]

/-- A bound on a trial value m, expressed without square roots.
The two deficits are measured from the largest of the three prices. -/
theorem budget {p W d e u v w m : ℝ}
    (hp : 0 < p) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hsmall : d+e ≤ 2*p*L)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hu' : u ≤ x) (hv' : v ≤ y) (hw' : w ≤ z)
    (hm : 0 ≤ m) (h : m ≤ x+y+z)
    (hfail : p*D < W-d*b-e*c) :
    let V := 3000*L*W+276*m*(d+e)-(1000*L*(d+e)+786*(d*v+e*w))
    0 < V ∧ (3000*L*p)^2*(3*L^2+2*L*m-m^2+4*(u*v+v*w+w*u)) < 4*V^2 := by
  intro V
  have h₁ := mul_le_mul_of_nonneg_left F.second hd
  have h₂ := mul_le_mul_of_nonneg_left F.third he
  have h₃ : 0 ≤ (x+y+z-m)*(0.19*p*L-0.092*(d+e)) :=
    mul_nonneg (sub_nonneg.mpr h) (by linarith [mul_pos hp F.pos])
  have h₄ : 3000*L*p*(D-0.19*(x+y+z-m)) < V := by
    unfold V
    linarith only [h₁,h₂,h₃,mul_lt_mul_of_pos_left hfail F.pos,
      mul_le_mul_of_nonneg_left hv' hd,mul_le_mul_of_nonneg_left hw' he]
  obtain ⟨ha,hb⟩ := F.area_at hu hv hw hu' hv' hw' hm h
  have hpos : 0 ≤ 3000*L*p*(D-0.19*(x+y+z-m)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) F.pos.le) hp.le) hb
  refine ⟨hpos.trans_lt h₄,?_⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
  linarith only [pow_lt_pow_left₀ h₄ hpos (by decide : (2:ℕ) ≠ 0)]

end Near

namespace Trial

/-- All inputs use the same integral units as the supporting mesh.
Truncated subtraction only replaces a negative upper price by zero. -/
def check (L p W d e u v w m : ℕ) : Bool :=
  let V := 3000*L*W+276*m*(d+e)-(1000*L*(d+e)+786*(d*v+e*w))
  decide (d+e ≤ 2*p*L ∧ 4*V*V ≤ (3000*L*p)*(3000*L*p)*
    (3*L*L+2*L*m+4*(u*v+v*w+w*u)-m*m))

theorem sound {L p W d e u v w m : ℕ} {x y z D a b c : ℝ}
    (F : Near L x y z D a b c)
    (hp : 0 < p) (hu : (u:ℝ) ≤ x) (hv : (v:ℝ) ≤ y) (hw : (w:ℝ) ≤ z)
    (hfail : (p:ℝ)*D < W-d*b-e*c) (ht : check L p W d e u v w m = true) :
    x+y+z < m := by
  by_contra! h
  simp only [check,decide_eq_true_eq] at ht
  obtain ⟨hv₀,hlt⟩ := F.budget (W := W) (d := d) (e := e) (u := u) (v := v) (w := w)
    (m := m) (p := p) (by exact_mod_cast hp) (by positivity) (by positivity)
    (by exact_mod_cast ht.1) (by positivity) (by positivity) (by positivity) hu hv hw
    (by positivity) h hfail
  have h₀ : 1000*L*(d+e)+786*(d*v+e*w) ≤ 3000*L*W+276*m*(d+e) := by
    exact_mod_cast (sub_pos.mp hv₀).le
  have h₁ : m*m ≤ 3*L*L+2*L*m+4*(u*v+v*w+w*u) := by
    have hh : (m:ℝ) ≤ (L:ℝ) := by linarith [F.short,F.pos]
    have h₂ : m ≤ L := by exact_mod_cast hh
    have h₃ := Nat.mul_le_mul h₂ h₂
    nlinarith
  have ht' := Nat.cast_le (α := ℝ) |>.mpr ht.2
  push_cast [Nat.cast_sub h₀,Nat.cast_sub h₁] at ht'
  linarith only [ht',hlt]

end Trial
end
end GlobalOptimality.Interior
