import GlobalOptimality.CellPlot

/-! # Faces with doubled area at least 0.931 times the side threshold

Each angle supplies a fraction 17/90 of the endpoint deficit.
Each of its two incident edges may use half of this fraction. -/
namespace GlobalOptimality.Cells
noncomputable section
set_option maxHeartbeats 800000

structure Direction where
  p : Bool
  u : Lattice
  v : Lattice
  w : Lattice

def invoice (j : Job) (n : Counts) (d : Direction) (a b c : ℝ) :=
  j.g * (n.a*a+n.b*b+n.c*c)-j.k+
    sign d.p*j.T.edge d.u n.a n.b + sign d.p*j.T.edge d.w n.b n.c +
    sign (!d.p)*j.T.edge d.v n.a n.c

def Job.penalty (j : Job) := 17*j.g/180

def Job.far (j : Job) : Bool :=
  let U := j.T.global j.penalty j.N
  decide (1000*j.factor*(j.g*j.N+3*U) ≤ 931*j.p*j.L+1000*j.factor*(j.k+6000000))

namespace Tariff

theorem signed (t : Tariff) (k n : ℕ) (p : Bool) (v : Lattice) {x y : ℕ}
    (hx : x ≤ n) (hy : y ≤ n) :
    sign p*t.edge v x y ≤ (t.global k n:ℝ)-2000000+k*((n:ℝ)-x+((n:ℝ)-y)) := by
  cases p
  · rw [sign,ite_eq_right (by decide),neg_one_mul,← t.edge_rev,add_comm ((n:ℝ)-x)]
    exact t.all_edges k n hy hx
  simpa [sign] using t.all_edges k n (v := v) hx hy

def top (t : Tariff) : ℕ :=
  t.rates.allow ⟨37,36,412249,true,true⟩ 37 0 0 t.bins true

theorem from_top (t : Tariff) (ht : t.top ≤ 2000000) (p : Bool) (v : Lattice) {y : ℕ}
    (hy : y ≤ 36) :
    sign p*t.edge v 37 y ≤ 412249*(36-(y:ℝ)) := by
  have hl : 0 ≤ 412249*(36-(y:ℝ)) := by
    have h : (y:ℝ) ≤ 36 := by exact_mod_cast hy
    linarith
  by_cases h : t.bins = 0
  · simpa [edge,fee,h] using hl
  by_cases hv : Ray.ordinary v
  · have hd : Ray.bin t.bins v ≤ t.bins := by
      have hp : 0 < max v.1.natAbs v.2.natAbs := by unfold Ray.ordinary at hv;omega
      unfold Ray.bin
      apply le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (show
        min v.1.natAbs v.2.natAbs ≤ max v.1.natAbs v.2.natAbs by omega)))
      rw [Nat.mul_div_cancel _ hp]
    have he : sign p*t.edge v 37 y = t.rates.evaluate 37 y (Ray.bin t.bins v) ∨
        sign p*t.edge v 37 y = -t.rates.evaluate 37 y (Ray.bin t.bins v) := by
      rw [t.edge_order (show y ≤ 37 by omega) h,ite_eq_right (by omega),
        Ray.skew,ite_eq_left hv]
      unfold sign
      split_ifs <;> simp
    have hb := t.rates.price (q := ⟨37,36,412249,true,true⟩) (axis := true)
      (show 37 ≤ 37 by decide) le_rfl (Nat.zero_le y) hy (Nat.zero_le _) hd
      (j := sign p*t.edge v 37 y) (he.elim (fun h => Or.inr (.inl ⟨rfl,h⟩))
        (fun h => Or.inr (.inr ⟨rfl,h⟩)))
    have hu : (t.top:ℝ) ≤ 2000000 := by exact_mod_cast ht
    unfold top at hu
    dsimp only at hb
    push_cast at hb
    linarith only [hb,hu]
  simpa [edge,Ray.skew,hv] using hl

end Tariff

structure Fractions (a b c : ℝ) : Prop where
  first : 17/90 ≤ a
  second : 17/90 ≤ b
  third : 17/90 ≤ c
  sum : a+b+c = 1

variable {j : Job} {n : Counts} {a b c D : ℝ}

theorem Job.penalty_bound (j : Job) {a : ℝ} (h : 17/90 ≤ a) :
    2*(j.penalty:ℝ) ≤ j.g*a := by
  have hh : (j.penalty:ℝ)*180 ≤ 17*j.g := by exact_mod_cast Nat.div_mul_le_self (17*j.g) 180
  linarith only [hh,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j.g)]

theorem invoice_le {N : ℕ} (h : Fractions a b c) (hn : n.a ≤ N) (d : Direction) :
    invoice j n d a b c ≤ j.g*(N:ℝ)-j.k+3*((j.T.global j.penalty N:ℝ)-2000000) := by
  have hm := n.ab.trans hn
  have hl := n.bc.trans hm
  have h₁ := j.T.signed j.penalty N d.p d.u hn hm
  have h₂ := j.T.signed j.penalty N d.p d.w hm hl
  have h₃ := j.T.signed j.penalty N (!d.p) d.v hn hl
  have u := mul_le_mul_of_nonneg_right (j.penalty_bound h.first)
    (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hn))
  have v := mul_le_mul_of_nonneg_right (j.penalty_bound h.second)
    (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hm))
  have w := mul_le_mul_of_nonneg_right (j.penalty_bound h.third)
    (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hl))
  unfold invoice
  linarith only [h₁,h₂,h₃,u,v,w,congrArg (fun t => (j.g:ℝ)*N*t) h.sum]

theorem far_invoice (h : Fractions a b c) (hn : n.a ≤ j.N) (d : Direction)
    (hf : 0 < j.factor) (hD : 0.931*(j.L:ℝ) ≤ j.factor*D) (ht : j.far = true) :
    invoice j n d a b c ≤ j.p*D := by
  apply le_trans (invoice_le h hn d)
  have hh : 1000*(j.factor:ℝ)*(j.g*j.N+3*(j.T.global j.penalty j.N:ℝ)) ≤
      931*(j.p:ℝ)*j.L+1000*j.factor*(j.k+6000000:ℝ) := by
    simp only [Job.far,decide_eq_true_eq] at ht
    exact_mod_cast ht
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hf : (0:ℝ) < j.factor)
  linarith only [hh,mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg j.p)]

end
end GlobalOptimality.Cells
