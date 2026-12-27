import GlobalOptimality.CellFar
import GlobalOptimality.PeakCells

/-! # Far-face tariffs at the 37-site peak -/
namespace GlobalOptimality.Cells
noncomputable section
set_option maxHeartbeats 600000

def Job.peak (j : Job) : Bool :=
  decide (j.N = 37 ∧ j.mesh.m = 128 ∧ j.g = 2910000 ∧ j.k = 6000000 ∧ j.p = 2709982 ∧
    40*j.factor ≤ j.L ∧ 10*j.mesh.q ≤ 101*128*128 ∧
    j.T.global 274833 37 ≤ 2000000 ∧ j.T.global 274833 36 ≤ 2549666 ∧ j.T.top ≤ 2000000 ∧
    1000*j.factor*(101670000+j.T.global 137416 36) ≤ 931*2709982*j.L+1000*j.factor*3099330) &&
  (centreTest j.mesh 1 || decide (643*j.factor ≤ 16*j.L) && centreTest j.mesh 2)

namespace Peak

structure Terms (j : Job) (D : ℝ) : Prop where
  g : j.g = 2910000
  k : j.k = 6000000
  p : j.p = 2709982
  full : j.T.global 274833 37 ≤ 2000000
  rest : j.T.global 274833 36 ≤ 2549666
  top : j.T.top ≤ 2000000
  cost : 101670000+(j.T.global 137416 36:ℝ) ≤ 2709982*D+3099330
  low : 37.24 ≤ D

variable {j : Job} {D a b c : ℝ} {n : Counts} {d : Direction} {o : ℕ}
    (t : Terms j D) (h : Fractions a b c)
    (fail : j.p*D+j.g*(o:ℝ) < invoice j n d a b c)

include t h fail

private theorem limit (hn : n.a ≤ 37) : D ≤ 37.52 ∧ o = 0 ∧ n.a = 37 := by
  have hp : j.penalty = 274833 := by rw [Job.penalty,t.g]
  have hh := invoice_le (j := j) h hn d
  have h₁ : (j.T.global 274833 37:ℝ) ≤ 2000000 := by exact_mod_cast t.full
  have h₂ : (j.T.global 274833 36:ℝ) ≤ 2549666 := by exact_mod_cast t.rest
  rw [t.p,t.g] at fail
  rw [t.k,t.g,hp] at hh
  push_cast at hh fail
  refine ⟨by linarith only [fail,hh,h₁,Nat.cast_nonneg (α := ℝ) o],?_,?_⟩
  · by_contra h₀
    have ho : (1:ℝ) ≤ o := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₀
    linarith only [fail,hh,h₁,t.low,ho]
  by_contra ha
  have hh' := invoice_le (j := j) h (by omega : n.a ≤ 36) d
  rw [t.k,t.g,hp] at hh'
  push_cast at hh'
  linarith only [fail,hh',h₂,t.low,Nat.cast_nonneg (α := ℝ) o]

theorem two_high (hn : n.a ≤ 37) : D ≤ 37.52 ∧ o = 0 ∧ n.a = 37 ∧ n.b = 37 := by
  obtain ⟨hd,ho,ha⟩ := limit t h fail hn
  refine ⟨hd,ho,ha,?_⟩
  by_contra hb
  have hb' : n.b ≤ 36 := by have := n.ab;omega
  have hc := n.bc.trans hb'
  have h₁ := j.T.from_top t.top d.p d.u hb'
  have h₂ := j.T.signed 137416 36 d.p d.w hb' hc
  have h₃ := j.T.from_top t.top (!d.p) d.v hc
  unfold invoice at fail
  rw [t.p,t.g,t.k,ha,ho] at fail
  push_cast at fail h₂
  have lb : (n.b:ℝ) ≤ 36 := by exact_mod_cast hb'
  have lc : (n.c:ℝ) ≤ 36 := by exact_mod_cast hc
  have h₄ := mul_le_mul_of_nonneg_left h.second (show 0 ≤ 37-(n.b:ℝ) by linarith)
  have h₅ := mul_le_mul_of_nonneg_left h.third (show 0 ≤ 37-(n.c:ℝ) by linarith)
  linarith only [fail,h₁,h₂,h₃,h.sum,h₄,h₅,t.cost,lb,lc]

theorem three_high (ha : n.a = 37) (hb : n.b = 37) (hc : 0.29 ≤ c) : n.c = 37 := by
  by_contra hn
  have hc' : n.c ≤ 36 := by have := n.bc;omega
  have h₁ := j.T.from_top t.top d.p d.w hc'
  have h₂ := j.T.from_top t.top (!d.p) d.v hc'
  unfold invoice at fail
  rw [t.p,t.g,t.k,ha,hb,show j.T.edge d.u 37 37 = 0 from by simp [Tariff.edge,Tariff.fee]]
    at fail
  push_cast at fail
  have lb : (n.c:ℝ) ≤ 36 := by exact_mod_cast hc'
  have h₃ := mul_le_mul_of_nonneg_left hc (show 0 ≤ 37-(n.c:ℝ) by linarith)
  linarith only [fail,h₁,h₂,h.sum,h₃,lb,t.low,Nat.cast_nonneg (α := ℝ) o]

end Peak
end
end GlobalOptimality.Cells
