import GlobalOptimality.PackedDiscrepancy

/-! # A common discrepancy envelope for the preliminary cases -/

namespace GlobalOptimality.Initial
open MeshCount.Packed
noncomputable section

def major (E R : ℝ) : ℝ := 3.141592*R^2+E

structure Outer where
  start : ℕ
  stop : ℕ
  extra : ℕ
  deriving DecidableEq

def Outer.valid (o : Outer) : Prop :=
  ∀ R : ℝ, 0 ≤ R → o.start ≤ R^2 → R^2 < o.stop → SiteCap R (major (o.extra/1000000) R)

theorem Outer.of_check (o : Outer) (m B g f : ℕ)
    (hm : 1 < m) (hg : 0 < g) (hf : 0 < f) (hs : f*g = m^2)
    (hB : o.stop ≤ B^2) (hb : (2*B+1)^2 < pulse 42 1)
    (h₁ : 0 < o.stop-o.start)
    (hk : (1000000*f)*(2*B+1)^2 < pulse 41 1)
    (ha : (3141592*o.start+o.extra)*f+3141592*((o.stop-o.start)*f) < pulse 41 1)
    (h : checkBand m B g 42 (o.start*f) ((o.stop-o.start)*f) (1000000*f)
      ((3141592*o.start+o.extra)*f) 3141592 = true) :
    o.valid := by
  intro R hR hl hu
  have hB' : R ≤ B := by
    apply le_of_sq_le_sq _ (by positivity)
    exact hu.le.trans (by exact_mod_cast hB)
  have hml : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hfl : 0 < (f:ℝ) := by exact_mod_cast hf
  have hs' : (f:ℝ)*g = (m:ℝ)^2 := by exact_mod_cast hs
  have hsum : o.start*f+(o.stop-o.start)*f = o.stop*f := by
    rw [← add_mul,Nat.add_sub_of_le (by omega)]
  have hsum' : (↑(o.start*f):ℝ)+ ↑((o.stop-o.start)*f) = o.stop*(f:ℝ) := by exact_mod_cast hsum
  obtain ⟨k,_,hlo,hcap⟩ := checkBand_sound (by decide) hb ha hk hm hg
    (by positivity : 0 < 1000000*f) h hR hB' (by
      push_cast; rw [mul_assoc,hs',mul_comm]
      exact mul_le_mul_of_nonneg_left hl (by positivity)) (by
      rw [hsum',mul_assoc,hs',mul_comm (o.stop:ℝ)]
      exact mul_lt_mul_of_pos_left hu (by positivity))
  apply hcap.mono le_rfl
  push_cast at hlo ⊢
  rw [mul_assoc,hs'] at hlo
  rw [div_le_iff₀ (by positivity)]
  unfold major
  apply le_of_mul_le_mul_left _ (show 0 < (g:ℝ) by exact_mod_cast hg)
  rw [← hs'] at hlo
  linarith only [hlo]

end
end GlobalOptimality.Initial
