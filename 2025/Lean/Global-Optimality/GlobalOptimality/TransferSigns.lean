import GlobalOptimality.TransferBands
import GlobalOptimality.CellRotation

/-! # Direction bins and reflection symmetry -/
namespace GlobalOptimality.Cells
noncomputable section
set_option maxHeartbeats 700000

namespace Ray

abbrev V := ℤ × ℤ
def ordinary (v : V) : Prop := v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ v.1.natAbs ≠ v.2.natAbs
instance (v : V) : Decidable (ordinary v) := by unfold ordinary; infer_instance

def positive (v : V) : Bool :=
  ((decide (v.1 < 0) == decide (v.2 < 0)) == decide (v.2.natAbs < v.1.natAbs))

def bin (B : ℕ) (v : V) :=
  B * min v.1.natAbs v.2.natAbs / max v.1.natAbs v.2.natAbs

def skew (v : V) : ℝ := if ordinary v then sign (positive v) else 0

def flip (v : V) : V := (v.1,-v.2)

theorem flip_skew (v : V) : skew (flip v) = -skew v := by
  simp only [skew,positive,flip,ordinary,neg_ne_zero,Int.natAbs_neg]
  split
  · next h =>
    by_cases ha : v.1 < 0 <;> by_cases hb : v.2 < 0 <;>
      by_cases hc : v.2.natAbs < v.1.natAbs <;>
      simp [sign,ha,hb,hc,show (0 < v.2) = (¬v.2 < 0) by apply propext;omega,
        show (v.1.natAbs < v.2.natAbs) = (¬v.2.natAbs < v.1.natAbs) by apply propext;omega]
  simp

theorem swap_skew (v : V) : skew v.swap = -skew v := by
  simp only [skew,positive,Prod.fst_swap,Prod.snd_swap,ordinary]
  split
  · next h =>
    rw [ite_eq_left (by omega : v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ v.1.natAbs ≠ v.2.natAbs)]
    by_cases ha : v.1 < 0 <;> by_cases hb : v.2 < 0 <;>
      by_cases hc : v.2.natAbs < v.1.natAbs <;>
      simp [sign,ha,hb,hc,show (0 < v.2) = (¬v.2 < 0) by apply propext;omega,
        show (v.1.natAbs < v.2.natAbs) = (¬v.2.natAbs < v.1.natAbs) by apply propext;omega]
  · rw [ite_eq_right (by omega : ¬(v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ v.1.natAbs ≠ v.2.natAbs))]
    simp

@[simp] theorem flip_bin (B : ℕ) (v : V) : bin B (flip v) = bin B v := by simp [bin,flip]
@[simp] theorem swap_bin (B : ℕ) (v : V) : bin B v.swap = bin B v := by
  simp [bin,min_comm,max_comm]

@[simp] theorem neg_skew (v : V) : skew (-v) = skew v := by
  have he : -v = flip (flip v.swap).swap := by simp [flip,Prod.ext_iff]
  rw [he,flip_skew,swap_skew,flip_skew,swap_skew,neg_neg,neg_neg]

@[simp] theorem neg_bin (B : ℕ) (v : V) : bin B (-v) = bin B v := by simp [bin]

end Ray

namespace Span

def near (s : Span) := max (shift-s.hi) (s.lo-shift)
def far (s : Span) := max (shift-s.lo) (s.hi-shift)

theorem Step.mag {s : Span} {a : ℤ} (h : s.Step a) :
    s.near ≤ a.natAbs ∧ a.natAbs ≤ s.far := by
  unfold Step Holds at h
  unfold near far
  omega

end Span

namespace Box
variable {s : Box} {v : Ray.V} (B : ℕ)

def changes (s : Box) : Bool :=
  s.x.near == 0 || s.y.near == 0 ||
    (decide (s.x.near ≤ s.y.far) && decide (s.y.near ≤ s.x.far))

def polarity (s : Box) : Bool :=
  ((decide (s.x.hi < shift) == decide (s.y.hi < shift)) == decide (s.y.far < s.x.near))

def firstBin (s : Box) (B : ℕ) := B * min s.x.near s.y.near / max s.x.far s.y.far

def lastBin (s : Box) (B : ℕ) :=
  let lo := max s.x.near s.y.near
  if lo == 0 then B else min B (B * min s.x.far s.y.far / lo)

theorem Step.fixed (h : s.Step v) (hc : s.changes = false) :
    Ray.ordinary v ∧ Ray.positive v = s.polarity := by
  have hx := h.1.mag
  have hy := h.2.mag
  simp only [changes,Bool.or_eq_false_iff,beq_eq_false_iff_ne,Bool.and_eq_false_imp,
    decide_eq_true_eq,decide_eq_false_iff_not] at hc
  have h₀ : s.x.near ≠ 0 ∧ s.y.near ≠ 0 ∧ (s.x.near ≤ s.y.far → ¬s.y.near ≤ s.x.far) := by
    tauto
  have h₁ : v.1 < 0 ↔ s.x.hi < shift := by
    have := h.1
    unfold Span.Step Span.Holds at this
    unfold Span.near at h₀
    omega
  have h₂ : v.2 < 0 ↔ s.y.hi < shift := by
    have := h.2
    unfold Span.Step Span.Holds at this
    unfold Span.near at h₀
    omega
  have h₃ : v.2.natAbs < v.1.natAbs ↔ s.y.far < s.x.near := by omega
  refine ⟨by unfold Ray.ordinary;omega,?_⟩
  simp only [Ray.positive,polarity,decide_eq_decide.mpr h₁,decide_eq_decide.mpr h₂,
    decide_eq_decide.mpr h₃]

theorem Step.bins (h : s.Step v) (hv : Ray.ordinary v) :
    s.firstBin B ≤ Ray.bin B v ∧ Ray.bin B v ≤ s.lastBin B := by
  have hx := h.1.mag
  have hy := h.2.mag
  have hp : 0 < max v.1.natAbs v.2.natAbs := by unfold Ray.ordinary at hv;omega
  have hm : max v.1.natAbs v.2.natAbs ≤ max s.x.far s.y.far := by omega
  have hn : max s.x.near s.y.near ≤ max v.1.natAbs v.2.natAbs := by omega
  have hu : min v.1.natAbs v.2.natAbs ≤ min s.x.far s.y.far := by omega
  have hl : min s.x.near s.y.near ≤ min v.1.natAbs v.2.natAbs := by omega
  have hb : Ray.bin B v ≤ B := by
    unfold Ray.bin
    apply le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left B
      (show min v.1.natAbs v.2.natAbs ≤ max v.1.natAbs v.2.natAbs by omega)))
    rw [Nat.mul_div_cancel _ hp]
  constructor
  · unfold Ray.bin firstBin
    apply (Nat.le_div_iff_mul_le hp).mpr
    exact (Nat.mul_le_mul_left _ hm).trans ((Nat.div_mul_le_self _ _).trans
      (Nat.mul_le_mul_left _ hl))
  simp only [lastBin]
  split
  · exact hb
  · next hh =>
    refine le_min hb ?_
    have h₀ : 0 < max s.x.near s.y.near := Nat.pos_of_ne_zero (by simpa using hh)
    apply (Nat.le_div_iff_mul_le h₀).mpr
    exact (Nat.mul_le_mul_left _ hn).trans ((Nat.div_mul_le_self _ _).trans
      (Nat.mul_le_mul_left _ hu))

end Box
end
end GlobalOptimality.Cells
