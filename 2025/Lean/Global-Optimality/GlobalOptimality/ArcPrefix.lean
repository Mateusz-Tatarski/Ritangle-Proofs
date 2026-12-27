import GlobalOptimality.ArcDigits

/-! # Doubling the span of a prefix maximum -/
namespace GlobalOptimality.MovingArc.PackedTicks
open MeshWords
noncomputable section
set_option maxHeartbeats 600000

def lag (d : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := if d ≤ i then f (i-d) else 0

theorem lag_fits {f : ℕ → ℕ} {u : ℕ} (hf : Fits f u) (d : ℕ) : Fits (lag d f) u := by
  intro i hi
  unfold lag
  split
  · exact hf _ (by omega)
  exact Nat.zero_lt_of_lt (hf _ hi)

theorem lag_eq {f : ℕ → ℕ} (hf : Fits f 512) (d : ℕ) :
    ((pack f <<< (10*d)) % unit 700) = pack (lag d f) := by
  have h₁ : ∀ i < 700, f i < 2^10 := fun i hi => lt_trans (hf i hi) (by decide)
  have h₂ : ∀ i < 700, lag d f i < 2^10 :=
    fun i hi => lt_trans (lag_fits hf d i hi) (by decide)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [unit_eq,Nat.testBit_mod_two_pow]
  by_cases hi : i < 10*700
  · have hd : i/10 < 700 := by omega
    have hm : i%10 < 10 := by omega
    rw [decide_eq_true hi,Bool.true_and,Nat.testBit_shiftLeft]
    conv => rhs; rw [show i = 10*(i/10)+i%10 from (Nat.div_add_mod _ _).symm,bit h₂ hd hm]
    unfold lag
    by_cases hv : d ≤ i/10
    · rw [ite_eq_left hv,decide_eq_true (show i ≥ 10*d by omega),Bool.true_and,
        show i - 10*d = 10*(i/10-d)+i%10 by omega,bit h₁ (by omega) hm]
    rw [ite_eq_right hv,decide_eq_false (show ¬i ≥ 10*d by omega),Bool.false_and,Nat.zero_testBit]
  rw [decide_eq_false hi,Bool.false_and]
  exact (Nat.testBit_lt_two_pow ((bound h₂).trans_le (Nat.pow_le_pow_right
    (by decide) (le_of_not_gt hi)))).symm

def steps (x n : ℕ) := (List.range n).foldl prefixStep x

theorem steps_sound {f : ℕ → ℕ} {u : ℕ} (hf : Fits f u) (hu : u ≤ 512) (n : ℕ) :
    ∃ g, steps (pack f) n = pack g ∧ Fits g u ∧
      ∀ i < 700, ∀ j ≤ i, i < j+2^n → f j ≤ g i := by
  induction n with
  | zero =>
    refine ⟨f,by simp only [steps,List.range_zero,List.foldl_nil],hf,?_⟩
    intro i hi j hj ht
    rw [pow_zero] at ht
    exact le_of_eq (congrArg f (by omega))
  | succ n ih =>
    obtain ⟨g,he,hg,hb⟩ := ih
    let d := 2^n
    let t := fun i => max (g i) (lag d g i)
    have hg' : Fits g 512 := fun i hi => lt_of_lt_of_le (hg _ hi) hu
    refine ⟨t,?_,?_,?_⟩
    · rw [steps,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      unfold steps at he
      rw [he,prefixStep,Nat.shiftLeft_eq 1,one_mul,lag_eq hg',
        largest_eq hg' (lag_fits hg' _)]
    · intro i hi
      exact max_lt (hg i hi) (lag_fits hg d i hi)
    · intro i hi j hj ht
      rw [pow_succ] at ht
      by_cases hl : i < j+d
      · exact le_max_of_le_left (hb i hi j hj hl)
      apply le_max_of_le_right
      rw [lag,ite_eq_left (by omega : d ≤ i)]
      apply hb _ (by omega) j (by omega)
      unfold d at *
      omega

theorem prefix_sound {f : ℕ → ℕ} {u : ℕ} (hf : Fits f u) (hu : u ≤ 512) :
    ∃ g, prefixMax (pack f) = pack g ∧ Fits g u ∧
      ∀ i < 700, ∀ j ≤ i, f j ≤ g i := by
  obtain ⟨g,he,hg,h⟩ := steps_sound hf hu 10
  exact ⟨g,he,hg,fun i hi j hj => h i hi j hj (by norm_num;omega)⟩

end
end GlobalOptimality.MovingArc.PackedTicks
