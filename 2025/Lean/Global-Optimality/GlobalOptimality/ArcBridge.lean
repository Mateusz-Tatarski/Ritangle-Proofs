import GlobalOptimality.ArcWeights
import GlobalOptimality.ArcBin
import GlobalOptimality.ArcChecks.All

/-! # From the parallel recurrence to the moving-arc bounds

A round handles one extra possible tick. After k rounds the packed
digits dominate the optimal totals on all prefixes of at most k gaps.
Seven gaps suffice for each of the seven radius bands.
-/
namespace GlobalOptimality.MovingArc.PackedTicks
open MeshWords
noncomputable section
set_option maxHeartbeats 850000

def rounds (gap ws n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc _ => recurrence gap ws acc) 0

private theorem majorize {f g w : ℕ → ℕ} {k gap : ℕ} (hg : 0 < gap)
    (h : ∀ i < 700, i < k*gap → tickDP w gap (i+1) ≤ f i)
    (h' : ∀ i < 700, ∀ j ≤ i, w j + lag gap f j ≤ g i) :
    ∀ i < 700, i < (k+1)*gap → tickDP w gap (i+1) ≤ g i := by
  intro i hi hk
  have hu (j : ℕ) (hj : j ≤ i) : tickDP w gap (j+1) ≤ g i := by
    induction j with
    | zero =>
      have hw := h' i hi 0 hj
      rw [tickDP,Nat.zero_sub,tickDP]
      omega
    | succ j ih =>
      rw [Nat.succ_mul] at hk
      rw [tickDP]
      apply max_le (ih (by omega))
      apply le_trans _ (h' i hi (j+1) hj)
      apply Nat.add_le_add_left
      unfold lag
      split
      · rw [show j+1-(gap-1) = (j+1-gap)+1 by omega]
        exact h _ (by omega) (by omega)
      rw [Nat.sub_eq_zero_of_le (by omega),tickDP]
  exact hu i le_rfl

theorem rounds_bound (w : ℕ → ℕ) (hw : ∀ i, w i ≤ 54) {gap : ℕ} (hg : 0 < gap)
    (n : ℕ) (hn : n ≤ 7) :
    ∃ f, rounds gap (pack w) n = pack f ∧ Fits f (n*54+1) ∧
      ∀ i < 700, i < n*gap → tickDP w gap (i+1) ≤ f i := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,?_,fun _ _ => by norm_num,fun i _ hi => ?_⟩
    · simp only [rounds,List.range_zero,List.foldl_nil,pack,zero]
    · simp at hi
  | succ n ih =>
    obtain ⟨f,he,hf,h⟩ := ih (by omega)
    have hf' : Fits f 512 := fun i hi => lt_of_lt_of_le (hf i hi) (by omega)
    have ht : Fits (fun i => w i + lag gap f i) ((n+1)*54+1) := by
      intro i hi
      have := lag_fits hf gap i hi
      have := hw i
      dsimp
      omega
    obtain ⟨g,hg',hu,hb⟩ := prefix_sound ht (by omega)
    refine ⟨g,?_,hu,majorize hg h hb⟩
    rw [rounds,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [rounds] at he
    rw [he,recurrence,lag_eq hf']
    have hp : pack w + pack (lag gap f) = pack (fun i => w i+lag gap f i) :=
      (plus ..).symm
    rw [hp,hg']

theorem cost_bound (b : Band) (i j : ℕ) :
    tickDP (weight (tests b i j)) b.gap 700 ≤ cost b.gap (tests b i j) := by
  have hg : 108 ≤ b.gap := by cases b <;> decide
  have hw : ∀ k, weight (tests b i j) k ≤ 54 := by
    intro k
    exact (List.countP_le_length ..).trans (tests_size b i j)
  obtain ⟨f,he,hf,h⟩ := rounds_bound _ hw (show 0 < b.gap by omega) 7 le_rfl
  have hf' : Fits f 1024 := fun k hk => lt_of_lt_of_le (hf k hk) (by decide)
  change _ ≤ (rounds b.gap (weights (tests b i j)) 7 >>> (10*699)) % 1024
  rw [weights_eq _ (tests_short b i j),he,read_pack hf' (by decide)]
  exact h 699 (by decide) (by omega)

theorem ordinary (b : Band) (i : ℕ) (hi : i < 256) : MovingArc.checkBin b i = true := by
  have ht := all_bins b i hi
  simp only [MovingArc.checkBin,PackedTicks.checkBin] at ht ⊢
  split
  · rfl
  · next h =>
    rw [ite_eq_right h] at ht
    apply List.all_eq_true.mpr
    intro j hj
    have h₁ := List.all_eq_true.mp ht j hj
    simp only [check,decide_eq_true_eq] at h₁
    have h₂ := cost_bound b i j
    simp only [decide_eq_true_eq,dpMissed,table_eq,Nat.sub_zero]
    omega

end
end GlobalOptimality.MovingArc.PackedTicks
