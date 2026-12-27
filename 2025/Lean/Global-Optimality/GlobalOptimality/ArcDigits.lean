import GlobalOptimality.MeshWords
import GlobalOptimality.ArcPacked

/-! # Correctness of the parallel maximum on ten-bit digits -/
namespace GlobalOptimality.MovingArc.PackedTicks
open MeshWords
noncomputable section
set_option maxHeartbeats 750000

abbrev pack (f : ℕ → ℕ) := word 10 700 f
def Fits (f : ℕ → ℕ) (u : ℕ) := ∀ i < 700, f i < u

variable {f g : ℕ → ℕ}

theorem unit_eq (n : ℕ) : unit n = 2^(10*n) := by simp [unit,Nat.shiftLeft_eq]

theorem units_eq (n : ℕ) : units n = word 10 n (fun _ => 1) := by
  rw [← rep_eq (by decide : 0 < 10),units,rep,unit_eq,Nat.shiftLeft_eq,one_mul,← pow_mul]

theorem read_pack (hf : Fits f 1024) {i : ℕ} (hi : i < 700) :
    (pack f >>> (10*i)) % 1024 = f i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (1024:ℕ) = 2^10 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hj : j < 10
  · rw [bit (show ∀ i < 700, f i < 2^10 from hf) hi hj]
    simp [hj]
  have hh := Nat.testBit_lt_two_pow (i := j) ((hf i hi).trans_le
    (Nat.pow_le_pow_right (n := 2) (by decide) (le_of_not_gt hj)))
  simp [hh,hj]

private theorem outer {i : ℕ} (hf : Fits f 1024) (hi : 10*700 ≤ i) :
    (pack f).testBit i = false :=
  Nat.testBit_lt_two_pow ((bound (show ∀ i < 700, f i < 2^10 from hf)).trans_le
    (Nat.pow_le_pow_right (by decide) hi))

theorem pack_and (hf : Fits f 1024) (hg : Fits g 1024) :
    pack f &&& pack g = pack (fun i => f i &&& g i) := by
  have hh : Fits (fun i => f i &&& g i) 1024 := fun i hi => Nat.and_le_left.trans_lt (hf i hi)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : 10*700 ≤ i
  · simp [outer hf hi,outer hh hi]
  have hd : i/10 < 700 := by omega
  have hm : i%10 < 10 := by omega
  have he : i = 10*(i/10)+i%10 := (Nat.div_add_mod _ _).symm
  rw [he,bit (n := 700) (b := 10) hf hd hm,bit (n := 700) (b := 10) hg hd hm,
    bit (n := 700) (b := 10) hh hd hm,Nat.testBit_and]

theorem pack_sub (h : ∀ i < 700, g i ≤ f i) :
    pack f - pack g = pack (fun i => f i - g i) := by
  have h' : pack f = pack (fun i => f i - g i) + pack g := by
    rw [pack,pack,pack,← plus]
    exact MeshWords.ext fun i hi => (Nat.sub_add_cancel (h i hi)).symm
  omega

theorem pack_all (k : ℕ) : units 700*k = pack (fun _ => k) := by
  rw [units_eq,← times,pack]
  simp

theorem pack_times (k : ℕ) (f : ℕ → ℕ) : pack f*k = pack (fun i => f i*k) :=
  (times ..).symm

private theorem high_bit {a b : ℕ} (ha : a < 512) (hb : b < 512) :
    ((a+512-b) &&& 512) = (if b ≤ a then 1 else 0)*512 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,show (512:ℕ)=2^9 by decide,Nat.testBit_two_pow]
  by_cases h : b ≤ a
  · rw [ite_eq_left h,one_mul,Nat.testBit_two_pow]
    by_cases hi : i = 9
    · subst i
      rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by norm_num;omega)
        (by norm_num;omega)]
      simp
    simp [Ne.symm hi]
  rw [ite_eq_right h,zero_mul,Nat.zero_testBit]
  by_cases hi : i = 9
  · subst i
    rw [Nat.testBit_lt_two_pow (by norm_num;omega),Bool.false_and]
  simp [Ne.symm hi]

private theorem take_low {a : ℕ} (ha : a < 512) : a &&& 511 = a := by
  rw [show (511:ℕ)=2^9-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt ha]

private theorem select (hf : Fits f 512) (hg : Fits g 512) :
    ((pack f + 512*units 700 - pack g) &&& (512*units 700)) >>> 9 =
      pack (fun i => if g i ≤ f i then 1 else 0) := by
  let k := fun i => if g i ≤ f i then 1 else 0
  rw [mul_comm 512,pack_all]
  have he : pack f + pack (fun _ => 512) = pack (fun i => f i + 512) :=
    (plus ..).symm
  rw [he, pack_sub (by intro i hi;have := hg i hi;omega)]
  have hw : Fits (fun i => f i + 512 - g i) 1024 := by
    intro i hi
    have := hf i hi
    dsimp
    omega
  rw [pack_and hw (fun _ _ => by decide)]
  have hh : pack (fun i => (f i+512-g i) &&& 512) = pack k * 512 := by
    rw [pack_times]
    apply MeshWords.ext
    intro i hi
    exact high_bit (hf i hi) (hg i hi)
  rw [hh,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel _ (by decide : 0 < 512)]

theorem largest_eq (hf : Fits f 512) (hg : Fits g 512) :
    largest (pack f) (pack g) = pack (fun i => max (f i) (g i)) := by
  let k := fun i => if g i ≤ f i then 1 else 0
  have hk (i : ℕ) : k i ≤ 1 := by unfold k;split <;> omega
  have h₁ : Fits f 1024 := fun i hi => lt_trans (hf i hi) (by decide)
  have h₂ : Fits g 1024 := fun i hi => lt_trans (hg i hi) (by decide)
  have h₃ : Fits (fun i => k i*511) 1024 := by intro i _; dsimp;have := hk i;omega
  have h₄ : Fits (fun i => (1-k i)*511) 1024 := by intro i _;dsimp;omega
  have h₅ : units 700 - pack k = pack (fun i => 1-k i) := by
    rw [units_eq]
    exact pack_sub fun i _ => hk i
  simp only [largest,select hf hg]
  change (pack f &&& (pack k*511)) + (pack g &&& ((units 700-pack k)*511)) = _
  rw [h₅,pack_times,pack_times,pack_and h₁ h₃,pack_and h₂ h₄]
  unfold pack
  rw [← plus]
  apply MeshWords.ext
  intro i hi
  unfold k
  by_cases h : g i ≤ f i
  · simp [h,take_low (hf i hi),max_eq_left h]
  simp [h,take_low (hg i hi),max_eq_right (le_of_not_ge h)]

end
end GlobalOptimality.MovingArc.PackedTicks
