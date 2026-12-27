import GlobalOptimality.BatchDiscrepancy
import Mathlib.Data.Nat.Bitwise

/-! # Packed profiles for checking lattice-disc discrepancies

Base 2^w digits encode all squared-radius bins in one integer. The
highest bit of each digit is reserved for a simultaneous comparison. -/

namespace GlobalOptimality.MeshCount.Packed
open Finset

def pulse (w k : ℕ) : ℕ := 1 <<< (w*k)

def pack (w n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ k ∈ range n, f k * pulse w k

def digit (w i x : ℕ) : ℕ := (x >>> (w*i)) % pulse w 1

theorem pulse_eq (w k : ℕ) : pulse w k = (2^w)^k := by
  rw [pulse, Nat.shiftLeft_eq, one_mul, pow_mul]

theorem pulse_pos (w k : ℕ) : 0 < pulse w k := by
  rw [pulse_eq]
  positivity

theorem pulse_add (w k l : ℕ) : pulse w (k+l) = pulse w k * pulse w l := by
  simp only [pulse_eq, pow_add]

theorem pack_succ (w n : ℕ) (f : ℕ → ℕ) :
    pack w (n+1) f = pack w n f + f n * pulse w n := sum_range_succ _ _

theorem pack_lt {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ k < n, f k < pulse w 1) :
    pack w n f < pulse w n := by
  induction n with
  | zero => simp [pack,pulse_eq]
  | succ n ih =>
    have h1 := ih (fun k hk => hf k (by omega))
    have h2 := Nat.mul_le_mul_right (pulse w n) (show f n+1 ≤ pulse w 1 from hf n (by omega))
    rw [pack_succ,pulse_add]
    nlinarith

theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    pack w n (fun i => f i+g i) = pack w n f + pack w n g := by
  simp only [pack, add_mul, sum_add_distrib]

theorem pack_mul (w n d : ℕ) (f : ℕ → ℕ) :
    pack w n (fun i => d*f i) = d * pack w n f := by
  simp only [pack,mul_sum,mul_assoc]

theorem pack_sum {α : Type*} (w n : ℕ) (s : Finset α) (f : α → ℕ → ℕ) :
    pack w n (fun i => ∑ x ∈ s, f x i) = ∑ x ∈ s, pack w n (f x) := by
  simp only [pack, sum_mul]
  rw [sum_comm]

theorem pack_div (w n i : ℕ) (f : ℕ → ℕ) (hi : i ≤ n)
    (hf : ∀ k < n, f k < pulse w 1) :
    pack w n f / pulse w i = pack w (n-i) (fun k => f (i+k)) := by
  have h1 : pack w n f = pack w i f + pulse w i * pack w (n-i) (fun k => f (i+k)) := by
    unfold pack
    conv_lhs => rw [← Nat.add_sub_of_le hi, sum_range_add]
    simp only [pulse_add,mul_sum,mul_left_comm]
  rw [h1, Nat.add_mul_div_left _ _ (pulse_pos _ _),
      Nat.div_eq_of_lt (pack_lt fun k hk => hf k (by omega)), zero_add]

theorem digit_pack (w n i : ℕ) (f : ℕ → ℕ) (hi : i < n)
    (hf : ∀ k < n, f k < pulse w 1) : digit w i (pack w n f) = f i := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, ← show pulse w i = 2^(w*i) by simp [pulse, Nat.shiftLeft_eq],
      pack_div _ _ _ _ hi.le hf]
  rw [show n-i = 1+(n-i-1) by omega]
  unfold pack
  rw [sum_range_add, sum_range_one]
  simp only [Nat.add_zero, pulse_eq, pow_zero, mul_one, pow_one]
  rw [show (∑ x ∈ range (n-i-1), f (i+(1+x)) * (2^w)^(1+x)) =
        2^w * (∑ x ∈ range (n-i-1), f (i+(1+x)) * (2^w)^x) by
      simp only [mul_sum, pow_add, pow_one, mul_left_comm],
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by simpa [pulse_eq] using hf i hi)]

def ones (w n : ℕ) : ℕ := (pulse w n - 1)/(pulse w 1 - 1)

theorem ones_eq (w n : ℕ) (hw : 0 < w) :
    ones w n = pack w n (fun _ => 1) := by
  have h : 1 < pulse w 1 := by
    rw [pulse_eq,pow_one]
    exact one_lt_pow₀ (by decide) (by omega)
  have h1 : (pulse w 1 - 1) * pack w n (fun _ => 1) + 1 = pulse w n := by
    induction n with
    | zero => simp [pack,pulse_eq]
    | succ n ih =>
      rw [pack_succ,pulse_add,one_mul, mul_add]
      have h' : pulse w 1-1+1 = pulse w 1 := by omega
      nlinarith [congrArg (· * pulse w n) h']
  unfold ones
  rw [← h1, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]

def affine (w a d n : ℕ) : ℕ :=
  let b := pulse w 1
  let K := ones w n
  a*K + d*((n*pulse w n - b*K)/(b-1))

theorem affine_eq (w a d n : ℕ) (hw : 0 < w) :
    affine w a d n = pack w n (fun k => a+d*k) := by
  have h : 1 < pulse w 1 := by
    rw [pulse_eq,pow_one]
    exact one_lt_pow₀ (by decide) (by omega)
  have h1 : (pulse w 1-1) * pack w n id + pulse w 1 * pack w n (fun _ => 1) =
      n*pulse w n := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pack_succ,pack_succ,pulse_add]
      simp only [id_eq,one_mul]
      have h' : pulse w 1-1+1 = pulse w 1 := by omega
      nlinarith [congrArg (· * (n*pulse w n)) h']
  unfold affine
  dsimp only
  rw [ones_eq _ _ hw, ← h1, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
  rw [show (fun k => a+d*k) = (fun k => a*1+d*id k) by funext k; simp,
      pack_add,pack_mul,pack_mul]


def compare (w n x low a d : ℕ) : Bool :=
  let mask := (pulse (w-1) 1) * ones w n
  ((affine w a d n + mask - ((x >>> (w*low)) % pulse w n)) &&& mask) == mask

theorem digit_and (w i x y : ℕ) :
    digit w i (x &&& y) = digit w i x &&& digit w i y := by
  simp only [digit, Nat.shiftRight_eq_div_pow, pulse_eq, pow_one,
    Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem compare_sound {w n x low a d : ℕ} {f : ℕ → ℕ}
    (hw : 0 < w) (ha : a+d*n < pulse (w-1) 1)
    (hf : ∀ k < n, f k < pulse (w-1) 1)
    (hx : (x >>> (w*low)) % pulse w n = pack w n f)
    (hc : compare w n x low a d = true) :
    ∀ k < n, f k ≤ a+d*k := by
  let H := pulse (w-1) 1
  have hp : pulse w 1 = 2*H := by
    unfold H
    simp only [pulse_eq,pow_one]
    calc
      _ = 2^((w-1)+1) := by rw [Nat.sub_add_cancel hw]
      _ = _ := by rw [pow_succ]; ring
  have hb (k : ℕ) (hk : k < n) : a+d*k < H :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left d hk.le) _) ha
  have h0 : H*ones w n = pack w n (fun _ => H) := by
    rw [ones_eq _ _ hw, ← pack_mul]
    simp
  have h1 : affine w a d n + H*ones w n =
      pack w n (fun k => a+d*k+H-f k) + pack w n f := by
    rw [h0,affine_eq _ _ _ _ hw, ← pack_add, ← pack_add]
    apply sum_congr rfl
    intro k hk
    have hh : f k < H := hf _ (mem_range.mp hk)
    dsimp only
    rw [Nat.sub_add_cancel (by omega)]
  unfold compare at hc
  dsimp only at hc
  rw [hx, h1, Nat.add_sub_cancel, h0] at hc
  have h2 := beq_iff_eq.mp hc
  intro k hk
  have h3 := congrArg (digit w k) h2
  have hh : 0 < H := pulse_pos _ _
  have hd : ∀ i < n, a+d*i+H-f i < pulse w 1 := by
    intro i hi
    rw [hp]
    specialize hb i hi
    omega
  have he : ∀ _i : ℕ, H < pulse w 1 := by intro _; rw [hp]; omega
  rw [digit_and, digit_pack _ _ _ _ hk hd, digit_pack _ _ _ _ hk (fun i _ => he i)] at h3
  have h4 : H ≤ a+d*k+H-f k := by
    by_contra! h
    have h5 : (a+d*k+H-f k) &&& H = 0 := by
      unfold H at h ⊢
      rw [pulse_eq,pow_one] at h ⊢
      rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
      simp
    rw [h5] at h3
    omega
  omega

end GlobalOptimality.MeshCount.Packed
