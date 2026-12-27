import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Digit arrays for simultaneous mesh bounds

The entries of a column are combined in a single natural number.
The gap between consecutive entries prevents carries. Looking up a
rectangle then takes a single intersection of two bit masks.
-/
namespace GlobalOptimality.MeshWords
noncomputable section

def word (b n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, 2^(b*i)*f i

variable {b n i j : ℕ} {f g : ℕ → ℕ}

theorem ext (h : ∀ i < n, f i = g i) : word b n f = word b n g :=
  Finset.sum_congr rfl fun i hi => by rw [h _ (Finset.mem_range.mp hi)]

@[simp] theorem empty : word b 0 f = 0 := by simp [word]

theorem succ (b n : ℕ) (f : ℕ → ℕ) :
    word b (n+1) f = 2^(b*n)*f n + word b n f := by
  rw [word,Finset.sum_range_succ,add_comm,word]

theorem zero (b n : ℕ) : word b n (fun _ => 0) = 0 := by simp [word]

theorem plus (b n : ℕ) (f g : ℕ → ℕ) :
    word b n (fun i => f i + g i) = word b n f + word b n g := by
  simp only [word,mul_add,Finset.sum_add_distrib]

theorem times (b n k : ℕ) (f : ℕ → ℕ) :
    word b n (fun i => f i * k) = word b n f * k := by
  simp only [word,Finset.sum_mul,mul_assoc]

theorem bound (h : ∀ i < n, f i < 2^b) : word b n f < 2^(b*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ, Nat.mul_succ, pow_add]
    calc
      _ < 2^(b*n)*f n + 2^(b*n) := Nat.add_lt_add_left
        (ih (fun i hi => h i (by omega))) _
      _ = 2^(b*n)*(f n+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (h n (by omega))

theorem bit (h : ∀ k < n, f k < 2^b) (hi : i < n) (hj : j < b) :
    (word b n f).testBit (b*i+j) = (f i).testBit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : ∀ k < n, f k < 2^b := fun k hk => h k (by omega)
    rw [succ, Nat.testBit_two_pow_mul_add _ (bound h')]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi'|rfl
    · have h₁ := Nat.mul_le_mul_left b hi'
      rw [Nat.mul_succ] at h₁
      rw [ite_eq_left (by omega)]
      exact ih h' hi'
    rw [ite_eq_right (by omega)]
    simp

def rep (b n : ℕ) : ℕ := (((1 <<< b)^n)-1)/((1 <<< b)-1)

theorem rep_eq (hb : 0 < b) (n : ℕ) : rep b n = word b n (fun _ => 1) := by
  have h : ∀ m, 2^(b*m) = word b m (fun _ => 1) * (2^b-1) + 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ, Nat.mul_succ, pow_add, add_mul, mul_one, mul_tsub, mul_one]
      have hl : 2^(b*m) ≤ 2^(b*m)*2^b :=
        Nat.le_mul_of_pos_right _ (by positivity)
      omega
  have hp : 0 < 2^b-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hb.ne')
  simp only [rep,Nat.shiftLeft_eq,one_mul,← Nat.pow_mul,h n,Nat.add_sub_cancel,
    Nat.mul_div_cancel _ hp]

theorem initial (hb : 0 < b) (hi : i ≤ n) :
    rep b i = word b n (fun k => if k < i then 1 else 0) := by
  induction n, hi using Nat.le_induction with
  | base =>
    rw [rep_eq hb]
    apply ext
    intro k hk
    rw [ite_eq_left hk]
  | succ n h ih =>
    rw [succ,ite_eq_right (by omega),mul_zero,zero_add,← ih]

theorem tail (hb : 0 < b) (hi : i ≤ n) :
    rep b n - rep b i = word b n (fun k => if i ≤ k then 1 else 0) := by
  rw [initial hb hi,rep_eq hb]
  have h : word b n (fun _ => 1) =
      word b n (fun k => if i ≤ k then 1 else 0) +
      word b n (fun k => if k < i then 1 else 0) := by
    rw [← plus]
    apply ext
    intro k _
    split_ifs <;> omega
  omega

theorem band (hb : 0 < b) (hi : i ≤ j) (hj : j ≤ n) :
    rep b j - rep b i = word b n (fun k => if i ≤ k ∧ k < j then 1 else 0) := by
  rw [initial hb hj,initial hb (hi.trans hj)]
  have h : word b n (fun k => if k < j then 1 else 0) =
      word b n (fun k => if i ≤ k ∧ k < j then 1 else 0) +
      word b n (fun k => if k < i then 1 else 0) := by
    rw [← plus]
    apply ext
    intro k _
    split_ifs <;> omega
  omega

/-- A run may cross the edge of the fundamental square. -/
def run (b m l u : ℕ) : ℕ :=
  let j := l % m
  let z := j + (u-l) + 1
  (rep b (min m z) - rep b j) + rep b (min j (z-m))

def covers (m l u x : ℕ) : Prop :=
  l%m ≤ x ∧ x ≤ l%m + (u-l) ∨ x < l%m ∧ x+m ≤ l%m+(u-l)

instance (m l u x : ℕ) : Decidable (covers m l u x) := by unfold covers; infer_instance

theorem run_eq {m : ℕ} (hm : 0 < m) (hb : 0 < b) (l u : ℕ) :
    run b m l u = word b m (fun i => if covers m l u i then 1 else 0) := by
  have h := Nat.mod_lt l hm
  simp only [run]
  rw [band (i := l%m) hb (by omega) (min_le_left m (l%m+(u-l)+1)),initial hb (le_trans (min_le_left (l%m) _) h.le),← plus]
  apply ext
  intro k hk
  unfold covers
  split_ifs <;> omega

theorem covers_mod {m l u x : ℕ} (hm : 0 < m) (hl : l ≤ x) (hu : x ≤ u) :
    covers m l u (x%m) := by
  unfold covers
  have hx := Nat.mod_add_div x m
  have h₀ := Nat.mod_add_div l m
  rcases eq_or_lt_of_le (show l/m ≤ x/m from Nat.div_le_div_right hl) with h|h
  · rw [h] at h₀
    omega
  have h₁ := Nat.mul_le_mul_left m h
  rw [Nat.mul_succ] at h₁
  omega

def matrix (m : ℕ) (f : ℕ → ℕ → ℕ) : ℕ := word (12*m) m (fun i => word 12 m (f i))

theorem plus_matrix (m : ℕ) (f g : ℕ → ℕ → ℕ) :
    matrix m (fun i j => f i j + g i j) = matrix m f + matrix m g := by
  simp only [matrix,plus]

theorem bit_matrix {m x y : ℕ} {a : ℕ → ℕ → ℕ}
    (ha : ∀ i < m, ∀ j < m, a i j < 4096) (hx : x < m) (hy : y < m) :
    (matrix m a).testBit (12*m*x+(12*y+11)) = (a x y).testBit 11 := by
  have h : ∀ i < m, word 12 m (a i) < 2^(12*m) :=
    fun i hi => bound (fun j hj => ha i hi j hj)
  rw [matrix,bit h hx (by omega),bit (show ∀ j < m, a x j < 2^12 from fun j hj =>
    ha x hx j hj) hy (by decide)]

def mask (m l u v w : ℕ) : ℕ := run (12*m) m l u * (run 12 m v w * 2048)

def stencil (m l u v w i j : ℕ) : ℕ :=
  if covers m l u i ∧ covers m v w j then 2048 else 0

theorem mask_eq {m : ℕ} (hm : 0 < m) (l u v w : ℕ) :
    mask m l u v w = matrix m (stencil m l u v w) := by
  unfold mask matrix
  rw [run_eq hm (by positivity),run_eq hm (by decide),← times,← times]
  apply ext
  intro i _
  by_cases h : covers m l u i
  · simp only [h,ite_true,one_mul]
    apply ext
    intro j _
    unfold stencil
    split_ifs <;> simp_all
  simp only [ite_eq_right h,zero_mul]
  rw [← zero 12 m]
  apply ext
  intros
  simp [stencil,h]

def fill (m t : ℕ) : ℕ := rep (12*m) m * (rep 12 m * t)

theorem fill_eq {m : ℕ} (hm : 0 < m) (t : ℕ) :
    fill m t = matrix m (fun _ _ => t) := by
  unfold fill matrix
  rw [rep_eq (show 0 < 12*m by omega),rep_eq (by decide : 0 < 12),← times,← times]
  simp

def upper (m data l u v w n : ℕ) : Bool :=
  decide (n ≤ 2047) && ((data + fill m (2047-n)) &&& mask m l u v w == 0)

theorem upper_sound {m l u v w n x y : ℕ} {a : ℕ → ℕ → ℕ}
    (hm : 0 < m) (ha : ∀ i < m, ∀ j < m, a i j ≤ 2048)
    (hl : l ≤ x) (hu : x ≤ u) (hv : v ≤ y) (hw : y ≤ w)
    (ht : upper m (matrix m a) l u v w n = true) :
    a (x%m) (y%m) ≤ n := by
  simp only [upper,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  have h := ht.2
  rw [mask_eq hm,fill_eq hm,← plus_matrix] at h
  have hx := Nat.mod_lt x hm
  have hy := Nat.mod_lt y hm
  have hb := congrArg (fun p : ℕ => p.testBit (12*m*(x%m)+(12*(y%m)+11))) h
  have ha' : ∀ i < m, ∀ j < m, a i j + (2047-n) < 4096 := by
    intro i hi j hj
    have := ha i hi j hj
    omega
  have hs : ∀ i < m, ∀ j < m, stencil m l u v w i j < 4096 := by
    intros
    unfold stencil
    split <;> decide
  rw [Nat.testBit_and,bit_matrix ha' hx hy,bit_matrix hs hx hy,stencil,
    ite_eq_left ⟨covers_mod hm hl hu,covers_mod hm hv hw⟩] at hb
  by_contra! hn
  have hp : 2048 ≤ a (x%m) (y%m)+(2047-n) := by omega
  rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (i := 11) hp (ha' _ hx _ hy)] at hb
  simp at hb
  exact absurd hb (by decide)

end
end GlobalOptimality.MeshWords
