import GlobalOptimality.MeshWords

/-! # The footprint profile of a whole period

For each possible abscissa of a mesh square, count the sites in lattice
columns. Each lattice column has at most two jumps as the ordinate varies
over a period. All ordinates can therefore be processed by two masks.
-/
namespace GlobalOptimality.MeshWords
noncomputable section
set_option maxHeartbeats 600000

structure Raster where
  m : ℕ
  b : ℕ
  q : ℕ

namespace Raster
variable (r : Raster)

structure Valid (r : Raster) : Prop where
  pos : 0 < r.m
  small : r.b ≤ 16
  rad : r.q < r.m*r.b*(r.m*r.b)

def dx (i k : ℕ) : ℕ := max (i + r.m*r.b - r.m*k) (r.m*k - (i+1+r.m*r.b))

def extent (i k : ℕ) : ℕ := Nat.sqrt (r.q - r.dx i k*r.dx i k)

def size (j h : ℕ) : ℕ :=
  2*(h/r.m) + (if r.m-1-h%r.m ≤ j then 1 else 0) + (if j < h%r.m+1 then 1 else 0)

def amount (i k j : ℕ) : ℕ :=
  if r.dx i k*r.dx i k ≤ r.q then r.size j (r.extent i k) else 0

def stack (h : ℕ) : ℕ :=
  let p := rep 12 r.m
  p * (2*(h/r.m)) + (p - rep 12 (r.m-1-h%r.m)) + rep 12 (h%r.m+1)

def strip (i k : ℕ) : ℕ :=
  let u := r.dx i k
  if u*u ≤ r.q then r.stack (Nat.sqrt (r.q-u*u)) else 0

def line (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => line i n + r.strip i n

def rows : ℕ → ℕ
  | 0 => 0
  | n+1 => (1 <<< (12*r.m))^n * r.line n (2*r.b+1) + rows n

def table := r.rows r.m

def value (i j : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (2*r.b+1), r.amount i k j

variable {r} (hr : r.Valid)
include hr

theorem stack_eq (h : ℕ) : r.stack h = word 12 r.m (fun j => r.size j h) := by
  have h₁ := Nat.mod_lt h hr.pos
  simp only [stack,size,plus]
  rw [tail (by decide : 0 < 12) (by omega : r.m-1-h%r.m ≤ r.m),
    initial (by decide : 0 < 12) (by omega : h%r.m+1 ≤ r.m),
    rep_eq (by decide : 0 < 12) r.m,← times]
  simp only [one_mul]

theorem strip_eq (i k : ℕ) : r.strip i k = word 12 r.m (r.amount i k) := by
  simp only [strip]
  split
  · next h =>
    rw [stack_eq hr]
    apply ext
    intros
    simp [amount,h,extent]
  · next h =>
    rw [← zero 12 r.m]
    apply ext
    intros
    simp [amount,h]

theorem line_eq (i n : ℕ) : r.line i n =
    word 12 r.m (fun j => ∑ k ∈ Finset.range n, r.amount i k j) := by
  induction n with
  | zero => simp [line,zero]
  | succ n ih =>
    simp only [line,ih,Finset.sum_range_succ,plus,strip_eq hr]

theorem rows_eq (n : ℕ) : r.rows n =
    word (12*r.m) n (fun i => word 12 r.m (r.value i)) := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows,succ,ih,line_eq hr,Nat.shiftLeft_eq,one_mul,← pow_mul]
    rfl

theorem table_eq : r.table = matrix r.m r.value := rows_eq hr r.m

theorem extent_le (i k : ℕ) : r.extent i k < r.m*r.b :=
  Nat.sqrt_lt.mpr ((Nat.sub_le _ _).trans_lt hr.rad)

theorem value_le (i j : ℕ) : r.value i j ≤ 2048 := by
  have h : ∀ k, r.amount i k j ≤ 34 := by
    intro k
    have h₁ := Nat.div_lt_of_lt_mul (extent_le hr i k)
    have := hr.small
    unfold amount size
    split_ifs <;> omega
  have hs := Finset.sum_le_sum (s := Finset.range (2*r.b+1)) (fun k _ => h k)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] at hs
  unfold value
  have := hr.small
  omega

theorem cap {l u v w n x y : ℕ}
    (hl : l ≤ x) (hu : x ≤ u) (hv : v ≤ y) (hw : y ≤ w)
    (ht : upper r.m r.table l u v w n = true) :
    r.value (x%r.m) (y%r.m) ≤ n := by
  rw [table_eq hr] at ht
  exact upper_sound hr.pos (fun i _ j _ => value_le hr i j) hl hu hv hw ht

end Raster
end
end GlobalOptimality.MeshWords
