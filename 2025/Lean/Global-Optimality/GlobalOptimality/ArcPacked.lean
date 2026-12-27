module

public import GlobalOptimality.ArcArithmetic

@[expose] public section

/-! # Packed interval recurrence

A digit at index j represents tick j. The high bit in each digit
allows simultaneous comparisons. The prefix maximum is computed by
doubling its span ten times. A spaced set has at most seven ticks.
-/

namespace GlobalOptimality.MovingArc
namespace PackedTicks

def unit (n : ℕ) := 1 <<< (10*n)
def units (n : ℕ) := (unit n-1)/1023

def encode (a : TickInterval) : ℕ :=
  unit a.1 * units (a.2+1-a.1)

def weights (xs : List TickInterval) : ℕ :=
  xs.foldl (fun s a => s+encode a) 0

def largest (x y : ℕ) : ℕ :=
  let high := 512 * units 700
  let mask := ((x+high-y) &&& high) >>> 9
  (x &&& (mask*511)) + (y &&& ((units 700-mask)*511))

def prefixStep (x k : ℕ) : ℕ :=
  largest x ((x <<< (10*(1 <<< k))) % unit 700)

def prefixMax (x : ℕ) : ℕ :=
  (List.range 10).foldl prefixStep x

def recurrence (gap ws : ℕ) (x : ℕ) : ℕ :=
  prefixMax (ws + ((x <<< (10*gap)) % unit 700))

def cost (gap : ℕ) (xs : List TickInterval) : ℕ :=
  let ws := weights xs
  let d := (List.range 7).foldl (fun acc _ => recurrence gap ws acc) 0
  (d >>> (10*699)) % 1024

def check (b : Band) (i j : ℕ) : Bool :=
  let xs := tests b i j
  decide (b.m i + cost b.gap xs ≤ xs.length)

def checkBin (b : Band) (i : ℕ) : Bool :=
  if b.m i = 0 then true else (List.range 64).all (check b i)

def checkRange (b : Band) (start n : ℕ) : Bool :=
  (List.range n).all fun i => checkBin b (start+i)

def Certified (b : Band) (i n : ℕ) := checkRange b i n = true

theorem certify {b : Band} {i n : ℕ} (h : checkRange b i n = true) : Certified b i n := h

theorem join {b : Band} {i n m : ℕ} (h : Certified b i n)
    (h' : Certified b (i+n) m) : Certified b i (n+m) := by
  unfold Certified at *
  apply List.all_eq_true.mpr
  intro k hk
  have hk' := List.mem_range.mp hk
  by_cases h₁ : k < n
  · exact List.all_eq_true.mp h k (List.mem_range.mpr h₁)
  · have hu := List.all_eq_true.mp h' (k-n) (List.mem_range.mpr (by omega))
    rw [show i+n+(k-n) = i+k by omega] at hu
    exact hu

theorem checked {b : Band} (h : Certified b 0 256) :
    ∀ i < 256, checkBin b i = true := by
  intro i hi
  unfold Certified at h
  simpa using List.all_eq_true.mp h i (List.mem_range.mpr hi)

attribute [irreducible] Certified

end PackedTicks
end GlobalOptimality.MovingArc
