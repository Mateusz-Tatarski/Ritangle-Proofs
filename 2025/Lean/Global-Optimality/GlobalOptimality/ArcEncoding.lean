import GlobalOptimality.ChordTrace

/-! # Integer encoding for the short-arc certificates

A field occupies 40 bits. Rational fields are in hundred millionths.
The proof only depends on the decoded data passing the tests in
ChordTrace. It does not require any assumption about the encoder.
-/

namespace GlobalOptimality.FourIndices.Arc.Encoding
open FourDirections

def nth (u i : ℕ) : ℕ := (u >>> (40*i)) % 1099511627776

def rat (u i : ℕ) : ℚ := (nth u i : ℚ) / 100000000

def site (u i : ℕ) : Site :=
  let k := 6*i
  ⟨(nth u k : ℤ)-1024,(nth u (k+1) : ℤ)-1024,rat u (k+2),rat u (k+3),
    rat u (k+4),rat u (k+5)⟩

def gap (u i : ℕ) : Arc.Gap := ⟨rat u (2*i),rat u (2*i+1)⟩

def step (u i : ℕ) : Check :=
  match nth u i with
  | 0 => .empty
  | 1 => .apart ⟨rat u (i+1),rat u (i+2),rat u (i+3)⟩
  | j => .common ⟨rat u (i+1),rat u (i+2),rat u (i+3),rat u (i+4)⟩ (j == 3)

def action (u i : ℕ) : Action :=
  let k := 11*i
  let code := nth u k
  ⟨code / 512, code % 2 == 1, code / 2 % 256,step u (k+1),step u (k+6)⟩

def trace (h ps ds as' : ℕ) : Trace :=
  let n := nth h 5
  ⟨nth h 0 == 1, rat h 1, rat h 2, rat h 3, rat h 4,
    (List.range n).map (site ps),(List.range (n*(n-1)/2)).map (gap ds),
    (List.range (nth h 6)).map (action as'),nth h 7⟩

def frame (f : ℕ) : Frame :=
  ⟨rat f 0,rat f 1,rat f 2,rat f 3,rat f 4,rat f 5,rat f 6,rat f 7,rat f 8⟩

def check (f h ps ds as' : ℕ) : Bool := (trace h ps ds as').valid (frame f)

end GlobalOptimality.FourIndices.Arc.Encoding
