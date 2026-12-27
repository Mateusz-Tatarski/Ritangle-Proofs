import Init

namespace GlobalOptimality.MeshCount.Packed

namespace Fast

def pulse (w k : Nat) : Nat := 1 <<< (w*k)

def ones (w n : Nat) : Nat := (pulse w n - 1)/(pulse w 1 - 1)

def affine (w a d n : Nat) : Nat :=
  let b := pulse w 1
  let K := ones w n
  a*K + d*((n*pulse w n - b*K)/(b-1))

def compare (w n x low a d : Nat) : Bool :=
  let mask := (pulse (w-1) 1) * ones w n
  ((affine w a d n + mask - ((x >>> (w*low)) % pulse w n)) &&& mask) == mask

end Fast

def sparse (w m : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, s => if s < m then 1 else 0
  | h+1, s =>
    let r := s+2^h
    sparse w m f h s + (sparse w m f h r <<< (w*(f r-f s)))

def posOffset (m g i x : Nat) := (m*x-(i+1))^2/g
def negOffset (m g i x : Nat) := (m*(x+1)+i)^2/g

def treePowers (m B g w i h : Nat) : Nat :=
  sparse w (B+1) (posOffset m g i) h 0 +
    (sparse w B (negOffset m g i) h 0 <<< (w*negOffset m g i 0))

def treeCounts (m B g w n i j h : Nat) : Nat :=
  (treePowers m B g w i h * treePowers m B g w j h * Fast.ones w (n+1)) % Fast.pulse w (n+1)

def treeRows (m B g w low n K a d start length : Nat) : Bool :=
  (List.range length).all fun r =>
    let i := start+r
    (List.range (i+1)).all fun j =>
      Fast.compare w n (treeCounts m B g w (low+n-1) i j 9 * K) low a d

end GlobalOptimality.MeshCount.Packed
