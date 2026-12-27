import Solution.Digits

/-! # Finite weights on half-integral points -/
namespace Ritangle2021.Proof

def size (b : P) := b.x * b.y * b.z
def ix (b p : P) := (p.x * b.y + p.y) * b.z + p.z
def plus (p q : P) : P := ⟨p.x+q.x, p.y+q.y, p.z+q.z⟩
def diag (r : ℕ) : P := ⟨r,r,r⟩

/-- The points in the open ball, measured from the corner of its bounding cube.
All coordinates and distances are doubled when testing membership. -/
def mask (r : ℕ) : List P :=
  (grid (diag (2*r))).filter fun p =>
    decide (dist2 ⟨2*p.x+1, 2*p.y+1, 2*p.z+1⟩ (diag (2*r)) < (2*r)^2)

def origins (b : P) (r : ℕ) := grid ⟨b.x+1-2*r, b.y+1-2*r, b.z+1-2*r⟩
def atOrigin (p : P) (r : ℕ) : Ball := ⟨plus p (diag r), r⟩

def cost (b : P) (w : ℕ) := ((List.range (size b)).map (col w)).sum
def payments (b : P) (r w : ℕ) :=
  ((mask r).map fun p => dropCols w (ix b p)).sum

/-- R = 0 for an entire box. Otherwise restrict to the inside of radius R. -/
def needed (R : ℕ) (a : Ball) : Bool :=
  R == 0 || decide (dist2 a.p (diag R) ≤ (R-a.r)^2)

def checkRadius (b : P) (R w r : ℕ) : Bool :=
  let t := payments b r w
  (origins b r).all fun p =>
    !needed R (atOrigin p r) || decide (256 * value r ≤ col t (ix b p))

def checkField (b : P) (R cap budget w : ℕ) : Bool :=
  decide (cost b w < 256*(budget+1)) &&
    (List.range cap).all fun k => checkRadius b R w (k+1)

end Ritangle2021.Proof
