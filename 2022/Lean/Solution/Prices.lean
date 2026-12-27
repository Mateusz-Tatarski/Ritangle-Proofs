import Solution.Graph

/-!
For every edge compare its integer cost to its two vertex prices and the
prices of the cuts it crosses. Vertex prices have a common positive offset
so that all computations in the checker are on natural numbers.
-/
namespace Ritangle2022.Proof

structure Cut where
  mask : ℕ
  price : ℕ

def Cut.inside (c : Cut) (i : ℕ) : Bool := ((c.mask >>> i) % 2 == 1)
def Cut.pay (c : Cut) (e : Edge) := if c.inside e.1 = c.inside e.2 then 0 else c.price
def Cut.valid (c : Cut) := !c.inside 0 && vertices.any c.inside

structure Prices where
  table : ℕ
  cuts : List Cut
  useSecond : Bool
  saving : ℕ

def shift : ℕ := 100000000000
def Prices.vertex (p : Prices) (i : ℕ) := (p.table >>> (40*i)) % 1099511627776
def Prices.base (p : Prices) (e : Edge) := p.vertex e.1 + p.vertex e.2
def Prices.bill (p : Prices) (e : Edge) :=
  p.base e + (p.cuts.map (fun c => c.pay e)).sum
def Prices.credit (p : Prices) (e : Edge) := p.bill e - (weight e + shift)
def Prices.surplus (p : Prices) (e : Edge) := (weight e + shift) - p.bill e
def Prices.total (p : Prices) :=
  2 * (((0 :: vertices).map p.vertex).sum + (p.cuts.map Cut.price).sum)
def Prices.special (p : Prices) := if p.useSecond then second else first

def available (banned : List Edge) := graph.filter (fun e => !banned.contains e)
def check (p : Prices) (forced banned : List Edge) : Bool :=
  p.cuts.all Cut.valid &&
  decide forced.Nodup &&
  (p.saving == 0 || p.special.all fun e =>
    forced.contains e || (!banned.contains e && decide (p.saving ≤ p.credit e))) &&
  decide (target + 61*shift + ((available banned).map p.credit).sum ≤
    p.total + (forced.map p.surplus).sum + p.saving)

end Ritangle2022.Proof
