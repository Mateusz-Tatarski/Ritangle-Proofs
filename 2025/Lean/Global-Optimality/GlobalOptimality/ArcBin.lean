module

public import GlobalOptimality.ArcTable
public import GlobalOptimality.ArcBands

@[expose] public section

namespace GlobalOptimality.MovingArc



def checkBin (band : Band) (i : ℕ) : Bool :=
  let m := band.m i
  if m = 0 then true else
  (List.range 64).all fun j => decide (m ≤ dpMissed band.gap 700 (tests band i j))

end GlobalOptimality.MovingArc
