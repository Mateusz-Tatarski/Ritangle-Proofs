module

public import Mathlib.Algebra.Order.Round
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

/-!
# Ritangle 2020, Stage 3 — Rectangle Division

MEI's question booklet, page 35: https://mei.org.uk/resource/ritangle-2020/

A dissection is a closed set of cuts of finite length. Removing it from the
open rectangle must leave exactly four connected regions of equal area.
This allows curved cuts, junctions and closed loops.
-/

namespace Ritangle2020

open MeasureTheory Set
open scoped ENNReal

/-- Using the Euclidean metric is essential for measuring diagonal and curved cuts. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The closed rectangle of width `a` and height 1. -/
def rectangle (a : ℝ) : Set Plane :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ a ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}

/-- The four open regions are the connected components left after cutting. -/
structure Dissection (a : ℝ) where
  width : 1 ≤ a
  cuts : Set Plane
  closed : IsClosed cuts
  contained : cuts ⊆ rectangle a
  finiteLength : μH[1] cuts < ∞
  pieces : Fin 4 → Set Plane
  isOpen : ∀ i, IsOpen (pieces i)
  connected : ∀ i, IsConnected (pieces i)
  disjoint : Pairwise (fun i j => Disjoint (pieces i) (pieces j))
  cover : (⋃ i, pieces i) = interior (rectangle a) \ cuts
  equalArea : ∀ i, volume (pieces i) = ENNReal.ofReal (a / 4)

/-- Measure the union of the internal cuts once, excluding the outer perimeter. -/
noncomputable def Dissection.length {a : ℝ} (D : Dissection a) : ℝ :=
  (μH[1] (D.cuts ∩ interior (rectangle a))).toReal

/-- Some dissection attains `L`, and every dissection has length at least `L`. -/
def IsMinimum (a L : ℝ) : Prop :=
  IsLeast (Set.range (Dissection.length (a := a))) L

/-- An answer is the minimum rounded to the nearest ten-thousandth, expressed
as an integer number of ten-thousandths. Halfway cases round upwards. -/
def IsAnswer (a : ℝ) (tenThousandths : ℤ) : Prop :=
  ∃ L : ℝ, IsMinimum a L ∧ round (10000 * L) = tenThousandths

/-- Find the two integers satisfying this predicate, for widths 1 and 2 in order. -/
def FinalQuestion (square wide : ℤ) : Prop :=
  IsAnswer 1 square ∧ IsAnswer 2 wide

end Ritangle2020
