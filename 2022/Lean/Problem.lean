import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Ritangle 2022, Stage 3 — Volcania

Distances on the map and heights are in kilometres. Speeds are horizontal
speeds in metres per second. The shore convention follows MEI's scoring sheet.
https://mei.org.uk/resource/ritangle-2022/
-/

namespace Ritangle2022

noncomputable section

structure Point where
  x : ℕ
  y : ℕ

/-- A sea point on the outer edge of the land grid. At least one inward
horizontal or vertical step reaches dry land. -/
def Shore (p : Point) : Prop :=
  28 ^ 2 ≤ p.x ^ 2 + p.y ^ 2 ∧
    ((0 < p.x ∧ (p.x - 1) ^ 2 + p.y ^ 2 < 28 ^ 2) ∨
     (0 < p.y ∧ p.x ^ 2 + (p.y - 1) ^ 2 < 28 ^ 2))

structure Peak where
  point : Point
  c : ℕ

def Summit (p : Peak) : Prop :=
  0 < p.point.x ∧ 0 < p.point.y ∧ 0 < p.c ∧
    p.point.x ^ 2 + p.point.y ^ 2 + p.c ^ 2 = 734

structure Stop where
  point : Point
  height : ℝ

def Peak.stop (p : Peak) : Stop :=
  ⟨p.point, 3 * (p.c : ℝ) / 16⟩

def distance (a b : Point) : ℝ :=
  Real.sqrt (((a.x : ℝ) - b.x) ^ 2 + ((a.y : ℝ) - b.y) ^ 2)

/-- In the 2022 speed formula, the signed grade tan β is positive downhill. -/
def mapSpeed (grade θ : ℝ) : ℝ :=
  2 * (grade * (1 + Real.cos (2 * θ)) + Real.sin (2 * θ))

/-- One slope is shared by all the cones. The runner can choose a separate
stride angle on each kind of terrain. -/
structure Speeds where
  grade : ℝ
  flat : ℝ
  uphill : ℝ
  downhill : ℝ
  positive : 0 < grade ∧ 0 < flat ∧ 0 < uphill
  flatMax : IsGreatest (Set.range (mapSpeed 0)) flat
  uphillMax : IsGreatest (Set.range (mapSpeed (-grade))) uphill
  downhillMax : IsGreatest (Set.range (mapSpeed grade)) downhill
  ratio : downhill = 4 * uphill

/-- Neither summit may lie strictly below the other cone's surface. -/
def Allowed (s : Speeds) (a b : Stop) : Prop :=
  |a.height - b.height| ≤ s.grade * distance a.point b.point

/-- The two profiles meet at this altitude, or reach the coastal plain first. -/
def saddle (s : Speeds) (a b : Stop) : ℝ :=
  max 0 ((a.height + b.height - s.grade * distance a.point b.point) / 2)

def legSeconds (s : Speeds) (a b : Stop) : ℝ :=
  let h := saddle s a b
  let down := (a.height - h) / s.grade
  let up := (b.height - h) / s.grade
  let level := distance a.point b.point - down - up
  1000 * (down / s.downhill + level / s.flat + up / s.uphill)

structure Route where
  start : Point
  peaks : List Peak
  finish : Point

def Route.stops (r : Route) : List Stop :=
  ⟨r.start, 0⟩ :: (r.peaks.map Peak.stop ++ [⟨r.finish, 0⟩])

def Valid (s : Speeds) (r : Route) : Prop :=
  Shore r.start ∧ Shore r.finish ∧ r.peaks.Nodup ∧
    (∀ p, p ∈ r.peaks ↔ Summit p) ∧ r.stops.IsChain (Allowed s)

def seconds (s : Speeds) (r : Route) : ℝ :=
  ((r.stops.zip r.stops.tail).map fun (a, b) => legSeconds s a b).sum

/-- Find an optimal route and its time in hundredths of a second. Compare
unrounded times, allowing both ends of the route to vary. -/
def FinalQuestion (r : Route) (centiseconds : ℤ) : Prop :=
  ∃ s : Speeds, Valid s r ∧
    (∀ other, Valid s other → seconds s r ≤ seconds s other) ∧
    round (100 * seconds s r) = centiseconds

end

end Ritangle2022
