import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Dist

/-!
# Ritangle 2021, Stage 3 — Spheres in a cuboid

Lengths and coordinates are whole numbers. The objective is measured
in units of the volume of a sphere of radius one.
https://mei.org.uk/resource/ritangle-2021/
-/

namespace Ritangle2021

/-- The three side lengths u, v, w, in coordinate order. -/
abbrev Box := Fin 3 → ℕ

structure Sphere where
  centre : Fin 3 → ℕ
  radius : ℕ

def Fits (box : Box) (s : Sphere) : Prop :=
  0 < s.radius ∧ ∀ i, s.radius ≤ s.centre i ∧ s.centre i + s.radius ≤ box i

def distanceSquared (s t : Sphere) : ℕ :=
  ∑ i, Nat.dist (s.centre i) (t.centre i) ^ 2

/-- The two alternatives allow external and internal tangency respectively. -/
def Compatible (s t : Sphere) : Prop :=
  s.centre ≠ t.centre ∧
    ((s.radius + t.radius) ^ 2 ≤ distanceSquared s t ∨
      distanceSquared s t ≤ Nat.dist s.radius t.radius ^ 2)

def Valid (box : Box) (spheres : List Sphere) : Prop :=
  (∀ i, 0 < box i) ∧ (∑ i, box i) ≤ 51 ∧
    (∀ s ∈ spheres, Fits box s) ∧ spheres.Pairwise Compatible

/-- Each sphere contributes its full volume, including a nested sphere. -/
def volume (spheres : List Sphere) : ℕ :=
  (spheres.map fun s => s.radius ^ 3).sum

/-- Find a box and a list of spheres attaining the maximum over all boxes. -/
def FinalQuestion (box : Box) (V : ℕ) (spheres : List Sphere) : Prop :=
  Valid box spheres ∧ V = volume spheres ∧
    ∀ otherBox otherSpheres, Valid otherBox otherSpheres → volume otherSpheres ≤ V

end Ritangle2021
