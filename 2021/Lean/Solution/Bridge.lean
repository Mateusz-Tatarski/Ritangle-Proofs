import Solution.Packing

/-! # Conversion in both directions between triples and the problem statement -/
namespace Ritangle2021.Proof

def coords (b : Box) : P := ⟨b 0,b 1,b 2⟩
def triple (p : P) : Box := ![p.x,p.y,p.z]
def readBall (s : Sphere) : Ball := ⟨coords s.centre, s.radius⟩
def makeSphere (a : Ball) : Sphere := ⟨triple a.p, a.r⟩

theorem coords_inj {b c : Box} (h : coords b = coords c) : b = c := by
  simp only [coords, P.mk.injEq] at h
  funext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem fits_iff (b : Box) (s : Sphere) : Fits b s ↔ fit (coords b) (readBall s) := by
  constructor
  · rintro ⟨h,hf⟩
    exact ⟨h,(hf 0).1,(hf 0).2,(hf 1).1,(hf 1).2,(hf 2).1,(hf 2).2⟩
  · rintro ⟨h,h0,k0,h1,k1,h2,k2⟩
    refine ⟨h,fun i => ?_⟩
    fin_cases i
    · exact ⟨h0,k0⟩
    · exact ⟨h1,k1⟩
    · exact ⟨h2,k2⟩

theorem compatible_iff (s t : Sphere) : Compatible s t ↔ good (readBall s) (readBall t) := by
  unfold Compatible good
  rw [distanceSquared, Fin.sum_univ_three]
  exact and_congr ⟨fun h e => h (coords_inj e),fun h e => h (congrArg coords e)⟩ Iff.rfl

def testPairs {α : Type} (f : α → α → Bool) : List α → Bool
  | [] => true
  | x::xs => xs.all (f x) && testPairs f xs

theorem testPairs_iff {α : Type} (f : α → α → Bool) (l : List α) :
    testPairs f l = true ↔ l.Pairwise (fun a b => f a b = true) := by
  induction l with
  | nil => simp [testPairs]
  | cons a l ih => simp only [testPairs, Bool.and_eq_true, List.pairwise_cons,
      List.all_eq_true, ih]

def fitsTest (b : P) (a : Ball) : Bool :=
  decide (0 < a.r ∧ a.r ≤ a.p.x ∧ a.p.x + a.r ≤ b.x ∧ a.r ≤ a.p.y ∧
    a.p.y + a.r ≤ b.y ∧ a.r ≤ a.p.z ∧ a.p.z + a.r ≤ b.z)

def goodTest (a c : Ball) : Bool :=
  decide (a.p ≠ c.p ∧ ((a.r+c.r)^2 ≤ dist2 a.p c.p ∨
    dist2 a.p c.p ≤ Nat.dist a.r c.r ^ 2))

theorem packing_good : packing.Pairwise good := by
  have h : testPairs goodTest packing = true := by decide +kernel
  exact ((testPairs_iff _ _).mp h).imp (fun hh => of_decide_eq_true hh)

theorem packing_fit : ∀ a ∈ packing, fit ⟨16,17,18⟩ a := by
  have h : packing.all (fitsTest ⟨16,17,18⟩) = true := by decide +kernel
  unfold fit
  exact fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha)

end Ritangle2021.Proof

namespace Ritangle2021
open Proof

def winningBox : Box := triple ⟨16,17,18⟩
def winningSpheres : List Sphere := packing.map makeSphere

theorem feasible : Valid winningBox winningSpheres := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · rw [Fin.sum_univ_three]
    decide
  · intro s hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    exact (fits_iff _ _).mpr (packing_fit a ha)
  · apply List.pairwise_map.mpr
    exact packing_good.imp fun h => (compatible_iff _ _).mpr h

theorem attained : 1610 = volume winningSpheres := by decide +kernel

end Ritangle2021
