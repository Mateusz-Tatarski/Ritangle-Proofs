import GlobalOptimality.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Data.Set.Card

/-! # The set of discs and its translation orbits

This gives the formulation of admissibility in Section 1 directly with
closed balls. A disc is specified by its centre and its positive radius.
Its orbit is its class modulo the two periods, with the radius unchanged.
The number of orbits is a cardinality, independent of any indexing.
-/

namespace GlobalOptimality
open Metric
noncomputable section

namespace DiscOrbits

def move (u v : ℂ) (d : ℂ × ℝ) (a b : ℤ) : ℂ × ℝ :=
  (d.1 + (a:ℂ)*u + (b:ℂ)*v, d.2)

variable {u v : ℂ} {d e : ℂ × ℝ}

@[simp] theorem move_zero (u v : ℂ) (d : ℂ × ℝ) : move u v d 0 0 = d := by
  simp [move]

theorem move_add (u v : ℂ) (d : ℂ × ℝ) (a b c f : ℤ) :
    move u v (move u v d a b) c f = move u v d (a+c) (b+f) := by
  apply Prod.ext
  · simp only [move, Int.cast_add]
    ring
  rfl

def relation (u v : ℂ) : Setoid (ℂ × ℝ) where
  r d e := ∃ a b : ℤ, move u v d a b = e
  iseqv := by
    constructor
    · exact fun d => ⟨0, 0, move_zero u v d⟩
    · rintro d _ ⟨a,b,rfl⟩
      exact ⟨-a, -b, by simp [move_add]⟩
    · rintro d _ _ ⟨a,b,rfl⟩ ⟨c,f,rfl⟩
      exact ⟨a+c, b+f, (move_add ..).symm⟩

def orbit (u v : ℂ) : ℂ × ℝ → Quotient (relation u v) :=
  Quotient.mk _

theorem orbit_eq : orbit u v d = orbit u v e ↔ ∃ a b : ℤ, move u v d a b = e :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := relation u v) h⟩

@[simp] theorem orbit_move (u v : ℂ) (d : ℂ × ℝ) (a b : ℤ) :
    orbit u v (move u v d a b) = orbit u v d :=
  (orbit_eq.mpr ⟨a,b,rfl⟩).symm

/-- A nonzero determinant makes the integer action free. -/
theorem move_injective (h : u.re*v.im-u.im*v.re ≠ 0) {a b c f : ℤ}
    (he : move u v d a b = move u v d c f) : a = c ∧ b = f := by
  have hre := congrArg (fun z => z.1.re) he
  have him := congrArg (fun z => z.1.im) he
  simp [move,Complex.mul_re,Complex.mul_im] at hre him
  constructor
  · have ha : ((a:ℝ)-c)*(u.re*v.im-u.im*v.re) = 0 := by
      linear_combination v.im * hre - v.re * him
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right h)
  have hb : ((b:ℝ)-f)*(u.re*v.im-u.im*v.re) = 0 := by
    linear_combination u.re * him - u.im * hre
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right h)

end DiscOrbits
open DiscOrbits

/-- Admissibility as a translation-invariant set of discs. -/
structure AdmissibleFamily where
  u : ℂ
  v : ℂ
  independent : u.re*v.im-u.im*v.re ≠ 0
  discs : Set (ℂ × ℝ)
  positive : ∀ d ∈ discs, 0 < d.2
  sizes : (Prod.snd '' discs).encard ≤ 3
  invariant : ∀ d ∈ discs, ∀ a b : ℤ, move u v d a b ∈ discs
  finite_orbits : (orbit u v '' discs).Finite
  packing : ∀ d ∈ discs, ∀ e ∈ discs, d ≠ e →
    Disjoint (interior (closedBall d.1 d.2)) (interior (closedBall e.1 e.2))
  cover : ∀ x y : ℤ, ∃ d ∈ discs, grid x y ∈ closedBall d.1 d.2

namespace AdmissibleFamily
variable (F : AdmissibleFamily)

def orbits := orbit F.u F.v '' F.discs

def area : ℝ := |F.u.re*F.v.im-F.u.im*F.v.re|

def density : ℝ := F.orbits.ncard / F.area

def score : ℝ := 1 / F.density

theorem orbits_pos : 0 < F.orbits.ncard := by
  obtain ⟨d,hd,_⟩ := F.cover 0 0
  exact (Set.ncard_pos F.finite_orbits).mpr ⟨_,d,hd,rfl⟩

private def labels : Fin F.orbits.ncard ≃ F.orbits :=
  (Nat.equivFinOfCardPos (α := F.orbits) F.orbits_pos.ne').symm

private theorem has_rep (i : Fin F.orbits.ncard) :
    ∃ d ∈ F.discs, orbit F.u F.v d = (F.labels i).val :=
  (F.labels i).property

private def rep (i : Fin F.orbits.ncard) := (F.has_rep i).choose

private theorem rep_mem (i : Fin F.orbits.ncard) : F.rep i ∈ F.discs :=
  (F.has_rep i).choose_spec.1

private theorem rep_orbit (i : Fin F.orbits.ncard) :
    orbit F.u F.v (F.rep i) = (F.labels i).val :=
  (F.has_rep i).choose_spec.2

theorem mem_iff (d : ℂ × ℝ) :
    d ∈ F.discs ↔ ∃ i a b, move F.u F.v (F.rep i) a b = d := by
  constructor
  · intro hd
    obtain ⟨i,hi⟩ := F.labels.surjective ⟨_,d,hd,rfl⟩
    refine ⟨i,orbit_eq.mp ?_⟩
    rw [F.rep_orbit,hi]
  rintro ⟨i,a,b,rfl⟩
  exact F.invariant _ (F.rep_mem i) a b

private theorem rep_separate (i j : Fin F.orbits.ncard) (a b c f : ℤ)
    (hne : i ≠ j ∨ a ≠ c ∨ b ≠ f) :
    (F.rep i).2 + (F.rep j).2 ≤
      dist (move F.u F.v (F.rep i) a b).1 (move F.u F.v (F.rep j) c f).1 := by
  have hd := F.invariant _ (F.rep_mem i) a b
  have he := F.invariant _ (F.rep_mem j) c f
  have h := F.packing _ hd _ he (by
    intro h
    have heq := congrArg (orbit F.u F.v) h
    rw [orbit_move,orbit_move,F.rep_orbit,F.rep_orbit] at heq
    have hij := F.labels.injective (Subtype.ext heq)
    subst j
    obtain ⟨rfl,rfl⟩ := move_injective F.independent h
    simp at hne)
  have hp := F.positive _ hd
  have hq := F.positive _ he
  rw [interior_closedBall _ hp.ne',interior_closedBall _ hq.ne'] at h
  exact (disjoint_ball_ball_iff hp hq).mp h

private theorem radii : (Prod.snd '' F.discs).Finite ∧ (Prod.snd '' F.discs).ncard ≤ 3 :=
  (Set.encard_le_coe_iff_finite_ncard_le (k := 3)).mp (by simpa using F.sizes)

/-- Choose one representative from every orbit. Distinct addresses
specify distinct discs, including distinct translates of the same disc. -/
def arrangement : Arrangement where
  orbitCount := F.orbits.ncard
  orbitCount_pos := F.orbits_pos
  u := F.u
  v := F.v
  det_ne := F.independent
  centre := fun i => (F.rep i).1
  radius := fun i => (F.rep i).2
  radius_pos := fun i => F.positive _ (F.rep_mem i)
  sizes := F.radii.1.toFinset
  sizes_card := by rw [← Set.ncard_eq_toFinset_card _ F.radii.1]; exact F.radii.2
  radius_mem := fun i => F.radii.1.mem_toFinset.mpr ⟨_,F.rep_mem i,rfl⟩
  separate := F.rep_separate
  cover := by
    intro x y
    obtain ⟨d,hd,hxy⟩ := F.cover x y
    obtain ⟨i,a,b,rfl⟩ := (F.mem_iff d).mp hd
    exact ⟨i,a,b,hxy⟩

theorem arrangement_score : F.arrangement.score = F.score := by
  rw [score,density,one_div,inv_div]
  rfl

end AdmissibleFamily

namespace Arrangement
variable (A : Arrangement)

def originDisc (i : Fin A.orbitCount) : ℂ × ℝ := (A.centre i, A.radius i)

def discSet : Set (ℂ × ℝ) :=
  {d | ∃ i a b, move A.u A.v (A.originDisc i) a b = d}

private theorem orbit_set :
    orbit A.u A.v '' A.discSet = Set.range (fun i => orbit A.u A.v (A.originDisc i)) := by
  ext q
  constructor
  · rintro ⟨_,⟨i,a,b,rfl⟩,rfl⟩
    exact ⟨i,(orbit_move ..).symm⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,⟨i,0,0,move_zero ..⟩,rfl⟩

private theorem orbit_injective :
    Function.Injective (fun i => orbit A.u A.v (A.originDisc i)) := by
  intro i j hij
  by_contra h
  obtain ⟨a,b,he⟩ := orbit_eq.mp hij
  have hc : A.centre i + (a:ℂ)*A.u + (b:ℂ)*A.v = A.centre j := congrArg Prod.fst he
  have hd := A.separate i j a b 0 0 (.inl h)
  simp [hc] at hd
  exact (add_pos (A.radius_pos i) (A.radius_pos j)).not_ge hd

/-- Unfold all translates, forgetting the original indexing. -/
def family : AdmissibleFamily where
  u := A.u
  v := A.v
  independent := A.det_ne
  discs := A.discSet
  positive := by
    rintro _ ⟨i,a,b,rfl⟩
    exact A.radius_pos i
  sizes := by
    have h : Prod.snd '' A.discSet ⊆ (A.sizes : Set ℝ) := by
      rintro _ ⟨_,⟨i,a,b,rfl⟩,rfl⟩
      exact A.radius_mem i
    apply (Set.encard_le_encard h).trans
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast A.sizes_card
  invariant := by
    rintro _ ⟨i,a,b,rfl⟩ c f
    exact ⟨i,a+c,b+f,(move_add ..).symm⟩
  finite_orbits := by
    rw [A.orbit_set]
    exact Set.finite_range _
  packing := by
    rintro _ ⟨i,a,b,rfl⟩ _ ⟨j,c,f,rfl⟩ hne
    simp only [move,originDisc]
    rw [interior_closedBall _ (A.radius_pos i).ne',interior_closedBall _ (A.radius_pos j).ne']
    apply ball_disjoint_ball
    apply A.separate
    by_contra! h
    exact hne (by rw [h.1,h.2.1,h.2.2])
  cover := by
    intro x y
    obtain ⟨i,a,b,hi⟩ := A.cover x y
    exact ⟨_,⟨i,a,b,rfl⟩,hi⟩

theorem family_orbit_count : A.family.orbits.ncard = A.orbitCount := by
  change (orbit A.u A.v '' A.discSet).ncard = _
  rw [A.orbit_set,Set.ncard_range_of_injective A.orbit_injective]
  simp

theorem family_score : A.family.score = A.score := by
  rw [AdmissibleFamily.score,AdmissibleFamily.density,A.family_orbit_count,one_div,inv_div]
  rfl

end Arrangement

theorem AdmissibleFamily.discs_recovered (F : AdmissibleFamily) :
    F.arrangement.family.discs = F.discs := by
  ext d
  exact (F.mem_iff d).symm

/-- The two formulations give exactly the same set of attainable scores. -/
theorem family_scores : Set.range AdmissibleFamily.score = allScores := by
  ext p
  constructor
  · rintro ⟨F,rfl⟩
    exact ⟨F.arrangement,F.arrangement_score⟩
  rintro ⟨A,rfl⟩
  exact ⟨A.family,A.family_score⟩


end
end GlobalOptimality
