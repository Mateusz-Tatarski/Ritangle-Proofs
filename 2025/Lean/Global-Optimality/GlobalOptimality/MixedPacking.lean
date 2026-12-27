import GlobalOptimality.MixedTransfers
import GlobalOptimality.WeightedRepairs

/-! # Passing from the saturated packing to labelled triangles -/

namespace GlobalOptimality.Mixed
open Real SupportedPacking
open scoped EuclideanGeometry
noncomputable section
set_option maxHeartbeats 800000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {d : Fee}

open scoped Classical in
def kind (C : Candidate A) (a : Address (C.relevant ⊕ X)) : Tag :=
  (C.original X a.1).elim .free (fun i => if A.radius i = C.classes.R then .large else .mid)

theorem orig_radius {a : Address (C.relevant ⊕ X)} {i}
    (h : C.original X a.1 = some i) : A.radius i = C.classes.r ∨ A.radius i = C.classes.R := by
  have hi : i ∈ C.relevant := by
    cases he : a.1 with
    | inl j =>
      simp [he,Candidate.original] at h
      exact h ▸ j.property
    | inr => simp [he,Candidate.original] at h
  rcases C.classes.all i with h'|h'|h'
  · exact (not_lt.mpr (C.relevant_radius _ hi) (h' ▸ C.classes.hsr)).elim
  · exact Or.inl h'
  exact Or.inr h'

theorem mid_iff {a : Address (C.relevant ⊕ X)} : kind C a = .mid ↔
    ∃ i, C.original X a.1 = some i ∧ A.radius i = C.classes.r := by
  unfold kind
  cases h : C.original X a.1 with
  | none => simp
  | some i =>
    rcases orig_radius (a := a) h with hi|hi
    · simp [hi,C.classes.hrR.ne]
    simp [hi,C.classes.hrR.ne.symm]

theorem large_iff {a : Address (C.relevant ⊕ X)} : kind C a = .large ↔
    ∃ i, C.original X a.1 = some i ∧ A.radius i = C.classes.R := by
  unfold kind
  cases h : C.original X a.1 <;> simp

def Gap (C : Candidate A) (t : ℝ) : Prop :=
  ∀ a b : DiscAddress A, a.size = C.classes.R → b.size = C.classes.R → a ≠ b →
    2*(C.classes.R+t*C.classes.r) ≤ dist a.position b.position

theorem gap_zero (C : Candidate A) : Gap C 0 := by
  intro a b ha hb hab
  simpa [ha,hb,two_mul] using DiscAddress.separation hab

/-- The actual comparison packing and the hypotheses used on its faces. -/
structure Model (C : Candidate A) {X : Finset ℂ}
    (P : SupportedPacking A (C.relevant ⊕ X)) (d : Fee) : Prop where
  valid : d.Applies (C.classes.R/C.classes.r)
  base : P.b = d.scale.base*C.classes.r
  orig : ∀ i : C.relevant, P.centre (.inl i) = A.centre i ∧
    P.radius (.inl i) = C.comparisonRadius P.b i
  aux : ∀ x : X, P.radius (.inr x) = P.b
  sep : Gap C d.t

namespace Model

variable (M : Model C P d)

include M

theorem size (a : Address (C.relevant ⊕ X)) :
    P.size a = if kind C a = .large then C.classes.R else P.b := by
  unfold kind SupportedPacking.size
  cases h : a.1 with
  | inl i =>
    rw [(M.orig i).2]
    simp [Candidate.original,Candidate.comparisonRadius]
  | inr x => simp [Candidate.original,M.aux]

theorem position (a : Address (C.relevant ⊕ X)) {i : Fin A.orbitCount}
    (h : C.original X a.1 = some i) : P.position a = A.orbitPosition i a.2 := by
  unfold SupportedPacking.position
  cases he : a.1 with
  | inl j =>
    simp [he,Candidate.original] at h
    rw [(M.orig j).1,h]
    rfl
  | inr => simp [he,Candidate.original] at h

theorem original (a : Address (C.relevant ⊕ X)) (h : kind C a ≠ .free) :
    ∃ e : DiscAddress A, e.position = P.position a ∧
      e.size = if kind C a = .large then C.classes.R else C.classes.r := by
  cases he : C.original X a.1 with
  | none => simp [kind,he] at h
  | some i =>
    refine ⟨⟨i,a.2.1,a.2.2⟩,(A.orbitPosition_address i a.2).symm.trans (M.position a he).symm,?_⟩
    change A.radius i = _
    rcases orig_radius (a := a) he with hi|hi <;> simp [kind,he,hi,C.classes.hrR.ne]

theorem radius_lt : P.b < C.classes.r := by
  rw [M.base]
  exact mul_lt_of_lt_one_left C.classes.hs' (by linarith [d.scale.bounds.2.1])

theorem is_large (a : Address (C.relevant ⊕ X)) :
    P.size a = C.classes.R ↔ kind C a = .large := by
  rw [M.size]
  split_ifs with h
  · simp [h]
  simp [h,(M.radius_lt.trans C.classes.hrR).ne]

omit M in
theorem triangle (P : SupportedPacking A (C.relevant ⊕ X)) (f : P.Face) :
    ∑ i : Fin 3, P.cornerAngle (f,i) = π := by
  let x := fun i => P.position (f.corner i)
  rw [Fin.sum_univ_three]
  change ∠ (x 1) (x 0) (x 2) + ∠ (x 2) (x 1) (x 0) + ∠ (x 0) (x 2) (x 1) = π
  have he := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (x 1)
    (p₁ := x 2) (p₂ := x 0) ((P.faceTriangle f).independent.injective.ne (by decide))
  rw [EuclideanGeometry.angle_comm (x 2) (x 0) (x 1),
    EuclideanGeometry.angle_comm (x 0) (x 1) (x 2),
    EuclideanGeometry.angle_comm (x 1) (x 2) (x 0)] at he
  exact he

def face (M : Model C P d) (f : P.Face) : Layout d C.classes.r C.classes.R where
  T := P.faceTriangle f
  θ i := P.cornerAngle (f,i)
  D := 2*P.faceArea f
  ang _ := rfl
  range i := P.corner_angle_range (f,i)
  total := triangle P f
  area := P.faceArea_at f
  tag i := kind C (f.corner i)
  hr := C.classes.hs'
  valid := M.valid
  o := f.centre
  s := P.clearance (f.corner 0) f.centre
  hs := f.support.1.nonneg
  upper := f.support.1.small.trans_eq M.base
  tangent i := by
    rw [← M.base,← M.size]
    exact f.support.2 i
  sep i j hij := by
    rw [← M.base,← M.size,← M.size]
    exact P.separate (fun he => hij ((P.faceTriangle f).independent.injective
      (congrArg P.position he)))
  strong i j hij hi hj := by
    obtain ⟨a,ha,ha'⟩ := M.original (f.corner i) hi
    obtain ⟨b,hb,hb'⟩ := M.original (f.corner j) hj
    have hne : a ≠ b := fun h => hij ((P.faceTriangle f).independent.injective
      (ha.symm.trans ((congrArg DiscAddress.position h).trans hb)))
    have hs := DiscAddress.separation hne
    rw [ha,hb,ha',hb'] at hs
    exact hs
  gap i j hij hi hj := by
    obtain ⟨a,ha,ha'⟩ := M.original (f.corner i) (by simp [hi])
    obtain ⟨b,hb,hb'⟩ := M.original (f.corner j) (by simp [hj])
    have hne : a ≠ b := fun h => hij ((P.faceTriangle f).independent.injective
      (ha.symm.trans ((congrArg DiscAddress.position h).trans hb)))
    have hs := M.sep a b (by simpa [hi] using ha') (by simpa [hj] using hb') hne
    rw [ha,hb] at hs
    exact hs

theorem middle (f : P.Face) : Repairs.middleFace C f ↔ ∀ i, (M.face f).tag i = .mid :=
  forall_congr' (fun i => (mid_iff (C := C) (a := f.corner i)).symm)

end Model
end
end GlobalOptimality.Mixed
