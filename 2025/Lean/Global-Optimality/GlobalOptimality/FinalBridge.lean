import GlobalOptimality.ShortEdges
import GlobalOptimality.GrantIncidences
import GlobalOptimality.TrappedGrants
import GlobalOptimality.ProofChain

/-! # Local inputs for the last radius rectangle

The triangulation, the original vertex labels, dummy corners for omitted
orbits, and the grant accounting are supplied by the proof. The residual
face tests can use either an ordinary or a weighted comparison packing.
-/

namespace GlobalOptimality
open Finset FinalDensity
open scoped Classical
noncomputable section

namespace Candidate
variable {A : Arrangement} (C : Candidate A)

def comparisonRadius (b : ℝ) (i : Fin A.orbitCount) :=
  if A.radius i = C.classes.R then C.classes.R else b

theorem reduced_extension {b : ℝ} (hb : 0 < b) (hb' : b ≤ C.classes.r) :
    ∃ X : Finset ℂ, ∃ P : SupportedPacking A (C.relevant ⊕ X),
      P.b = b ∧
      (∀ i : C.relevant, P.centre (.inl i) = A.centre i ∧
        P.radius (.inl i) = C.comparisonRadius b i) ∧
      (∀ x : X, P.centre (.inr x) = x ∧ P.radius (.inr x) = b) := by
  have hi : C.largest ∈ C.relevant := mem_union_right _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  refine A.reduced_saturated_packing ⟨C.largest,hi⟩ hb (C.comparisonRadius b) ?_ ?_
  · intro i _
    unfold comparisonRadius
    split
    · exact hb'.trans C.classes.hrR.le
    · exact le_rfl
  · intro i hi
    unfold comparisonRadius
    split
    · next h => exact h.ge
    · exact hb'.trans (C.relevant_radius i hi)

def original (X : Finset ℂ) : C.relevant ⊕ X → Option (Fin A.orbitCount) :=
  Sum.elim (fun i => some i.val) (fun _ => none)

theorem original_inj (X : Finset ℂ) (i j : C.relevant ⊕ X) (k : Fin A.orbitCount)
    (hi : C.original X i = some k) (hj : C.original X j = some k) : i = j := by
  cases i <;> cases j <;> simp [original] at hi hj
  exact congrArg Sum.inl (Subtype.ext (hi.trans hj.symm))

theorem omitted (X : Finset ℂ) (i : Fin A.orbitCount)
    (h : ¬∃ a, C.original X a = some i) : A.radius i = C.classes.s := by
  rcases C.classes.all i with he | he | he
  · exact he
  · exact (h ⟨.inl ⟨i,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)⟩,rfl⟩).elim
  · exact (h ⟨.inl ⟨i,mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)⟩,rfl⟩).elim

end Candidate

namespace FinalDensity

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}

/-- A local charge for an actual supported packing. Its edge entries
are indexed by directed incidences, even when two vertices are
translates of the same orbit. -/
structure FacePlan (C : Candidate A) {X : Finset ℂ}
    (P : SupportedPacking A (C.relevant ⊕ X)) (row : Row)
    (S : Type) [Fintype S] where
  G : Grants A C.classes.r
  slots : TrappedLosses A P.Face S C.classes.s G
  transfer : P.Incidence → Period → ℝ
  bounded : ∀ j, ∃ M, ∀ g, |transfer j g| ≤ M
  cancel : ∀ j g, transfer j g = -transfer (P.pairing j) (g + P.edgeShift j)
  local_bound : ∀ f : P.Face, ∀ g : Period,
    let v := Real.sqrt (row.low/262144 : ℝ)
    (∑ i : Fin 3, P.cornerAngle (f,i) / (2*Real.pi) *
      ((C.original X (f.corner i).1).elim 0
        (fun j => grantWeight G C.classes.R v row j (g+(f.corner i).2)))) +
      (∑ i : Fin 3, transfer (f,i) g) + (∑ i : Fin 3, rowCharge P row C.classes.R (f,i)) -
      ((∑ i : Fin 3, overlapCost P (C.original X) C.classes.r row.rate G (f,i) g) +
        (∑ j, if slots.face j = f then slots.cost j g else 0)/(row.rate:ℝ)) ≤ P.faceArea f

variable {P : SupportedPacking A (C.relevant ⊕ X)} {row : Row}
    {fan : ∀ i, VoronoiFan A C.classes.R i} {S : Type} [Fintype S]

def FacePlan.edge (_ : FacePlan C P row S) : P.Incidence → ℝ :=
  rowCharge P row C.classes.R

def FacePlan.loss (L : FacePlan C P row S) : P.Face → Period → ℝ :=
  faceLoss P (C.original X) C.classes.r (C.original_inj X) L.slots row.rate

theorem FacePlan.exclude (L : FacePlan C P row S) {b : Band}
    (hr : row ∈ b.rows) (hrow : row.Contains (C.classes.r^2))
    (hscale : P.b = row.saturationRadius b.lower C.classes.r)
    (hc : ∀ i : C.relevant, P.centre (.inl i) = A.centre i ∧
      P.radius (.inl i) = C.comparisonRadius P.b i)
    (hcheck : row.check b.upper b.gamma b.gap = true)
    (hb : b ∈ bands) (hband : b.Contains C.classes.R)
    (hsmall : ∀ i, 0.707 ≤ A.radius i)
    (hlarge : SiteCap C.classes.R (3.141592 * C.classes.R^2 + (b.gamma : ℝ)/1000 * C.classes.R))
    (hfan : ∀ i, ValidFan (fan i)) : A.score < 322.23 := by
  let I := P.incidences (C.original X) (C.original_inj X) L.transfer L.bounded L.cancel L.edge L.loss
  have hangle : ∀ j, 0 ≤ I.angle j := by
    rintro ⟨f,i⟩
    cases f with
    | inl f => exact (P.corner_angle_range (f,i)).1.le
    | inr k =>
      change 0 ≤ P.allAngle (C.original X) (.inr k,i)
      simp only [SupportedPacking.allAngle]
      split <;> positivity
  have hlocal : ∀ f g, I.payment
      (grantWeight L.G C.classes.R (Real.sqrt (row.low/262144 : ℝ)) row) f g ≤ I.area f := by
    apply P.local_bound
    · intro f g
      rw [P.real_payment]
      apply le_trans _ (L.local_bound f g)
      exact sub_le_sub_left (faceLoss_overlap P (C.original X) C.classes.r (C.original_inj X)
        L.slots row.rate f g (Row.rate_pos hcheck)) _
    · intro i hi g
      have he := C.omitted X i hi
      simp [grantWeight, he, C.classes.hsr.ne, (C.classes.hsr.trans C.classes.hrR).ne]
  apply exclude_grants (I := I) C L.G
    (supportedGrantEdges P (C.original X) C.classes.r (C.original_inj X))
    (liftSlots P C.classes.r L.slots) (chargedFace P (C.original X) C.classes.r)
    hcheck hb hband hsmall hlarge fan hfan hangle ?_ hlocal
  · rw [show ∑ j, I.edgeCost j = ∑ j, L.edge j from P.allEdgeCost_sum ..]
    have ht := (Row.saturation_radius_bounds hcheck C.classes.hs' hrow).2
    exact reduced_short_edges P (hscale.trans_le ht) hc hb hband hr hrow hscale hfan
  · intro x g
    cases x <;> simp [I, SupportedPacking.incidences, FacePlan.loss, faceLoss,
      SupportedPacking.extendFace,chargedFace,liftSlots]

/-- Supply only the face-level tests for the selected row. This uses
the actual large centres and the support triangles of the reduced
middle discs. -/
def FaceChecks : Prop :=
  ∀ (A : Arrangement) (C : Candidate A), 1/Real.sqrt 2 ≤ C.classes.s → C.classes.s < 1 →
    200 ≤ C.classes.R → C.classes.R < 345 → 25/2 ≤ C.classes.r^2 → C.classes.r^2 < 196 →
    ∀ b ∈ bands, b.Contains C.classes.R → ∀ row ∈ b.rows, row.Contains (C.classes.r^2) →
    let t := row.saturationRadius b.lower C.classes.r
    ∀ (X : Finset ℂ) (P : SupportedPacking A (C.relevant ⊕ X)), P.b = t →
      (∀ i : C.relevant, P.centre (.inl i) = A.centre i ∧
        P.radius (.inl i) = C.comparisonRadius t i) →
      (∀ x : X, P.centre (.inr x) = x ∧ P.radius (.inr x) = t) →
      ∃ (S : Type) (_ : Fintype S), Nonempty (FacePlan C P row S)

theorem FaceChecks.exclude (h : FaceChecks) (disc : BoundedCounts)
    (C : Candidate A) (hs₀ : 1/Real.sqrt 2 ≤ C.classes.s) (hs₁ : C.classes.s < 1)
    (hR : 200 ≤ C.classes.R) (hR' : C.classes.R < 345)
    (hq : 25/2 ≤ C.classes.r^2) (hq' : C.classes.r^2 < 196) : A.score < 322.23 := by
  obtain ⟨b,hb,hband,hcheck⟩ := bands_cover hR hR'
  obtain ⟨row,hr,hrow,htest⟩ := b.select hcheck hq hq'
  obtain ⟨fan,hfan,_⟩ := voronoi_fan_with_degree A C.classes.hR
  obtain ⟨ht,ht'⟩ := Row.saturation_radius_bounds htest C.classes.hs' hrow
  obtain ⟨X,P,hb',hc,hf⟩ := C.reduced_extension ht ht'
  obtain ⟨S,iS,⟨L⟩⟩ := h A C hs₀ hs₁ hR hR' hq hq' b hb hband row hr hrow X P hb' hc hf
  have hc' : ∀ i : C.relevant, P.centre (.inl i) = A.centre i ∧
      P.radius (.inl i) = C.comparisonRadius P.b i := by rw [hb']; exact hc
  exact L.exclude hr hrow hb' hc' htest hb hband (C.s_lower hs₀) (disc.final hR hR' hb hband) hfan

end FinalDensity
end
end GlobalOptimality
