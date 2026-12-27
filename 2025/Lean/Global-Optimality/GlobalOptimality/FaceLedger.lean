import GlobalOptimality.LossLedger
import GlobalOptimality.FinalBridge

/-! # Canonical loss slots for a supported triangulation -/

namespace GlobalOptimality
open Finset FinalDensity
open scoped Classical
noncomputable section

namespace SupportedPacking

variable {A : Arrangement} {ι : Type} [Fintype ι] (P : SupportedPacking A ι)

def inside (s : ℝ) (f : P.Face) : Finset (DiscAddress A) := by
  let R := P.radius_bounded.choose
  have hR := P.radius_bounded.choose_spec.2
  exact (Set.Finite.subset
    (A.finite_positions_in_closedBall (P.positionAt (f,0) 0) (2*R+2*P.b))
    (show {d : DiscAddress A | d.size = s ∧ d.position ∈ P.region (f,0)} ⊆ _
        from fun _ h => P.bounded_region (f,0) hR (P.region_subset _ h.2))).toFinset

theorem inside_mem (s : ℝ) (f : P.Face) (d : DiscAddress A) :
    d ∈ P.inside s f ↔ d.size = s ∧ d.position ∈ P.region (f,0) := by
  simp [inside]

theorem region_translate (f : P.Face) (g : Period) (x : ℂ) :
    x ∈ P.region (f,0) ↔ A.periodTranslation g+x ∈ P.region (f,g) := by
  simp only [region,positionAt,vertexAt,position_shift,map_zero,zero_add]
  rw [inner_shift]
  exact ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨y,hy,he⟩ => (add_left_cancel he) ▸ hy⟩

def occupants (s : ℝ) : Occupants A P.Face s where
  discs := P.inside s
  radius := fun f d h => (P.inside_mem s f d |>.mp h).1
  disjoint := by
    intro f f' g g' d d' hd hd' he
    have h₁ := (P.region_translate f g _).mp ((P.inside_mem _ _ _).mp hd).2
    have h₂ := (P.region_translate f' g' _).mp ((P.inside_mem _ _ _).mp hd').2
    rw [← DiscAddress.translate_position,he,DiscAddress.translate_position] at h₁
    have h : (f,g) = (f',g') := by
      by_contra hn
      exact Set.disjoint_left.mp (P.region_disjoint hn) h₁ h₂
    exact Prod.mk.inj h

theorem translated_inside (s : ℝ) (f : P.Face) (g : Period) (d : DiscAddress A) :
    d ∈ (P.inside s f).image (fun a => a.translate g) ↔
      d.size = s ∧ d.position ∈ P.region (f,g) := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨hs,ha'⟩ := (P.inside_mem _ _ _).mp ha
    rw [DiscAddress.translate_position]
    exact ⟨hs,(P.region_translate _ _ _).mp ha'⟩
  · rintro ⟨hs,hd⟩
    refine mem_image.mpr ⟨d.translate (-g),(P.inside_mem _ _ _).mpr ⟨hs,?_⟩,
      d.translate_cancel g⟩
    apply (P.region_translate f g _).mpr
    rwa [← DiscAddress.translate_position,DiscAddress.translate_cancel]

end SupportedPacking

namespace FinalDensity
variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    (P : SupportedPacking A (C.relevant ⊕ X)) (row : Row)

def FaceDeduction (G : Grants A C.classes.r) (f : P.Face) (g : Period) : ℝ :=
  ∑ d ∈ (P.inside C.classes.s f).image (fun a => a.translate g),
    (4 - ((unused G d).card:ℝ))

/-- The algebraic charge is exactly the sum of the unused allowances,
where a site granted by another centre is already reserved at that centre. -/
theorem deduction_eq (G : Grants A C.classes.r) (hs : C.classes.s < 1)
    (f : P.Face) (g : Period) :
    let L := (P.occupants C.classes.s).losses G C.classes.hsr hs
    (∑ j, if L.face j = f then L.cost j g else 0) = FaceDeduction P G f g := by
  refine ((P.occupants C.classes.s).total G C.classes.hsr hs f g).trans ?_
  unfold FaceDeduction
  rw [sum_image (fun _ _ _ _ he => Occupants.recover he)]
  rfl

/-- The input for a single row after constructing all the slots,
the overlap deductions and the two-sided charges. -/
structure TriangleTest (C : Candidate A) {X : Finset ℂ}
    (P : SupportedPacking A (C.relevant ⊕ X)) (row : Row) where
  G : Grants A C.classes.r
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
        FaceDeduction P G f g/(row.rate:ℝ)) ≤ P.faceArea f

def TriangleTest.plan (L : TriangleTest C P row) (hs : C.classes.s < 1) :
    FacePlan C P row ((P.occupants C.classes.s).Slot C.classes.r) where
  G := L.G
  slots := (P.occupants C.classes.s).losses L.G C.classes.hsr hs
  transfer := L.transfer
  bounded := L.bounded
  cancel := L.cancel
  local_bound := by
    intro f g
    rw [deduction_eq P L.G hs f g]
    exact L.local_bound f g

def TriangleChecks : Prop :=
  ∀ (A : Arrangement) (C : Candidate A), 1/Real.sqrt 2 ≤ C.classes.s → C.classes.s < 1 →
    200 ≤ C.classes.R → C.classes.R < 345 → 25/2 ≤ C.classes.r^2 → C.classes.r^2 < 196 →
    ∀ b ∈ bands, b.Contains C.classes.R → ∀ row ∈ b.rows, row.Contains (C.classes.r^2) →
    let t := row.saturationRadius b.lower C.classes.r
    ∀ (X : Finset ℂ) (P : SupportedPacking A (C.relevant ⊕ X)), P.b = t →
      (∀ i : C.relevant, P.centre (.inl i) = A.centre i ∧
        P.radius (.inl i) = C.comparisonRadius t i) →
      (∀ x : X, P.centre (.inr x) = x ∧ P.radius (.inr x) = t) →
      Nonempty (TriangleTest C P row)

theorem TriangleChecks.faces (h : TriangleChecks) : FaceChecks := by
  intro A C hs hs' hR hR' hr hr' b hb hband row hw hrow t X Q ht hc hx
  obtain ⟨L⟩ := h A C hs hs' hR hR' hr hr' b hb hband row hw hrow X Q ht hc hx
  exact ⟨_,inferInstance,⟨TriangleTest.plan Q row L hs'⟩⟩

end FinalDensity
end
end GlobalOptimality
