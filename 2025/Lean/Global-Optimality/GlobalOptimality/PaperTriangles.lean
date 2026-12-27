import GlobalOptimality.FaceLedger
import GlobalOptimality.PaperGrants
import GlobalOptimality.WeightedRepairs

/-! # The final triangle test

Section 13 uses a doubled charge in the original length units. The
correction for small discs is twice the exact unused allowance. The
passage from this test to the periodic area bound uses the same grant
sets and the same directed transfers throughout. -/

namespace GlobalOptimality.FinalDensity
open Finset
noncomputable section

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {b : Band} {row : Row}

def Row.grantRule (row : Row) (L : ℕ) {r : ℝ} (rule : GrantRule r) : Prop :=
  match rule with
  | .ordinary => row.saturationFactor L = 1
  | .weighted _ u _ _ _ =>
      row.saturationFactor L = 0.885 ∧ u = Real.sqrt (row.high/262144 : ℝ)

def siteCharge (G : Grants A C.classes.r) (row : Row) (i : Fin A.orbitCount) (z : Period) : ℝ :=
  if A.radius i = C.classes.R then
    (row.rate:ℝ) * largeCost C.classes.R (Real.sqrt (row.low/262144 : ℝ)) row.cLower
  else if A.radius i = C.classes.r then ((G.sites ⟨i,z.1,z.2⟩).card : ℝ)-4
  else 0

def angleCharge (C : Candidate A) (P : SupportedPacking A (C.relevant ⊕ X))
    (G : Grants A C.classes.r) (row : Row) (f : P.Face) (z : Period) : ℝ :=
  ∑ i : Fin 3, P.cornerAngle (f,i)/Real.pi *
    ((C.original X (f.corner i).1).elim 0
      (fun j => siteCharge (C := C) G row j (z+(f.corner i).2)))

/-- The quantity on the left of the face test includes the large
corners and the short sides on mixed faces. These terms vanish on
triangles with three real middle vertices. -/
structure PaperTriangle (C : Candidate A) {X : Finset ℂ}
    (P : SupportedPacking A (C.relevant ⊕ X)) (b : Band) (row : Row) where
  rule : GrantRule C.classes.r
  kind : row.grantRule b.lower rule
  cap : rule.cap row.cap
  transfer : Repairs.Transfers (C.relevant ⊕ X)
  test : ∀ f : P.Face, ∀ z : Period,
    let G := rule.grants A C.classes.hs'
    angleCharge C P G row f z +
      (∑ i : Fin 3, transfer.charge (f,i) z) - Repairs.overlaps C G f z -
      2*FaceDeduction P G f z +
      2*(row.rate:ℝ)*(∑ i : Fin 3, rowCharge P row C.classes.R (f,i)) ≤
      2*(row.rate:ℝ)*P.faceArea f

namespace PaperTriangle

variable (L : PaperTriangle C P b row)

def cost (j : P.Incidence) (z : Period) : ℝ :=
  L.transfer.charge j z / (2*(row.rate:ℝ))

theorem scaled_angles (G : Grants A C.classes.r) (f : P.Face) (z : Period)
    (hμ : 0 < (row.rate:ℝ)) :
    let v := Real.sqrt (row.low/262144 : ℝ)
    2*(row.rate:ℝ) * (∑ i : Fin 3, P.cornerAngle (f,i)/(2*Real.pi) *
      ((C.original X (f.corner i).1).elim 0
        (fun j => grantWeight G C.classes.R v row j (z+(f.corner i).2)))) =
      angleCharge C P G row f z := by
  dsimp only
  rw [mul_sum,angleCharge]
  apply sum_congr rfl
  intro i _
  cases he : C.original X (f.corner i).1 with
  | none => simp
  | some j =>
    simp only [Option.elim_some,grantWeight,siteCharge]
    split_ifs <;> field_simp; ring

def triangle (hμ : 0 < (row.rate:ℝ)) : TriangleTest C P row where
  G := L.rule.grants A C.classes.hs'
  transfer := L.cost
  bounded := by
    intro j
    refine ⟨(2/3)/|2*(row.rate:ℝ)|,fun z => ?_⟩
    rw [cost,abs_div]
    exact div_le_div_of_nonneg_right (L.transfer.bound _ _) (abs_nonneg _)
  cancel := by
    intro j z
    rw [cost,L.transfer.cancel,neg_div]
    rfl
  local_bound := by
    intro f z
    let G := L.rule.grants A C.classes.hs'
    have hc := scaled_angles (P := P) (row := row) G f z hμ
    have ht : 2*(row.rate:ℝ) * (∑ i, L.cost (f,i) z) = ∑ i, L.transfer.charge (f,i) z := by
      simp only [cost,← sum_div]
      field_simp
    have ho : 2*(row.rate:ℝ) * (∑ i, overlapCost P (C.original X) C.classes.r row.rate G (f,i) z) =
        Repairs.overlaps C G f z := by
      simp only [overlapCost,← sum_div,Repairs.overlaps]
      field_simp
    have hd : 2*(row.rate:ℝ)*(FaceDeduction P G f z/(row.rate:ℝ)) = 2*FaceDeduction P G f z := by
      field_simp
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(row.rate:ℝ))
    dsimp only at hc ⊢
    linarith only [L.test f z,hc,ht,ho,hd]

end PaperTriangle

/-- The local comparisons required from the last table of the paper. -/
def PaperChecks : Prop :=
  ∀ (A : Arrangement) (C : Candidate A), 1/Real.sqrt 2 ≤ C.classes.s → C.classes.s < 1 →
    200 ≤ C.classes.R → C.classes.R < 345 → 25/2 ≤ C.classes.r^2 → C.classes.r^2 < 196 →
    ∀ b ∈ bands, b.Contains C.classes.R → ∀ row ∈ b.rows, row.Contains (C.classes.r^2) →
    let t := row.saturationRadius b.lower C.classes.r
    ∀ (X : Finset ℂ) (P : SupportedPacking A (C.relevant ⊕ X)), P.b = t →
      (∀ i : C.relevant, P.centre (.inl i) = A.centre i ∧
        P.radius (.inl i) = C.comparisonRadius t i) →
      (∀ x : X, P.centre (.inr x) = x ∧ P.radius (.inr x) = t) →
      Nonempty (PaperTriangle C P b row)

theorem PaperChecks.triangles (h : PaperChecks) : TriangleChecks := by
  intro A C hs hs' hR hR' hr hr' b hb hband row hw hrow t X Q ht hc hx
  obtain ⟨L⟩ := h A C hs hs' hR hR' hr hr' b hb hband row hw hrow X Q ht hc hx
  have hcheck : b.check = true := by
    simp [bands] at hb
    rcases hb with h | h | h | h <;> subst b
    · exact band200_checked
    · exact band300_checked
    · exact band330_checked
    · exact band340_checked
  simp only [Band.check, Bool.and_eq_true, List.all_eq_true] at hcheck
  exact ⟨L.triangle (Row.rate_pos (hcheck.2 row hw))⟩

end
end GlobalOptimality.FinalDensity
