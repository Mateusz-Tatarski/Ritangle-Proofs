import GlobalOptimality.RadiusPricing
import GlobalOptimality.PaperGrants
import GlobalOptimality.WeightedRepairs

/-! # The intermediate pricing rows

The two rates in Section 11 are μ₀ for the charge on a grant and
μ = λ μ₀ for the density inequality. In the ordinary case λ = 1.
The table supplies the parameters and the tests on individual triangles.
The passage to an inequality on the whole packing is proved below. -/

namespace GlobalOptimality.Pricing
open FinalDensity Finset
open scoped Classical
noncomputable section

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ} {R r k g : ℝ}

def saturation (rule : GrantRule r) (v : ℝ) : ℝ :=
  match rule with
  | .ordinary => v
  | .weighted .. => 0.885*r

structure Row (R r k g : ℝ) where
  t : Rate R k g
  rule : GrantRule r
  n : ℝ
  p : ℝ
  μ₀ : ℝ
  μ₀_pos : 0 < μ₀
  cap : rule.cap n
  initial : p ≤ k
  rate : t.μ ≤ μ₀
  endpoint : μ₀*(n-k) ≤ t.μ*(n-p)
  large : SiteCap R (Real.pi*R^2+t.γ*R)
  v_le : t.v ≤ r
  short :
    let b := saturation rule t.v
    (R+t.u*t.v)^2 ≤ R^2+2*R*b-3*b^2

namespace Row

def radius (L : Row R r k g) : ℝ := saturation L.rule L.t.v

theorem radius_bounds (L : Row R r k g) : 0 < L.radius ∧ L.radius ≤ r := by
  have hr := L.t.v_pos.trans_le L.v_le
  unfold radius saturation
  split
  · exact ⟨L.t.v_pos,L.v_le⟩
  · constructor <;> linarith

/-- The affine comparison in the weighted case, evaluated at the cap. -/
theorem site_rate (L : Row R r k g) (x : ℝ) (hx : x ≤ L.n) :
    (x-k)/L.t.μ ≤ (x-L.p)/L.μ₀ := by
  rw [div_le_div_iff₀ L.t.μ_pos L.μ₀_pos]
  linarith only [L.endpoint,mul_nonneg (sub_nonneg.mpr L.rate) (sub_nonneg.mpr hx)]

end Row

variable (C) (L : Row C.classes.R C.classes.r k g)

def grant := L.rule.grants A C.classes.hs'

def weight (i : Fin A.orbitCount) (z : Period) : ℝ :=
  if A.radius i = C.classes.R then largeCost C.classes.R L.t.v L.t.c
  else if A.radius i = C.classes.r then
    (((grant C L).sites ⟨i,z.1,z.2⟩).card - L.p)/L.μ₀
  else 0

theorem weight_bounded (i : Fin A.orbitCount) : ∃ M, ∀ z, |weight C L i z| ≤ M := by
  let M := |largeCost C.classes.R L.t.v L.t.c|
  have hn := L.μ₀_pos
  refine ⟨M+(|L.n|+|L.p|)/L.μ₀,fun z => ?_⟩
  unfold weight
  split
  · exact le_add_of_nonneg_right (by positivity)
  split
  · next hi =>
    rw [abs_div,abs_of_pos hn]
    apply le_add_of_nonneg_of_le (abs_nonneg _)
    apply div_le_div_of_nonneg_right _ hn.le
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact add_le_add_left ((L.rule.count L.cap A C.classes.hs' ⟨i,z.1,z.2⟩ hi).trans
      (le_abs_self _)) _
  · rw [abs_zero]
    exact add_nonneg (abs_nonneg _) (by positivity)

def edge (P : SupportedPacking A (C.relevant ⊕ X)) : P.Incidence → ℝ :=
  let D := C.classes.R+L.t.u*L.t.v
  shortCharge P C.classes.R D (D^2/C.classes.R^2/√3) L.t.α

/-- The doubled charge in original area units, with the incidence
transfer in site units as in the paper. -/
structure FaceTest (P : SupportedPacking A (C.relevant ⊕ X)) where
  transfer : Repairs.Transfers (C.relevant ⊕ X)
  local_bound : ∀ f : P.Face, ∀ z : Period,
    2*L.μ₀ * ((∑ i : Fin 3, P.cornerAngle (f,i)/(2*Real.pi) *
        ((C.original X (f.corner i).1).elim 0
          (fun j => weight C L j (z+(f.corner i).2)))) +
        (∑ i : Fin 3, edge C L P (f,i))) +
      (∑ i : Fin 3, transfer.charge (f,i) z) -
        Repairs.overlaps C (grant C L) f z ≤ 2*L.μ₀*P.faceArea f

variable {C L} {P : SupportedPacking A (C.relevant ⊕ X)} (J : FaceTest C L P)

def FaceTest.cost (j : P.Incidence) (z : Period) := J.transfer.charge j z / (2*L.μ₀)

theorem FaceTest.bounded (j : P.Incidence) : ∃ M, ∀ z, |J.cost j z| ≤ M := by
  refine ⟨(2/3)/|2*L.μ₀|, fun z => ?_⟩
  rw [cost,abs_div]
  exact div_le_div_of_nonneg_right (J.transfer.bound _ _) (abs_nonneg _)

theorem FaceTest.cancel (j : P.Incidence) (z : Period) :
    J.cost j z = -J.cost (P.pairing j) (z + P.edgeShift j) := by
  rw [cost,J.transfer.cancel,neg_div]
  rfl

def FaceTest.loss (_ : FaceTest C L P) (f : P.Face) (z : Period) : ℝ :=
  ∑ e : Endpoints P (C.original X) C.classes.r, if e.1.val.1 = f then
    (supportedGrantEdges P (C.original X) C.classes.r (C.original_inj X)).cost
      (grant C L) L.μ₀ e z else 0

def FaceTest.I : Incidences A P.FaceIndex :=
  P.incidences (C.original X) (C.original_inj X) J.cost J.bounded J.cancel
    (edge C L P) J.loss

def FaceTest.allocation : Allocation A P.FaceIndex J.I (Endpoints P (C.original X) C.classes.r) :=
  let H := supportedGrantEdges P (C.original X) C.classes.r (C.original_inj X)
  { face := chargedFace P (C.original X) C.classes.r
    index := H.src
    offset := H.start
    cost := H.cost (grant C L) L.μ₀
    cost_bound := H.cost_bounded _ _
    pays := by
      rintro (f|i) z
      · simp [I,SupportedPacking.incidences,SupportedPacking.extendFace,loss,chargedFace,H]
      · simp [I,SupportedPacking.incidences,SupportedPacking.extendFace,chargedFace] }

theorem FaceTest.site (hs : SiteCap C.classes.s k) (i : Fin A.orbitCount) (z : Period) :
    if A.radius i = C.classes.R then largeCost C.classes.R L.t.v L.t.c ≤
      weight C L i z - J.allocation.credit i z
    else ((A.assignedSites i z).card-k) / L.t.μ ≤ weight C L i z - J.allocation.credit i z := by
  let H := supportedGrantEdges P (C.original X) C.classes.r (C.original_inj X)
  have hzero (hi : A.radius i ≠ C.classes.r) : J.allocation.credit i z = 0 := by
    apply sum_eq_zero
    intro j _
    have h : H.src j ≠ i := fun he => hi (he ▸ H.radius j)
    exact ite_eq_right h
  rcases C.classes.all i with hi | hi | hi
  · rw [hzero (hi.trans_ne C.classes.hsr.ne),weight,ite_eq_right (hi.trans_ne (C.classes.hsr.trans C.classes.hrR).ne),
      ite_eq_right (hi.trans_ne C.classes.hsr.ne),ite_eq_right (hi.trans_ne (C.classes.hsr.trans C.classes.hrR).ne),sub_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ L.t.μ_pos.le
    apply sub_nonpos.mpr
    apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
    rw [hi]
    exact hs _
  · rw [weight,ite_eq_right (hi.trans_ne C.classes.hrR.ne),ite_eq_left hi,ite_eq_right (hi.trans_ne C.classes.hrR.ne)]
    have h := H.cost_vertex (grant C L) L.μ₀ L.μ₀_pos i z
    have h' := Nat.cast_le (α := ℝ) |>.mpr (card_le_card ((grant C L).reserved_assigned i z hi))
    apply (L.site_rate _ (h'.trans ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
      (L.rule.count L.cap A C.classes.hs' ⟨i,z.1,z.2⟩ hi)))).trans
    apply le_sub_iff_add_le.mpr
    apply (add_le_add_right h _).trans
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) L.μ₀_pos.le
  · rw [hzero (hi.trans_ne C.classes.hrR.ne.symm),weight,ite_eq_left hi,ite_eq_left hi,sub_zero]

theorem FaceTest.local (f : P.Face) (z : Period) :
    J.I.payment (weight C L) (.inl f) z ≤ P.faceArea f := by
  rw [I,P.real_payment]
  have hp := L.μ₀_pos
  have h := overlap_le P (C.original X) C.classes.r (C.original_inj X)
    (G := grant C L) L.μ₀ f z hp
  have hL : Repairs.overlaps C (grant C L) f z ≤ 2*L.μ₀*J.loss f z := by
    simp only [overlapCost,← sum_div] at h
    exact (div_le_iff₀' (by positivity : 0 < 2*L.μ₀)).mp h
  have ht : 2*L.μ₀ * (∑ i, J.cost (f,i) z) = ∑ i, J.transfer.charge (f,i) z := by
    simp only [cost,← sum_div]
    field_simp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*L.μ₀)
  linarith only [J.local_bound f z,hL,ht]

def FaceTest.payments (hs : SiteCap C.classes.s k) (hb : P.b = L.radius)
    (hc : ∀ i : C.relevant, P.centre (.inl i) = A.centre i ∧
      P.radius (.inl i) = C.comparisonRadius L.radius i)
    {fan : ∀ i, VoronoiFan A C.classes.R i} (hfan : ∀ i, ValidFan (fan i)) :
    Payments A L.t fan P.FaceIndex (Endpoints P (C.original X) C.classes.r) where
  I := J.I
  L := J.allocation
  weight := weight C L
  bounded := weight_bounded C L
  local_bound := by
    apply P.local_bound
    · exact J.local
    · intro i hi z
      simp [weight,C.omitted X i hi,C.classes.hsr.ne,(C.classes.hsr.trans C.classes.hrR).ne]
  site := J.site hs
  edge := by
    rw [I,P.allEdgeCost_sum]
    apply short_edge_coverage P (hb.trans_le (L.radius_bounds.2.trans C.classes.hrR.le))
      (le_add_of_nonneg_right (mul_nonneg L.t.u_nonneg L.t.v_pos.le)) _ (by positivity)
      L.t.α_nonneg hfan
    · intro i hi
      let j : C.relevant := ⟨i,mem_union_right _ hi⟩
      refine ⟨.inl j,(hc j).1,?_⟩
      rw [(hc j).2]
      simp [Candidate.comparisonRadius,j,(mem_filter.mp hi).2]
    · rw [hb]
      exact L.short

/-- Table coverage, and the local inequalities on the supported
triangles of a row chosen from that table. -/
def RowChecks : Type :=
  ∀ R r k g : ℝ, 0 < r → 8*r ≤ R → Requested R (r^2) k g → Row R r k g

def FaceChecks (rows : RowChecks) : Prop :=
  ∀ (A : Arrangement) (C : Candidate A) (k g : ℝ) (h8 : 8*C.classes.r ≤ C.classes.R)
    (hreq : Requested C.classes.R (C.classes.r^2) k g),
    SiteCap C.classes.s k → 1/Real.sqrt 2 ≤ C.classes.s →
    let L := rows _ _ k g C.classes.hs' h8 hreq
    ∀ (X : Finset ℂ)
      (P : SupportedPacking A (C.relevant ⊕ X)), P.b = L.radius →
      (∀ i : C.relevant, P.centre (.inl i) = A.centre i ∧
        P.radius (.inl i) = C.comparisonRadius L.radius i) →
      (∀ x : X, P.centre (.inr x) = x ∧ P.radius (.inr x) = L.radius) →
      Nonempty (FaceTest C L P)

theorem tables (rows : RowChecks) (faces : FaceChecks rows) : Tables := by
  intro R r k g hr h8 hreq
  refine ⟨(rows R r k g hr h8 hreq).t,(rows R r k g hr h8 hreq).large,?_⟩
  intro A C hR he hs hmin fan hfan
  subst R r
  let L := rows _ _ k g C.classes.hs' h8 hreq
  obtain ⟨X,P,hb,hc,hx⟩ := C.reduced_extension L.radius_bounds.1 L.radius_bounds.2
  obtain ⟨J⟩ := faces A C k g h8 hreq hs hmin X P hb hc hx
  exact ⟨_,_,inferInstance,inferInstance,⟨J.payments hs hb hc hfan⟩⟩

end
end GlobalOptimality.Pricing
