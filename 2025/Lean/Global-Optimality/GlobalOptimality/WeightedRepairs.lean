import GlobalOptimality.TwoSite
import GlobalOptimality.FinalBridge

/-! # Weighted two-site repairs

Use the triangulation of the middle and large discs, after shrinking the
middle discs by the factor 0.885 and saturating the packing. Each original
middle vertex uses a single grant. Overlaps are charged at their endpoints
and the remaining repair deductions use the unused site allowances.
-/

namespace GlobalOptimality.Repairs

open FinalDensity Finset Real
open scoped Classical
noncomputable section

variable {A : Arrangement} {C : Candidate A}

def exteriorRate (C : Candidate A) : ℝ :=
  if C.classes.R < 900 then 0.086 else 0.1073

def ExistsPlan (C : Candidate A) : Prop :=
  ∃ (F S : Type) (_ : Fintype F) (_ : Fintype S), Nonempty (Plan C (exteriorRate C) F S)

def Direct (C : Candidate A) : Prop :=
  SiteCap C.classes.r (2+(14/15-0.000006)*(2*Real.sqrt 3*C.classes.r^2))

def mixedRate (C : Candidate A) : ℝ :=
  if C.classes.R < 900 then if C.classes.r^2 < 35 then 0.035 else 0.025 else 0.045

structure Rate where
  β : ℝ
  nonneg : 0 ≤ β
  upper : β ≤ 1400/3000

namespace Rate

def g (w : Rate) : ℝ := 1-w.β
def p (w : Rate) : ℝ := 14/15-0.000006-w.β
def μ (w : Rate) : ℝ := w.p/w.g

theorem g_pos (w : Rate) : 0 < w.g := by unfold g; linarith [w.upper]
theorem p_pos (w : Rate) : 0 < w.p := by unfold p; linarith [w.upper]
theorem μ_pos (w : Rate) : 0 < w.μ := div_pos w.p_pos w.g_pos

theorem gain (w : Rate) (C : Candidate A) (hr : 581/64 < C.classes.r^2) :
    exteriorRate C * w.g ≤ w.p * mixedRate C * C.classes.r := by
  have h₁ : 0.874*w.g ≤ w.p := by unfold g p; linarith [w.upper]
  have h₂ : 3 < C.classes.r := by nlinarith [C.classes.hs']
  have h₃ : 0 < w.g := w.g_pos
  have h₄ : 0 < w.p := w.p_pos
  unfold exteriorRate mixedRate
  split_ifs with hR hq
  · nlinarith [mul_pos h₄ (sub_pos.mpr h₂)]
  · have h₅ : 5 < C.classes.r := by nlinarith [C.classes.hs']
    nlinarith [mul_pos h₄ (sub_pos.mpr h₅)]
  · nlinarith [mul_pos h₄ (sub_pos.mpr h₂)]

end Rate

def price (C : Candidate A) (w : Rate) (G : Grants A C.classes.r)
    (i : Fin A.orbitCount) (z : Period) : ℝ :=
  if A.radius i = C.classes.R then w.p * largeCost C.classes.R C.classes.r (mixedRate C)
  else if A.radius i = C.classes.r then w.g*(G.sites ⟨i,z.1,z.2⟩).card - 2
  else 0

def weight (C : Candidate A) (w : Rate) (G : Grants A C.classes.r)
    (i : Fin A.orbitCount) (z : Period) : ℝ := price C w G i z / w.p

private theorem weight_bounded (C : Candidate A) (w : Rate) (G : Grants A C.classes.r)
    (i : Fin A.orbitCount) : ∃ M, ∀ z, |weight C w G i z| ≤ M := by
  let N := π*(1.02*C.classes.r+√(1/2))^2
  refine ⟨(|w.p*largeCost C.classes.R C.classes.r (mixedRate C)|+w.g*N+2)/|w.p|,?_⟩
  intro z
  have hN : 0 ≤ N := by unfold N; positivity
  have hg := w.g_pos
  have h : ((G.sites ⟨i,z.1,z.2⟩).card:ℝ) ≤ N := by
    have hsub : G.sites ⟨i,z.1,z.2⟩ ⊆ discSiteFinset (A.orbitPosition i z) (1.02*C.classes.r) := by
      intro y hy
      rw [mem_discSiteFinset,A.orbitPosition_address,dist_comm]
      exact G.outer _ y hy
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (discSiteFinset_card_le_tile_area _ (by have := G.pos; positivity))
  rw [weight,abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  unfold price
  split_ifs
  · linarith [mul_nonneg hg.le hN]
  · rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left h hg.le,
      mul_nonneg hg.le (Nat.cast_nonneg (α := ℝ) (G.sites ⟨i,z.1,z.2⟩).card),
      abs_nonneg (w.p*largeCost C.classes.R C.classes.r (mixedRate C)),mul_nonneg hg.le hN]
  · rw [abs_zero]; positivity


private theorem weighted_site {F E S : Type} [Fintype F] [Fintype E] [Fintype S]
    {I : Incidences A F} (C : Candidate A) (w : Rate) (G : Grants A C.classes.r)
    (H : GrantEdges A C.classes.r E) (L : TrappedLosses A F S C.classes.s G)
    (f : E → F)
    (hsmall : ∀ i z, A.radius i = C.classes.s →
      (∑ j, if L.index j = i then L.cost j (z-L.offset j) else 0) ≤
        2/w.g - (A.assignedSites i z).card)
    (hpay : ∀ x z, I.loss x z ≤ (∑ e, if f e = x then H.cost G w.μ e z else 0) +
      (∑ j, if L.face j = x then L.cost j z else 0)/w.μ)
    (i : Fin A.orbitCount) (z : Period) :
    if A.radius i = C.classes.R then
      largeCost C.classes.R C.classes.r (mixedRate C) ≤
        weight C w G i z - (allocation G H L f w.μ hpay).credit i z
    else ((A.assignedSites i z).card-2/w.g)/w.μ ≤
        weight C w G i z - (allocation G H L f w.μ hpay).credit i z := by
  have hcredit :
      (allocation G H L f w.μ hpay).credit i z =
        (∑ e, if H.src e = i then H.cost G w.μ e (z-H.start e) else 0) +
        (∑ j, if L.index j = i then L.cost j (z-L.offset j) else 0)/w.μ := by
    rw [Allocation.credit, Fintype.sum_sum_type, sum_div]
    simp [allocation,ite_div]
    rfl
  have h₁ (hi : A.radius i ≠ C.classes.r) : ∀ e, H.src e ≠ i :=
    fun e he => hi (he ▸ H.radius e)
  have h₂ (hi : A.radius i ≠ C.classes.s) (hi' : A.radius i ≠ C.classes.r) : ∀ j, L.index j ≠ i :=
    fun j he => (he ▸ L.allowed j : A.radius i = C.classes.s ∨ A.radius i = C.classes.r).elim hi hi'
  have hp := w.p_pos
  have hg := w.g_pos
  unfold weight price
  rw [hcredit]
  rcases C.classes.all i with hi | hi | hi
  · have hs := hsmall i z hi
    simp only [ite_eq_right (hi.trans_ne (C.classes.hsr.trans C.classes.hrR).ne),
      ite_eq_right (hi.trans_ne C.classes.hsr.ne),ite_eq_right (h₁ (hi.trans_ne C.classes.hsr.ne) _),
      sum_const_zero,zero_add,zero_div,zero_sub,← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) w.μ_pos.le
  · simp only [ite_eq_right (hi.trans_ne C.classes.hrR.ne), ite_eq_left hi]
    have h := H.cost_vertex G _ w.μ_pos i z
    have h' := div_le_div_of_nonneg_right (L.reserved i z hi) w.μ_pos.le
    rw [le_sub_iff_add_le]
    apply (add_le_add_right (add_le_add h h') _).trans
    rw [← add_div, ← add_div,show (w.g*(G.sites ⟨i,z.1,z.2⟩).card-2)/w.p =
      ((G.sites ⟨i,z.1,z.2⟩).card-2/w.g)/w.μ by unfold Rate.μ; field_simp]
    exact div_le_div_of_nonneg_right (by linarith) w.μ_pos.le
  · simp only [ite_eq_left hi, ite_eq_right (h₁ (hi.trans_ne C.classes.hrR.ne.symm) _),
      ite_eq_right (h₂ (hi.trans_ne (C.classes.hsr.trans C.classes.hrR).ne.symm)
        (hi.trans_ne C.classes.hrR.ne.symm) _),sum_const_zero,zero_div,add_zero,sub_zero]
    rw [mul_div_cancel_left₀ _ hp.ne']


variable {X : Finset ℂ} {P : SupportedPacking A (C.relevant ⊕ X)}
    {S : Type} [Fintype S]

/-- Opposite incidences use the same two translated endpoints in reverse
order, so antisymmetry at the pair of addresses suffices. -/
structure Transfers (ι : Type) where
  value : SupportedPacking.Address ι → SupportedPacking.Address ι → ℝ
  antisymm : ∀ a b, value a b = -value b a
  bound : ∀ a b, |value a b| ≤ 2/3

def Transfers.charge (T : Transfers (C.relevant ⊕ X)) (j : P.Incidence) (z : Period) : ℝ :=
  T.value (SupportedPacking.shift z j.first) (SupportedPacking.shift z j.second)

theorem Transfers.cancel (T : Transfers (C.relevant ⊕ X)) (j : P.Incidence) (z : Period) :
    T.charge j z = -T.charge (P.pairing j) (z + P.edgeShift j) := by
  have h₁ := congrArg (SupportedPacking.shift z) (P.pairing_first j)
  have h₂ := congrArg (SupportedPacking.shift z) (P.pairing_second j)
  simp only [SupportedPacking.shift] at h₁ h₂
  unfold Transfers.charge
  simp only [SupportedPacking.shift,add_assoc,h₁,h₂]
  exact T.antisymm _ _

def middleFace (C : Candidate A) {P : SupportedPacking A (C.relevant ⊕ X)} (f : P.Face) : Prop :=
  ∀ i, ∃ j, C.original X (f.corner i).1 = some j ∧ A.radius j = C.classes.r

def corners (C : Candidate A) {P : SupportedPacking A (C.relevant ⊕ X)} (w : Rate) (G : Grants A C.classes.r)
    (f : P.Face) (z : Period) : ℝ :=
  ∑ i : Fin 3, P.cornerAngle (f,i)/π *
    ((C.original X (f.corner i).1).elim 0 (fun j => price C w G j (z+(f.corner i).2)))

def overlaps (C : Candidate A) {P : SupportedPacking A (C.relevant ⊕ X)} (G : Grants A C.classes.r)
    (f : P.Face) (z : Period) : ℝ :=
  ∑ i : Fin 3, ((grantedAt (C.original X) C.classes.r G (SupportedPacking.Incidence.first (f,i)) z ∩
    grantedAt (C.original X) C.classes.r G (SupportedPacking.Incidence.second (f,i)) z).card : ℝ)

/-- Each slot costs a number of site units before multiplication by g.
The budget on a small disc is 2/g; a middle disc may spend only its
reserved sites left over after assignment. -/
structure WeightedRow (C : Candidate A) {X : Finset ℂ}
    (P : SupportedPacking A (C.relevant ⊕ X)) (S : Type) [Fintype S] where
  w : Rate
  G : Grants A C.classes.r
  slots : TrappedLosses A P.Face S C.classes.s G
  small : ∀ i z, A.radius i = C.classes.s →
    (∑ j, if slots.index j = i then slots.cost j (z-slots.offset j) else 0) ≤
      2/w.g - (A.assignedSites i z).card
  transfer : Transfers (C.relevant ⊕ X)
  interior : ∀ f : P.Face, ∀ z, middleFace C f →
    corners C w G f z + (∑ i, transfer.charge (f,i) z) - w.g*overlaps C G f z ≤
      2*w.p*P.faceArea f + 2*w.g*(∑ j, if slots.face j = f then slots.cost j z else 0)
  mixed : ∀ f : P.Face, ∀ z, ¬ middleFace C f →
    corners C w G f z + (∑ i, transfer.charge (f,i) z) ≤ 2*w.p*P.faceArea f
  nonneg : ∀ j z, 0 ≤ slots.cost j z


namespace WeightedRow

variable (L : WeightedRow C P S)

def transferCost (j : P.Incidence) (z : Period) := L.transfer.charge j z / (2*L.w.p)

private theorem bounded (j : P.Incidence) : ∃ M, ∀ z, |L.transferCost j z| ≤ M := by
  refine ⟨(2/3)/|2*L.w.p|,fun z => ?_⟩
  rw [transferCost,abs_div]
  exact div_le_div_of_nonneg_right (L.transfer.bound _ _) (abs_nonneg _)

private theorem cancel (j : P.Incidence) (z : Period) :
    L.transferCost j z = -L.transferCost (P.pairing j) (z+P.edgeShift j) := by
  rw [transferCost,L.transfer.cancel,neg_div]
  rfl

def loss (f : P.Face) (z : Period) :=
  faceLoss P (C.original X) C.classes.r (C.original_inj X) L.slots L.w.μ f z

def I : Incidences A P.FaceIndex :=
  P.incidences (C.original X) (C.original_inj X) L.transferCost L.bounded L.cancel (fun _ => 0) L.loss

private theorem real_bound (f : P.Face) (z : Period) :
    L.I.payment (weight C L.w L.G) (.inl f) z ≤ P.faceArea f := by
  rw [I,P.real_payment]
  have hp := L.w.p_pos
  have hg := L.w.g_pos
  have hμ := L.w.μ_pos
  have hface : corners C L.w L.G f z + (∑ i, L.transfer.charge (f,i) z) -
      L.w.g*overlaps C L.G f z ≤
      2*L.w.p*P.faceArea f+2*L.w.g*(∑ j, if L.slots.face j = f then L.slots.cost j z else 0) := by
    by_cases h : middleFace C f
    · exact L.interior f z h
    have h₁ : 0 ≤ overlaps C L.G f z := by unfold overlaps; positivity
    have h₂ : 0 ≤ (∑ j, if L.slots.face j = f then L.slots.cost j z else 0) := by
      apply sum_nonneg
      intro j _
      split
      · exact L.nonneg _ _
      · exact le_rfl
    linarith only [L.mixed f z h,mul_nonneg hg.le h₁,mul_nonneg hg.le h₂]
  have hc : 2*L.w.p * (∑ i : Fin 3, P.cornerAngle (f,i) / (2*π) *
        ((C.original X (f.corner i).1).elim 0
          (fun j => weight C L.w L.G j (z+(f.corner i).2)))) = corners C L.w L.G f z := by
    rw [mul_sum,corners]
    apply sum_congr rfl
    intro i _
    cases he : C.original X (f.corner i).1 with
    | none => simp
    | some j =>
      simp only [Option.elim_some,weight]
      field_simp
  have ht : 2*L.w.p * (∑ i, L.transferCost (f,i) z) = ∑ i, L.transfer.charge (f,i) z := by
    simp only [transferCost,← sum_div]
    field_simp
  have hL : L.w.g*overlaps C L.G f z+2*L.w.g*(∑ j, if L.slots.face j = f then L.slots.cost j z else 0)
      ≤ 2*L.w.p*L.loss f z := by
    have h := faceLoss_overlap P (C.original X) C.classes.r (C.original_inj X) L.slots L.w.μ f z hμ
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*L.w.p))
    simp only [overlaps,overlapCost,← sum_div,Rate.μ]
    apply le_of_eq
    field_simp
  rw [sum_const_zero,add_zero]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*L.w.p)
  linarith only [hc,ht,hL,hface]


private theorem all_bounds (f : P.FaceIndex) (z : Period) :
    L.I.payment (weight C L.w L.G) f z ≤ L.I.area f := by
  apply P.local_bound
  · exact L.real_bound
  · intro i hi g
    have he := C.omitted X i hi
    simp [weight,price,he,C.classes.hsr.ne,(C.classes.hsr.trans C.classes.hrR).ne]

include L in
theorem existsPlan (hr : 581/64 < C.classes.r^2) : ExistsPlan C := by
  let H := supportedGrantEdges P (C.original X) C.classes.r (C.original_inj X)
  let slots := liftSlots P C.classes.r L.slots
  let alloc := allocation (I := L.I) L.G H slots (chargedFace P (C.original X) C.classes.r) L.w.μ
    (by
      intro f z
      cases f <;> simp [I,SupportedPacking.incidences,loss,faceLoss,
        SupportedPacking.extendFace,chargedFace,liftSlots,slots,H])
  refine ⟨P.FaceIndex, Endpoints P (C.original X) C.classes.r ⊕ S, inferInstance, inferInstance,
    ⟨⟨L.w.g,L.w.p,mixedRate C,L.w.g_pos,L.w.p_pos,?_,L.w.gain C hr,
      L.I,alloc,weight C L.w L.G,weight_bounded C L.w L.G,L.all_bounds,?_,?_⟩⟩⟩
  · unfold Rate.g Rate.p
    ring
  · exact weighted_site C L.w L.G H slots _ L.small _
  · rw [I,P.allEdgeCost_sum]
    simp

end WeightedRow

/-- The local tests concern only the selected support triangles and the
repair sites that are credited to their actual discs. -/
def WeightedChecks : Prop :=
  ∀ (A : Arrangement) (C : Candidate A), C.classes.s < 1/√2 →
    581/64 < C.classes.r^2 → C.classes.r^2 < 100 → ¬ Direct C →
    ∀ (X : Finset ℂ) (P : SupportedPacking A (C.relevant ⊕ X)), P.b = 0.885*C.classes.r →
      (∀ i : C.relevant, P.centre (.inl i) = A.centre i ∧
        P.radius (.inl i) = C.comparisonRadius (0.885*C.classes.r) i) →
      (∀ x : X, P.centre (.inr x) = x ∧ P.radius (.inr x) = 0.885*C.classes.r) →
      ∃ (S : Type) (_ : Fintype S), Nonempty (WeightedRow C P S)

theorem WeightedChecks.existsPlan (h : WeightedChecks) (C : Candidate A)
    (hs : C.classes.s < 1/√2) (hr : 581/64 < C.classes.r^2)
    (hr' : C.classes.r^2 < 100) (hd : ¬ Direct C) : ExistsPlan C := by
  have hr₀ := C.classes.hs'
  obtain ⟨X,P,hb,hi,hf⟩ := C.reduced_extension (b := 0.885*C.classes.r)
    (by positivity) (by linarith)
  obtain ⟨S,iS,⟨L⟩⟩ := h A C hs hr hr' hd X P hb hi hf
  exact L.existsPlan hr

end
end GlobalOptimality.Repairs
