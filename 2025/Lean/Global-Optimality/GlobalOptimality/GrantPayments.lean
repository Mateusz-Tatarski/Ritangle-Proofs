import GlobalOptimality.EdgeLoss

/-! # Grant charges on triangular faces -/

namespace GlobalOptimality.FinalDensity

open Finset
open scoped Classical
noncomputable section

variable {A : Arrangement} {F E S : Type*} [Fintype F] [Fintype E] [Fintype S]
variable {I : Incidences A F} {r : ℝ}

/-- A trapped small disc can use its unused allowance and the reserved
grants for sites it owns. The slots use offsets from the source face. -/
structure TrappedLosses (A : Arrangement) (F S : Type*) [Fintype S] (s : ℝ)
    (G : Grants A r) where
  face : S → F
  index : S → Fin A.orbitCount
  offset : S → Period
  cost : S → Period → ℝ
  bound : ∀ j, ∃ M, ∀ g, |cost j g| ≤ M
  allowed : ∀ j, A.radius (index j) = s ∨ A.radius (index j) = r
  capacity : ∀ i g, A.radius i = s →
    (∑ j, if index j = i then cost j (g-offset j) else 0) ≤
      (4 - (A.assignedSites i g).card : ℝ)
  reserved : ∀ i g, A.radius i = r →
    (∑ j, if index j = i then cost j (g-offset j) else 0) ≤
      ((G.reserved ⟨i,g.1,g.2⟩).card - (A.assignedSites i g).card : ℝ)

def grantWeight (G : Grants A r) (R v : ℝ) (row : Row) (i : Fin A.orbitCount) (g : Period) :=
  if A.radius i = R then largeCost R v row.cLower
  else if A.radius i = r then ((G.sites ⟨i,g.1,g.2⟩).card - (4:ℝ)) / (row.rate:ℝ)
  else 0

/-- Comparing charges is pointwise. The only coefficients attached to
the weights are the nonnegative angle fractions. -/
theorem Incidences.payment_mono (I : Incidences A F)
    {a b : Fin A.orbitCount → Period → ℝ} (hangle : ∀ j, 0 ≤ I.angle j)
    (h : ∀ i g, a i g ≤ b i g) (f : F) (g : Period) :
    I.payment a f g ≤ I.payment b f g := by
  unfold payment
  gcongr
  unfold corner
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (hangle _) (by positivity))
  cases I.vertex (f,i) with
  | none => exact le_rfl
  | some j => exact h _ _

def allocation {s : ℝ} (G : Grants A r) (H : GrantEdges A r E)
    (L : TrappedLosses A F S s G) (f : E → F) (μ : ℝ)
    (hpay : ∀ x g, I.loss x g ≤
      (∑ e, if f e = x then H.cost G μ e g else 0) +
        (∑ j, if L.face j = x then L.cost j g else 0)/μ) :
    Allocation A F I (E ⊕ S) where
  face := Sum.elim f L.face
  index := Sum.elim H.src L.index
  offset := Sum.elim H.start L.offset
  cost := Sum.elim (H.cost G μ) (fun j g => L.cost j g / μ)
  cost_bound := by
    rintro (e | j)
    · exact H.cost_bounded G μ e
    · obtain ⟨M,hM⟩ := L.bound j
      exact ⟨M/|μ|, fun g => by
        rw [Sum.elim_inr, abs_div]
        exact div_le_div_of_nonneg_right (hM g) (abs_nonneg _)⟩
  pays := by
    intro x g
    rw [Fintype.sum_sum_type]
    apply (hpay x g).trans
    simp only [Sum.elim_inl, Sum.elim_inr, sum_div, ite_div, zero_div]
    exact le_rfl

/-- At a middle vertex the unused sites pay for the edge overlaps.
At a small vertex the unused four-site allowance pays for the
short-face deductions. At a large vertex both allocations vanish. -/
theorem vertex_le_grant {s R v : ℝ} (G : Grants A r) (H : GrantEdges A r E)
    (L : TrappedLosses A F S s G) (f : E → F) (row : Row) (hμ : 0 < (row.rate:ℝ))
    (hs : s < r) (hr : r < R)
    (hclass : ∀ i, A.radius i = s ∨ A.radius i = r ∨ A.radius i = R)
    (hp : ∀ x g, I.loss x g ≤
      (∑ e, if f e = x then H.cost G row.rate e g else 0) +
        (∑ j, if L.face j = x then L.cost j g else 0)/(row.rate:ℝ))
    (i : Fin A.orbitCount) (g : Period) :
    vertexWeight (allocation G H L f row.rate hp) R v row i g ≤ grantWeight G R v row i g := by
  have hcredit :
      (allocation G H L f row.rate hp).credit i g =
        (∑ e, if H.src e = i then H.cost G row.rate e (g-H.start e) else 0) +
        (∑ j, if L.index j = i then L.cost j (g-L.offset j) else 0)/(row.rate:ℝ) := by
    rw [Allocation.credit, Fintype.sum_sum_type, sum_div]
    simp [allocation, ite_div]
    rfl
  have h₁ (hi : A.radius i ≠ r) : ∀ e, H.src e ≠ i :=
    fun e he => hi (he ▸ H.radius e)
  have h₂ (hi : A.radius i ≠ s) (hi' : A.radius i ≠ r) : ∀ j, L.index j ≠ i :=
    fun j he => (he ▸ L.allowed j : A.radius i = s ∨ A.radius i = r).elim hi hi'
  unfold vertexWeight grantWeight
  rw [hcredit]
  rcases hclass i with hi | hi | hi
  · have h := L.capacity i g hi
    simp only [ite_eq_right (hi.trans_ne (hs.trans hr).ne), ite_eq_right (hi.trans_ne hs.ne),
      ite_eq_right (h₁ (hi.trans_ne hs.ne) _), sum_const_zero, zero_add]
    rw [← add_div]
    apply div_nonpos_of_nonpos_of_nonneg _ hμ.le
    linarith
  · simp only [ite_eq_right (hi.trans_ne hr.ne), ite_eq_left hi]
    have h := H.cost_vertex G _ hμ i g
    have h' := div_le_div_of_nonneg_right (L.reserved i g hi) hμ.le
    apply (add_le_add_right (add_le_add h h') _).trans
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hμ.le
  · simp only [ite_eq_left hi, ite_eq_right (h₁ (hi.trans_ne hr.ne.symm) _),
      ite_eq_right (h₂ (hi.trans_ne (hs.trans hr).ne.symm) (hi.trans_ne hr.ne.symm) _),
      sum_const_zero, zero_div, add_zero, le_rfl]

theorem exclude_grants (C : Candidate A) (G : Grants A C.classes.r)
    (H : GrantEdges A C.classes.r E) (L : TrappedLosses A F S C.classes.s G)
    (f : E → F) {b : Band} {row : Row}
    (hcheck : row.check b.upper b.gamma b.gap = true)
    (hb : b ∈ bands) (hband : b.Contains C.classes.R)
    (hsmall : ∀ i, 0.707 ≤ A.radius i)
    (hlarge : SiteCap C.classes.R (3.141592 * C.classes.R^2 + (b.gamma : ℝ)/1000 * C.classes.R))
    (fan : ∀ i, VoronoiFan A C.classes.R i) (hfan : ∀ i, ValidFan (fan i))
    (hangle : ∀ j, 0 ≤ I.angle j)
    (hpay : ∀ x g, I.loss x g ≤
      (∑ e, if f e = x then H.cost G row.rate e g else 0) +
        (∑ j, if L.face j = x then L.cost j g else 0)/(row.rate:ℝ))
    (hlocal : ∀ x g, I.payment (grantWeight G C.classes.R (Real.sqrt (row.low/262144 : ℝ)) row)
      x g ≤ I.area x)
    (hedge : let v := Real.sqrt (row.low/262144 : ℝ)
             let D := C.classes.R + row.uLower*v
             (row.credit : ℝ) * (∑ i ∈ A.largeOrbits C.classes.R,
               (fan i).deficit D (D^2/C.classes.R^2/√3)) ≤ ∑ j, I.edgeCost j) :
    A.score < 322.23 := by
  have hw := vertex_le_grant (v := Real.sqrt (row.low/262144 : ℝ)) G H L f row
    (Row.rate_pos hcheck) C.classes.hsr C.classes.hrR C.classes.all hpay
  exact exclude_local (q := C.classes.r^2) (allocation G H L f row.rate hpay)
    C.classes.hR hb hband hcheck hsmall hlarge fan hfan
    (fun x g => (I.payment_mono hangle hw x g).trans (hlocal x g)) hedge

end
end GlobalOptimality.FinalDensity
