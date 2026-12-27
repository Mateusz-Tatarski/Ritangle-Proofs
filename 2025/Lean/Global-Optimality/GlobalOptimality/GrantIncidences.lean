import GlobalOptimality.SupportedIncidences
import GlobalOptimality.GrantPayments

/-! # Overlap charges on supported edges

Each face charges the two endpoints of every middle-middle edge. An
ordered pair of middle centres occurs at most twice even after taking
the quotient by periods.
-/

namespace GlobalOptimality.FinalDensity
open SupportedPacking Finset MeasureTheory
open scoped Classical
noncomputable section

variable {A : Arrangement} {ι : Type} [Fintype ι] (P : SupportedPacking A ι)

theorem directed_edge_unique {j k : P.Incidence}
    (h₁ : j.first.1 = k.first.1) (h₂ : j.second.1 = k.second.1)
    (h₃ : j.second.2 - j.first.2 = k.second.2 - k.first.2) : j = k := by
  have he : P.edgeVec j = P.edgeVec k := by
    unfold edgeVec position
    rw [h₁,h₂]
    have h := congrArg A.periodTranslation h₃
    rw [map_sub,map_sub] at h
    exact sub_eq_sub_iff_add_eq_add.mpr (by linear_combination h)
  by_contra hn
  have hd := P.sector_disjoint h₁ hn
  have hpos (a : P.Incidence) : 0 < volume (P.cornerSector a) := by
    rw [P.sector_volume]
    exact ENNReal.ofReal_pos.mpr (half_pos (P.corner_angle_range a).1)
  have hsub {a b : P.Incidence} (h : P.edgeVec a = P.edgeVec b)
      (hab : P.cornerAngle a ≤ P.cornerAngle b) : P.cornerSector a ⊆ P.cornerSector b := by
    intro x hx
    exact ⟨hx.1,by rw [← h]; exact ⟨hx.2.1,hx.2.2.trans_le hab⟩⟩
  rcases le_total (P.cornerAngle j) (P.cornerAngle k) with h|h
  · obtain ⟨x,hx⟩ := MeasureTheory.nonempty_of_measure_ne_zero (hpos j).ne'
    exact Set.disjoint_left.mp hd hx (hsub he h hx)
  · obtain ⟨x,hx⟩ := MeasureTheory.nonempty_of_measure_ne_zero (hpos k).ne'
    exact Set.disjoint_left.mp hd (hsub he.symm h hx) hx

variable (origin : ι → Option (Fin A.orbitCount)) (r : ℝ)

def MiddlePair (j : P.Incidence) : Prop :=
  ∃ i k, origin j.first.1 = some i ∧ A.radius i = r ∧
    origin j.second.1 = some k ∧ A.radius k = r

abbrev MiddleEdge := {j : P.Incidence // MiddlePair P origin r j}

abbrev Endpoints := MiddleEdge P origin r × Bool

def endpoint (e : Endpoints P origin r) : Address ι :=
  if e.2 then e.1.val.second else e.1.val.first

def otherEnd (e : Endpoints P origin r) : Address ι :=
  if e.2 then e.1.val.first else e.1.val.second

omit [Fintype ι] in
theorem endpoint_original (e : Endpoints P origin r) :
    ∃ i, origin (endpoint P origin r e).1 = some i ∧ A.radius i = r := by
  obtain ⟨i,k,hi,hi',hk,hk'⟩ := e.1.property
  unfold endpoint
  split
  · exact ⟨k,hk,hk'⟩
  · exact ⟨i,hi,hi'⟩

omit [Fintype ι] in
theorem other_original (e : Endpoints P origin r) :
    ∃ i, origin (otherEnd P origin r e).1 = some i ∧ A.radius i = r := by
  obtain ⟨i,k,hi,hi',hk,hk'⟩ := e.1.property
  unfold otherEnd
  split
  · exact ⟨i,hi,hi'⟩
  · exact ⟨k,hk,hk'⟩

def src (e : Endpoints P origin r) : Fin A.orbitCount := (endpoint_original P origin r e).choose
def dst (e : Endpoints P origin r) : Fin A.orbitCount := (other_original P origin r e).choose

variable (hinj : ∀ a d i, origin a = some i → origin d = some i → a = d)

include hinj

theorem endpoint_inj {e f : Endpoints P origin r}
    (h₁ : src P origin r e = src P origin r f)
    (h₂ : dst P origin r e = dst P origin r f)
    (h₃ : (otherEnd P origin r e).2 - (endpoint P origin r e).2 =
      (otherEnd P origin r f).2 - (endpoint P origin r f).2)
    (h₄ : e.2 = f.2) : e = f := by
  have he := hinj _ _ _ (endpoint_original P origin r e).choose_spec.1
    ((endpoint_original P origin r f).choose_spec.1.trans (congrArg some h₁.symm))
  have hf := hinj _ _ _ (other_original P origin r e).choose_spec.1
    ((other_original P origin r f).choose_spec.1.trans (congrArg some h₂.symm))
  refine Prod.ext (Subtype.ext ?_) h₄
  simp only [endpoint,otherEnd] at he hf h₃
  rw [h₄] at he hf h₃
  split at he
  · next hh =>
    simp only [hh,↓reduceIte] at hf h₃
    exact directed_edge_unique P hf he (neg_injective (by rw [neg_sub,neg_sub]; exact h₃))
  · next hh =>
    simp only [hh] at hf h₃
    exact directed_edge_unique P he hf h₃

/-- Both charges are indexed by the same physical triangle. The Boolean
coordinate records whether the source is the first or second endpoint. -/
def supportedGrantEdges : GrantEdges A r (Endpoints P origin r) where
  src := src P origin r
  dst := dst P origin r
  start := fun e => (endpoint P origin r e).2
  stop := fun e => (otherEnd P origin r e).2
  radius := fun e => (endpoint_original P origin r e).choose_spec.2
  distinct := by
    intro e h
    have h₁ := hinj _ _ _ (endpoint_original P origin r e).choose_spec.1
      ((other_original P origin r e).choose_spec.1.trans (congrArg some (congrArg Prod.fst h).symm))
    have hp := congrArg Prod.snd h
    have h₂ : endpoint P origin r e = otherEnd P origin r e := Prod.ext h₁ hp
    have hne := (P.corner_active e.1.val.corner).2.2.2.1
    unfold endpoint otherEnd at h₂
    split at h₂
    · exact hne h₂.symm
    · exact hne h₂
  multiplicity := by
    intro i k d
    apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    intro e he f hf h
    obtain ⟨_,he,he',he''⟩ := mem_filter.mp he
    obtain ⟨_,hf,hf',hf''⟩ := mem_filter.mp hf
    exact endpoint_inj P origin r hinj (he.trans hf.symm) (he'.trans hf'.symm)
      (he''.trans hf''.symm) h

omit hinj in
def chargedFace (e : Endpoints P origin r) : P.FaceIndex := .inl e.1.val.1

omit hinj in
def liftSlots {S : Type} [Fintype S] {s : ℝ} {G : Grants A r}
    (slots : TrappedLosses A P.Face S s G) : TrappedLosses A P.FaceIndex S s G where
  face := fun j => .inl (slots.face j)
  index := slots.index
  offset := slots.offset
  cost := slots.cost
  bound := slots.bound
  allowed := slots.allowed
  capacity := slots.capacity
  reserved := slots.reserved

variable {S : Type} [Fintype S] {s : ℝ} {G : Grants A r}
    (slots : TrappedLosses A P.Face S s G) (μ : ℝ)

/-- Total deduction allocated to the real face from all its endpoint
overlaps and the slots reserved by the trapped occupants. -/
def faceLoss (f : P.Face) (g : FinalDensity.Period) : ℝ :=
  (∑ e, if e.1.val.1 = f then (supportedGrantEdges P origin r hinj).cost G μ e g else 0) +
    (∑ j, if slots.face j = f then slots.cost j g else 0)/μ

theorem faceLoss_paid (x : P.FaceIndex) (g : FinalDensity.Period) :
    P.extendFace (faceLoss P origin r hinj slots μ) x g =
    (∑ e, if chargedFace P origin r e = x then (supportedGrantEdges P origin r hinj).cost G μ e g else 0) +
      (∑ j, if (liftSlots P r slots).face j = x then (liftSlots P r slots).cost j g else 0)/μ := by
  cases x <;> simp [faceLoss,extendFace,chargedFace,liftSlots]

omit hinj [Fintype ι] in
def grantedAt (G : Grants A r) (a : Address ι) (g : FinalDensity.Period) : Finset Site :=
  (origin a.1).elim ∅ (fun i => G.sites ⟨i,(g+a.2).1,(g+a.2).2⟩)

omit hinj [Fintype ι] in
theorem grantedAt_middle (G : Grants A r) {a : Address ι} {g : FinalDensity.Period}
    (h : (grantedAt origin r G a g).Nonempty) :
    ∃ i, origin a.1 = some i ∧ A.radius i = r := by
  cases he : origin a.1 with
  | none => simp [grantedAt,he] at h
  | some i =>
    rw [grantedAt, he] at h
    exact ⟨i,rfl,G.radius ⟨i,(g+a.2).1,(g+a.2).2⟩ h⟩

omit hinj in
def overlapCost (G : Grants A r) (j : P.Incidence) (g : FinalDensity.Period) : ℝ :=
  ((grantedAt origin r G j.first g ∩ grantedAt origin r G j.second g).card : ℝ) / (2*μ)

theorem overlapCost_le (j : MiddleEdge P origin r) (g : FinalDensity.Period) (hμ : 0 < μ) :
    overlapCost P origin r μ G j.val g ≤
      ∑ b, (supportedGrantEdges P origin r hinj).cost G μ (j,b) g := by
  let H := supportedGrantEdges P origin r hinj
  have ha : grantedAt origin r G j.val.first g = G.sites (H.source (j,false) g) := by
    have h : origin j.val.first.1 = some (H.src (j,false)) :=
      (endpoint_original P origin r (j,false)).choose_spec.1
    rw [grantedAt,h]
    rfl
  have hb : grantedAt origin r G j.val.second g = G.sites (H.target (j,false) g) := by
    have h : origin j.val.second.1 = some (H.dst (j,false)) :=
      (other_original P origin r (j,false)).choose_spec.1
    rw [grantedAt,h]
    rfl
  have h₁ : H.source (j,true) g = H.target (j,false) g := by
    have hs : H.src (j,true) = H.dst (j,false) := Option.some.inj
      ((endpoint_original P origin r (j,true)).choose_spec.1.symm.trans
        (other_original P origin r (j,false)).choose_spec.1)
    rw [GrantEdges.source,GrantEdges.target,hs]
    rfl
  have h₂ : H.target (j,true) g = H.source (j,false) g := by
    have hs : H.dst (j,true) = H.src (j,false) := Option.some.inj
      ((other_original P origin r (j,true)).choose_spec.1.symm.trans
        (endpoint_original P origin r (j,false)).choose_spec.1)
    rw [GrantEdges.source,GrantEdges.target,hs]
    rfl
  rw [overlapCost,ha,hb,Fintype.sum_bool]
  change _ ≤ H.cost G μ (j,true) g + H.cost G μ (j,false) g
  rw [GrantEdges.cost,GrantEdges.cost,h₁,h₂,← add_div,add_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast G.overlap (H.different (j,false) g)

theorem overlap_le (f : P.Face) (g : FinalDensity.Period) (hμ : 0 < μ) :
    (∑ i : Fin 3, overlapCost P origin r μ G (f,i) g) ≤
      ∑ e, if e.1.val.1 = f then (supportedGrantEdges P origin r hinj).cost G μ e g else 0 := by
  let cost := fun j : P.Incidence => if j.1 = f then overlapCost P origin r μ G j g else 0
  have hsum : (∑ i : Fin 3, overlapCost P origin r μ G (f,i) g) = ∑ j, cost j := by
    rw [Fintype.sum_prod_type]
    rw [sum_eq_single f]
    · simp [cost]
    · intro a _ ha
      simp [cost,ha]
    · simp
  rw [hsum]
  have hcut : (∑ j, cost j) = ∑ j : MiddleEdge P origin r, cost j.val := by
    rw [← sum_subtype (univ.filter (MiddlePair P origin r)) (by simp) cost, sum_filter]
    apply sum_congr rfl
    intro j _
    split
    · rfl
    · next hn =>
      have hnil : grantedAt origin r G j.first g ∩ grantedAt origin r G j.second g = ∅ := by
        by_contra he
        obtain ⟨z,hz⟩ := ne_empty_iff_nonempty.mp he
        obtain ⟨ha,hb⟩ := mem_inter.mp hz
        obtain ⟨i,hi,hi'⟩ := grantedAt_middle origin r G ⟨z,ha⟩
        obtain ⟨k,hk,hk'⟩ := grantedAt_middle origin r G ⟨z,hb⟩
        exact hn ⟨i,k,hi,hi',hk,hk'⟩
      simp [cost,overlapCost,hnil]
  rw [hcut, Fintype.sum_prod_type]
  apply sum_le_sum
  intro j _
  by_cases h : j.val.1 = f
  · simpa [cost,h] using overlapCost_le (G := G) P origin r hinj μ j g hμ
  · simp [cost,h]

theorem faceLoss_overlap (f : P.Face) (g : FinalDensity.Period) (hμ : 0 < μ) :
    (∑ i : Fin 3, overlapCost P origin r μ G (f,i) g) +
      (∑ j, if slots.face j = f then slots.cost j g else 0)/μ ≤
    faceLoss P origin r hinj slots μ f g :=
  add_le_add_left (overlap_le P origin r hinj μ f g hμ) _

end
end GlobalOptimality.FinalDensity

