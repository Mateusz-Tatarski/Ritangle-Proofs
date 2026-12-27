import GlobalOptimality.MixedPacking

/-! # Actual site and side charges on the periodic packing -/

namespace GlobalOptimality.Mixed
open Real FinalDensity
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {d : Fee}

def revenue (C : Candidate A) (G : Grants A C.classes.r) (μ g k v c : ℝ)
    (i : Fin A.orbitCount) (z : Period) :=
  if A.radius i = C.classes.R then μ*largeCost C.classes.R v c
  else if A.radius i = C.classes.r then g*(G.sites ⟨i,z.1,z.2⟩).card-k
  else 0

def bill (C : Candidate A) (G : Grants A C.classes.r) (μ g k v c : ℝ)
    (a : SupportedPacking.Address (C.relevant ⊕ X)) (z : Period) :=
  (C.original X a.1).elim 0 fun i => revenue C G μ g k v c i (z+a.2)

def angles (C : Candidate A) {P : SupportedPacking A (C.relevant ⊕ X)} (G : Grants A C.classes.r) (μ g k v c : ℝ)
    (f : P.Face) (z : Period) :=
  ∑ i : Fin 3, P.cornerAngle (f,i)/π*bill C G μ g k v c (f.corner i) z

def count (C : Candidate A) (G : Grants A C.classes.r)
    (a : SupportedPacking.Address (C.relevant ⊕ X)) : ℝ :=
  (grantedAt (C.original X) C.classes.r G a 0).card

theorem bill_mid {a : SupportedPacking.Address (C.relevant ⊕ X)}
    (h : kind C a = .mid) (G : Grants A C.classes.r) (μ g k v c : ℝ) (z : Period) :
    bill C G μ g k v c a z = g*count C G (SupportedPacking.shift z a)-k := by
  obtain ⟨i,ho,hi⟩ := mid_iff.mp h
  simp [bill,count,revenue,grantedAt,SupportedPacking.shift,ho,hi,C.classes.hrR.ne]

/-- Allowances can be established from footprint counts on one disc
and from the antisymmetric table on a single pair of addresses. -/
structure Allowed (C : Candidate A) (d : Fee) (G : Grants A C.classes.r)
    (T : Repairs.Transfers (C.relevant ⊕ X)) (μ g k : ℝ) : Prop where
  pos : 0 < μ
  cap : ∀ a : SupportedPacking.Address (C.relevant ⊕ X), kind C a = .mid →
    g*count C G a-k ≤ μ*C.classes.r^2*d.W
  pair : ∀ a b, 0 < T.value a b → kind C a = .mid ∧ kind C b = .mid ∧ d.scale = .weighted ∧
    6*T.value a b ≤ (μ*C.classes.r^2*d.W-(g*count C G a-k))+
      (μ*C.classes.r^2*d.W-(g*count C G b-k))

variable {G : Grants A C.classes.r} {T : Repairs.Transfers (C.relevant ⊕ X)}
    {μ g k v c : ℝ}

namespace Model

theorem price (M : Model C P d) (h : Allowed C d G T μ g k)
    (hc : c*v ≤ d.c*C.classes.r) (f : P.Face) (i : Fin 3) (z : Period) :
    bill C G μ g k v c (f.corner i) z ≤ μ*π*(M.face f).coeff i := by
  let a := f.corner i
  change bill C G μ g k v c a z ≤ _
  have he : (M.face f).tag i = kind C a := rfl
  rw [Layout.coeff,he]
  cases ha : kind C a with
  | free =>
    cases ho : C.original X a.1 with
    | none => simp [bill,ho]
    | some j => simp [kind,ho] at ha; split at ha <;> contradiction
  | mid =>
    have hp := h.cap (SupportedPacking.shift z a) ha
    rw [bill_mid ha]
    exact hp.trans_eq (by dsimp;field_simp)
  | large =>
    obtain ⟨l,ho,hl⟩ := large_iff.mp ha
    have hR := C.classes.hR
    simp only [bill,revenue,ho,Option.elim_some,hl,ite_true,largeCost]
    have he' : (1+2*c*v/C.classes.R)*(π*C.classes.R^2) =
        π*(C.classes.R^2+2*c*v*C.classes.R) := by field_simp
    rw [he',← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg h.pos.le pi_pos.le)
    linarith only [mul_le_mul_of_nonneg_right hc hR.le]

theorem apply_charge (M : Model C P d) (h : Allowed C d G T μ g k)
    (hc : c*v ≤ d.c*C.classes.r)
    (f : P.Face) (z : Period) (hm : ¬Repairs.middleFace C f)
    (fee : Fin 3 → ℝ) (hf : ∀ i, fee i ≤ μ*(M.face f).edge i (i+1)) :
    angles C G μ g k v c f z + (∑ i, T.charge (f,i) z) + ∑ i, fee i ≤ 2*μ*P.faceArea f := by
  rw [show 2*μ*P.faceArea f = μ*(M.face f).D from by change _ = μ*(2*P.faceArea f);ring]
  apply (M.face f).charge (mt (M.middle f).mpr hm) h.pos
    (fun i => bill C G μ g k v c (f.corner i) z) (fun i => T.charge (f,i) z) fee
    (fun i => M.price h hc f i z) hf
  intro j hj
  obtain ⟨ha,hb,hs,ht⟩ := h.pair (SupportedPacking.shift z (f.corner j))
    (SupportedPacking.shift z (f.corner (j+1))) hj
  change kind C (f.corner j) = .mid at ha
  change kind C (f.corner (j+1)) = .mid at hb
  refine ⟨ha,hb,hs,?_⟩
  rw [bill_mid ha,bill_mid hb]
  exact ht

theorem plain (M : Model C P d) (h : Allowed C d G T μ g k)
    (hc : c*v ≤ d.c*C.classes.r) (f : P.Face) (z : Period) (hm : ¬Repairs.middleFace C f) :
    angles C G μ g k v c f z + (∑ i, T.charge (f,i) z) ≤ 2*μ*P.faceArea f := by
  suffices ∀ i, 0 ≤ μ*(M.face f).edge i (i+1) by
    simpa using M.apply_charge h hc f z hm (fun _ => 0) this
  intro i
  apply mul_nonneg h.pos.le
  unfold Layout.edge
  split
  · exact mul_nonneg (mul_nonneg (by norm_num) M.valid.main.2.2.2.2.2.2.2.2.2.2.1) (le_max_left _ _)
  exact le_rfl

theorem with_edges (M : Model C P d) (h : Allowed C d G T μ g k)
    (hc : c*v ≤ d.c*C.classes.r)
    {u α : ℝ} (hu : u*v ≤ d.u*C.classes.r) (hD : 0 ≤ C.classes.R+u*v)
    (hcost : α*((C.classes.R+u*v)^2/C.classes.R^2/√3) ≤ d.cost)
    (f : P.Face) (z : Period) (hm : ¬Repairs.middleFace C f) :
    let D := C.classes.R+u*v
    angles C G μ g k v c f z + (∑ i, T.charge (f,i) z) +
      2*μ*∑ i, shortCharge P C.classes.R D (D^2/C.classes.R^2/√3) α (f,i) ≤
      2*μ*P.faceArea f := by
  dsimp only
  rw [Finset.mul_sum]
  apply M.apply_charge h hc f z hm
  intro i
  rw [shortCharge,Layout.edge]
  simp only [M.is_large,SupportedPacking.Incidence.first,SupportedPacking.Incidence.second]
  simp only [show ∀ j, (M.face f).tag j = kind C (f.corner j) from fun j => rfl]
  by_cases hl : kind C (f.corner i) = .large ∧ kind C (f.corner (i+1)) = .large
  · rw [ite_eq_left hl,ite_eq_left hl,Fee.extra]
    rw [show 2*μ = μ*2 by ring,mul_assoc μ,← mul_assoc 2]
    apply mul_le_mul_of_nonneg_left _ h.pos.le
    apply mul_le_mul (mul_le_mul_of_nonneg_left hcost (by norm_num)) _ (le_max_left _ _)
      (mul_nonneg (by norm_num) M.valid.main.2.2.2.2.2.2.2.2.2.2.1)
    apply max_le_max le_rfl
    exact sub_le_sub (pow_le_pow_left₀ hD (add_le_add_right hu _) 2) le_rfl
  rw [ite_eq_right hl,ite_eq_right hl,mul_zero,mul_zero]

end Model
end
end GlobalOptimality.Mixed
