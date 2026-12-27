import GlobalOptimality.TriangleRegions
import GlobalOptimality.FaceAggregation
import Mathlib.Geometry.Euclidean.Triangle

/-! # Incidence data for a periodic supported triangulation

The faces of the support fan give the disjoint pieces and their exact
areas. Their corners carry full turns and the edge involution has the
translations required by the periodic charging argument.
-/

namespace GlobalOptimality.SupportedPacking
open Set MeasureTheory
open scoped ENNReal EuclideanGeometry
noncomputable section

variable {A : Arrangement} {ι : Type} (P : SupportedPacking A ι)

def faceArea (f : P.Face) : ℝ :=
  turn (P.position (f.corner 0)) (P.position (f.corner 1)) (P.position (f.corner 2)) / 2

theorem faceArea_pos (f : P.Face) : 0 < P.faceArea f :=
  half_pos (f.positive 0)

theorem faceArea_at (f : P.Face) (i : Fin 3) :
    2 * P.faceArea f =
      dist (P.position (f.corner (i+2))) (P.position (f.corner i)) *
      dist (P.position (f.corner (i+1))) (P.position (f.corner i)) *
      Real.sin (P.cornerAngle (f,i)) := by
  let j : P.Incidence := (f,i)
  have h : 2 * P.faceArea f = det (P.edgeVec j) (P.nextVec j) := by
    unfold faceArea edgeVec nextVec
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    fin_cases i
    · rfl
    · exact turn_cyclic _ _ _
    · exact (turn_cyclic _ _ _).trans (turn_cyclic _ _ _)
  rw [h,P.corner_angle_arg,Complex.sin_arg,dist_eq_norm,dist_eq_norm]
  change det (P.edgeVec j) (P.nextVec j) =
    ‖P.nextVec j‖ * ‖P.edgeVec j‖ * ((P.nextVec j / P.edgeVec j).im / ‖P.nextVec j / P.edgeVec j‖)
  rw [Complex.div_im,← sub_div,Complex.normSq_eq_norm_sq,norm_div]
  have hx := norm_ne_zero_iff.mpr (P.edge_ne_zero j)
  have hy := norm_ne_zero_iff.mpr (P.next_ne_zero j)
  field_simp
  unfold det
  ring

def facePoints (f : P.Face) (i : Fin 3) : ℂ := P.position (f.corner i)

theorem faceIndependent (f : P.Face) : AffineIndependent ℝ (P.facePoints f) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum i
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (P.facePoints f 0),
    Finset.weightedVSubOfPoint_apply,Fin.sum_univ_three] at hsum
  rw [Fin.sum_univ_three] at hw
  have h₁ : w 1 • (P.edgeVec (f,0)) + w 2 • (P.nextVec (f,0)) = 0 := by
    rw [vsub_self,smul_zero,zero_add] at hsum
    exact hsum
  have h₂ := congrArg (fun a => det a (P.nextVec (f,0))) h₁
  have h₃ := congrArg (fun a => det (P.edgeVec (f,0)) a) h₁
  have h₄ : 0 < det (P.edgeVec (f,0)) (P.nextVec (f,0)) := f.positive 0
  have h₅ : w 1 * det (P.edgeVec (f,0)) (P.nextVec (f,0)) = 0 := by
    simp only [det,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,
      Complex.zero_re,Complex.zero_im,zero_mul,sub_self] at h₂ ⊢
    linear_combination h₂
  have h₆ : w 2 * det (P.edgeVec (f,0)) (P.nextVec (f,0)) = 0 := by
    simp only [det,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,
      Complex.zero_re,Complex.zero_im,mul_zero,sub_self] at h₃ ⊢
    linear_combination h₃
  have h₇ := (mul_eq_zero.mp h₅).resolve_right h₄.ne'
  have h₈ := (mul_eq_zero.mp h₆).resolve_right h₄.ne'
  fin_cases i
  · exact (by change w 0 = 0; linarith)
  · exact h₇
  · exact h₈

def faceTriangle (f : P.Face) : Affine.Triangle ℝ ℂ :=
  ⟨P.facePoints f,P.faceIndependent f⟩

variable [Fintype ι]

def pieces : FinalDensity.Pieces A P.Face where
  region := fun f => inner (P.facePoints f 0) (P.facePoints f 1) (P.facePoints f 2)
  measurable := fun _ => (inner_open _ _ _).measurableSet
  disjoint := by
    intro i j g k h
    rw [← inner_shift,← inner_shift]
    have hne : (i,g) ≠ (j,k) := fun he => h.elim (fun h => h (congrArg Prod.fst he))
      (fun h => h (congrArg Prod.snd he))
    have hd := P.region_disjoint hne
    simp only [region,positionAt,vertexAt,position_shift] at hd
    exact hd.aedisjoint

theorem faceArea_volume (f : P.Face) :
    volume (P.pieces.region f) = ENNReal.ofReal (P.faceArea f) :=
  inner_volume (f.positive 0)

/-- Empty pieces supply the corner of an omitted orbit. They have no
edges with a nonzero payment and no loss allocations. -/
abbrev FaceIndex := P.Face ⊕ Fin A.orbitCount

abbrev CornerIndex := P.FaceIndex × Fin 3

def allPieces : FinalDensity.Pieces A P.FaceIndex where
  region := Sum.elim P.pieces.region (fun _ => ∅)
  measurable := by
    rintro (i|i)
    · exact P.pieces.measurable i
    · exact MeasurableSet.empty
  disjoint := by
    rintro (i|i) (j|j) g k h
    · exact P.pieces.disjoint _ _ _ _ (h.imp (fun hn he => hn (congrArg Sum.inl he)) id)
    · simp [AEDisjoint]
    · simp [AEDisjoint]
    · simp [AEDisjoint]

def allArea : P.FaceIndex → ℝ := Sum.elim P.faceArea (fun _ => 0)

omit [Fintype ι] in
theorem allArea_nonneg (f : P.FaceIndex) : 0 ≤ P.allArea f := by
  cases f
  · exact (P.faceArea_pos _).le
  · exact le_rfl

theorem allArea_volume (f : P.FaceIndex) :
    volume (P.allPieces.region f) = ENNReal.ofReal (P.allArea f) := by
  cases f
  · exact P.faceArea_volume _
  · simp [allPieces,allArea]

def realCorner (j : P.Incidence) : P.CornerIndex := (.inl j.1,j.2)

def allPair : P.CornerIndex → P.CornerIndex
  | (.inl f,i) => P.realCorner (P.pairing (f,i))
  | (.inr k,i) => (.inr k,i)

theorem allPair_involutive : Function.Involutive P.allPair := by
  rintro ⟨f,i⟩
  cases f with
  | inl f =>
    change P.realCorner (P.pair (P.pair (f,i))) = _
    rw [P.pair_involutive]
    rfl
  | inr _ => rfl

def allPairing : P.CornerIndex ≃ P.CornerIndex :=
  ⟨P.allPair,P.allPair,P.allPair_involutive,P.allPair_involutive⟩

def allShift : P.CornerIndex → Period
  | (.inl f,i) => (f.corner i).2
  | (.inr _,_) => 0

def allEdgeShift : P.CornerIndex → Period
  | (.inl f,i) => P.edgeShift (f,i)
  | (.inr _,_) => 0

def allVertex (original : ι → Option (Fin A.orbitCount)) : P.CornerIndex → Option (Fin A.orbitCount)
  | (.inl f,i) => original (f.corner i).1
  | (.inr k,i) => if i = 0 then some k else none

def allAngle (original : ι → Option (Fin A.orbitCount)) : P.CornerIndex → ℝ := by
  classical
  exact fun j => match j with
    | (.inl f,i) => P.cornerAngle (f,i)
    | (.inr k,i) => if i = 0 ∧ ¬∃ a, original a = some k then 2*Real.pi else 0

theorem all_turn (original : ι → Option (Fin A.orbitCount))
    (hinj : ∀ a d i, original a = some i → original d = some i → a = d)
    (i : Fin A.orbitCount) :
    (∑ j : P.CornerIndex, if P.allVertex original j = some i then P.allAngle original j else 0) =
      2 * Real.pi := by
  classical
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  have hd : (∑ k : Fin A.orbitCount, ∑ t : Fin 3,
      if P.allVertex original (.inr k,t) = some i then P.allAngle original (.inr k,t) else 0) =
      if ∃ a, original a = some i then 0 else 2*Real.pi := by
    rw [Finset.sum_eq_single i]
    · by_cases h : ∃ a, original a = some i
      · simp [allVertex,allAngle,h]
      · simp [allVertex,allAngle,h]
    · intro k _ hk
      simp [allVertex,hk]
    · simp
  rw [hd]
  by_cases h : ∃ a, original a = some i
  · obtain ⟨a,ha⟩ := h
    have he (x : ι) : original x = some i ↔ x = a :=
      ⟨fun hx => hinj x a i hx ha,fun hx => hx.symm ▸ ha⟩
    rw [ite_eq_left ⟨a,ha⟩,add_zero,← P.turn_sum a,Fintype.sum_prod_type]
    simp [allVertex,allAngle,he,Incidence.first]
    rfl
  · rw [ite_eq_right h]
    have he (x : ι) : original x ≠ some i := fun hx => h ⟨x,hx⟩
    simp [allVertex,he]

def extendEdge {β : Type*} [Zero β] (f : P.Incidence → β) : P.CornerIndex → β
  | (.inl i,j) => f (i,j)
  | (.inr _,_) => 0

def extendFace {β : Type*} [Zero β] (f : P.Face → β) : P.FaceIndex → β :=
  Sum.elim f (fun _ => 0)

/-- Geometry supplies all fields of the incidence table except the
actual payments, their boundedness and antisymmetry. -/
def incidences (original : ι → Option (Fin A.orbitCount))
    (hinj : ∀ a d i, original a = some i → original d = some i → a = d)
    (transfer : P.Incidence → Period → ℝ)
    (hbound : ∀ j, ∃ M, ∀ g, |transfer j g| ≤ M)
    (hcancel : ∀ j g, transfer j g = -transfer (P.pairing j) (g + P.edgeShift j))
    (edgeCost : P.Incidence → ℝ) (loss : P.Face → Period → ℝ) :
    FinalDensity.Incidences A P.FaceIndex where
  pieces := P.allPieces
  area := P.allArea
  area_nonneg := P.allArea_nonneg
  area_le := fun f => (P.allArea_volume f).symm.le
  vertex := P.allVertex original
  shift := P.allShift
  angle := P.allAngle original
  turn := P.all_turn original hinj
  pairing := P.allPairing
  edgeShift := P.allEdgeShift
  transfer := P.extendEdge transfer
  transfer_bound := by
    rintro ⟨f,i⟩
    cases f
    · exact hbound _
    · exact ⟨0,fun g => by simp [extendEdge]⟩
  cancel := by
    rintro ⟨f,i⟩ g
    cases f
    · exact hcancel _ g
    · exact (neg_zero).symm
  edgeCost := P.extendEdge edgeCost
  loss := P.extendFace loss

section
variable (original : ι → Option (Fin A.orbitCount))
    (hinj : ∀ a d i, original a = some i → original d = some i → a = d)
    (transfer : P.Incidence → Period → ℝ)
    (hbound : ∀ j, ∃ M, ∀ g, |transfer j g| ≤ M)
    (hcancel : ∀ j g, transfer j g = -transfer (P.pairing j) (g + P.edgeShift j))
    (edgeCost : P.Incidence → ℝ) (loss : P.Face → Period → ℝ)

local notation "I" => P.incidences original hinj transfer hbound hcancel edgeCost loss

theorem real_payment (w : Fin A.orbitCount → Period → ℝ) (f : P.Face) (g : Period) :
    (I).payment w (.inl f) g =
      (∑ i : Fin 3, P.cornerAngle (f,i) / (2*Real.pi) *
        ((original (f.corner i).1).elim 0 (fun j => w j (g+(f.corner i).2)))) +
      (∑ i : Fin 3, transfer (f,i) g) + (∑ i : Fin 3, edgeCost (f,i)) - loss f g := rfl

theorem dummy_payment (w : Fin A.orbitCount → Period → ℝ) (i : Fin A.orbitCount) (g : Period) :
    (I).payment w (.inr i) g =
      if ∃ a, original a = some i then 0 else w i g := by
  classical
  unfold FinalDensity.Incidences.payment FinalDensity.Incidences.corner
  by_cases h : ∃ a, original a = some i
  · simp [incidences,allVertex,allAngle,extendEdge,extendFace,h]
  · simp [incidences,allVertex,allAngle,allShift,extendEdge,extendFace,h,
      Fin.sum_univ_three,Real.pi_ne_zero]

theorem local_bound (w : Fin A.orbitCount → Period → ℝ)
    (hreal : ∀ f : P.Face, ∀ g, (I).payment w (.inl f) g ≤ P.faceArea f)
    (habsent : ∀ i, (¬∃ a, original a = some i) → ∀ g, w i g ≤ 0) :
    ∀ f g, (I).payment w f g ≤ (I).area f := by
  rintro (f|i) g
  · exact hreal f g
  · rw [P.dummy_payment]
    split
    · exact le_rfl
    · next hi => exact habsent i hi g

theorem allEdgeCost_sum : (∑ j, (I).edgeCost j) = ∑ j, edgeCost j := by
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_prod_type edgeCost]
  simp [incidences,extendEdge]

end

end
end GlobalOptimality.SupportedPacking

