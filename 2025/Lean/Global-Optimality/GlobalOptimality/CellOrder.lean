import GlobalOptimality.CellTransfers

/-! # Sorting the three corners of a translated face -/
namespace GlobalOptimality.Cells
open Mixed Real FinalDensity SupportedPacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {d : Fee} {w : Line}

def Run.cluster (E : Run C P d w) (f : P.Face) (z : FinalDensity.Period) (i : Fin 3) :=
  E.sites (P.vertexAt (f,z) i)

structure Cut (E : Run C P d w) (f : P.Face) (z : FinalDensity.Period) where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  middle : ∀ l, kind C (f.corner l) = .mid
  a : (E.cluster f z j).card ≤ (E.cluster f z i).card
  b : (E.cluster f z k).card ≤ (E.cluster f z j).card

theorem Run.cut (E : Run C P d w) {f : P.Face} (z : FinalDensity.Period) (h : Repairs.middleFace C f) :
    Nonempty (Cut E f z) := by
  obtain ⟨k,j,i,h₁,h₂,h₃,h₄,h₅⟩ := Mixed.order fun l => (E.cluster f z l).card
  exact ⟨⟨i,j,k,h₃.symm,h₂.symm,h₁.symm,fun l => mid_iff.mpr (h l),h₅,h₄⟩⟩

namespace Cut
variable {E : Run C P d w} {f : P.Face} {z : FinalDensity.Period} (H : Cut E f z)

def p := decide (H.i+1 = H.j)
def plot : Plot := ⟨H.p,xy (P.positionAt (f,z) H.i),xy (P.positionAt (f,z) H.j),
  xy (P.positionAt (f,z) H.k),E.cluster f z H.i,E.cluster f z H.j,E.cluster f z H.k⟩
def counts : Counts := ⟨_,_,_,H.a,H.b⟩

include H in
theorem mid (i : Fin 3) : kind C (P.vertexAt (f,z) i) = .mid := H.middle i

def survey : Survey w.j H.plot H.counts :=
  ⟨_,_,_,E.survey_at _ (H.mid H.i),E.survey_at _ (H.mid H.j),E.survey_at _ (H.mid H.k),
    mesh_valid E.validLine.cap,E.count_le _ (H.mid H.i)⟩

theorem orientations :
    (H.p = true ∧ H.i+1 = H.j ∧ H.i+2 = H.k ∧ H.j+1 = H.k ∧ H.k+1 = H.i) ∨
    (H.p = false ∧ H.i+1 = H.k ∧ H.i+2 = H.j ∧ H.j+1 = H.i ∧ H.k+1 = H.j) := by
  have := H.ij
  have := H.ik
  have := H.jk
  simp only [p,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

private theorem signed_area (x y z : ℂ) : Peak.area (xy x) (xy y) (xy z) = turn x y z := by
  simp only [Peak.area,xy,turn,SupportedPacking.det,Complex.sub_re,Complex.sub_im]; ring

theorem area : sign H.plot.p * Peak.area H.plot.A H.plot.B H.plot.C = 2*P.faceArea f := by
  have h (i : Fin 3) :
      turn (P.position (f.corner i)) (P.position (f.corner (i+1)))
        (P.position (f.corner (i+2))) = 2*P.faceArea f := by
    unfold faceArea
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    fin_cases i
    · rfl
    · exact (turn_cyclic ..).symm
    · exact turn_cyclic .. 
  simp only [plot,positionAt,vertexAt,signed_area,position_shift,turn_translate]
  rcases H.orientations with ⟨hp,ha,hb,_⟩|⟨hp,ha,hb,_⟩
  · simpa only [hp,sign,ite_true,one_mul,ha,hb] using h H.i
  simp only [hp,sign,Bool.false_eq_true,ite_false,neg_one_mul]
  rw [turn_swap,neg_neg]
  simpa only [ha,hb] using h H.i

private theorem grid_turn (x y : ℂ) (z : Site) :
    Cells.det (xy x) (xy y) z = turn x y (grid z.1 z.2) := by
  simp only [Cells.det,xy,turn,SupportedPacking.det,Complex.sub_re,Complex.sub_im,grid,Achievability.point]
  ring

private theorem rev (x y u : ℂ) : -(turn x y u) = turn y x u := by
  simp only [turn,SupportedPacking.det,Complex.sub_re,Complex.sub_im];ring

theorem inside (y : Site) : H.plot.inside y ↔ grid y.1 y.2 ∈ P.region (f,z) := by
  rw [P.region_cycle _ H.i]
  simp only [Plot.inside,plot,Inside,grid_turn,SupportedPacking.inner,Set.mem_ofPred_eq]
  rcases H.orientations with ⟨hp,ha,hb,_⟩|⟨hp,ha,hb,_⟩
  · simp [hp,sign,ha,hb]
  simp only [hp,sign,Bool.false_eq_true,ite_false,neg_one_mul,rev,ha,hb]
  tauto

theorem granted (y : Site) : H.plot.granted y ↔ ∃ l, y ∈ E.cluster f z l := by
  simp only [Plot.granted,plot]
  constructor
  · rintro (h|h|h)
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
    exact ⟨_,h⟩
  rintro ⟨l,hl⟩
  have := H.ij
  have := H.ik
  have := H.jk
  rcases (show l = H.i ∨ l = H.j ∨ l = H.k by omega) with rfl|rfl|rfl <;> tauto

end Cut
end
end GlobalOptimality.Cells
