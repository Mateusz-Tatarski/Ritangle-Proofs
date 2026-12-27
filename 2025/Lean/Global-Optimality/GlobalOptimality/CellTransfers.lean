import GlobalOptimality.CellRoot
import GlobalOptimality.MixedCharges

/-! # Mesh grants and directed charges on the supported packing -/
namespace GlobalOptimality.Cells
open Mixed Real FinalDensity SupportedPacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

def Job.unit (j : Job) : ℝ := j.g/3000000
def Job.fixed (j : Job) : ℝ := j.k/3000000
def Job.mult (j : Job) : ℝ := j.p/3000000

def xy (z : ℂ) : Pt := (z.re,z.im)

theorem xy_dist (u v : ℂ) : sqdist (xy u) (xy v) = dist u v ^ 2 := by
  rw [dist_sq_coordinates];rfl

theorem xy_grid (z : Site) : xy (grid z.1 z.2) = point z := rfl

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {d : Fee} {w : Line}

structure Run (C : Candidate A) {X : Finset ℂ} (P : SupportedPacking A (C.relevant ⊕ X))
    (d : Fee) (w : Line) : Prop extends Model C P d where
  validLine : w.Good C.classes.r

namespace Run
variable (E : Run C P d w)

def grants (E : Run C P d w) : Grants A C.classes.r := E.validLine.mesh.grants A

def loc (_E : Run C P d w) (a : Address (C.relevant ⊕ X)) : Lattice :=
  w.j.mesh.cell (P.position a)

def sites (E : Run C P d w) (a : Address (C.relevant ⊕ X)) : Finset Site :=
  grantedAt (C.original X) C.classes.r E.grants a 0

theorem survey_at (a : Address (C.relevant ⊕ X)) (ha : kind C a = .mid) :
    Sample w.j.mesh (xy (P.position a)) (E.sites a) (E.loc a) (E.sites a).card := by
  refine ⟨MeshWords.Raster.at_cell _ (P.position a),?_,rfl⟩
  obtain ⟨i,ho,hi⟩ := mid_iff.mp ha
  have he : (⟨i,a.2.1,a.2.2⟩ : DiscAddress A).size = C.classes.r := hi
  have hx : (⟨i,a.2.1,a.2.2⟩ : DiscAddress A).position = P.position a :=
    (A.orbitPosition_address i a.2).symm.trans (E.position a ho).symm
  intro z
  simp only [sites,grantedAt,ho,Option.elim_some,zero_add,grants,MeshWords.Raster.Fits.grants,
    he,ite_true,hx]
  exact MeshWords.Raster.mem_sites E.validLine.mesh

theorem count_le (a : Address (C.relevant ⊕ X)) (ha : kind C a = .mid) :
    (E.sites a).card ≤ w.j.N :=
  mesh_capacity E.validLine.cap _ (fun z h => ((E.survey_at a ha).foot z).mp h)

def value (E : Run C P d w) (a b : Address (C.relevant ⊕ X)) : ℝ :=
  if kind C a = .mid ∧ kind C b = .mid then
    w.j.T.edge (E.loc b-E.loc a) (E.sites a).card (E.sites b).card / 3000000 else 0

def transfers (E : Run C P d w) : Repairs.Transfers (C.relevant ⊕ X) where
  value := E.value
  antisymm := by
    intro a b
    unfold value
    simp only [and_comm]
    split
    · rw [show E.loc a-E.loc b = -(E.loc b-E.loc a) by abel,w.j.T.edge_neg,
        w.j.T.edge_rev _ (E.sites a).card (E.sites b).card,neg_div,neg_neg]
    exact (neg_zero).symm
  bound := by
    intro a b
    unfold value
    split
    · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3000000),div_le_iff₀ (by norm_num)]
      exact (w.j.T.edge_bound E.validLine.tariff _ _ _).trans (by norm_num)
    norm_num

theorem transfer_eq {a b : Address (C.relevant ⊕ X)} (ha : kind C a = .mid) (hb : kind C b = .mid) :
    E.transfers.value a b =
      w.j.T.edge (E.loc b-E.loc a) (E.sites a).card (E.sites b).card / 3000000 := by
  simp [transfers,value,ha,hb]

end Run
end
end GlobalOptimality.Cells
