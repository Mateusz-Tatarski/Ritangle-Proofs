import GlobalOptimality.CellChart

/-! # Carrying the ordered survey into local lattice coordinates -/
namespace GlobalOptimality.Cells
open MeshWords Finset
noncomputable section
set_option maxHeartbeats 650000

namespace Chart

variable {r : Raster} (Q : Chart r)

def grant (S : Finset Lattice) := S.image Q.site

theorem mem {S : Finset Lattice} {z : Lattice} : Q.site z ∈ Q.grant S ↔ z ∈ S := by
  simp [grant]

theorem card (S : Finset Lattice) : (Q.grant S).card = S.card :=
  card_image_of_injective _ Q.site.injective

theorem inter (S T : Finset Lattice) : (Q.grant S ∩ Q.grant T).card = (S ∩ T).card := by
  rw [← Q.card (S ∩ T)]
  congr 1
  ext z
  obtain ⟨u,rfl⟩ := Q.site.surjective z
  rw [mem_inter,Q.mem,Q.mem,Q.mem,mem_inter]

def plot (t : Plot) : Plot :=
  ⟨Q.sense t.p,Q.move t.A,Q.move t.B,Q.move t.C,Q.grant t.a,Q.grant t.b,Q.grant t.c⟩

theorem overlap_eq (t : Plot) : (Q.plot t).sharedCount = t.sharedCount := by
  simp only [Plot.sharedCount,plot,overlap,Q.inter]

theorem inside (t : Plot) (z : Lattice) : (Q.plot t).inside (Q.site z) ↔ t.inside z := by
  have ha (p : Bool) (A B : Pt) :
      sign (Q.sense p)*det (Q.move A) (Q.move B) (Q.site z) = sign p*det A B z := by
    have h := Q.orient p (point z) A B
    rw [Q.map_site] at h
    simp only [Peak.area,point] at h
    unfold det
    linarith only [h]
  simp only [Plot.inside,Inside,plot,ha]

theorem granted (t : Plot) (z : Lattice) : (Q.plot t).granted (Q.site z) ↔ t.granted z := by
  simp only [Plot.granted,plot,Q.mem]

theorem missed (t : Plot) (z : Lattice) : (Q.plot t).missed (Q.site z) ↔ t.missed z := by
  rw [Plot.missed,Q.inside,Q.granted,Plot.missed]

theorem sample {A : Pt} {S : Finset Lattice} {n : ℕ} {u : Lattice} (h : Sample r A S u n) :
    Sample r (Q.move A) (Q.grant S) (Q.cell u) n where
  pos := Q.place h.pos
  foot z := by
    obtain ⟨z,rfl⟩ := Q.site.surjective z
    rw [Q.mem,Q.cover,h.foot]
  size := (Q.card _).trans h.size

theorem point_dist (A : Pt) (z : Lattice) :
    sqdist (Q.move A) (point (Q.site z)) = sqdist A (point z) := by
  rw [← Q.map_site,Q.distance]

end Chart

namespace Survey
variable {j : Job} {t : Plot} {n : Counts} (s : Survey j t n) (Q : Chart j.mesh)

def change : Survey j (Q.plot t) n where
  u := Q.cell s.u
  v := Q.cell s.v
  w := Q.cell s.w
  a := Q.sample s.a
  b := Q.sample s.b
  c := Q.sample s.c
  valid := s.valid
  high := s.high

theorem invariant (a b c : ℝ) :
    invoice j n (s.change Q).direction a b c = invoice j n s.direction a b c := by
  simp only [invoice,direction,change,Chart.plot,← Q.reverse,Q.edge]

theorem normalize (start : ℕ) :
    ∃ Q : Chart j.mesh, Chart.Normal j.mesh.m start (s.change Q).u (s.change Q).v :=
  Chart.normal s.valid _ _ _

end Survey
end
end GlobalOptimality.Cells
