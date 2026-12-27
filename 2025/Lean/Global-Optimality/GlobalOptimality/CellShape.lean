import GlobalOptimality.CellBalance
import GlobalOptimality.ExcessTriangle

/-! # Geometric hypotheses for subdivision and for the large-area test -/
namespace GlobalOptimality.Cells
open Mixed Real FinalDensity SupportedPacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {d : Fee} {w : Line}

theorem dist_at {ι : Type} {P : SupportedPacking A ι} (f : P.Face) (z : FinalDensity.Period)
    (i j : Fin 3) : sqdist (xy (P.positionAt (f,z) i)) (xy (P.positionAt (f,z) j)) =
      dist (P.position (f.corner i)) (P.position (f.corner j)) ^ 2 := by
  simp only [xy_dist,positionAt,vertexAt,P.position_shift,dist_add_left]

namespace Cut
variable {E : Run C P d w} {f : P.Face} {z : FinalDensity.Period} (H : Cut E f z)

include H

theorem separation {i j : Fin 3} (hij : i ≠ j) :
    2*C.classes.r ≤ dist ((E.face f).x i) ((E.face f).x j) :=
  (E.face f).middle hij (H.middle i) (H.middle j)

theorem circum (h : d.scale = .weighted) : (E.face f).T.circumradius ≤ 1.77*C.classes.r := by
  have ht (i : Fin 3) : (E.face f).tag i = .mid := H.middle i
  apply ((E.face f).minor (by simp [ht])).1.trans
  rw [h]
  norm_num [Scale.base]
  linarith

theorem minimum (h : d.scale = .weighted) (i : Fin 3) : Interior.α ≤ H.angle i := by
  rw [angle,(E.face f).ang]
  exact Interior.angle_lower_bound (E.face f).T C.classes.hs' (H.circum h) (by omega)
    (by omega) (by omega) (H.separation (by omega))

theorem unsigned : 2*P.faceArea f = |Peak.area H.plot.A H.plot.B H.plot.C| := by
  have hp := P.faceArea_pos f
  have h := congrArg abs H.area
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*P.faceArea f)] at h
  simpa [sign,apply_ite] using h.symm

def triangle (h : d.scale = .weighted) : Peak.TriangleData H.plot (2*C.classes.r) (2*P.faceArea f)
    (H.angle H.i) (H.angle H.j) (H.angle H.k) where
  x := dist ((E.face f).x H.i) ((E.face f).x H.j)
  y := dist ((E.face f).x H.i) ((E.face f).x H.k)
  z := dist ((E.face f).x H.j) ((E.face f).x H.k)
  ab := (dist_at f z _ _).symm
  ac := (dist_at f z _ _).symm
  bc := (dist_at f z _ _).symm
  u := H.separation H.ij
  v := H.separation H.ik
  w := H.separation H.jk
  da := (E.face f).twice H.ij H.ik H.jk
  db := by
    rw [dist_comm _ ((E.face f).x H.j)]
    exact (E.face f).twice H.ij.symm H.jk H.ik
  dc := by
    rw [dist_comm _ ((E.face f).x H.k),dist_comm ((E.face f).x H.j)]
    exact (E.face f).twice H.ik.symm H.jk.symm H.ij
  ha := H.minimum h _
  hb := H.minimum h _
  hc := H.minimum h _
  hs := (E.face f).angles H.ij H.ik H.jk
  area := H.unsigned

def seen := View w.j H.plot (2*P.faceArea f) (H.angle H.i) (H.angle H.j) (H.angle H.k)

theorem view (h : d.scale = .weighted)
    (hu : w.j.factor*(2*P.faceArea f) < 0.931*(w.j.L:ℝ)) : H.seen := by
  refine ⟨H.area,?_⟩
  let L := (w.j.L:ℝ)/w.j.factor
  have hp : (0:ℝ) < w.j.factor := by exact_mod_cast E.validLine.factor
  have hL : 0 < L := div_pos (by exact_mod_cast E.validLine.pos) hp
  have he : w.j.factor*L = (w.j.L:ℝ) := mul_div_cancel₀ _ hp.ne'
  have hq : L ≤ (2*C.classes.r)^2 := by
    apply le_of_mul_le_mul_left _ hp
    rw [he]
    exact E.validLine.scale
  have hl : √3/2*L ≤ (E.face f).D := by
    apply le_trans _ ((E.face f).all_middle H.middle)
    linarith only [mul_le_mul_of_nonneg_left hq (sqrt_nonneg 3)]
  have hd : (E.face f).D < 0.931*L := by
    apply lt_of_mul_lt_mul_left _ hp.le
    change w.j.factor*(2*P.faceArea f) < _
    linarith only [hu,he]
  have hs (i j : Fin 3) (hij : i ≠ j) : L ≤ dist ((E.face f).x i) ((E.face f).x j)^2 :=
    hq.trans (pow_le_pow_left₀ (by have := C.classes.hs';positivity) (H.separation hij) _)
  have ht := (Interior.Local.near (E.face f).toGeometry hL hs (H.minimum h) hd hl H.ij H.ik H.jk).scale hp
  simp only [mul_sub,he] at ht
  simp only [plot,diff,dist_at]
  exact ht

theorem far (h : d.scale = .weighted)
    (hu : 0.931*(w.j.L:ℝ) ≤ w.j.factor*(2*P.faceArea f)) :
    H.total ≤ w.j.p*(2*P.faceArea f)+w.j.g*H.plot.sharedCount :=
  E.validLine.guide H.survey (H.triangle h) (by have := C.classes.hs'; positivity) E.validLine.scale
    E.validLine.factor hu

end Cut
end
end GlobalOptimality.Cells
