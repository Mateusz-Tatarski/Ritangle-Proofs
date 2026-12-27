import GlobalOptimality.CellBarycentric
import GlobalOptimality.CellShape

/-! # The short triangle of original centres, at the actual translate -/
namespace GlobalOptimality.Cells
open Mixed Real FinalDensity SupportedPacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {d : Fee} {w : Line}

theorem sizes (C : Candidate A) (a : DiscAddress A) :
    a.size = C.classes.s ∨ C.classes.r ≤ a.size := by
  rcases C.classes.all a.index with hs|hr|hR
  · exact .inl hs
  · exact .inr (ge_of_eq hr)
  exact .inr (C.classes.hrR.le.trans_eq hR.symm)

namespace Cut
variable {E : Run C P d w} {f : P.Face} {z : FinalDensity.Period} (H : Cut E f z)
include H

theorem disc (l : Fin 3) : ∃ a : DiscAddress A, a.size = C.classes.r ∧
    a.position = P.positionAt (f,z) l ∧ E.grants.sites a = E.cluster f z l := by
  let b := P.vertexAt (f,z) l
  obtain ⟨i,ho,hi⟩ := mid_iff.mp (H.mid l)
  refine ⟨⟨i,b.2.1,b.2.2⟩,hi,(A.orbitPosition_address i b.2).symm.trans (E.position b ho).symm,?_⟩
  simp only [Run.cluster,Run.sites,grantedAt,ho,Option.elim_some,zero_add,b]

def v (l : Fin 3) := (H.disc l).choose
theorem radius (l : Fin 3) : (H.v l).size = C.classes.r := (H.disc l).choose_spec.1
theorem position (l : Fin 3) : (H.v l).position = P.positionAt (f,z) l := (H.disc l).choose_spec.2.1
theorem grants (l : Fin 3) : E.grants.sites (H.v l) = E.cluster f z l := (H.disc l).choose_spec.2.2

theorem distinct {y : Site} (hy : H.plot.missed y) (l : Fin 3) :
    A.siteOwner y ≠ H.v l := by
  intro he
  apply hy.2
  rw [H.granted]
  refine ⟨l,?_⟩
  rw [← H.grants]
  apply E.grants.covers _ (H.radius l)
  rw [mem_discSiteFinset]
  simpa only [he,H.radius] using A.siteOwner_covers y

theorem owner_sep {y : Site} (hy : H.plot.missed y) (l : Fin 3) :
    C.classes.r + (A.siteOwner y).size ≤ dist (A.siteOwner y).position (P.positionAt (f,z) l) := by
  rw [← H.position,← H.radius l,add_comm]
  exact DiscAddress.separation (H.distinct hy l)

theorem circle (l : Fin 3) :
    dist (A.periodTranslation z+(E.face f).o) (P.positionAt (f,z) l) =
      d.scale.base*C.classes.r+(E.face f).s := by
  rw [positionAt,vertexAt,P.position_shift,dist_add_left]
  have he : (E.face f).tag l = .mid := H.middle l
  exact (E.face f).small (by simp [he])

def Short (_H : Cut E f z) (s : ℝ) := ∀ a b, a ≠ b →
    dist (P.positionAt (f,z) a) (P.positionAt (f,z) b)^2 < 4*C.classes.r^2 + 8*C.classes.r*s

def face {s : ℝ} (hs : 0 < s) (he : H.Short s) : ShortFace where
  vertices := P.bary (f,z)
  r := C.classes.r
  s := s
  r_pos := C.classes.hs'
  s_pos := hs
  circumcentre := A.periodTranslation z+(E.face f).o
  circumradius := d.scale.base*C.classes.r+(E.face f).s
  on_circle := H.circle
  short_side := he
  short_radius := by linarith only [(E.face f).upper,(E.face f).base_lt]

theorem face_region {s : ℝ} (hs : 0 < s) (he : H.Short s) :
    (H.face hs he).interior = P.region (f,z) :=
  Set.ext (fun x => (P.bary_inside (f,z) x).symm)

def realized (he : H.Short C.classes.s) : (H.face C.classes.hs he).Realization A where
  v := H.v
  pos := H.position
  radius := H.radius
  least a := (sizes C a).elim (fun h => h.ge) (fun h => C.classes.hsr.le.trans h)
  sizes := sizes C

theorem short_of_three {s : ℝ}
    (ha : sqdist H.plot.A H.plot.B < 4*C.classes.r^2 + 8*C.classes.r*s)
    (hb : sqdist H.plot.A H.plot.C < 4*C.classes.r^2 + 8*C.classes.r*s)
    (hc : sqdist H.plot.B H.plot.C < 4*C.classes.r^2 + 8*C.classes.r*s) : H.Short s := by
  simp only [plot,xy_dist] at ha hb hc
  intro a b h
  have ht (l : Fin 3) : l = H.i ∨ l = H.j ∨ l = H.k := by
    have := H.ij
    have := H.ik
    have := H.jk
    omega
  rcases ht a with rfl|rfl|rfl <;> rcases ht b with rfl|rfl|rfl <;>
    first | contradiction | assumption | (rwa [dist_comm])

theorem self_short (h : H.seen) : H.Short C.classes.r := by
  have hh := h.near
  have ht := hh.short
  have hx := hh.x₀
  have hy := hh.y₀
  have hz := hh.z₀
  unfold diff at ht hx hy hz
  have hp : (0:ℝ) < w.j.factor := by exact_mod_cast E.validLine.factor
  apply H.short_of_three <;> apply lt_of_mul_lt_mul_left _ hp.le <;>
    linarith only [ht,hx,hy,hz,E.validLine.scale,mul_pos hp (sq_pos_of_pos C.classes.hs')]

theorem owner (h : H.seen) {y : Site} (hy : H.plot.missed y) :
    (A.siteOwner y).size = C.classes.s := by
  rcases sizes C (A.siteOwner y) with he|he
  · exact he
  let F := H.face C.classes.hs' (H.self_short h)
  have hi : grid y.1 y.2 ∈ F.interior := (H.face_region _ _).symm ▸ (H.inside y).mp hy.1
  have hb : F.r+(A.siteOwner y).size ≤ F.circumradius :=
    F.radius_bound he (H.owner_sep hy) hi (A.siteOwner_covers y)
  change F.r ≤ (A.siteOwner y).size at he
  linarith only [he,hb,F.short_radius]

end Cut
end
end GlobalOptimality.Cells
