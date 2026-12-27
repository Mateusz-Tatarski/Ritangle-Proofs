import GlobalOptimality.CellCircle

/-! # An exterior site must clear each pair of vertices -/
namespace GlobalOptimality.Cells
open Mixed Real FinalDensity SupportedPacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {d : Fee} {w : Line}

def totalSq (a b x : Pt) :=
  (a.1-x.1+(b.1-x.1))^2 + (a.2-x.2+(b.2-x.2))^2

theorem totalSq_eq (a b x : Pt) :
    totalSq a b x = 2*sqdist a x+2*sqdist b x-sqdist a b := by
  unfold totalSq sqdist;ring

theorem Chart.total {r : MeshWords.Raster} (Q : Chart r) (a b x : Pt) :
    totalSq (Q.move a) (Q.move b) (Q.move x) = totalSq a b x := by
  simp only [totalSq_eq,Q.distance]

theorem totalSq_norm (a b x : ℂ) : √(totalSq (xy a) (xy b) (xy x)) = ‖a+b-2*x‖ := by
  rw [← sqrt_sq (norm_nonneg _)]
  congr 1
  simp only [totalSq,xy,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

def Plot.Pair (t : Plot) (r σ : ℝ) : Prop :=
  ∀ y, t.missed y → ∀ a b, t.vertex a → t.vertex b →
    2*r^2+4*r*σ ≤ sqdist a (point y) + sqdist b (point y) + 2*σ*√(totalSq a b (point y))

namespace Cut
variable {E : Run C P d w} {f : P.Face} {z : FinalDensity.Period} (H : Cut E f z)

theorem pair (Q : Chart w.j.mesh) {σ : ℝ} (h₀ : 0 ≤ σ) (hσ : σ ≤ C.classes.s) :
    (Q.plot H.plot).Pair C.classes.r σ := by
  intro y hy a b ha hb
  obtain ⟨u,rfl⟩ := Q.site.surjective y
  rw [Q.missed] at hy
  obtain ⟨i,rfl⟩ := (H.point_iff Q a).mp ha
  obtain ⟨j,rfl⟩ := (H.point_iff Q b).mp hb
  rw [← Q.map_site,Q.distance,Q.distance,Q.total,← xy_grid,xy_dist,xy_dist,totalSq_norm]
  have he : σ ≤ (A.siteOwner u).size :=
    hσ.trans ((sizes C _).elim (fun h => h.ge) (fun h => C.classes.hsr.le.trans h))
  linarith only [site_separation C.classes.hs'.le h₀ he (A.siteOwner_covers u)
    (H.owner_sep hy i) (H.owner_sep hy j)]

end Cut
end
end GlobalOptimality.Cells
