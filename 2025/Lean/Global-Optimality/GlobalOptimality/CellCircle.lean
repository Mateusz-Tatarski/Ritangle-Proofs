import GlobalOptimality.CellShort

/-! # A containing circle excludes an interior owner

A centre in the open triangle minimizes the sum of squared distances
to the vertices weighted by its own barycentric coordinates. Thus an
enclosing circle can be given by any convenient mesh point. -/
namespace GlobalOptimality.Cells
open Mixed Real FinalDensity SupportedPacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {d : Fee} {w : Line}
open Finset

theorem closer (V : AffineBasis (Fin 3) ℝ ℂ) (c o : ℂ) (h : ∀ i, 0 < V.coord i c) :
    ∃ i, dist c (V i) ≤ dist o (V i) := by
  by_contra! hf
  let w := fun i => V.coord i c
  have hs : ∑ j, w j = 1 := V.sum_coord_apply_eq_one c
  have hv : ∑ j, w j • V j = c := V.linear_combination_coord_eq_self c
  have hx : ∑ j, w j * (V j).re = c.re := by
    simpa [Complex.re_sum, Complex.real_smul, Complex.mul_re] using congrArg Complex.re hv
  have hy : ∑ j, w j * (V j).im = c.im := by
    simpa [Complex.im_sum, Complex.real_smul, Complex.mul_im] using congrArg Complex.im hv
  have ht : ∑ i, w i * dist o (V i)^2 < ∑ i, w i * dist c (V i)^2 :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ =>
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (hf i) dist_nonneg (by decide : 2 ≠ 0)) (h i))
  have he : ∑ i, w i * dist o (V i)^2 =
      ∑ i, w i * dist c (V i)^2 + dist c o^2 := by
    calc
      _ = ∑ i, (w i * dist c (V i)^2 + w i * (o.re^2-c.re^2+o.im^2-c.im^2) +
            2*(c.re-o.re)*(w i*(V i).re) + 2*(c.im-o.im)*(w i*(V i).im)) := by
        apply sum_congr rfl
        intro i _
        rw [dist_sq_coordinates,dist_sq_coordinates];ring
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,
          hs,hx,hy,dist_sq_coordinates c o]
        ring
  linarith only [he,ht,sq_nonneg (dist c o)]

def Plot.Short (t : Plot) (r σ : ℝ) : Prop :=
  sqdist t.A t.B < 4*r^2+8*r*σ ∧ sqdist t.A t.C < 4*r^2+8*r*σ ∧
  sqdist t.B t.C < 4*r^2+8*r*σ

def Plot.vertex (t : Plot) (x : Pt) := x = t.A ∨ x = t.B ∨ x = t.C

def Plot.Safe (t : Plot) (r σ : ℝ) : Prop :=
  t.Short r σ → ∀ y, t.missed y → ∀ o, ∃ x, t.vertex x ∧ (r+σ)^2 ≤ sqdist x o

namespace Cut
variable {E : Run C P d w} {f : P.Face} {z : FinalDensity.Period} (H : Cut E f z)
variable (Q : Chart w.j.mesh)

theorem every (l : Fin 3) : l = H.i ∨ l = H.j ∨ l = H.k := by
  have := H.ij
  have := H.ik
  have := H.jk
  omega

theorem point_iff (x : Pt) : (Q.plot H.plot).vertex x ↔
    ∃ i, x = Q.move (xy (P.positionAt (f,z) i)) := by
  simp only [Plot.vertex,Chart.plot,plot]
  constructor
  · rintro (rfl|rfl|rfl) <;> exact ⟨_,rfl⟩
  rintro ⟨i,rfl⟩
  rcases H.every i with rfl|rfl|rfl <;> tauto

theorem short {σ : ℝ} (hσ : σ ≤ C.classes.s)
    (hs : (Q.plot H.plot).Short C.classes.r σ) : H.Short C.classes.s := by
  simp only [Plot.Short,Chart.plot,Q.distance] at hs
  have hh := mul_le_mul_of_nonneg_left hσ C.classes.hs'.le
  apply H.short_of_three <;> linarith only [hs.1,hs.2.1,hs.2.2,hh]

theorem trapped {y : Site} (hy : H.plot.missed y) (he : H.Short C.classes.s) :
    (A.siteOwner y).position ∈ P.region (f,z) := by
  let F := H.face C.classes.hs he
  have hi : grid y.1 y.2 ∈ F.interior := (H.face_region _ _).symm ▸ (H.inside y).mp hy.1
  rw [← H.face_region C.classes.hs he]
  exact F.trapped ((H.realized he).least _) (H.owner_sep hy) hi (A.siteOwner_covers y)
    (Metric.mem_closedBall_self (C.classes.hs.le.trans ((H.realized he).least _)))

theorem safe {σ : ℝ} (h₀ : 0 ≤ σ) (hσ : σ ≤ C.classes.s) :
    (Q.plot H.plot).Safe C.classes.r σ := by
  intro hs y hy o
  obtain ⟨u,rfl⟩ := Q.site.surjective y
  rw [Q.missed] at hy
  obtain ⟨v,rfl⟩ := Q.onto o
  let a : ℂ := ⟨v.1,v.2⟩
  obtain ⟨i,h⟩ := closer (P.bary (f,z)) (A.siteOwner u).position a
    ((P.bary_inside _ _).mp (H.trapped hy (H.short Q hσ hs)))
  refine ⟨_,(H.point_iff Q _).mpr ⟨i,rfl⟩,?_⟩
  rw [Q.distance,show v = xy a from rfl,xy_dist,dist_comm]
  exact pow_le_pow_left₀ (add_nonneg C.classes.hs'.le h₀)
    ((add_le_add le_rfl (hσ.trans ((H.realized (H.short Q hσ hs)).least _))).trans
      ((H.owner_sep hy i).trans h)) 2

end Cut
end
end GlobalOptimality.Cells
