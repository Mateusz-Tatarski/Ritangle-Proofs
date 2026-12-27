import GlobalOptimality.CellCredit
import GlobalOptimality.CellMate
import GlobalOptimality.CellAccounts

/-! # Interpreting the weighted credits on a physical face -/
namespace GlobalOptimality.Cells
open Mixed Real FinalDensity SupportedPacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {d : Fee} {w : Line}
open Finset Partner

namespace Cut
variable {E : Run C P d w} {f : P.Face} {z : FinalDensity.Period} (H : Cut E f z)
variable (hs : C.classes.s < 1/√2) (h : H.seen) (Q : Chart w.j.mesh)

include hs h

theorem next_to {y : Site} (hy : H.plot.missed y) (hne : mate A y ≠ y) :
    Adj (Q.site y) (Q.site (mate A y)) := by
  apply adjacent_of_close _ (Q.site.injective.ne hne)
  rw [← Q.map_site,← Q.map_site,Q.distance]
  exact Partner.close hs (H.owner h hy)

theorem alone {y : Site} (hy : H.plot.missed y)
    (hl : (Q.plot H.plot).lonely C.classes.r (Q.site y)) : mate A y = y := by
  by_contra hn
  let U := xy (A.siteOwner y).position
  have ho := H.owner h hy
  have he (l : Fin 3) : (C.classes.r+C.classes.s)^2 ≤
      sqdist (Q.move (xy (P.positionAt (f,z) l))) (Q.move U) := by
    rw [Q.distance,xy_dist,dist_comm,← ho]
    apply pow_le_pow_left₀ _ (H.owner_sep hy l)
    rw [ho]
    exact add_nonneg C.classes.hs'.le C.classes.hs.le
  have hc (a : Site) (ha : A.siteOwner a = A.siteOwner y) :
      sqdist (Q.move U) (point (Q.site a)) ≤ C.classes.s^2 := by
    rw [Q.point_dist,← xy_grid,xy_dist,dist_comm]
    exact pow_le_pow_left₀ dist_nonneg (by rw [← ho,← ha];exact A.siteOwner_covers a) 2
  exact hl (Q.move U) C.classes.s C.classes.hs.le (half_sq C.classes.hs hs)
    ⟨he H.i,he H.j,he H.k⟩ (hc y rfl) _ (H.next_to hs h Q hy hn) (hc _ (Partner.owner A y))

variable (v : Repairs.Rate) (hv : 3000000*v.β = (w.j.rebate:ℝ))

def account (hs : C.classes.s < 1/√2) (h : H.seen) (Q : Chart w.j.mesh)
    (v : Repairs.Rate) (hv : 3000000*v.β = (w.j.rebate:ℝ)) :
    Account (Q.plot H.plot) C.classes.r w.j.rebate (3000000*Marking.fund v E.grants f z) where
  fee y := 3000000*Marking.fee v E.grants f z (Q.site.symm y)
  mate y := Q.site (Partner.mate A (Q.site.symm y))
  total := by
    intro T _
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have ht := Marking.total v E.grants f z (T.image Q.site.symm)
    rw [sum_image (fun _ _ _ _ he => Q.site.symm.injective he)] at ht
    exact ht
  back := by
    intro y
    obtain ⟨x,rfl⟩ := Q.site.surjective y
    simp only [Q.missed,Equiv.symm_apply_apply,EmbeddingLike.apply_eq_iff_eq]
    intro hx
    exact Partner.back hs (H.owner h hx)
  hop := by
    intro y
    obtain ⟨x,rfl⟩ := Q.site.surjective y
    simp only [Q.missed,Equiv.symm_apply_apply,ne_eq,EmbeddingLike.apply_eq_iff_eq]
    exact fun hx => H.next_to hs h Q hx
  fixed := by
    intro y
    obtain ⟨x,rfl⟩ := Q.site.surjective y
    simp only [Q.missed,Equiv.symm_apply_apply,EmbeddingLike.apply_eq_iff_eq]
    exact fun hx => H.alone hs h Q hx
  base := by
    intro y
    obtain ⟨x,rfl⟩ := Q.site.surjective y
    rw [Q.missed,Equiv.symm_apply_apply,← hv]
    intro hx
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (Marking.basic v (G := E.grants) ((H.inside x).mp hx.1)
      (H.owner h hx) (Partner.mem A x))
    split <;> linarith
  single := by
    intro y
    obtain ⟨x,rfl⟩ := Q.site.surjective y
    rw [Q.missed,Equiv.symm_apply_apply,← hv]
    intro hx he
    have hh := Marking.basic v (G := E.grants) ((H.inside x).mp hx.1)
      (H.owner h hx) (Partner.mem A x)
    rw [ite_eq_left (Partner.single (Q.site.injective he))] at hh
    linarith only [hh]
  both := by
    intro y
    obtain ⟨x,rfl⟩ := Q.site.surjective y
    simp only [Q.missed,Equiv.symm_apply_apply,Q.inside]
    intro hx hi
    rw [← hv]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (Marking.basic v (G := E.grants) ((H.inside _).mp hi)
      ((congrArg DiscAddress.size (Partner.owner A x)).trans (H.owner h hx)) (Partner.mem A _))
    split <;> linarith
  reserve := by
    intro y
    obtain ⟨x,rfl⟩ := Q.site.surjective y
    simp only [Q.missed,Equiv.symm_apply_apply,Q.inside,Q.granted]
    intro hx hi hg
    obtain ⟨i,hi'⟩ := (H.granted _).mp hg
    rw [← H.grants] at hi'
    have ht := Marking.double v ((H.inside _).mp hi)
      ((congrArg DiscAddress.size (Partner.owner A x)).trans (H.owner h hx))
      (Partner.mem A _) (G := E.grants) ⟨_,hi'⟩
    linarith only [ht]

end Cut
end
end GlobalOptimality.Cells
