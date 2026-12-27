import GlobalOptimality.PeakTax
import GlobalOptimality.PeakAngles

/-! # Completing the large-area case near squared radius ten -/

namespace GlobalOptimality.Cells
open Real Finset Interior
noncomputable section
set_option maxHeartbeats 1000000

theorem fractions {a b c : ℝ} (ha : α ≤ a) (hb : α ≤ b) (hc : α ≤ c) (hs : a+b+c = π) :
    Fractions (a/π) (b/π) (c/π) := by
  constructor
  · rw [le_div_iff₀ pi_pos]; linarith only [ha,α_ge]
  · rw [le_div_iff₀ pi_pos]; linarith only [hb,α_ge]
  · rw [le_div_iff₀ pi_pos]; linarith only [hc,α_ge]
  rw [← add_div,← add_div,hs,div_self pi_ne_zero]

namespace Peak

structure TriangleData (t : Plot) (l D a b c : ℝ) where
  x : ℝ
  y : ℝ
  z : ℝ
  ab : x^2 = sqdist t.A t.B
  ac : y^2 = sqdist t.A t.C
  bc : z^2 = sqdist t.B t.C
  u : l ≤ x
  v : l ≤ y
  w : l ≤ z
  da : D = x*y*sin a
  db : D = x*z*sin b
  dc : D = y*z*sin c
  ha : α ≤ a
  hb : α ≤ b
  hc : α ≤ c
  hs : a+b+c = π
  area : D = |Peak.area t.A t.B t.C|

variable {t : Plot} {l D a b c δ : ℝ} {j : Job} {n : Counts} {d : Direction}

private theorem empty_overlap (h : t.sharedCount = 0) :
    Disjoint t.a t.b ∧ Disjoint t.a t.c ∧ Disjoint t.b t.c := by
  unfold Plot.sharedCount overlap at h
  simp only [disjoint_iff_inter_eq_empty,← card_eq_zero]
  omega

theorem resolve (G : TriangleData t l D a b c) (h : Range δ l) (hl : 40 ≤ l^2) (q : Terms j D)
    (hn : n.a ≤ 37)
    (pa : n.a = 37 → Nonempty (Peak t.A t.a δ))
    (pb : n.b = 37 → Nonempty (Peak t.B t.b δ))
    (pc : n.c = 37 → Nonempty (Peak t.C t.c δ)) :
    invoice j n d (a/π) (b/π) (c/π) ≤ j.p*D+j.g*(t.sharedCount:ℝ) := by
  by_contra! hf
  have fr := fractions G.ha G.hb G.hc G.hs
  obtain ⟨hu,ho,ha,hb⟩ := two_high q fr hf hn
  obtain ⟨ab,ac,bc⟩ := empty_overlap ho
  obtain ⟨A⟩ := pa ha
  obtain ⟨B⟩ := pb hb
  have hd : 0 < D := by linarith only [q.low]
  have he := A.separated B h.1 (by rw [← G.ab]; nlinarith only [G.u,h.lower,hl]) ab
  have θc := angle A B he G.ha G.hb G.hc G.hs G.u G.v G.w h hd G.da G.db G.dc hu G.ab
  obtain ⟨C⟩ := pc (three_high q fr hf ha hb θc)
  have he' := A.separated C h.1 (by rw [← G.ac];nlinarith only [G.v,h.lower,hl]) ac
  have he'' := B.separated C h.1 (by rw [← G.bc];nlinarith only [G.w,h.lower,hl]) bc
  have θb := angle A C he' G.ha G.hc G.hb (by linarith only [G.hs]) G.v G.u G.w h hd
    (by rw [mul_comm G.y];exact G.da) G.dc G.db hu G.ac
  have θa := angle B C he'' G.hb G.hc G.ha (by linarith only [G.hs]) G.w G.u G.v h hd
    (by rw [mul_comm G.z];exact G.db) (by rw [mul_comm G.z];exact G.dc) G.da hu G.bc
  apply impossible A B C h.1 (G.area ▸ q.low) (G.area ▸ hu) he he' he''
  · rw [← G.bc]
    exact short θb θa θc (by linarith only [G.hs]) (by linarith [G.w,h.lower])
      (h.lower.trans G.u) (by rw [mul_comm G.z];exact G.db) hu
  · rw [← G.ac]
    exact short θa θb θc G.hs (by linarith [G.v,h.lower]) (h.lower.trans G.u)
      (by rw [mul_comm G.y];exact G.da) hu
  rw [← G.ab]
  exact short θa θb θc G.hs (by linarith [G.u,h.lower]) (h.lower.trans G.v) G.da hu

end Peak
end
end GlobalOptimality.Cells
