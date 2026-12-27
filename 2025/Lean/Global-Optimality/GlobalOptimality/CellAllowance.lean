import GlobalOptimality.CellTransfers

/-! # The allowance for a single disc and for a directed side -/
namespace GlobalOptimality.Cells
open Mixed Real FinalDensity SupportedPacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {d : Fee} {w : Line}

theorem Job.positive {j : Job} (h : 0 < j.p) : 0 < j.mult := by
  unfold mult; positivity

theorem Line.margin {W : ℕ} {r μ W' : ℝ} (ht : w.clears W = true)
    (h : w.applies (r^2)) (hp : 0 < w.j.p) (hW : (W:ℝ) ≤ 100*W') (hμ : w.j.mult ≤ μ) :
    (w.j.g:ℝ)*w.j.N + 3*((w.j.T.global (w.j.g/6) w.j.N:ℝ)-2000000) ≤
      3000000*μ*r^2*W'+w.j.k := by
  simp only [Line.clears,decide_eq_true_eq] at ht
  have ha := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at ha
  have hb : (w.j.p:ℝ)*W*w.lo ≤ 3000000*μ*(100*W')*(4096*r^2) := by
    refine mul_le_mul ?_ h.1 (Nat.cast_nonneg _) ?_
    · refine mul_le_mul ?_ hW (Nat.cast_nonneg _) ?_
      · unfold Job.mult at hμ; linarith
      have := (Job.positive hp).trans_le hμ
      positivity
    have := (Job.positive hp).trans_le hμ
    have : 0 ≤ W' := by linarith [Nat.cast_nonneg (α := ℝ) W]
    positivity
  linarith only [ha,hb]

namespace Run
variable (E : Run C P d w)

theorem allowed_of_margin {μ : ℝ} (hμ : w.j.mult ≤ μ)
    (hs : d.scale = .weighted ∨ w.j.T.bins = 0)
    (hm : (w.j.g:ℝ)*w.j.N + 3*((w.j.T.global (w.j.g/6) w.j.N:ℝ)-2000000) ≤
      3000000*μ*C.classes.r^2*d.W+w.j.k) :
    Allowed C d E.grants E.transfers μ w.j.unit w.j.fixed := by
  have he : (2000000:ℝ) ≤ w.j.T.global (w.j.g/6) w.j.N := by
    unfold Tariff.global
    split
    · norm_num
    simp [Rates.allow]
  have cap (a : Address (C.relevant ⊕ X)) (ha : kind C a = .mid) :
      ((E.sites a).card:ℝ) ≤ w.j.N := by exact_mod_cast E.count_le a ha
  refine ⟨(Job.positive E.validLine.price).trans_le hμ,?_,?_⟩
  · intro a ha
    change w.j.unit*((E.sites a).card:ℝ)-w.j.fixed ≤ _
    unfold Job.unit Job.fixed
    linarith only [he,hm,mul_le_mul_of_nonneg_left (cap a ha) (Nat.cast_nonneg w.j.g)]
  intro a b hpos
  have hab : kind C a = .mid ∧ kind C b = .mid := by
    by_contra h'
    simp [transfers,value,h'] at hpos
  refine ⟨hab.1,hab.2,?_,?_⟩
  · rcases hs with hs|hs
    · exact hs
    rw [E.transfer_eq hab.1 hab.2] at hpos
    simp [Tariff.edge,Tariff.fee,hs] at hpos
  rw [E.transfer_eq hab.1 hab.2]
  have hp : 6*((w.j.g/6:ℕ):ℝ) ≤ w.j.g := by
    exact_mod_cast (by omega : 6*(w.j.g/6) ≤ w.j.g)
  have hh := mul_le_mul_of_nonneg_right hp
    (show (0:ℝ) ≤ ↑w.j.N-(E.sites a).card + (↑w.j.N-(E.sites b).card) from
      add_nonneg (sub_nonneg.mpr (cap a hab.1)) (sub_nonneg.mpr (cap b hab.2)))
  have hu := w.j.T.all_edges (w.j.g/6) w.j.N (v := E.loc b-E.loc a)
    (E.count_le a hab.1) (E.count_le b hab.2)
  change _ ≤ (_-(w.j.unit*(E.sites a).card-w.j.fixed))+(_-(w.j.unit*(E.sites b).card-w.j.fixed))
  unfold Job.unit Job.fixed
  linarith only [hh,hu,hm]

theorem allowed {W : ℕ} {μ : ℝ} (ht : w.clears W = true)
    (h : w.applies (C.classes.r^2)) (hW : (W:ℝ) ≤ 100*d.W) (hμ : w.j.mult ≤ μ)
    (hs : d.scale = .weighted ∨ w.j.T.bins = 0) :
    Allowed C d E.grants E.transfers μ w.j.unit w.j.fixed :=
  E.allowed_of_margin hμ hs (Line.margin ht h E.validLine.price hW hμ)

end Run
end
end GlobalOptimality.Cells
