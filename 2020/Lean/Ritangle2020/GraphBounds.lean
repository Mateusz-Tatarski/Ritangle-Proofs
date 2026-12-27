module

public import Ritangle2020.WideFour
public import Ritangle2020.SquareRepeat
public import Ritangle2020.Tripod
public import Ritangle2020.WallContact

@[expose] public section

/-! Lower bounds for the finite networks and for the original cuts. -/
namespace Ritangle2020
open Real Set Side MeasureTheory
open scoped ENNReal
noncomputable section
namespace ReducedGraph

theorem square_four {D : Dissection 1} {R : ReducedGraph D} (A : R.OrderedArms 4)
    (hwall : R.WallContact) {e : ℝ} (H : A.PairLengths e) :
    squareLength ≤ A.total R + e := by
  by_cases hs : A.side 0 = bottom ∧ A.side 1 = right ∧ A.side 2 = top ∧ A.side 3 = left
  · have h := A.corners hwall hs H.paired e H.chord
    rw [Real.sqrt_one,mul_one,show (1:ℝ)+1 = 2 by norm_num,
      show (2:ℝ)/√2 = √2 by
        field_simp
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]] at h
    exact h
  exact A.square_repeat hwall H hs

theorem square_graph {D : Dissection 1} (R : ReducedGraph D) :
    squareLength ≤ ∑ c : ↥R.internal, armLength (R.arms c).y (R.arms c).x := by
  by_contra! h
  have hwall := R.square_wall_contact (R.length.trans_le h.le)
  cases R.ordered_classification hwall with
  | three_paths A hlen =>
    have h₀ := (A 0).lower hwall
    have h₁ := (A 1).lower hwall
    have h₂ := (A 2).lower hwall
    rw [square_basic] at h₀ h₁ h₂
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at hlen
    change (A 0).arm.P.length + ((A 1).arm.P.length + (A 2).arm.P.length) = _ at hlen
    linarith [square_bounds.2,sqrt_pi_bounds.1]
  | path_tripod A B x hx hlen =>
    have h₀ := A.basic_pair hwall (show (0:Fin 3) < 1 by decide)
    have h₁ := A.basic_pair hwall (show (0:Fin 3) < 2 by decide)
    have h₂ := A.basic_pair hwall (show (1:Fin 3) < 2 by decide)
    have h₃ := B.lower hwall
    rw [square_basic] at h₀ h₁ h₂ h₃
    rw [A.pair_same ((hx 0).trans (hx 1).symm)] at h₀
    rw [A.pair_same ((hx 0).trans (hx 2).symm)] at h₁
    rw [A.pair_same ((hx 1).trans (hx 2).symm)] at h₂
    rw [A.len_sum_three] at hlen
    linarith [square_Y h₀ h₁ h₂ h₃]
  | four_star A x hx hlen =>
    exact h.not_ge (by simpa [hlen] using square_four A hwall (A.star_lengths x hx))
  | double_tripod A x y _ hb hp hn c B hL _ hlen =>
    rw [← hlen] at h
    exact h.not_ge (square_four A hwall (A.double_lengths hb hp B hL hn))

theorem wide_graph {D : Dissection 2} (R : ReducedGraph D) :
    wideLength ≤ ∑ c : ↥R.internal, armLength (R.arms c).y (R.arms c).x := by
  by_contra! h
  have hwall := R.wide_wall_contact (R.length.trans_le h.le)
  cases R.ordered_classification hwall with
  | three_paths A hlen =>
    have h₀ := (A 0).lower hwall
    have h₁ := (A 1).lower hwall
    have h₂ := (A 2).lower hwall
    rw [wide_basic] at h₀ h₁ h₂
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at hlen
    change (A 0).arm.P.length + ((A 1).arm.P.length + (A 2).arm.P.length) = _ at hlen
    linarith [wide_bounds.2]
  | path_tripod A B x hx hlen =>
    rw [← hlen] at h
    exact h.not_ge (A.wide_tripod hwall x hx B)
  | four_star A x hx hlen =>
    rw [← hlen] at h
    exact h.not_ge (A.wide_star hwall x hx)
  | double_tripod A x y hne hb hp hn c B hL hM hlen =>
    rw [← hlen] at h
    exact h.not_ge (A.wide_double hwall hne hb hp hn B hL hM)

end ReducedGraph

theorem square_lower (D : Dissection 1) : squareLength ≤ D.length :=
  (lower_iff_graphs 1 squareLength).mpr (fun _ R => R.square_graph) D

theorem wide_lower (D : Dissection 2) : wideLength ≤ D.length :=
  (lower_iff_graphs 2 wideLength).mpr (fun _ R => R.wide_graph) D

end
end Ritangle2020
