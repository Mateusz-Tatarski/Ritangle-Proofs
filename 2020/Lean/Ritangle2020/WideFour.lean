module

public import Ritangle2020.TwoVertical
public import Ritangle2020.FourCorners
public import Ritangle2020.MissingHorizontal

@[expose] public section

/-! Exhaust the ordered wall assignments in the width-two rectangle. -/
namespace Ritangle2020.ReducedGraph.OrderedArms
open Set Real Side
noncomputable section

variable {D : Dissection 2} {R : ReducedGraph D} (A : R.OrderedArms 4)
    (hwall : R.WallContact) {e : ℝ} (H : A.PairLengths e)

def Sides (b r t l : Side) := A.side 0 = b ∧ A.side 1 = r ∧ A.side 2 = t ∧ A.side 3 = l

theorem wall_patterns :
    (∀ i, A.side i ≠ bottom) ∨ (∀ i, A.side i ≠ top) ∨
    A.Sides bottom right top left ∨
    A.Sides bottom right right top ∨ A.Sides bottom top left left ∨
    A.Sides bottom bottom bottom top ∨ A.Sides bottom top top top ∨
    A.Sides bottom right top top ∨ A.Sides bottom top top left ∨
    A.Sides bottom bottom right top ∨ A.Sides bottom bottom top left ∨
    A.Sides bottom bottom top top := by
  have h₁ := A.side_mono (show (0:Fin 4) ≤ 1 by decide)
  have h₂ := A.side_mono (show (1:Fin 4) ≤ 2 by decide)
  have h₃ := A.side_mono (show (2:Fin 4) ≤ 3 by decide)
  simp [Fin.forall_fin_succ,Sides]
  cases h₀ : A.side 0 <;> cases h' : A.side 1 <;> cases h'' : A.side 2 <;>
    cases h''' : A.side 3 <;>
    simp [h₀,h',h'',h''',index] at h₁ h₂ h₃ ⊢

include H hwall in
theorem triple_wall (hs : A.Sides bottom bottom bottom top ∨ A.Sides bottom top top top) :
    wideLength < A.total R + e := by
  apply wide_three_top (e := e)
  · rcases H.paired with hp|hp
    · have he := PairLengths.first (e := e) hp
      rcases hs with ⟨h₀,h₁,h₂,h₃⟩|⟨h₀,h₁,h₂,h₃⟩
      · have h := A.wide_pair hwall (show (0:Fin 4) < 1 by decide) (h₀.trans h₁.symm)
        have h' := A.opposite hwall (show (2:Fin 4) < 3 by decide) (by rw [h₂,h₃]; rfl)
        linarith
      · have h := A.wide_pair hwall (show (2:Fin 4) < 3 by decide) (h₂.trans h₃.symm)
        have h' := A.opposite hwall (show (0:Fin 4) < 1 by decide) (by rw [h₀,h₁]; rfl)
        linarith
    · have he := PairLengths.second (e := e) hp
      have he₁ : A.side 1 = A.side 2 := hs.elim (fun h => h.2.1.trans h.2.2.1.symm)
        (fun h => h.2.1.trans h.2.2.1.symm)
      have h := A.wide_pair hwall (show (1:Fin 4) < 2 by decide) he₁
      have h' := A.opposite hwall (show (0:Fin 4) < 3 by decide)
        (by rw [hs.elim (·.1) (·.1),hs.elim (·.2.2.2) (·.2.2.2)]; rfl)
      linarith
  · have he := H.diagonals
    rcases hs with ⟨h₀,h₁,h₂,h₃⟩|⟨h₀,h₁,h₂,h₃⟩
    · have h := A.same hwall (show (0:Fin 4) < 2 by decide) (h₀.trans h₂.symm)
        (show (0:ℝ) < 1 by norm_num) (by norm_num)
      have h' := A.opposite hwall (show (1:Fin 4) < 3 by decide) (by rw [h₁,h₃]; rfl)
      rw [mul_one] at h
      linarith
    · have h := A.same hwall (show (1:Fin 4) < 3 by decide) (h₁.trans h₃.symm)
        (show (0:ℝ) < 1 by norm_num) (by norm_num)
      have h' := A.opposite hwall (show (0:Fin 4) < 2 by decide) (by rw [h₀,h₂]; rfl)
      rw [mul_one] at h
      linarith

/- When the two contacts on the same horizontal wall are paired, the
other pair is a corner or lies on the opposite horizontal wall. -/
include H hwall in
theorem paired_horizontal (hs : A.Sides bottom right top top ∨ A.Sides bottom top top left ∨
    A.Sides bottom bottom right top ∨ A.Sides bottom bottom top left ∨
    A.Sides bottom bottom top top)
    (hp : (A.branch 0 = A.branch 1 ∧ A.branch 2 = A.branch 3) ∧
          ¬ A.Sides bottom top top left ∨
          (A.branch 0 = A.branch 3 ∧ A.branch 1 = A.branch 2) ∧ A.Sides bottom top top left) :
    wideLength ≤ A.total R + e := by
  rcases hp with ⟨hp,hn⟩|⟨hp,ht⟩
  · have h := PairLengths.first (e := e) hp
    rcases hs with ⟨h₀,h₁,h₂,h₃⟩|h'|⟨h₀,h₁,h₂,h₃⟩|⟨h₀,h₁,h₂,h₃⟩|⟨h₀,h₁,h₂,h₃⟩
    · have h₄ := A.wide_corner_pair hwall (show (0:Fin 4) < 1 by decide) (by rw [h₀,h₁]; rfl)
      have h₅ := A.wide_pair hwall (show (2:Fin 4) < 3 by decide) (h₂.trans h₃.symm)
      linarith [H.nonneg,wide_bounds.2,sqrt_pi_bounds.1,sqrt_half_pi_bounds.1]
    · exact (hn h').elim
    · have h₄ := A.wide_pair hwall (show (0:Fin 4) < 1 by decide) (h₀.trans h₁.symm)
      have h₅ := A.wide_corner_pair hwall (show (2:Fin 4) < 3 by decide) (by rw [h₂,h₃]; rfl)
      linarith [H.nonneg,wide_bounds.2,sqrt_pi_bounds.1,sqrt_half_pi_bounds.1]
    · have h₄ := A.wide_pair hwall (show (0:Fin 4) < 1 by decide) (h₀.trans h₁.symm)
      have h₅ := A.wide_corner_pair hwall (show (2:Fin 4) < 3 by decide) (by rw [h₂,h₃]; rfl)
      linarith [H.nonneg,wide_bounds.2,sqrt_pi_bounds.1,sqrt_half_pi_bounds.1]
    · have h₄ := A.wide_pair hwall (show (0:Fin 4) < 1 by decide) (h₀.trans h₁.symm)
      have h₅ := A.wide_pair hwall (show (2:Fin 4) < 3 by decide) (h₂.trans h₃.symm)
      linarith [H.nonneg,wide_bounds.2,sqrt_pi_bounds.1]
  · have h := PairLengths.second (e := e) hp
    have h₄ := A.wide_pair hwall (show (1:Fin 4) < 2 by decide) (ht.2.1.trans ht.2.2.1.symm)
    have h₅ := A.wide_across hwall ht.1 ht.2.2.2
    linarith [H.nonneg,wide_bounds.2,sqrt_pi_bounds.1,sqrt_half_pi_bounds.1]

include H hwall in
theorem wide_four
    (hc : ∀ i j, A.branch i = A.branch j ∨ Nonempty (A.Bridge i j A.bridgeLength))
    (hspecial : ∀ (_hp : A.branch 0 = A.branch 3 ∧ A.branch 1 = A.branch 2),
      (A.Sides bottom right top top ∨ A.Sides bottom bottom right top ∨
        A.Sides bottom bottom top left ∨ A.Sides bottom bottom top top) →
      wideLength ≤ A.total R + e)
    (hspecial' : ∀ (_hp : A.branch 0 = A.branch 1 ∧ A.branch 2 = A.branch 3),
      A.Sides bottom top top left → wideLength ≤ A.total R + e) :
    wideLength ≤ A.total R + e := by
  rcases A.wall_patterns with h|h|h|h|h|h|h|h|h|h|h|h
  · exact A.missing_horizontal hwall H (Or.inl h)
  · exact A.missing_horizontal hwall H (Or.inr h)
  · apply rectangle_corner_gap.le.trans
    rw [show (3:ℝ) = 2+1 by norm_num]
    exact A.corners hwall h H.paired e H.chord
  · exact (A.wide_BRRT H hwall h (hc 0 3)).le
  · exact (A.wide_BTLL H hwall h (hc 0 1)).le
  · exact (A.triple_wall hwall H (Or.inl h)).le
  · exact (A.triple_wall hwall H (Or.inr h)).le
  · rcases H.paired with hp|hp
    · exact A.paired_horizontal hwall H (Or.inl h) (Or.inl ⟨hp,by
        intro hh; exact (by decide : right ≠ top) (h.2.1.symm.trans hh.2.1)⟩)
    · exact hspecial hp (Or.inl h)
  · rcases H.paired with hp|hp
    · exact hspecial' hp h
    · exact A.paired_horizontal hwall H (Or.inr (Or.inl h)) (Or.inr ⟨hp,h⟩)
  · rcases H.paired with hp|hp
    · exact A.paired_horizontal hwall H (Or.inr (Or.inr (Or.inl h))) (Or.inl ⟨hp,by
        intro hh; exact (by decide : bottom ≠ top) (h.2.1.symm.trans hh.2.1)⟩)
    · exact hspecial hp (Or.inr (Or.inl h))
  · rcases H.paired with hp|hp
    · exact A.paired_horizontal hwall H (Or.inr (Or.inr (Or.inr (Or.inl h)))) (Or.inl ⟨hp,by
        intro hh; exact (by decide : bottom ≠ top) (h.2.1.symm.trans hh.2.1)⟩)
    · exact hspecial hp (Or.inr (Or.inr (Or.inl h)))
  · rcases H.paired with hp|hp
    · exact A.paired_horizontal hwall H (Or.inr (Or.inr (Or.inr (Or.inr h)))) (Or.inl ⟨hp,by
        intro hh; exact (by decide : bottom ≠ top) (h.2.1.symm.trans hh.2.1)⟩)
    · exact hspecial hp (Or.inr (Or.inr (Or.inr h)))

theorem wide_star (hwall : R.WallContact) (x : R.InteriorVertex) (hx : ∀ i, A.branch i = x) :
    wideLength ≤ A.total R := by
  have H := A.star_lengths x hx
  rw [← add_zero (A.total R)]
  apply A.wide_four hwall H (fun i j => Or.inl ((hx i).trans (hx j).symm))
  · intro _ hs
    have hp' : A.branch 0 = A.branch 1 ∧ A.branch 2 = A.branch 3 :=
      ⟨(hx 0).trans (hx 1).symm,(hx 2).trans (hx 3).symm⟩
    have h : ¬ A.Sides bottom top top left := by
      intro ht
      rcases hs with h|h|h|h
      · exact (by decide : right ≠ top) (h.2.1.symm.trans ht.2.1)
      · exact (by decide : bottom ≠ top) (h.2.1.symm.trans ht.2.1)
      · exact (by decide : bottom ≠ top) (h.2.1.symm.trans ht.2.1)
      · exact (by decide : bottom ≠ top) (h.2.1.symm.trans ht.2.1)
    exact A.paired_horizontal hwall H (hs.imp id Or.inr)
      (Or.inl ⟨hp',h⟩)
  · intro _ hs
    exact A.paired_horizontal hwall H (Or.inr (Or.inl hs))
      (Or.inr ⟨⟨(hx 0).trans (hx 3).symm,(hx 1).trans (hx 2).symm⟩,hs⟩)

theorem wide_double (hwall : R.WallContact) {x y : R.InteriorVertex} (hne : x ≠ y)
    (hbranch : ∀ i, A.branch i = x ∨ A.branch i = y) (hp : A.Paired)
    (hsep : A.branch 0 ≠ A.branch 2)
    {c : R.Path} (B : R.ChainArm A.U (.inl x) (.inl y) c) (hL : A.bridgeLength = B.P.length)
    (hM : ∀ u v, A.bridgeMoment u v = if u = v then 0 else if u = x then B.P.moment else -B.P.moment) :
    wideLength ≤ A.total R + B.P.length := by
  apply A.wide_four hwall (A.double_lengths hbranch hp B hL hsep)
  · intro i j
    by_cases he : A.branch i = A.branch j
    · exact Or.inl he
    · right
      rw [hL]
      exact A.choose_bridge B hbranch hne hM he
  · intro hp hs
    have hn : A.branch 0 ≠ A.branch 1 := fun h => hsep (h.trans hp.2)
    rcases hs with h|h|h|h
    · exact (A.mixed_BRTT hwall h hp hn B hL hM hbranch hne).le
    · exact (A.mixed_BBRT hwall h hp hn B hL hM hbranch hne).le
    · exact (A.mixed_BBTL hwall h hp hn B hL hM hbranch hne).le
    · exact A.end_BBTT hwall h hp hn B hL hM hbranch hne
  · intro hp hs
    have hn : A.branch 0 ≠ A.branch 3 := fun h => hsep (h.trans hp.2.symm)
    exact (A.mixed_BTTL hwall hs hp hn B hL hM hbranch hne).le
