module

public import Ritangle2020.EndEstimates
public import Ritangle2020.Corner
public import Ritangle2020.Mixed
public import Ritangle2020.IntegralTable

@[expose] public section

/-! Sections 3–7. Scalar case analysis for a rectifiable network. -/

namespace Ritangle2020
open Real Set
noncomputable section

theorem mixedBounds : MixedBounds Fp := by
  have eq (x : ℝ) : Fp 1 x = diskIntegral x := by simp [Fp,diskIntegral]
  exact ⟨by rw [eq, disk_full], by rw [eq]; exact disk_1, by rw [eq]; exact disk_2,
    by rw [eq]; exact disk_3, by rw [eq]; exact disk_4, by rw [eq]; exact disk_5,
    by rw [eq]; exact disk_6, by rw [eq]; exact disk_7, by rw [eq]; exact disk_8,
    by rw [eq]; exact disk_9⟩

theorem mixed_lower (z : MixedGeometry Fp) : wideLength < z.L := by
  apply mixed_excluded (fun _ _ => rfl) mixedBounds _ _ z
  · exact fun u hu => (C_bounds hu.1 hu.2).1
  · intro u hu h
    have hh := (C_bounds hu.1 hu.2).2.2
    unfold Cstar C F at hh
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    change 0.94 < Fp 1 u + Fp 1 (1-u)
    nlinarith [pi_gt_d6, sqrt_three_bounds.1]

structure OppositeCorners (a : ℝ) where
  x₁ : ℝ
  y₁ : ℝ
  x₂ : ℝ
  y₂ : ℝ
  p : ℝ
  q : ℝ
  e : ℝ
  first : cornerB * (x₁+y₁) + k * √(a/4) ≤ p
  second : cornerB * (a+1-x₂-y₂) + k * √(a/4) ≤ q
  projection : cornerB * (x₂-x₁+y₂-y₁) ≤ e

theorem OppositeCorners.lower {a : ℝ} (z : OppositeCorners a) (ha : 0 ≤ a) :
    (a+1)/√2 + k*√a ≤ z.p+z.q+z.e :=
  corner_pair_bound _ _ _ _ _ _ _ _ ha z.first z.second z.projection

/-- The face-perimeter estimates in Lemma 3.2. -/
theorem square_interior_excluded {L p q r s : ℝ}
    (h : p+q+r+s = 2*L) (hp : √π ≤ p) (hq : √π/2 ≤ q)
    (hr : √π/2 ≤ r) (hs : √π/2 ≤ s) : squareLength < L := by
  linarith [sqrt_pi_bounds.1,square_bounds.2]

theorem wide_interior_excluded {L p q r s : ℝ} (h : p+q+r+s = 2*L)
    (hp : √(2*π) ≤ p)
    (hrest : (1 ≤ q ∧ √(π/2) ≤ r ∧ √(π/2) ≤ s) ∨
      ∃ v : ℝ, 4-(2-v) ≤ q+r ∧ √π ≤ s+v) : wideLength < L := by
  rcases hrest with ⟨a,b,c⟩ | ⟨v,a,b⟩ <;>
    linarith [sqrt_pi_bounds.1,sqrt_half_pi_bounds.1,sqrt_two_pi_bounds.1,wide_bounds.2]

theorem square_Y {a b c d : ℝ}
    (h₁ : √π/2 ≤ a+b) (h₂ : √π/2 ≤ a+c) (h₃ : √π/2 ≤ b+c)
    (h₄ : √π/2 ≤ d) : squareLength < a+b+c+d := by
  linarith [square_bounds.2, sqrt_pi_bounds.1]

theorem square_repeat {L : ℝ} (h : √(π/2) + 1 + √π ≤ 2*L) :
    squareLength < L := by
  linarith [square_bounds.2, sqrt_pi_bounds.1,sqrt_half_pi_bounds.1]

/-- The Y whose three leaves touch the top, bottom and left walls. -/
theorem wide_Y_end {b t e d x h A : ℝ}
    (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (ha : 1 ≤ A)
    (hb : h ≤ b) (ht : 1-h ≤ t) (he : x ≤ e) (hd : 1 ≤ d)
    (hp : √(π/2) ≤ b+e) (hq : √(π/2) ≤ t+e)
    (hspan : C h + |x-A| ≤ b+t) : wideLength < b+t+e+d := by
  by_contra! hl
  have hh : 1/3 ≤ h ∧ h ≤ 2/3 := by
    constructor <;> linarith [wide_bounds.2,sqrt_half_pi_bounds.1]
  have hc : 0.93 < C h := by
    have H := (C_bounds h₀ h₁).2.2
    unfold Cstar at H
    nlinarith [pi_gt_d6,sqrt_three_bounds.1,hh.1,hh.2]
  linarith [neg_le_abs (x-A),wide_bounds.2]

theorem wide_Y_horizontal {b t d h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1)
    (ht : 1-h ≤ t) (hd : 1 ≤ d) (hb : √π ≤ b)
    (ha : 1/2+2*F h ≤ b) : wideLength < b+t+d := by
  by_contra! hl
  have h₁ : 4/5 ≤ h := by linarith [wide_bounds.2,sqrt_pi_bounds.1]
  have hf : ConcaveOn ℝ (Icc (0:ℝ) 1) F := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
      (fun x _ => (F_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (F_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx y hy hxy
    rw [(F_deriv x).deriv,(F_deriv y).deriv]
    exact sqrt_le_sqrt (by nlinarith [(interior_subset hx).1])
  have h₃ := hf.2 (show (0:ℝ) ∈ Icc 0 1 by simp) (show (1:ℝ) ∈ Icc 0 1 by simp)
    (show 0 ≤ 1-h by linarith) hh (sub_add_cancel 1 h)
  rw [show F 0 = 0 by simp [F,Fp], show F 1 = π/4 from mixedBounds.full] at h₃
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h₃
  nlinarith [wide_bounds.2,pi_gt_d6, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr pi_gt_d6.le)]

theorem wide_two_right {L b₁ b₂ e : ℝ}
    (h₁ : π/4+3/2+b₁ ≤ L) (h₂ : π/4+3/2+b₂ ≤ L)
    (hp : √π ≤ b₁+b₂+e) (he : 2*√(π/2)+e ≤ L ∨ 1+√π+e ≤ L) :
    wideLength < L := by
  rcases he with he | he <;>
    linarith [pi_gt_d6,wide_bounds.2,sqrt_pi_bounds.1,sqrt_half_pi_bounds.1]

theorem wide_three_top {L e : ℝ}
    (h₁ : √π+1+e ≤ L) (h₂ : 1+√(2*π) ≤ L+e) : wideLength < L := by
  linarith [wide_bounds.2, sqrt_pi_bounds.1,sqrt_two_pi_bounds.1]

/-- With top and bottom present, normalise the wall counts by reflections. -/
theorem wall_counts {t b r l : ℕ} (ht : 1 ≤ b) (ht' : b ≤ t)
    (hr : l ≤ r) (h : t+b+r+l = 4) :
    (t,b,r,l) = (1,1,1,1) ∨ (t,b,r,l) = (1,1,2,0) ∨
    (t,b,r,l) = (3,1,0,0) ∨ (t,b,r,l) = (2,1,1,0) ∨
    (t,b,r,l) = (2,2,0,0) := by
  simp only [Prod.mk.injEq]
  omega

/-- Each component has at least two leaves and the Euler count is three. -/
theorem forest_counts (xs : List ℕ) (h : ∀ x ∈ xs, 2 ≤ x)
    (he : (xs.map (· - 1)).sum = 3) :
    xs = [2,2,2] ∨ xs = [3,2] ∨ xs = [2,3] ∨ xs = [4] := by
  have aux : ∀ ys : List ℕ, (∀ x ∈ ys, 2 ≤ x) → ys.length ≤ (ys.map (· - 1)).sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons x ys ih =>
      simp only [List.forall_mem_cons, List.length_cons,List.map_cons,List.sum_cons]
      rintro ⟨hx,hy⟩
      have := ih hy
      omega
  have hlen := aux xs h
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,ds⟩⟩⟩⟩ <;>
    simp at h he hlen ⊢ <;> omega

/-- Scalar data for the square, with internal cuts counted once. -/
inductive SquareCases (L : ℝ) : Prop where
  | interior (p q r s : ℝ) (h : p+q+r+s = 2*L) (hp : √π ≤ p)
      (hq : √π/2 ≤ q) (hr : √π/2 ≤ r) (hs : √π/2 ≤ s)
  | paths (a b c : ℝ) (h : L = a+b+c) (ha : √π/2 ≤ a)
      (hb : √π/2 ≤ b) (hc : √π/2 ≤ c)
  | y (a b c d : ℝ) (h : L = a+b+c+d) (h₁ : √π/2 ≤ a+b)
      (h₂ : √π/2 ≤ a+c) (h₃ : √π/2 ≤ b+c) (h₄ : √π/2 ≤ d)
  | repeatedWall (h : √(π/2)+1+√π ≤ 2*L)
  | corners (z : OppositeCorners 1) (h : L = z.p+z.q+z.e)

theorem SquareCases.lower {L : ℝ} (h : SquareCases L) : squareLength ≤ L := by
  cases h with
  | interior p q r s e hp hq hr hs => exact (square_interior_excluded e hp hq hr hs).le
  | paths => linarith [square_bounds.2,sqrt_pi_bounds.1]
  | y a b c d e h₁ h₂ h₃ h₄ => rw [e]; exact (square_Y h₁ h₂ h₃ h₄).le
  | repeatedWall e => exact (square_repeat e).le
  | corners z e =>
    rw [e]
    exact square_corner_bound _ _ _ _ _ _ _ z.first (by simpa [show (1:ℝ)+1=2 by norm_num] using z.second) z.projection

/-- The cases of Sections 3 and 5–7, with lengths of the relevant
paths, face perimeters and area data as inputs. -/
inductive WideCases (L : ℝ) : Prop where
  | interior (p q r s : ℝ) (h : p+q+r+s = 2*L) (hp : √(2*π) ≤ p)
      (hrest : (1 ≤ q ∧ √(π/2) ≤ r ∧ √(π/2) ≤ s) ∨
        ∃ v : ℝ, 4-(2-v) ≤ q+r ∧ √π ≤ s+v)
  | paths (a b c : ℝ) (h : L = a+b+c) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
  | yBothVertical (y d : ℝ) (h : L = y+d) (hy : 2 ≤ y) (hd : 1 ≤ d)
  | yEnd (b t e d x h A : ℝ) (eq : L = b+t+e+d)
      (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (ha : 1 ≤ A) (hb : h ≤ b) (ht : 1-h ≤ t)
      (he : x ≤ e) (hd : 1 ≤ d) (hp : √(π/2) ≤ b+e) (hq : √(π/2) ≤ t+e)
      (span : C h + |x-A| ≤ b+t)
  | yHorizontal (b t d h : ℝ) (eq : L = b+t+d)
      (hh : 0 ≤ h) (hh' : h ≤ 1) (ht : 1-h ≤ t) (hd : 1 ≤ d)
      (hb : √π ≤ b) (ha : 1/2+2*F h ≤ b)
  | yAdjacent (y d : ℝ) (eq : L = y+d) (hy : 2*√(π/2)+√π ≤ 2*y) (hd : 1 ≤ d)
  | missingHorizontal (h : 2+√π+2*√(π/2) ≤ 2*L)
  | corners (z : OppositeCorners 2) (h : L = z.p+z.q+z.e)
  | twoRight (b₁ b₂ e : ℝ)
      (h₁ : π/4+3/2+b₁ ≤ L) (h₂ : π/4+3/2+b₂ ≤ L)
      (hp : √π ≤ b₁+b₂+e) (he : 2*√(π/2)+e ≤ L ∨ 1+√π+e ≤ L)
  | threeTop (e : ℝ) (h₁ : √π+1+e ≤ L) (h₂ : 1+√(2*π) ≤ L+e)
  | topAndCorner (p q : ℝ) (h : p+q ≤ L) (hp : √π ≤ p) (hq : √(π/2) ≤ q)
  | topAndBottom (p q : ℝ) (h : p+q ≤ L) (hp : √π ≤ p) (hq : √π ≤ q)
  | mixed (z : MixedGeometry Fp) (h : L = z.L)
  | ends (z : EndGeometry) (h : L = z.L)

theorem WideCases.lower {L : ℝ} (h : WideCases L) : wideLength ≤ L := by
  cases h with
  | interior p q r s e hp rest => exact (wide_interior_excluded e hp rest).le
  | yEnd b t e d x h A eq h₀ h₁ ha hb ht he hd hp hq span =>
    rw [eq]
    exact (wide_Y_end h₀ h₁ ha hb ht he hd hp hq span).le
  | yHorizontal b t d h eq hh hh' ht hd hb ha =>
    rw [eq]
    exact (wide_Y_horizontal hh hh' ht hd hb ha).le
  | corners z e =>
    rw [e]
    exact (wide_corner_bound _ _ _ _ _ _ _ z.first (by simpa [show (2:ℝ)+1=3 by norm_num] using z.second) z.projection).le
  | twoRight _ _ _ h₁ h₂ hp he => exact (wide_two_right h₁ h₂ hp he).le
  | threeTop _ h₁ h₂ => exact (wide_three_top h₁ h₂).le
  | mixed z e => exact e.symm ▸ (mixed_lower z).le
  | ends z e => exact e.symm ▸ z.lower_all
  | _ => linarith [wide_bounds.2, sqrt_pi_bounds.1,sqrt_half_pi_bounds.1]

end
end Ritangle2020
