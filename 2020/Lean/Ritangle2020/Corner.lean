module

public import Ritangle2020.Problem
public import Ritangle2020.Constants
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# The marked corner argument

Section 4 of the paper. Work with outward normal vectors multiplied by
speed. This avoids division by the speed on stationary parts of the curve.
-/
namespace Ritangle2020
open Set MeasureTheory
open scoped InnerProductSpace
noncomputable section

def cornerB : ℝ := 1 / Real.sqrt 2

/-- Intersection of the four unit discs, in Cartesian coordinates. -/
def cornerW : Set Plane :=
  {p | (|p 0| + cornerB)^2 + (p 1)^2 ≤ 1 ∧ (p 0)^2 + (|p 1| + cornerB)^2 ≤ 1}

def cornerSupport (n : Plane) : ℝ :=
  sSup ((fun w : Plane => ⟪w, n⟫_ℝ) '' cornerW)

private theorem b_pos : 0 < cornerB := by unfold cornerB; positivity

private theorem b_sq : cornerB^2 = 1/2 := by
  unfold cornerB
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem cornerW_zero : 0 ∈ cornerW := by
  norm_num [cornerW, b_sq]

theorem cornerW_closed : IsClosed cornerW := by
  have c₀ : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 _ 0
  have c₁ : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 _ 1
  exact (isClosed_le (show Continuous (fun p : Plane => (|p 0| + cornerB)^2 + (p 1)^2) by fun_prop)
    continuous_const).inter (isClosed_le (show Continuous (fun p : Plane => (p 0)^2 +
    (|p 1| + cornerB)^2) by fun_prop) continuous_const)

private theorem plane_norm (w : Plane) : ‖w‖^2 = (w 0)^2 + (w 1)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem cornerW_norm_le {w : Plane} (hw : w ∈ cornerW) : ‖w‖ ≤ 1 := by
  have h : (w 0)^2 ≤ (|w 0| + cornerB)^2 := by
    nlinarith [sq_abs (w 0), abs_nonneg (w 0), b_pos]
  nlinarith [plane_norm w, hw.1]

theorem cornerW_compact : IsCompact cornerW := by
  refine (isCompact_closedBall (0:Plane) 1).of_isClosed_subset cornerW_closed ?_
  intro w hw
  simpa using cornerW_norm_le hw

theorem cornerW_reflect (w z : Plane) (h0 : |w 0| = |z 0|) (h1 : |w 1| = |z 1|) :
    w ∈ cornerW ↔ z ∈ cornerW := by
  simp only [cornerW, mem_ofPred_eq, h0, h1, ← sq_abs (w 0), ← sq_abs (w 1), sq_abs (z 0), sq_abs (z 1)]

private theorem cornerSupport_attained (n : Plane) :
    ∃ w ∈ cornerW, cornerSupport n = ⟪w, n⟫_ℝ := by
  have h : Continuous (fun w : Plane => ⟪w,n⟫_ℝ) := by fun_prop
  obtain ⟨w, hw, hmax⟩ := cornerW_compact.exists_isMaxOn ⟨_, cornerW_zero⟩ h.continuousOn
  refine ⟨w, hw, csSup_eq_of_forall_le_of_forall_lt_exists_gt
    (Set.image_nonempty.mpr ⟨_, cornerW_zero⟩) ?_ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hmax hv
  · intro y hy
    exact ⟨_, ⟨w, hw, rfl⟩, hy⟩

theorem le_cornerSupport (n w : Plane) (hw : w ∈ cornerW) :
    ⟪w,n⟫_ℝ ≤ cornerSupport n := by
  refine le_csSup ?_ ⟨w, hw, rfl⟩
  exact (cornerW_compact.image (by fun_prop : Continuous (fun w : Plane => ⟪w,n⟫_ℝ))).bddAbove

theorem cornerSupport_lipschitz : LipschitzWith 1 cornerSupport := by
  have h (n m : Plane) : cornerSupport n - cornerSupport m ≤ ‖n-m‖ := by
    obtain ⟨w, hw, eq⟩ := cornerSupport_attained n
    rw [eq]
    calc
      _ ≤ ⟪w,n⟫_ℝ - ⟪w,m⟫_ℝ := sub_le_sub_left (le_cornerSupport m w hw) _
      _ = ⟪w,n-m⟫_ℝ := (inner_sub_right _ _ _).symm
      _ ≤ ‖w‖ * ‖n-m‖ := real_inner_le_norm _ _
      _ ≤ ‖n-m‖ := mul_le_of_le_one_left (norm_nonneg _) (cornerW_norm_le hw)
  refine LipschitzWith.of_dist_le_mul fun n m => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  exact ⟨by rw [← norm_sub_rev]; linarith [h m n], h n m⟩

/-- Translation by either positive coordinate vector of length b places W in the unit disc. -/
theorem cornerW_translated {w : Plane} (hw : w ∈ cornerW) (i : Fin 2) :
    ‖w + EuclideanSpace.single i cornerB‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [plane_norm]
  fin_cases i
  · simp
    nlinarith [hw.1, sq_abs (w 0), mul_le_mul_of_nonneg_left (le_abs_self (w 0)) b_pos.le]
  · simp
    nlinarith [hw.2, sq_abs (w 1), mul_le_mul_of_nonneg_left (le_abs_self (w 1)) b_pos.le]

/-- The support function inequality with an arbitrary, possibly non-unit, normal. -/
theorem corner_support_le (n : Plane) (i : Fin 2) :
    cornerSupport n + cornerB * n i ≤ ‖n‖ := by
  obtain ⟨w, hw, eq⟩ := cornerSupport_attained n
  rw [eq]
  calc
    _ = ⟪w + EuclideanSpace.single i cornerB,n⟫_ℝ := by
      rw [inner_add_left]
      simp [PiLp.inner_apply, mul_comm]
    _ ≤ ‖w + EuclideanSpace.single i cornerB‖ * ‖n‖ := real_inner_le_norm _ _
    _ ≤ ‖n‖ := mul_le_of_le_one_left (norm_nonneg _) (cornerW_translated hw i)

/-- The support function is unchanged by either coordinate reflection. -/
theorem corner_support_reflect (n m : Plane) (h₀ : |n 0| = |m 0|) (h₁ : |n 1| = |m 1|) :
    cornerSupport n = cornerSupport m := by
  have aux (x y : Plane) (hx : |x 0| = |y 0|) (hy : |x 1| = |y 1|) :
      cornerSupport x ≤ cornerSupport y := by
    obtain ⟨w, hw, eq⟩ := cornerSupport_attained x
    let z : Plane := WithLp.toLp 2 ![if x 0 = y 0 then w 0 else -w 0,
      if x 1 = y 1 then w 1 else -w 1]
    have hz : z ∈ cornerW := (cornerW_reflect w z (by simp [z]; split <;> simp) (by simp [z]; split <;> simp)).mp hw
    rw [eq]
    apply le_trans _ (le_cornerSupport y z hz)
    have a (u v r : ℝ) (h : |u| = |v|) : u*r = v*(if u = v then r else -r) := by
      split
      · simp_all
      · rcases abs_eq_abs.mp h with h' | h'
        · contradiction
        · rw [h']
          ring
    simp [PiLp.inner_apply, Fin.sum_univ_two, z, a _ _ (w 0) hx, a _ _ (w 1) hy]
  exact le_antisymm (aux n m h₀ h₁) (aux m n h₀.symm h₁.symm)

/-- Normal times speed on one portion of a rectifiable crosscut.
Its integral is a rotated displacement. The weighted integral is the
corresponding contribution to the anisotropic perimeter. -/
structure CornerArc where
  normal : ℝ → Plane
  start : ℝ
  finish : ℝ
  order : start ≤ finish
  integrable : IntervalIntegrable normal volume start finish

def CornerArc.length (a : CornerArc) : ℝ :=
  ∫ t in a.start..a.finish, ‖a.normal t‖

def CornerArc.weight (a : CornerArc) : ℝ :=
  ∫ t in a.start..a.finish, cornerSupport (a.normal t)

def CornerArc.flux (a : CornerArc) (i : Fin 2) : ℝ :=
  ∫ t in a.start..a.finish, a.normal t i

theorem CornerArc.bound (a : CornerArc) (i : Fin 2) :
    a.weight + cornerB * a.flux i ≤ a.length := by
  have h : IntervalIntegrable (fun t => cornerSupport (a.normal t)) volume a.start a.finish := by
    apply intervalIntegrable_iff.mpr
    refine a.integrable.def'.norm.mono' (cornerSupport_lipschitz.continuous.comp_aestronglyMeasurable
      a.integrable.def'.aestronglyMeasurable) ?_
    apply Filter.Eventually.of_forall
    intro t
    have h₀ : cornerSupport 0 = 0 := by
      obtain ⟨w, _, hw⟩ := cornerSupport_attained 0
      simp [hw]
    simpa [h₀] using cornerSupport_lipschitz.dist_le_mul (a.normal t) 0
  have h' : IntervalIntegrable (fun t => a.normal t i) volume a.start a.finish :=
    intervalIntegrable_iff.mpr ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).integrable_comp
      a.integrable.def')
  unfold weight flux length
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h (h'.const_mul _)]
  exact intervalIntegral.integral_mono_on a.order (h.add (h'.const_mul _)) a.integrable.norm
    (fun t _ => corner_support_le (a.normal t) i)

/-- The reflected weighted perimeter lower bound, before dividing by four. -/
def ReflectedBound (a₁ a₂ : CornerArc) (A : ℝ) : Prop :=
  2 * Real.sqrt (k^2 * (4*A)) ≤ 4 * (a₁.weight + a₂.weight)

theorem corner_path_bound (a₁ a₂ : CornerArc) (A x y : ℝ) (_hA : 0 ≤ A)
    (hy : a₁.flux 0 = y) (hx : a₂.flux 1 = x) (hw : ReflectedBound a₁ a₂ A) :
    cornerB * (x+y) + k * Real.sqrt A ≤ a₁.length + a₂.length := by
  unfold ReflectedBound at hw
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by norm_num] at hw
  have h₁ := a₁.bound 0
  have h₂ := a₂.bound 1
  rw [hy] at h₁
  rw [hx] at h₂
  linarith

/-- The two corner bounds and the signed projection of the joining segment. -/
theorem corner_pair_bound (a x₁ y₁ x₂ y₂ p q e : ℝ) (ha : 0 ≤ a)
    (hp : cornerB * (x₁+y₁) + k * Real.sqrt (a/4) ≤ p)
    (hq : cornerB * (a+1-x₂-y₂) + k * Real.sqrt (a/4) ≤ q)
    (he : cornerB * (x₂-x₁+y₂-y₁) ≤ e) :
    (a+1) / Real.sqrt 2 + k * Real.sqrt a ≤ p + q + e := by
  rw [Real.sqrt_div ha, show Real.sqrt 4 = 2 by norm_num] at hp hq
  unfold cornerB at hp hq he
  rw [div_eq_mul_inv]; rw [one_div] at hp hq he
  linarith

theorem square_corner_bound (x₁ y₁ x₂ y₂ p q e : ℝ)
    (hp : cornerB * (x₁+y₁) + k * Real.sqrt (1/4) ≤ p)
    (hq : cornerB * (2-x₂-y₂) + k * Real.sqrt (1/4) ≤ q)
    (he : cornerB * (x₂-x₁+y₂-y₁) ≤ e) :
    squareLength ≤ p + q + e := by
  have h := corner_pair_bound 1 x₁ y₁ x₂ y₂ p q e zero_le_one hp (by rw [show (1:ℝ)+1 = 2 by norm_num]; exact hq) he
  rw [Real.sqrt_one, mul_one, show (1:ℝ)+1=2 by norm_num, show (2:ℝ)/Real.sqrt 2 = Real.sqrt 2 by
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]] at h
  exact h

theorem wide_corner_bound (x₁ y₁ x₂ y₂ p q e : ℝ)
    (hp : cornerB * (x₁+y₁) + k * Real.sqrt (2/4) ≤ p)
    (hq : cornerB * (3-x₂-y₂) + k * Real.sqrt (2/4) ≤ q)
    (he : cornerB * (x₂-x₁+y₂-y₁) ≤ e) :
    wideLength < p + q + e := by
  have h := corner_pair_bound 2 x₁ y₁ x₂ y₂ p q e (by norm_num) hp
    (by rw [show (2:ℝ)+1 = 3 by norm_num]; exact hq) he
  rw [show (2:ℝ)+1 = 3 by norm_num] at h
  exact rectangle_corner_gap.trans_le h

/-- Closed unit discs centred on both signs of the two coordinate axes. -/
theorem cornerW_discs :
    cornerW = ⋂ i : Fin 2, (Metric.closedBall (EuclideanSpace.single i cornerB) 1 ∩
      Metric.closedBall (-EuclideanSpace.single i cornerB) 1) := by
  ext w
  simp only [mem_iInter, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm,
    sub_neg_eq_add]
  constructor
  · intro hw i
    refine ⟨?_, cornerW_translated hw i⟩
    apply le_of_sq_le_sq _ zero_le_one
    rw [plane_norm]
    fin_cases i
    · simp
      nlinarith [hw.1, sq_abs (w 0), mul_le_mul_of_nonneg_left (neg_le_abs (w 0)) b_pos.le]
    · simp
      nlinarith [hw.2, sq_abs (w 1), mul_le_mul_of_nonneg_left (neg_le_abs (w 1)) b_pos.le]
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have hp (v : Plane) (hv : ‖v‖ ≤ 1) : (v 0)^2 + (v 1)^2 ≤ 1 := by
      rw [← plane_norm]
      nlinarith [norm_nonneg v]
    have hx := hp _ h₀.1
    have hx' := hp _ h₀.2
    have hy := hp _ h₁.1
    have hy' := hp _ h₁.2
    simp at hx hx' hy hy'
    constructor
    · rcases le_total 0 (w 0) with ha|ha
      · rwa [abs_of_nonneg ha]
      · rw [abs_of_nonpos ha]
        nlinarith
    · rcases le_total 0 (w 1) with ha|ha
      · rwa [abs_of_nonneg ha]
      · rw [abs_of_nonpos ha]
        nlinarith

theorem cornerW_convex : Convex ℝ cornerW := by
  rw [cornerW_discs]
  exact convex_iInter fun i => (convex_closedBall _ _).inter (convex_closedBall _ _)

theorem cornerW_interior : (0:Plane) ∈ interior cornerW := by
  let V : Set Plane := {p | (|p 0| + cornerB)^2 + (p 1)^2 < 1 ∧ (p 0)^2 + (|p 1| + cornerB)^2 < 1}
  have c₀ : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 _ 0
  have c₁ : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 _ 1
  have he : IsOpen V := (isOpen_lt
    (show Continuous (fun p : Plane => (|p 0| + cornerB)^2 + (p 1)^2) by fun_prop)
      continuous_const).inter (isOpen_lt (show Continuous (fun p : Plane => (p 0)^2 +
      (|p 1| + cornerB)^2) by fun_prop) continuous_const)
  have hv : V ⊆ cornerW := fun _ h => ⟨h.1.le, h.2.le⟩
  exact interior_maximal hv he (by norm_num [V, b_sq])

theorem cornerW_closure : closure (interior cornerW) = cornerW := by
  rw [cornerW_convex.closure_interior_eq_closure_of_nonempty_interior ⟨_, cornerW_interior⟩,
    cornerW_closed.closure_eq]

/-- Orthogonal projection in the direction (1,1)/√2 for a joining arc. -/
theorem corner_projection (x y : ℝ) (e : ℝ) (h : Real.sqrt (x^2+y^2) ≤ e) :
    cornerB*(x+y) ≤ e := by
  refine le_trans ?_ h
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, b_sq]
  nlinarith [sq_nonneg (x-y)]

end
end Ritangle2020
