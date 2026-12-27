module

public import Ritangle2020.TreeEstimates
public import Ritangle2020.Cases

@[expose] public section

/-! The Y and a separate path in the wide rectangle. -/
namespace Ritangle2020.ReducedGraph.OrderedArms
open Set Real Side
noncomputable section

variable {D : Dissection 2} {R : ReducedGraph D}
    (A : R.OrderedArms 3) (hwall : R.WallContact) (x : R.InteriorVertex)
    (hx : ∀ i, A.branch i = x) (B : R.OrderedCut)

private theorem tripod_bottom_arm (i : Fin 3) (hi : A.side i = bottom) :
    -(A.p i).moment + F ((A.branch i).val 1) ≤ A.len i ∧
    (A.p i).moment + F ((A.branch i).val 1) ≤ A.len i := by
  let P := (A.arm i).P
  let p := P.reverse.coords
  have h₀ : p.s 0 = 0 := by
    change P.reverse.start 1 = _
    rw [Curve.reverse_start, A.arm_finish]
    exact (bottom_values (hi ▸ A.on i)).1
  have h₁ : p.s 1 = (A.branch i).val 1 := by
    change P.reverse.finish 1 = _
    rw [Curve.reverse_finish, A.arm_start]
  have hb : ∀ t ∈ Icc (0:ℝ) 1, p.s t ∈ Icc 0 1 := by
    intro t ht
    exact (A.arm_rect i (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2.2
  have h := p.unweighted h₀ hb
  have h' := (p.flipZ 0).unweighted h₀ hb
  rw [MixedPath.flipZ_length, MixedPath.flipZ_moment] at h'
  change -p.moment + F (p.s 1) ≤ p.length at h'
  rw [h₁] at h h'
  change P.reverse.moment + _ ≤ P.reverse.length at h
  change -P.reverse.moment + _ ≤ P.reverse.length at h'
  rw [Curve.reverse_moment, Curve.reverse_length] at h h'
  rw [neg_neg] at h'
  exact ⟨h,h'⟩

private theorem tripod_top_arm (i : Fin 3) (hi : A.side i = top) :
    ((A.p i).moment - ((A.p i).z 1 - (A.branch i).val 0)) + F (1 - (A.branch i).val 1) ≤
      A.len i ∧
    -((A.p i).moment - ((A.p i).z 1 - (A.branch i).val 0)) + F (1 - (A.branch i).val 1) ≤
      A.len i := by
  let P := (A.arm i).P
  let p := P.reverse.coords
  have h₀ : (p.flipS 1).s 0 = 0 := by
    change 1 - P.reverse.start 1 = _
    rw [Curve.reverse_start, A.arm_finish, (top_values (hi ▸ A.on i)).1, sub_self]
  have h₁ : (p.flipS 1).s 1 = 1 - (A.branch i).val 1 := by
    change 1 - P.reverse.finish 1 = _
    rw [Curve.reverse_finish, A.arm_start]
  have hb : ∀ t ∈ Icc (0:ℝ) 1, (p.flipS 1).s t ∈ Icc 0 1 := by
    intro t ht
    have h := (A.arm_rect i (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2.2
    change 1 - (A.arm i).P.f (1-t) 1 ∈ Icc 0 1
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have h := (p.flipS 1).unweighted h₀ hb
  have h' := ((p.flipS 1).flipZ 0).unweighted h₀ hb
  rw [MixedPath.flipZ_length, MixedPath.flipZ_moment] at h'
  change -(p.flipS 1).moment + F ((p.flipS 1).s 1) ≤ (p.flipS 1).length at h'
  rw [h₁, MixedPath.flipS_length, MixedPath.flipS_moment] at h h'
  change 1 * (P.reverse.finish 0 - P.reverse.start 0) - P.reverse.moment + _ ≤ P.reverse.length at h
  change -(1 * (P.reverse.finish 0 - P.reverse.start 0) - P.reverse.moment) + _ ≤ P.reverse.length at h'
  rw [Curve.reverse_moment, Curve.reverse_length, Curve.reverse_finish, Curve.reverse_start,
    A.arm_start, one_mul] at h h'
  change (A.branch i).val 0 - (A.p i).z 1 - -(A.p i).moment + _ ≤ A.len i at h
  change -((A.branch i).val 0 - (A.p i).z 1 - -(A.p i).moment) + _ ≤ A.len i at h'
  exact ⟨by linarith, by linarith⟩


include hwall hx

private theorem tripod_same {i j : Fin 3} (hij : i < j) (he : A.side i = A.side j) :
    √π ≤ A.len i + A.len j := by
  have h := A.pair_same_wall hwall hij he
  rw [A.pair_same ((hx i).trans (hx j).symm), show 2 * π * (2/4) = π by ring] at h
  exact h

private theorem tripod_corner {i j : Fin 3} (hij : i < j)
    (he : (A.side i).index + 1 = (A.side j).index) :
    √(π/2) ≤ A.len i + A.len j := by
  have h := A.pair_corner hwall hij he
  rw [A.pair_same ((hx i).trans (hx j).symm), show π * (2/4) = π/2 by ring] at h
  exact h

private theorem tripod_across {i j : Fin 3} (hij : i < j)
    (hi : A.side i = bottom) (hj : A.side j = left) :
    √(π/2) ≤ A.len i + A.len j := by
  have h := A.across hwall hij hi hj
  rw [A.pair_same ((hx i).trans (hx j).symm), show π * (2/4) = π/2 by ring] at h
  exact h

omit hx in
private theorem tripod_area {i j : Fin 3} (hij : i < j) :
    1/2 ≤ (A.between hwall hij).area := by
  have h := A.area hwall hij
  have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  exact le_trans (by linarith) h

omit hx in
private theorem tripod_rest {i j : Fin 3} (hij : i < j) (h : j.val = i.val + 1) :
    1 ≤ 2 - (A.between hwall hij).area := by
  have h' := (A.route i j hij.ne).area_bounds hwall _ _ (A.leaf_param i).symm
    (A.leaf_param j).symm (A.param.injective.ne hij.ne)
  rw [R.gap_count A.U A.param A.ordered j i, ite_eq_right hij.not_gt, gap_end,
    ite_eq_left (show A.param i < A.param j from A.ordered hij),
    show 3 - j.val + i.val = 2 by omega] at h'
  change 1 ≤ 2 - ((A.route i j hij.ne).P.moment -
    (wallPrimitive 2 (A.param j).val - wallPrimitive 2 (A.param i).val))
  linarith [h'.2]

private theorem tripod_bottom {i j : Fin 3} (hij : i < j)
    (hi : A.side i = bottom) (hj : A.side j = bottom) :
    1/2 + 2 * F (x.val 1) ≤ A.len i + A.len j := by
  have h := A.tripod_area hwall hij
  change 1/2 ≤ (A.route i j hij.ne).P.moment -
    (wallPrimitive 2 (A.s j) - wallPrimitive 2 (A.s i)) at h
  rw [A.pair_moment hij ((hx i).trans (hx j).symm),
    (bottom_values (hj ▸ A.on j)).2, (bottom_values (hi ▸ A.on i)).2] at h
  have h₁ := (A.tripod_bottom_arm i hi).1
  have h₂ := (A.tripod_bottom_arm j hj).2
  rw [hx] at h₁ h₂
  linarith

private theorem tripod_top {i j : Fin 3} (hij : i < j)
    (hi : A.side i = top) (hj : A.side j = top) :
    1/2 + 2 * F (1 - x.val 1) ≤ A.len i + A.len j := by
  have h := A.tripod_area hwall hij
  change 1/2 ≤ (A.route i j hij.ne).P.moment -
    (wallPrimitive 2 (A.s j) - wallPrimitive 2 (A.s i)) at h
  rw [A.pair_moment hij ((hx i).trans (hx j).symm),
    (top_values (hj ▸ A.on j)).2, (top_values (hi ▸ A.on i)).2, ← A.finish_x, ← A.finish_x] at h
  have h₁ := (A.tripod_top_arm i hi).2
  have h₂ := (A.tripod_top_arm j hj).1
  rw [hx] at h₁ h₂
  linarith

omit hwall hx in
private theorem tripod_height : 0 ≤ x.val 1 ∧ x.val 1 ≤ 1 :=
  (interior_subset x.property.2).2.2

omit hwall in
private theorem tripod_bottom_distance {i : Fin 3} (hi : A.side i = bottom) :
    x.val 1 ≤ A.len i := by
  have h := (A.p i).height_abs
  rw [A.start_y, hx, A.finish_y, (bottom_values (hi ▸ A.on i)).1] at h
  exact (show x.val 1 ≤ |(0:ℝ) - x.val 1| by linarith [neg_le_abs ((0:ℝ) - x.val 1)]).trans h

omit hwall in
private theorem tripod_top_distance {i : Fin 3} (hi : A.side i = top) :
    1 - x.val 1 ≤ A.len i := by
  have h := (A.p i).height_abs
  rw [A.start_y, hx, A.finish_y, (top_values (hi ▸ A.on i)).1] at h
  exact (le_abs_self _).trans h

omit hwall in
private theorem tripod_left_distance {i : Fin 3} (hi : A.side i = left) :
    x.val 0 ≤ A.len i := by
  have h := (A.p i).projection_abs
  rw [A.start_x, hx, A.finish_x, (left_values (hi ▸ A.on i)).1] at h
  exact (show x.val 0 ≤ |(0:ℝ) - x.val 0| by linarith [neg_le_abs ((0:ℝ) - x.val 0)]).trans h

omit hwall in
private theorem tripod_right_distance {i : Fin 3} (hi : A.side i = right) :
    2 - x.val 0 ≤ A.len i := by
  have h := (A.p i).projection_abs
  rw [A.start_x, hx, A.finish_x, (right_values (hi ▸ A.on i)).1] at h
  exact (le_abs_self _).trans h

private theorem tripod_span {i j : Fin 3} (hij : i < j) (hi : A.side i = bottom)
    (hj : A.side j = top) :
    C (x.val 1) + |x.val 0 - (2 - (A.between hwall hij).area)| ≤ A.len i + A.len j := by
  have h := A.span hwall hij hi hj ((hx i).trans (hx j).symm)
  rw [hx] at h
  exact h

private theorem tripod_left_end (h₀ : A.side 0 = bottom) (h₁ : A.side 1 = top)
    (h₂ : A.side 2 = left) : wideLength < A.total R + B.arm.P.length := by
  have hd := B.lower hwall
  rw [wide_basic] at hd
  have h := A.tripod_span hwall x hx (by decide : (0:Fin 3) < 1) h₀ h₁
  have hp := A.tripod_across hwall x hx (by decide : (0:Fin 3) < 2) h₀ h₂
  have hq := A.tripod_corner hwall x hx (by decide : (1:Fin 3) < 2) (by rw [h₁, h₂]; rfl)
  have he := wide_Y_end (tripod_height x).1 (tripod_height x).2
    (A.tripod_rest hwall (by decide : (0:Fin 3) < 1) rfl)
    (A.tripod_bottom_distance x hx h₀) (A.tripod_top_distance x hx h₁)
    (A.tripod_left_distance x hx h₂) hd hp hq h
  rw [A.len_sum_three]
  exact he

private theorem tripod_right_end (h₀ : A.side 0 = bottom) (h₁ : A.side 1 = right)
    (h₂ : A.side 2 = top) : wideLength < A.total R + B.arm.P.length := by
  have hd := B.lower hwall
  rw [wide_basic] at hd
  have h := A.tripod_span hwall x hx (by decide : (0:Fin 3) < 2) h₀ h₂
  have hA : 1 ≤ (A.between hwall (by decide : (0:Fin 3) < 2)).area := by
    have h' := A.area hwall (by decide : (0:Fin 3) < 2)
    norm_num at h'
    linarith
  rw [show x.val 0 - (2 - (A.between hwall (by decide : (0:Fin 3) < 2)).area) =
    -(2 - x.val 0 - (A.between hwall (by decide : (0:Fin 3) < 2)).area) by ring, abs_neg] at h
  have hp := A.tripod_corner hwall x hx (by decide : (0:Fin 3) < 1) (by rw [h₀,h₁]; rfl)
  have hq := A.tripod_corner hwall x hx (by decide : (1:Fin 3) < 2) (by rw [h₁,h₂]; rfl)
  have he := wide_Y_end (tripod_height x).1 (tripod_height x).2 hA
    (A.tripod_bottom_distance x hx h₀) (A.tripod_top_distance x hx h₂)
    (A.tripod_right_distance x hx h₁) hd hp (by rw [add_comm]; exact hq) h
  rw [A.len_sum_three]
  linarith

private theorem tripod_lower_repeat (h :
    (A.side 0 = A.side 1 ∨ A.side 1 = A.side 2) ∧
     (A.side 0 = A.side 2 ∨ (A.side 0).index + 1 = (A.side 2).index)) :
    wideLength < A.total R + B.arm.P.length := by
  have hd := B.lower hwall
  rw [wide_basic] at hd
  have h₀ := A.basic_pair hwall (by decide : (0:Fin 3) < 1)
  have h₁ := A.basic_pair hwall (by decide : (1:Fin 3) < 2)
  rw [wide_basic, A.pair_same ((hx 0).trans (hx 1).symm)] at h₀
  rw [wide_basic, A.pair_same ((hx 1).trans (hx 2).symm)] at h₁
  have h₂ : √(π/2) ≤ A.len 0 + A.len 2 := by
    rcases h.2 with h' | h'
    · exact (show √(π/2) ≤ √π by linarith [sqrt_half_pi_bounds.2, sqrt_pi_bounds.1]).trans
        (A.tripod_same hwall x hx (by decide : (0:Fin 3) < 2) h')
    · exact A.tripod_corner hwall x hx (by decide : (0:Fin 3) < 2) h'
  rw [A.len_sum_three]
  rcases h.1 with h' | h'
  · linarith [A.tripod_same hwall x hx (by decide : (0:Fin 3) < 1) h',
      sqrt_half_pi_bounds.1, sqrt_pi_bounds.1, wide_bounds.2]
  · linarith [A.tripod_same hwall x hx (by decide : (1:Fin 3) < 2) h',
      sqrt_half_pi_bounds.1, sqrt_pi_bounds.1, wide_bounds.2]

private theorem tripod_wrap (h₀ : A.side 0 = bottom) (h₂ : A.side 2 = left)
    (h₁ : A.side 1 = bottom ∨ A.side 1 = left) :
    wideLength < A.total R + B.arm.P.length := by
  have hd := B.lower hwall
  rw [wide_basic] at hd
  have h := A.tripod_across hwall x hx (by decide : (0:Fin 3) < 2) h₀ h₂
  rw [A.len_sum_three]
  rcases h₁ with h₁ | h₁
  · have h' := A.tripod_across hwall x hx (by decide : (1:Fin 3) < 2) h₁ h₂
    linarith [A.tripod_same hwall x hx (by decide : (0:Fin 3) < 1) (h₀.trans h₁.symm),
      sqrt_half_pi_bounds.1, sqrt_pi_bounds.1, wide_bounds.2]
  · have h' := A.tripod_across hwall x hx (by decide : (0:Fin 3) < 1) h₀ h₁
    linarith [A.tripod_same hwall x hx (by decide : (1:Fin 3) < 2) (h₁.trans h₂.symm),
      sqrt_half_pi_bounds.1, sqrt_pi_bounds.1, wide_bounds.2]

private theorem tripod_vertical {i j : Fin 3} (hij : i < j)
    (hi : A.side i = right) (hj : A.side j = left) :
    wideLength < A.total R + B.arm.P.length := by
  have hd := B.lower hwall
  rw [wide_basic] at hd
  have h := A.pair_horizontal hwall hij hi hj
  rw [A.pair_same ((hx i).trans (hx j).symm)] at h
  rw [A.len_sum_three]
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · change 2 ≤ A.len 0 + A.len 1 at h
    linarith [A.len_nonneg 2, wide_bounds.2]
  · change 2 ≤ A.len 0 + A.len 2 at h
    linarith [A.len_nonneg 1, wide_bounds.2]
  · change 2 ≤ A.len 1 + A.len 2 at h
    linarith [A.len_nonneg 0, wide_bounds.2]

private theorem tripod_bottom_pair (h₀ : A.side 0 = bottom) (h₁ : A.side 1 = bottom)
    (h₂ : A.side 2 = top) : wideLength < A.total R + B.arm.P.length := by
  have hd := B.lower hwall
  rw [wide_basic] at hd
  rw [A.len_sum_three]
  exact wide_Y_horizontal (tripod_height x).1 (tripod_height x).2
    (A.tripod_top_distance x hx h₂) hd
    (A.tripod_same hwall x hx (by decide : (0:Fin 3) < 1) (h₀.trans h₁.symm))
    (A.tripod_bottom hwall x hx (by decide : (0:Fin 3) < 1) h₀ h₁)

private theorem tripod_top_pair (h₀ : A.side 0 = bottom) (h₁ : A.side 1 = top)
    (h₂ : A.side 2 = top) : wideLength < A.total R + B.arm.P.length := by
  have hd := B.lower hwall
  rw [wide_basic] at hd
  rw [A.len_sum_three, add_assoc (A.len 0) (A.len 1) (A.len 2), add_comm (A.len 0)]
  have hh := tripod_height x
  exact wide_Y_horizontal (h := 1 - x.val 1) (b := A.len 1 + A.len 2) (t := A.len 0) (by linarith [hh.2]) (by linarith [hh.1])
    (by rw [sub_sub_cancel]; exact A.tripod_bottom_distance x hx h₀) hd
    (A.tripod_same hwall x hx (by decide : (1:Fin 3) < 2) (h₁.trans h₂.symm))
    (A.tripod_top hwall x hx (by decide : (1:Fin 3) < 2) h₁ h₂)

/-- The wide rectangle cannot attain the candidate length with a tripod and
a separate path. The three contacts are ordered in boundary parameter. -/
theorem wide_tripod : wideLength ≤ A.total R + B.arm.P.length := by
  have h₀ := A.side_mono (show (0:Fin 3) ≤ 1 by decide)
  have h₁ := A.side_mono (show (1:Fin 3) ≤ 2 by decide)
  apply le_of_lt
  cases ha : A.side 0 <;> cases hb : A.side 1 <;> cases hc : A.side 2 <;>
    simp [ha,hb,hc,Side.index] at h₀ h₁
  all_goals first
    | exact A.tripod_left_end hwall x hx B ha hb hc
    | exact A.tripod_right_end hwall x hx B ha hb hc
    | exact A.tripod_bottom_pair hwall x hx B ha hb hc
    | exact A.tripod_top_pair hwall x hx B ha hb hc
    | exact A.tripod_vertical hwall x hx B (by decide : (0:Fin 3) < 2) ha hc
    | exact A.tripod_vertical hwall x hx B (by decide : (1:Fin 3) < 2) hb hc
    | exact A.tripod_wrap hwall x hx B ha hc (Or.inl hb)
    | exact A.tripod_wrap hwall x hx B ha hc (Or.inr hb)
    | exact A.tripod_lower_repeat hwall x hx B (by simp [ha,hb,hc,Side.index])

end
end Ritangle2020.ReducedGraph.OrderedArms
