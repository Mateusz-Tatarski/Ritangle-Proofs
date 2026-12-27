module

public import Ritangle2020.TreeEstimates
public import Ritangle2020.CornerWulff
public import Ritangle2020.Cases

@[expose] public section

/-! The four-leaf estimate when each wall carries a leaf. -/

namespace Ritangle2020.ReducedGraph.OrderedArms
open Set Real Side
noncomputable section

variable {a : ℝ} {D : Dissection a} {R : ReducedGraph D} (A : R.OrderedArms 4)
  (hwall : R.WallContact)

/-- Orient the two arms from the horizontal wall towards the vertical wall.
Reflect the coordinates to put the corner at the origin. -/
private theorem corner_estimate (p q : MixedPath) (ha : 0 < a) (x y : ℝ)
    (hbottom : p.s 0 = 0) (hleft : q.z 1 = 0)
    (hx : p.z 1 = x) (hy : p.s 1 = y) (hx' : q.z 0 = x) (hy' : q.s 0 = y)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ p.s t) (hq : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ q.s t)
    (hm : p.moment + q.moment = -(a/4)) :
    cornerB * (x+y) + k * √(a/4) ≤ p.length + q.length := by
  rw [← hx, ← hy]
  exact corner_bound_signed_area p.hz p.hs q.hz q.hs hbottom hleft
    (hx.trans hx'.symm) (hy.trans hy'.symm) hp hq (by positivity) hm

include hwall in
private theorem corner_moment {i j : Fin 4} (hij : i < j) (he : A.branch i = A.branch j) :
    (A.p j).moment - (A.p i).moment =
      (j.val-i.val : ℝ)*(a/4) + wallPrimitive a (A.s j) - wallPrimitive a (A.s i) := by
  have h := A.area_four hwall hij
  change (A.route i j hij.ne).P.moment - (wallPrimitive a (A.s j) - wallPrimitive a (A.s i)) = _ at h
  rw [A.pair_moment hij he] at h
  linarith

private theorem corner_rev_y (i : Fin 4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ (A.arm i).P.reverse.coords.s t ∧ (A.arm i).P.reverse.coords.s t ≤ 1 :=
  (A.arm_rect i (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2.2

private theorem rev_x (i : Fin 4) : (A.arm i).P.reverse.coords.z 1 = (A.branch i).val 0 := by
  change (A.arm i).P.x (1-1) = _
  rw [sub_self]
  exact A.start_x i

private theorem rev_y (i : Fin 4) : (A.arm i).P.reverse.coords.s 1 = (A.branch i).val 1 := by
  change (A.arm i).P.y (1-1) = _
  rw [sub_self]
  exact A.start_y i

private theorem rev_start_y (i : Fin 4) : (A.arm i).P.reverse.coords.s 0 = frame a (A.s i) 1 := by
  change (A.arm i).P.y (1-0) = _
  rw [sub_zero]
  exact A.finish_y i

include hwall

private theorem lower_left (h₀ : A.side 0 = bottom) (h₃ : A.side 3 = left)
    (he : A.branch 0 = A.branch 3) :
    cornerB * ((A.branch 0).val 0 + (A.branch 0).val 1) + k * √(a/4) ≤ A.len 0 + A.len 3 := by
  let P := (A.arm 0).P.reverse
  have b := bottom_values (a := a) (h₀ ▸ A.on 0)
  have l := left_values (a := a) (h₃ ▸ A.on 3)
  rw [len, ← Curve.reverse_length]
  refine corner_estimate P.coords (A.p 3) (by linarith [D.width]) _ _
    ((A.rev_start_y 0).trans b.1) ((A.finish_x 3).trans l.1) (A.rev_x 0) (A.rev_y 0)
    (by rw [A.start_x,he]) (by rw [A.start_y,he])
    (fun t ht => (A.corner_rev_y 0 t ht).1) (fun t ht => (A.arm_rect 3 t ht).2.2.1) ?_
  have hm := A.corner_moment hwall (by decide : (0 : Fin 4) < 3) he
  rw [b.2,l.2] at hm
  norm_num at hm
  change (A.arm 0).P.reverse.moment + _ = _
  rw [Curve.reverse_moment]
  change -(A.p 0).moment + _ = _
  linarith

private theorem lower_right (h₀ : A.side 0 = bottom) (h₁ : A.side 1 = right)
    (he : A.branch 0 = A.branch 1) :
    cornerB * (a - (A.branch 0).val 0 + (A.branch 0).val 1) + k * √(a/4) ≤ A.len 0 + A.len 1 := by
  let P := (A.arm 0).P.reverse
  have b := bottom_values (a := a) (h₀ ▸ A.on 0)
  have r := right_values (a := a) (h₁ ▸ A.on 1)
  rw [len, ← Curve.reverse_length]
  change _ ≤ P.coords.length + (A.p 1).length
  rw [← P.coords.flipZ_length a, ← (A.p 1).flipZ_length a]
  refine corner_estimate (P.coords.flipZ a) ((A.p 1).flipZ a) (by linarith [D.width]) _ _
    ((A.rev_start_y 0).trans b.1) (sub_eq_zero.mpr ((A.finish_x 1).trans r.1).symm)
    (congrArg (a - ·) (A.rev_x 0)) (A.rev_y 0)
    (by simp only [MixedPath.flipZ,A.start_x,he]) (by simp only [MixedPath.flipZ,A.start_y,he])
    (fun t ht => (A.corner_rev_y 0 t ht).1) (fun t ht => (A.arm_rect 1 t ht).2.2.1) ?_
  have hm := A.corner_moment hwall (by decide : (0 : Fin 4) < 1) he
  rw [b.2,r.2] at hm
  norm_num at hm
  rw [MixedPath.flipZ_moment,MixedPath.flipZ_moment]
  change -(A.arm 0).P.reverse.moment + _ = _
  rw [Curve.reverse_moment]
  change -(-(A.p 0).moment) + _ = _
  linarith

omit hwall in
private theorem rev_start_x (i : Fin 4) : (A.arm i).P.reverse.coords.z 0 = frame a (A.s i) 0 := by
  change (A.arm i).P.x (1-0) = _
  rw [sub_zero]
  exact A.finish_x i

private theorem upper_left (h₂ : A.side 2 = top) (h₃ : A.side 3 = left)
    (he : A.branch 2 = A.branch 3) :
    cornerB * ((A.branch 2).val 0 + (1 - (A.branch 2).val 1)) + k * √(a/4) ≤ A.len 2 + A.len 3 := by
  let P := (A.arm 2).P.reverse
  have u := top_values (a := a) (h₂ ▸ A.on 2)
  have l := left_values (a := a) (h₃ ▸ A.on 3)
  rw [len, ← Curve.reverse_length]
  change _ ≤ P.coords.length + (A.p 3).length
  rw [← P.coords.flipS_length 1, ← (A.p 3).flipS_length 1]
  refine corner_estimate (P.coords.flipS 1) ((A.p 3).flipS 1) (by linarith [D.width]) _ _
    (sub_eq_zero.mpr ((A.rev_start_y 2).trans u.1).symm) ((A.finish_x 3).trans l.1)
    (A.rev_x 2) (congrArg (1 - ·) (A.rev_y 2))
    (by simp only [MixedPath.flipS,A.start_x,he]) (by simp only [MixedPath.flipS,A.start_y,he])
    (fun t ht => sub_nonneg.mpr (A.corner_rev_y 2 t ht).2)
    (fun t ht => sub_nonneg.mpr (A.arm_rect 3 t ht).2.2.2) ?_
  have hm := A.corner_moment hwall (by decide : (2 : Fin 4) < 3) he
  rw [u.2,l.2] at hm
  norm_num at hm
  rw [MixedPath.flipS_moment,MixedPath.flipS_moment,A.rev_x,A.rev_start_x,A.start_x,A.finish_x,l.1,he]
  change 1*(_-_) - (A.arm 2).P.reverse.moment + _ = _
  rw [Curve.reverse_moment]
  change 1*(_-_) - -(A.p 2).moment + _ = _
  linarith

private theorem upper_right (h₁ : A.side 1 = right) (h₂ : A.side 2 = top)
    (he : A.branch 1 = A.branch 2) :
    cornerB * (a - (A.branch 2).val 0 + (1 - (A.branch 2).val 1)) + k * √(a/4) ≤
      A.len 2 + A.len 1 := by
  let P := (A.arm 2).P.reverse
  have u := top_values (a := a) (h₂ ▸ A.on 2)
  have r := right_values (a := a) (h₁ ▸ A.on 1)
  rw [len, ← Curve.reverse_length]
  change _ ≤ P.coords.length + (A.p 1).length
  rw [← P.coords.flipS_length 1, ← (A.p 1).flipS_length 1,
    ← (P.coords.flipS 1).flipZ_length a, ← ((A.p 1).flipS 1).flipZ_length a]
  refine corner_estimate ((P.coords.flipS 1).flipZ a) (((A.p 1).flipS 1).flipZ a)
    (by linarith [D.width]) _ _
    (sub_eq_zero.mpr ((A.rev_start_y 2).trans u.1).symm)
    (sub_eq_zero.mpr ((A.finish_x 1).trans r.1).symm)
    (congrArg (a - ·) (A.rev_x 2)) (congrArg (1 - ·) (A.rev_y 2))
    (by simp only [MixedPath.flipS,MixedPath.flipZ,A.start_x,he])
    (by simp only [MixedPath.flipS,MixedPath.flipZ,A.start_y,he])
    (fun t ht => sub_nonneg.mpr (A.corner_rev_y 2 t ht).2)
    (fun t ht => sub_nonneg.mpr (A.arm_rect 1 t ht).2.2.2) ?_
  have hm := A.corner_moment hwall (by decide : (1 : Fin 4) < 2) he
  rw [u.2,r.2] at hm
  norm_num at hm
  rw [MixedPath.flipZ_moment,MixedPath.flipZ_moment,MixedPath.flipS_moment,MixedPath.flipS_moment,
    A.rev_x,A.rev_start_x,A.start_x,A.finish_x,r.1,he]
  change -(1*(_-_) - (A.arm 2).P.reverse.moment) + _ = _
  rw [Curve.reverse_moment]
  change -(1*(_-_) - -(A.p 2).moment) + _ = _
  linarith

/-- Both pairings of consecutive leaves yield two opposite quarter-area
corners. The signed projection of the bridge accounts for the difference
of the two junction coordinates. -/
theorem corners (hside : A.side 0 = bottom ∧ A.side 1 = right ∧
      A.side 2 = top ∧ A.side 3 = left)
    (hpair : (A.branch 0 = A.branch 1 ∧ A.branch 2 = A.branch 3) ∨
      (A.branch 0 = A.branch 3 ∧ A.branch 1 = A.branch 2))
    (e : ℝ) (hd : ∀ i j, √(((A.branch i).val 0 - (A.branch j).val 0)^2 +
      ((A.branch i).val 1 - (A.branch j).val 1)^2) ≤ e) :
    (a+1)/√2 + k*√a ≤ A.total R + e := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hside
  have ha : 0 ≤ a := by linarith [D.width]
  rw [A.len_sum_four]
  rcases hpair with ⟨h01,h23⟩ | ⟨h03,h12⟩
  · have hp := A.lower_right hwall h₀ h₁ h01
    have hq := A.upper_left hwall h₂ h₃ h23
    have h := corner_pair_bound a (a - (A.branch 0).val 0) ((A.branch 0).val 1)
      (a - (A.branch 2).val 0) ((A.branch 2).val 1) _ (A.len 2 + A.len 3) e ha hp
      (by convert hq using 1; ring)
      (by
        have he' := corner_projection ((A.branch 0).val 0 - (A.branch 2).val 0)
          ((A.branch 2).val 1 - (A.branch 0).val 1) e (by convert hd 2 0 using 2; ring)
        convert he' using 1
        ring)
    linarith
  · have hp := A.lower_left hwall h₀ h₃ h03
    have hq := A.upper_right hwall h₁ h₂ h12
    have h := corner_pair_bound a ((A.branch 0).val 0) ((A.branch 0).val 1)
      ((A.branch 2).val 0) ((A.branch 2).val 1) _ (A.len 2 + A.len 1) e ha hp
      (by convert hq using 1; ring)
      (by convert corner_projection _ _ e (hd 2 0) using 1; ring)
    linarith

end
end Ritangle2020.ReducedGraph.OrderedArms
