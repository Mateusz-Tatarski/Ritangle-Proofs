module

public import Ritangle2020.OrderedArms
public import Ritangle2020.WallEstimates

@[expose] public section

/-! Use the ordered leaves of the forest to instantiate the path estimates. -/
namespace Ritangle2020.ReducedGraph
open Set Real Side
noncomputable section

variable {a : ℝ} {D : Dissection a} {R : ReducedGraph D}
    {U : R.forest.ConnectedComponent} {l m : R.Leaf}

theorem gap_pos (s t : R.Param U) (_hne : s ≠ t) : 1 ≤ (R.gap U s t).card := by
  apply Finset.card_pos.mpr
  refine ⟨s,?_⟩
  rw [R.gap_mem]
  split <;> simp_all

def Route.between (P : R.Route U (.inr l) (.inr m)) (hwall : R.WallContact)
    (s t : R.Param U) (hs : s.val = R.leafParam l) (ht : t.val = R.leafParam m)
    (hst : s < t) : Between a s.val t.val := by
  have h := P.area_bounds hwall s t hs ht hst.ne
  rw [gap_end,ite_eq_left hst] at h
  have ha := D.width
  have hl : a/4 ≤ (R.gap U s t).card * (a/4) :=
    le_mul_of_one_le_left (by linarith) (by exact_mod_cast gap_pos s t hst.ne)
  have hu : a/4 ≤ (R.gap U t s).card * (a/4) :=
    le_mul_of_one_le_left (by linarith) (by exact_mod_cast gap_pos t s hst.ne.symm)
  exact ⟨P.P,by rw [P.start,hs,(R.leafParam_spec l).2],
    by rw [P.finish,ht,(R.leafParam_spec m).2],
    P.P.rect P.inside (P.start.symm ▸ l.2.property.2) (P.finish.symm ▸ m.2.property.2),
    hl.trans h.1,h.2.trans (sub_le_sub_left hu a)⟩

theorem OrderedCut.lower (B : R.OrderedCut) (hwall : R.WallContact) :
    min 1 √(π*(a/4)) ≤ B.arm.P.length := by
  let s : R.Param B.U := ⟨R.leafParam B.left,B.left,B.left_mem,rfl⟩
  let t : R.Param B.U := ⟨R.leafParam B.right,B.right,B.right_mem,rfl⟩
  exact (B.arm.toRoute.between hwall s t rfl rfl B.ordered).basic D.width B.ordered
    (R.leafParam_spec B.left).1 (R.leafParam_spec B.right).1

theorem square_basic : min 1 √(π*((1:ℝ)/4)) = √π/2 := by
  rw [show π*(1/4) = π/4 by ring,Real.sqrt_div (by positivity),show √(4:ℝ) = 2 by norm_num,
    min_eq_right (by linarith [sqrt_pi_bounds.2])]

theorem wide_basic : min 1 √(π*((2:ℝ)/4)) = 1 := by
  rw [show π*(2/4) = π/2 by ring,min_eq_left (by linarith [sqrt_half_pi_bounds.1])]

namespace OrderedArms
variable {n : ℕ} (A : R.OrderedArms n) (hwall : R.WallContact)

def s (i : Fin n) := (A.param i).val
def side (i : Fin n) := ofParam (A.s i)
def p (i : Fin n) := (A.arm i).P.coords
def len (i : Fin n) := (A.arm i).P.length

theorem param_mem (i : Fin n) : A.s i ∈ Ico 0 4 := R.leafParams_subset A.U (A.param i).property
theorem on (i : Fin n) : (A.side i).on (A.s i) := ofParam_on (A.param_mem i)
theorem side_mono : Monotone (fun i => (A.side i).index) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl|h
  · exact le_rfl
  · exact Side.mono (A.on i) (A.on j) (A.ordered h)

theorem arm_start (i : Fin n) : (A.arm i).P.start = (A.branch i).val := (A.arm i).start
theorem arm_finish (i : Fin n) : (A.arm i).P.finish = frame a (A.s i) :=
  (A.arm i).finish.trans (A.leaf_pos i)


theorem arm_rect (i : Fin n) : ∀ t ∈ Icc (0:ℝ) 1, (A.arm i).P.f t ∈ rectangle a := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h|h
  · subst t
    change (A.arm i).P.start ∈ _
    rw [A.arm_start]
    exact interior_subset (A.branch i).property.2
  rcases eq_or_lt_of_le ht.2 with h'|h'
  · subst t
    change (A.arm i).P.finish ∈ _
    rw [(A.arm i).finish]
    have hc : IsClosed (rectangle a) := by
      have x : Continuous (fun p : Plane => p 0) := by fun_prop
      have y : Continuous (fun p : Plane => p 1) := by fun_prop
      exact (isClosed_le continuous_const x).inter ((isClosed_le x continuous_const).inter
        ((isClosed_le continuous_const y).inter (isClosed_le y continuous_const)))
    exact hc.closure_eq ▸ (A.leaf i).2.property.2.1
  exact interior_subset ((A.arm i).inside ⟨_,⟨h,h'⟩,rfl⟩)

def between (hwall : R.WallContact) {i j : Fin n} (hij : i < j) : Between a (A.s i) (A.s j) :=
  (A.route i j hij.ne).between hwall _ _ (A.leaf_param i).symm (A.leaf_param j).symm (A.ordered hij)

theorem basic (hwall : R.WallContact) {i j : Fin n} (hij : i < j) :
    min 1 √(π*(a/4)) ≤ (A.route i j hij.ne).P.length :=
  (A.between hwall hij).basic D.width (A.ordered hij) (A.param_mem i) (A.param_mem j)

theorem area {i j : Fin n} (hij : i < j) :
    (j.val-i.val : ℝ)*(a/4) ≤ (A.between hwall hij).area := by
  have h := (A.route i j hij.ne).area_lower hwall _ _ (A.leaf_param i).symm
    (A.leaf_param j).symm (A.param.injective.ne hij.ne)
  rw [R.gap_count A.U A.param A.ordered,ite_eq_left hij,Nat.cast_sub hij.le,gap_end,
    ite_eq_left (show A.param i < A.param j from A.ordered hij)] at h
  exact h

theorem area_four (B : R.OrderedArms 4) (hwall : R.WallContact) {i j : Fin 4} (hij : i < j) :
    (B.between hwall hij).area = (j.val-i.val : ℝ)*(a/4) := by
  have h := (B.route i j hij.ne).area_four hwall B.param B.ordered hij
    (B.leaf_param i).symm (B.leaf_param j).symm
  change (B.route i j hij.ne).P.moment - (wallPrimitive a (B.param j).val -
    wallPrimitive a (B.param i).val) = _
  linarith

theorem len_nonneg (i : Fin n) : 0 ≤ A.len i := (A.arm i).P.length_nonneg
theorem start_x (i : Fin n) : (A.p i).z 0 = (A.branch i).val 0 :=
  congrArg (· 0) (A.arm_start i)
theorem start_y (i : Fin n) : (A.p i).s 0 = (A.branch i).val 1 :=
  congrArg (· 1) (A.arm_start i)
theorem finish_x (i : Fin n) : (A.p i).z 1 = frame a (A.s i) 0 :=
  congrArg (· 0) (A.arm_finish i)
theorem finish_y (i : Fin n) : (A.p i).s 1 = frame a (A.s i) 1 :=
  congrArg (· 1) (A.arm_finish i)

def pair (i j : Fin n) := A.len i + A.len j +
  (if A.branch i = A.branch j then 0 else A.bridgeLength)

theorem pair_eq {i j : Fin n} (hij : i < j) :
    (A.route i j hij.ne).P.length = A.pair i j := A.route_length _ _ _

theorem pair_same {i j : Fin n} (he : A.branch i = A.branch j) :
    A.pair i j = A.len i + A.len j := by rw [pair,ite_eq_left he,add_zero]

theorem pair_moment {i j : Fin n} (hij : i < j) (he : A.branch i = A.branch j) :
    (A.route i j hij.ne).P.moment = (A.p j).moment - (A.p i).moment := by
  have h : A.bridgeMoment (A.branch i) (A.branch j) = 0 := by rw [he,A.bridge_zero]
  rw [A.route_moment,h,add_zero]
  rfl

theorem same (hwall : R.WallContact) {i j : Fin n} (hij : i < j) (he : A.side i = A.side j)
    {b : ℝ} (hb : 0 < b) (h : b ≤ (j.val-i.val : ℝ)*(a/4)) : √(2*π*b) ≤ A.pair i j := by
  rw [← A.pair_eq hij]
  exact (A.between hwall hij).same hb (h.trans (A.area hwall hij)) (A.on i) (he.symm ▸ A.on j)

theorem adjacent (hwall : R.WallContact) {i j : Fin n} (hij : i < j)
    (he : (A.side i).index + 1 = (A.side j).index)
    {b : ℝ} (hb : 0 < b) (h : b ≤ (j.val-i.val : ℝ)*(a/4)) : √(π*b) ≤ A.pair i j := by
  rw [← A.pair_eq hij]
  exact (A.between hwall hij).adjacent hb (h.trans (A.area hwall hij)) (A.on i) (A.on j) he

theorem opposite (hwall : R.WallContact) {i j : Fin n} (hij : i < j)
    (he : (A.side i).index + 2 = (A.side j).index) : 1 ≤ A.pair i j := by
  rw [← A.pair_eq hij]
  exact (A.between hwall hij).opposite (A.on i) (A.on j) he D.width

theorem across (hwall : R.WallContact) {i j : Fin n} (hij : i < j)
    (hi : A.side i = bottom) (hj : A.side j = left) : √(π*(a/4)) ≤ A.pair i j := by
  rw [← A.pair_eq hij]
  have ha := D.width
  exact (A.between hwall hij).across_origin (by linarith)
    (by unfold Between.area; linarith [(A.between hwall hij).upper]) (hi ▸ A.on i) (hj ▸ A.on j)

theorem basic_pair (hwall : R.WallContact) {i j : Fin n} (hij : i < j) :
    min 1 √(π*(a/4)) ≤ A.pair i j := by rw [← A.pair_eq hij]; exact A.basic hwall hij

theorem pair_same_wall (hwall : R.WallContact) {i j : Fin n} (hij : i < j)
    (he : A.side i = A.side j) : √(2*π*(a/4)) ≤ A.pair i j := by
  have ha := D.width
  apply A.same hwall hij he (by linarith)
  have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  nlinarith

theorem pair_corner (hwall : R.WallContact) {i j : Fin n} (hij : i < j)
    (he : (A.side i).index + 1 = (A.side j).index) : √(π*(a/4)) ≤ A.pair i j := by
  have ha := D.width
  apply A.adjacent hwall hij he (by linarith)
  have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  nlinarith

theorem pair_horizontal (hwall : R.WallContact) {i j : Fin n} (hij : i < j)
    (hi : A.side i = right) (hj : A.side j = left) : a ≤ A.pair i j := by
  rw [← A.pair_eq hij]
  let B := A.between hwall hij
  have e := (right_values (a := a) (hi ▸ A.on i)).1
  have f := (left_values (a := a) (hj ▸ A.on j)).1
  have h := B.P.coords.projection_abs
  change |B.P.x 1 - B.P.x 0| ≤ B.P.length at h
  rw [Curve.x₀,Curve.x₁,B.start,B.finish,e,f] at h
  exact (show a ≤ |0-a| by linarith [neg_le_abs (0-a)]).trans h

theorem len_sum_three (B : R.OrderedArms 3) :
    B.total R = B.len 0 + B.len 1 + B.len 2 := by
  simp [total,len,Fin.sum_univ_succ,add_assoc]

theorem len_sum_four (B : R.OrderedArms 4) :
    B.total R = B.len 0 + B.len 1 + B.len 2 + B.len 3 := by
  simp [total,len,Fin.sum_univ_succ,add_assoc]

/-- Splitting a bottom-to-top path at its junction gives the signed
area of the portion on its left. -/
theorem span (hwall : R.WallContact) {i j : Fin n} (hij : i < j)
    (hi : A.side i = bottom) (hj : A.side j = top) (he : A.branch i = A.branch j) :
    C ((A.branch i).val 1) + |(A.branch i).val 0 - (a - (A.between hwall hij).area)| ≤
      A.len i + A.len j := by
  let P := (A.arm i).P.reverse
  let Q := (A.arm j).P.reverse
  let q := Q.coords.flipS 1
  have hbot : bottom.on (A.s i) := hi ▸ A.on i
  have htop : top.on (A.s j) := hj ▸ A.on j
  have h₀ : P.y 0 = 0 := by
    simpa [P,Curve.y,Curve.reverse,p,Curve.coords] using
      (A.finish_y i).trans (bottom_values (a := a) hbot).1
  have h₁ : q.s 0 = 0 := by
    have h := (A.finish_y j).trans (top_values (a := a) htop).1
    simpa [q,Q,Curve.y,Curve.reverse,p,Curve.coords,MixedPath.flipS] using sub_eq_zero.mpr h.symm
  have h₂ : P.y 1 = (A.branch i).val 1 := by
    simpa [P,Curve.y,Curve.reverse,p,Curve.coords] using A.start_y i
  have h₃ : q.s 1 = 1-(A.branch i).val 1 := by
    have h := A.start_y j
    rw [← he] at h
    simpa [q,Q,Curve.y,Curve.reverse,p,Curve.coords,MixedPath.flipS] using h
  have h₄ : ∀ t ∈ Icc (0:ℝ) 1, |P.y t| ≤ 1 := by
    intro t ht
    have h := A.arm_rect i (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact (abs_of_nonneg h.2.2.1).le.trans h.2.2.2
  have h₅ : ∀ t ∈ Icc (0:ℝ) 1, |q.s t| ≤ 1 := by
    intro t ht
    have h := A.arm_rect j (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    change |1-((A.arm j).P.f (1-t)) 1| ≤ 1
    exact abs_le.mpr ⟨by linarith [h.2.2.2],by linarith [h.2.2.1]⟩
  have h₆ : a - (A.between hwall hij).area = (A.branch i).val 0 - P.moment - q.moment := by
    change a - ((A.route i j hij.ne).P.moment - (wallPrimitive a (A.s j) -
      wallPrimitive a (A.s i))) = _
    rw [A.pair_moment hij he,(bottom_values hbot).2,(top_values htop).2,
      MixedPath.flipS_moment]
    have h₇ : Q.coords.z 1 = (A.p j).z 0 := by simp [Q,p,Curve.coords,Curve.x,Curve.reverse]
    have h₈ : Q.coords.z 0 = (A.p j).z 1 := by simp [Q,p,Curve.coords,Curve.x,Curve.reverse]
    rw [h₇,h₈,A.start_x,A.finish_x,← he]
    change _ = _ - (A.arm i).P.reverse.moment - (1*(_-_) - (A.arm j).P.reverse.moment)
    rw [Curve.reverse_moment,Curve.reverse_moment]
    change _ = _ - - (A.p i).moment - (1*(_-_) - - (A.p j).moment)
    ring
  have h := span_bound P.hy P.hx q.hs q.hz h₀ h₁ h₂ h₃ h₄ h₅ h₆
  change _ ≤ P.length + q.length at h
  rw [MixedPath.flipS_length] at h
  change _ ≤ (A.arm i).P.reverse.length + (A.arm j).P.reverse.length at h
  rw [Curve.reverse_length,Curve.reverse_length] at h
  exact h
