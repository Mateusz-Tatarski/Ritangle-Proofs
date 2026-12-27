module

public import Ritangle2020.FourBounds
public import Ritangle2020.SpecialCases

@[expose] public section

/-! The case with two contacts on the same vertical wall. -/
namespace Ritangle2020
open Set Side Real
noncomputable section

namespace Curve

def InStrip (P : Curve) := ∀ t ∈ Icc (0:ℝ) 1, P.y t ∈ Icc 0 1

theorem InStrip.rev {P : Curve} (h : P.InStrip) : P.reverse.InStrip := by
  intro t ht
  exact h (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩

theorem InStrip.join {P Q : Curve} (h : P.InStrip) (h' : Q.InStrip)
    (he : P.finish = Q.start) : (P.glue Q he).InStrip := by
  intro t ht
  unfold y
  rcases le_total t (1/2) with h₁|h₁
  · rw [glue_left _ _ h₁]
    exact h (2*t) ⟨by linarith [ht.1],by linarith⟩
  · rw [glue_right _ _ h₁]
    exact h' (2*t-1) ⟨by linarith,by linarith [ht.2]⟩

theorem span_at (P Q : Curve) (hP : P.InStrip) (hQ : Q.InStrip)
    (hb : P.start 1 = 0) (ht : Q.start 1 = 1) (he : P.finish = Q.finish) :
    π/4 + |P.finish 0 - (Q.start 0 - P.moment + Q.moment)| ≤ P.length + Q.length := by
  let q := Q.coords.flipS 1
  have h₁ : q.s 0 = 0 := sub_eq_zero.mpr ht.symm
  have h₂ : q.s 1 = 1-P.finish 1 := congrArg (1-·) (congrArg (· 1) he.symm)
  have h₃ : ∀ t ∈ Icc (0:ℝ) 1, |P.y t| ≤ 1 := fun t h =>
    (abs_of_nonneg (hP t h).1).le.trans (hP t h).2
  have h₄ : ∀ t ∈ Icc (0:ℝ) 1, |q.s t| ≤ 1 := fun t h =>
    abs_le.mpr ⟨by change -1 ≤ 1-Q.y t; linarith [(hQ t h).2],
      by change 1-Q.y t ≤ 1; linarith [(hQ t h).1]⟩
  have h₅ : Q.start 0 - P.moment + Q.moment = P.finish 0 - P.moment - q.moment := by
    rw [MixedPath.flipS_moment]
    change _ = _ - _ - (1*(Q.finish 0-Q.start 0)-Q.moment)
    rw [he]
    ring
  have h := span_bound P.hy P.hx q.hs q.hz hb h₁ rfl h₂ h₃ h₄ h₅
  change C (P.finish 1) + _ ≤ P.length + q.length at h
  rw [MixedPath.flipS_length] at h
  have hr := hP 1 (by simp)
  exact (add_le_add_left (C_bounds hr.1 hr.2).1 _).trans h

end Curve
namespace ReducedGraph.OrderedArms

variable {D : Dissection 2} {R : ReducedGraph D} (A : R.OrderedArms 4)
    {e : ℝ} (H : A.PairLengths e)

theorem arm_strip (i : Fin 4) : (A.arm i).P.InStrip := fun t ht =>
  ⟨(A.arm_rect i t ht).2.2.1,(A.arm_rect i t ht).2.2.2⟩



def leftArea (i j : Fin 4) :=
  frame 2 (A.s j) 0 - ((A.arm j).P.moment - (A.arm i).P.moment +
    A.bridgeMoment (A.branch i) (A.branch j))

theorem leftArea_eq (hwall : R.WallContact) {i j : Fin 4} (hij : i < j)
    (hi : A.side i = bottom) (hj : A.side j = top) :
    A.leftArea i j = 2 - (j.val-i.val : ℝ)*(2/4) := by
  have hb : bottom.on (A.s i) := hi ▸ A.on i
  have ht : top.on (A.s j) := hj ▸ A.on j
  have h := A.area_four hwall hij
  change (A.route i j hij.ne).P.moment - (wallPrimitive 2 (A.s j) -
    wallPrimitive 2 (A.s i)) = _ at h
  rw [A.route_moment,(bottom_values hb).2,(top_values ht).2] at h
  unfold leftArea
  linarith

def SpanAt (i j v : Fin 4) : Prop :=
  π/4 + |(A.branch v).val 0 - A.leftArea i j| ≤ A.pair i j

theorem span_both {i j : Fin 4} (hi : A.side i = bottom) (hj : A.side j = top)
    (hc : A.branch i = A.branch j ∨ Nonempty (A.Bridge i j A.bridgeLength)) :
    A.SpanAt i j i ∧ A.SpanAt i j j := by
  let P := (A.arm i).P.reverse
  let Q := (A.arm j).P.reverse
  have hb : bottom.on (A.s i) := hi ▸ A.on i
  have ht : top.on (A.s j) := hj ▸ A.on j
  have hp : P.start 1 = 0 := by simp only [P,Curve.reverse_start,A.arm_finish]; exact (bottom_values hb).1
  have hq : Q.start 1 = 1 := by simp only [Q,Curve.reverse_start,A.arm_finish]; exact (top_values ht).1
  have hP : P.InStrip := (A.arm_strip i).rev
  have hQ : Q.InStrip := (A.arm_strip j).rev
  have hs : P.finish = (A.branch i).val := by simp [P,A.arm_start]
  have hf : Q.finish = (A.branch j).val := by simp [Q,A.arm_start]
  have hq₀ : Q.start = frame 2 (A.s j) := by simp [Q,A.arm_finish]
  have hp₁ : P.moment = -(A.arm i).P.moment := Curve.reverse_moment _
  have hq₁ : Q.moment = -(A.arm j).P.moment := Curve.reverse_moment _
  have hp₂ : P.length = A.len i := Curve.reverse_length _
  have hq₂ : Q.length = A.len j := Curve.reverse_length _
  rcases hc with he|⟨B⟩
  · have h := P.span_at Q hP hQ hp hq (hs.trans (by rw [he,hf]))
    rw [hs,hq₀,hp₁,hq₁,hp₂,hq₂] at h
    have hu : A.SpanAt i j i := by
      unfold SpanAt leftArea
      rw [A.pair_same he,show A.bridgeMoment (A.branch i) (A.branch j) = 0 by rw [he,A.bridge_zero]]
      convert h using 2
      ring_nf
    exact ⟨hu,by unfold SpanAt at *; rw [← he]; exact hu⟩
  obtain ⟨B⟩ := B
  have hB : B.P.InStrip := fun t ht => (B.rect t ht).1
  have he : A.branch i ≠ A.branch j := by
    intro he
    have h := B.start.trans ((congrArg Subtype.val he).trans B.finish.symm)
    exact (by norm_num : (0:ℝ) ≠ 1) (B.simple (by simp) (by simp) h)
  unfold SpanAt leftArea pair
  rw [ite_eq_right he]
  constructor
  · have hjoin := hf.trans (B.P.reverse_start.trans B.finish).symm
    have h := P.span_at (Q.glue B.P.reverse hjoin) hP (hQ.join hB.rev hjoin)
      hp (by simp [hq]) (by simp [hs,B.start])
    rw [Curve.glue_start,Curve.glue_moment,Curve.glue_length,B.P.reverse_moment,
      B.P.reverse_length,hs,hq₀,hp₁,hq₁,hp₂,hq₂,B.moment,B.length] at h
    ring_nf at h ⊢
    exact h
  · have hjoin := hs.trans B.start.symm
    have h := (P.glue B.P hjoin).span_at Q (hP.join hB hjoin) hQ (by simp [hp]) hq
      (by simp [hf,B.finish])
    rw [Curve.glue_finish,Curve.glue_moment,Curve.glue_length,B.finish,hq₀,hp₁,hq₁,
      hp₂,hq₂,B.moment,B.length] at h
    ring_nf at h ⊢
    exact h

theorem right_arm {i : Fin 4} (hi : A.side i = right) :
    2 - (A.branch i).val 0 ≤ A.len i := by
  have h : right.on (A.s i) := hi ▸ A.on i
  have hd := (A.p i).projection
  rw [A.start_x,A.finish_x,(right_values h).1] at hd
  exact hd

theorem left_arm {i : Fin 4} (hi : A.side i = left) :
    (A.branch i).val 0 ≤ A.len i := by
  have h : left.on (A.s i) := hi ▸ A.on i
  have hd := (A.p i).projection_abs
  rw [A.start_x,A.finish_x,(left_values h).1] at hd
  exact (by linarith [neg_le_abs (0-(A.branch i).val 0)] : (A.branch i).val 0 ≤ _).trans hd

include H in
theorem arm_distance (i j : Fin 4) :
    |(A.branch i).val 0 - (A.branch j).val 0| ≤ e := by
  apply le_trans _ (H.chord i j)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

include H in
theorem vertical_cost {i j v : Fin 4} (h : A.SpanAt i j i ∧ A.SpanAt i j j)
    (hv : (A.side v = right ∧ A.leftArea i j = 1/2) ∨
      (A.side v = left ∧ A.leftArea i j = 3/2))
    (hb : A.branch i = A.branch j ∨ A.branch v = A.branch i ∨ A.branch v = A.branch j) :
    π/4+3/2 ≤ A.len i + A.len j + e + A.len v := by
  have h₁ : π/4 + |(A.branch i).val 0 - A.leftArea i j| ≤ A.pair i j := h.1
  have h₂ : π/4 + |(A.branch j).val 0 - A.leftArea i j| ≤ A.pair i j := h.2
  have h₃ : π/4 + |(A.branch v).val 0 - A.leftArea i j| ≤ A.len i + A.len j + e := by
    rcases hb with hb|hb|hb
    · rw [A.pair_same hb] at h₁
      linarith [abs_sub_le ((A.branch v).val 0) ((A.branch i).val 0) (A.leftArea i j),
        A.arm_distance H v i]
    · rw [hb]
      exact h₁.trans (H.upper _ _)
    · rw [hb]
      exact h₂.trans (H.upper _ _)
  rcases hv with ⟨hv,he⟩|⟨hv,he⟩
  · rw [he] at h₃
    linarith [A.right_arm hv,le_abs_self ((A.branch v).val 0 - 1/2)]
  · rw [he] at h₃
    linarith [A.left_arm hv,neg_le_abs ((A.branch v).val 0 - 3/2)]

include H in
theorem vertical_pair {i j : Fin 4} (hwall : R.WallContact) (hij : i < j)
    (he : A.side i = A.side j) : √π ≤ A.len i + A.len j + e := by
  have h := A.pair_same_wall hwall hij he
  rw [show 2*π*(2/4) = π by ring] at h
  exact h.trans (H.upper i j)

theorem wide_corner_pair (hwall : R.WallContact) {i j : Fin 4} (hij : i < j)
    (he : (A.side i).index + 1 = (A.side j).index) : √(π/2) ≤ A.pair i j := by
  have h := A.pair_corner hwall hij he
  rw [show π*(2/4) = π/2 by ring] at h
  exact h

theorem wide_across (hwall : R.WallContact) (hi : A.side 0 = bottom) (hj : A.side 3 = left) :
    √(π/2) ≤ A.pair 0 3 := by
  have h := A.across hwall (show (0:Fin 4) < 3 by decide) hi hj
  rw [show π*(2/4) = π/2 by ring] at h
  exact h

theorem wide_pair (hwall : R.WallContact) {i j : Fin 4} (hij : i < j)
    (he : A.side i = A.side j) : √π ≤ A.pair i j := by
  have h := A.pair_same_wall hwall hij he
  rw [show 2*π*(2/4) = π by ring] at h
  exact h

include H in
theorem wide_BRRT (hwall : R.WallContact)
    (hs : A.side 0 = bottom ∧ A.side 1 = right ∧ A.side 2 = right ∧ A.side 3 = top)
    (hc : A.branch 0 = A.branch 3 ∨ Nonempty (A.Bridge 0 3 A.bridgeLength)) :
    wideLength < A.total R + e := by
  obtain ⟨hb,hr,hr',ht⟩ := hs
  have hspan := A.span_both hb ht hc
  have hs₁ : A.leftArea 0 3 = 1/2 := by
    rw [A.leftArea_eq hwall (by decide) hb ht]
    norm_num
  have h₁ := A.vertical_cost H hspan (Or.inl ⟨hr,hs₁⟩)
    (by rcases H.paired with h|h; exact Or.inr (Or.inl h.1.symm); exact Or.inl h.1)
  have h₂ := A.vertical_cost H hspan (Or.inl ⟨hr',hs₁⟩)
    (by rcases H.paired with h|h; exact Or.inr (Or.inr h.2); exact Or.inl h.1)
  apply wide_two_right (b₁ := A.len 1) (b₂ := A.len 2) (e := e)
  · rw [A.len_sum_four]; linarith
  · rw [A.len_sum_four]; linarith
  · exact A.vertical_pair H hwall (by decide) (hr.trans hr'.symm)
  rcases H.paired with h|h
  · have h₃ := A.wide_corner_pair hwall (show (0:Fin 4) < 1 by decide) (by rw [hb,hr]; rfl)
    have h₄ := A.wide_corner_pair hwall (show (2:Fin 4) < 3 by decide) (by rw [hr',ht]; rfl)
    left
    linarith [PairLengths.first (e := e) h]
  · have h₃ := A.opposite hwall (show (0:Fin 4) < 3 by decide) (by rw [hb,ht]; rfl)
    have h₄ := A.wide_pair hwall (show (1:Fin 4) < 2 by decide) (hr.trans hr'.symm)
    right
    linarith [PairLengths.second (e := e) h]

include H in
theorem wide_BTLL (hwall : R.WallContact)
    (hs : A.side 0 = bottom ∧ A.side 1 = top ∧ A.side 2 = left ∧ A.side 3 = left)
    (hc : A.branch 0 = A.branch 1 ∨ Nonempty (A.Bridge 0 1 A.bridgeLength)) :
    wideLength < A.total R + e := by
  obtain ⟨hb,ht,hl,hl'⟩ := hs
  have hspan := A.span_both hb ht hc
  have hs₁ : A.leftArea 0 1 = 3/2 := by
    rw [A.leftArea_eq hwall (by decide) hb ht]
    norm_num
  have h₁ := A.vertical_cost H hspan (Or.inr ⟨hl,hs₁⟩)
    (by rcases H.paired with h|h; exact Or.inl h.1; exact Or.inr (Or.inr h.2.symm))
  have h₂ := A.vertical_cost H hspan (Or.inr ⟨hl',hs₁⟩)
    (by rcases H.paired with h|h; exact Or.inl h.1; exact Or.inr (Or.inl h.1.symm))
  apply wide_two_right (b₁ := A.len 2) (b₂ := A.len 3) (e := e)
  · rw [A.len_sum_four]; linarith
  · rw [A.len_sum_four]; linarith
  · exact A.vertical_pair H hwall (by decide) (hl.trans hl'.symm)
  rcases H.paired with h|h
  · have h₃ := A.opposite hwall (show (0:Fin 4) < 1 by decide) (by rw [hb,ht]; rfl)
    have h₄ := A.wide_pair hwall (show (2:Fin 4) < 3 by decide) (hl.trans hl'.symm)
    right
    linarith [PairLengths.first (e := e) h]
  · have h₃ := A.wide_across hwall hb hl'
    have h₄ := A.wide_corner_pair hwall (show (1:Fin 4) < 2 by decide) (by rw [ht,hl]; rfl)
    left
    linarith [PairLengths.second (e := e) h]

