import GlobalOptimality.ChordGaps

/-! # From finite substitutions to a directional obstruction

Each line of the certificate narrows one interval of possible centre
directions. Repeat the last site beyond the end of the list so that
the finite calculation can be used with the unrestricted index type.
-/

namespace GlobalOptimality.FourIndices.Arc
open FourDirections StraightRows
noncomputable section

structure Trace where
  neg : Bool
  b : ℚ
  S : ℚ
  a : ℚ
  A : ℚ
  sites : List Site
  distances : List Gap
  actions : List Action
  finish : ℕ

namespace Trace

variable (c : Trace)

def clamp (i : ℕ) : ℕ := min i (c.sites.length-1)

def get (i : ℕ) : Site :=
  c.sites[i]?.getD ⟨0,0,0,0,0,0⟩

def D (i j : ℕ) : Gap :=
  c.distances[j*(j-1)/2+i]?.getD ⟨0,0⟩

def lo (f : Frame) (i j : ℕ) : ℚ :=
  if i < j then (c.D i j).lo else if j < i then -(c.D j i).hi f else 0

def hi (f : Frame) (i j : ℕ) : ℚ :=
  if i < j then (c.D i j).hi f else if j < i then -(c.D j i).lo else 0

def table (f : Frame) : Table where
  L := f.L
  U := f.U
  minimum t := if t then c.a else c.b
  maximum t := if t then c.A else c.S
  height i := (c.get (c.clamp i)).hi
  lo i j := c.lo f (c.clamp i) (c.clamp j)
  hi i j := c.hi f (c.clamp i) (c.clamp j)

def state : State := fun i t =>
  let p := c.get (c.clamp i)
  let F := if t then p.middle else p.small
  ⟨-F,F⟩

def valid (f : Frame) : Bool :=
  f.valid && decide (0 < c.sites.length) &&
    (List.range c.sites.length).all (fun i =>
      (c.get i).valid f c.neg &&
      (c.table f).initValid c.state i false &&
      (c.table f).initValid c.state i true &&
      (List.range i).all fun j => (c.D j i).valid f (c.get j) (c.get i)) &&
    (c.table f).verify c.state c.finish c.actions

variable {R r s : ℝ} {I : Indices R s} {f : Frame}

def Along (c : Trace) (f : Frame) (I : Indices R s) (i : ℕ) : ℂ :=
  (c.get i).localRay f c.neg I.x I.y

theorem sound (h : Fits f I) (hs : 0.78 ≤ s) (hr : r ≤ 11.5)
    (hb : (c.b:ℝ) ≤ s) (hS : s ≤ (c.S:ℝ))
    (ha : (c.a:ℝ) ≤ r) (hA : r ≤ (c.A:ℝ))
    (hc : c.valid f = true) : DirectionCheck R r s I := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hc
  obtain ⟨⟨⟨hf,hn⟩,hc⟩,ht⟩ := hc
  have hk (i : ℕ) : c.clamp i < c.sites.length := by unfold clamp; omega
  have he (i : ℕ) : c.clamp (c.clamp i) = c.clamp i := by unfold clamp; omega
  have hv (i : ℕ) (hi : i < c.sites.length) : (c.get i).valid f c.neg = true :=
    (hc i hi).1.1.1
  have hw (i : ℕ) (hi : i < c.sites.length) : Enclosure (c.get i) R (c.Along f I i) :=
    Site.enclosure h hf (hv i hi)
  have hd (i j : ℕ) (hij : i < j) (hj : j < c.sites.length) :
      (c.D i j).valid f (c.get i) (c.get j) = true := (hc j hj).2 i hij
  have hg (i j : ℕ) (hij : i ≤ j) (hj : j < c.sites.length) :
      let d := dist (radialProjection R (c.Along f I i)) (radialProjection R (c.Along f I j))
      d ≤ 25 ∧ (c.lo f i j:ℝ) ≤ d ∧ d*(1+d^2/(22*R^2)) ≤ (c.hi f i j:ℝ) ∧
        (c.lo f j i:ℝ) ≤ -(c.hi f i j:ℝ) ∧ -(c.lo f i j:ℝ) ≤ (c.hi f j i:ℝ) := by
    rcases hij.eq_or_lt with h₀|h₀
    · subst i; simp [lo,hi]
    have h₁ := Gap.sound h hf (hv i (h₀.trans hj)) (hv j hj) (hd i j h₀ hj)
      (hw i (h₀.trans hj)) (hw j hj) (span_sq (c.get i) (c.get j) f c.neg I.x I.y)
    simp only [lo,hi,ite_eq_left h₀,ite_eq_right h₀.not_gt,Rat.cast_neg]
    exact ⟨h₁.1,h₁.2.1,h₁.2.2,le_rfl,le_rfl⟩
  have ho (i j : ℕ) (hij : i ≤ j) (hj : j < c.sites.length) :
      0 ≤ wedge (c.Along f I i) (c.Along f I j) := by
    rcases hij.eq_or_lt with h₀|h₀
    · subst i; unfold wedge; rw [mul_comm,sub_self]
    exact order h (of_decide_eq_true (hd i j h₀ hj)).1 _
  refine ⟨c.table f,c.state,c.finish,c.actions,⟨{
    sites := fun i => (c.get (c.clamp i)).pt f
    sign := orientation c.neg
    unit := orientation_sq _
    grid := fun i => Site.grid h _
    exterior := fun i => (hw _ (hk i)).exterior
    height := fun i => (hw _ (hk i)).upper
    high := fun i => ?_
    above := fun i => (hw _ (hk i)).above
    minimum := hs
    maximum := hr
    minSmall := hb
    maxSmall := hS
    minMiddle := ha
    maxMiddle := hA
    lower := h.radius.1
    upper := h.radius.2
    order := fun i j hij => ho _ _ (min_le_min_right _ hij.le) (hk j)
    gaps := fun i j hij => hg _ _ (min_le_min_right _ hij.le) (hk j)
    reflexive := fun i => by simp [table,lo,hi] }⟩,?_,ht⟩
  · have hhi := Rat.cast_le (K:=ℝ) |>.mpr (of_decide_eq_true (hv _ (hk i))).2.2.1
    norm_num at hhi ⊢
    exact hhi
  · intro i a
    have hh : (c.table f).initValid c.state (c.clamp i) a = true := by
      cases a
      · exact (hc _ (hk i)).1.1.2
      · exact (hc _ (hk i)).1.2
    simpa only [Table.initValid,table,state,he] using hh

end Trace

end
end GlobalOptimality.FourIndices.Arc
