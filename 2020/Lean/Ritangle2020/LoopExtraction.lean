module

public import Ritangle2020.BallWalks
public import Ritangle2020.Separators

@[expose] public section

/-! Extracting simple rectifiable separators from a closed set of finite length.
The approximating loops are walks inside open ball covers. No finiteness or
local connectedness assumption on the original set is needed. -/
namespace Ritangle2020
open Set Metric MeasureTheory Winding
open scoped ENNReal
noncomputable section

def loopBound (S : Set Plane) : NNReal :=
  ⟨6 * ((μH[1] S).toReal + 2), by positivity⟩

theorem nearby_indexed_loop {S : Set Plane} (hs : IsCompact S)
    (hfin : μH[1] S < ∞) {p q : Plane} (hp : p ∉ S) (hq : q ∉ S)
    (hsep : q ∉ connectedComponentIn Sᶜ p)
    (hb : Bornology.IsBounded (connectedComponentIn Sᶜ p))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ γ : BoundedContinuousFunction unitInterval Plane,
      LipschitzWith (loopBound S) γ ∧ γ 0 = γ 1 ∧ index p q γ ≠ 0 ∧
      ∀ t, ∃ x ∈ S, dist (γ t) x ≤ δ := by
  have hn : S.Nonempty := by
    by_contra he
    exact no_phase_lift hs.isClosed hp hq hsep hb (fun _ => 0) continuousOn_const
      (fun x hx => (he ⟨x,hx⟩).elim)
  obtain ⟨u,hu,hu'⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl p hp
  obtain ⟨v,hv,hv'⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl q hq
  let ε := min (δ/2) (min u v / 2)
  have hε : 0 < ε := by unfold ε; positivity
  have he : 2*ε ≤ δ := by linarith [min_le_left (δ/2) (min u v/2)]
  have he' : 2*ε ≤ min u v := by linarith [min_le_right (δ/2) (min u v/2)]
  obtain ⟨t,c,r,hc,hr,ht,hsum⟩ := finite_ball_cover hs hn hfin hε
  let U := ballUnion c r t
  have hU : U ⊆ {p,q}ᶜ := by
    intro x hx
    obtain ⟨i,_,hxi⟩ := mem_iUnion₂.mp hx
    have hd := (mem_ball.mp hxi).trans_le ((hr i).2.trans he')
    rw [dist_comm] at hd
    rintro (rfl|e)
    · exact hu' (mem_ball.mpr (hd.trans_le (min_le_left _ _))) (hc i)
    · rw [e] at hd
      exact hv' (mem_ball.mpr (hd.trans_le (min_le_right _ _))) (hc i)
  have hw : ∃ (x : Plane) (M : ℝ) (w : Walk U x x M),
      M ≤ 3 * (2 * ∑ i ∈ t, r i) ∧ index p q w.reparam ≠ 0 := by
    by_contra! h
    obtain ⟨f,hf,hf'⟩ := ballUnion_lift c r t (fun i => (hr i).1) hU h
    exact no_phase_lift hs.isClosed hp hq hsep hb f (hf.mono ht) (fun x hx => hf' x (ht hx))
  obtain ⟨x,M,w,hl,hi⟩ := hw
  let γ := BoundedContinuousFunction.mkOfCompact ⟨w.reparam,w.reparam_lip.continuous⟩
  refine ⟨γ,w.reparam_lip.weaken ?_,?_,hi,?_⟩
  · change M ≤ 6 * ((μH[1] S).toReal + 2)
    linarith
  · change w.f (M*0) = w.f (M*1)
    rw [mul_zero,mul_one,w.start 0 le_rfl,w.finish M le_rfl]
  · intro s
    obtain ⟨i,_,hxi⟩ := mem_iUnion₂.mp (w.mem (M*s))
    exact ⟨c i,hc i, (mem_ball.mp hxi).le.trans ((hr i).2.trans he)⟩

/-- A bounded complementary component can be separated from any other
component by a simple Lipschitz loop contained in the original set. -/
theorem simple_separator {S : Set Plane} (hs : IsCompact S)
    (hfin : μH[1] S < ∞) {p q : Plane} (hp : p ∉ S) (hq : q ∉ S)
    (hsep : q ∉ connectedComponentIn Sᶜ p)
    (hb : Bornology.IsBounded (connectedComponentIn Sᶜ p)) :
    Nonempty (SimpleLoop S p q) := by
  let δ := fun n : ℕ => (1:ℝ) / (n+1)
  have hδ : ∀ n, 0 < δ n := by intro n; unfold δ; positivity
  have hδ' : ∀ n, δ n ≤ 1 := fun n =>
    (div_le_one (by positivity : (0:ℝ) < n+1)).mpr (by simp)
  choose γ hl he hi hn using fun n =>
    nearby_indexed_loop hs hfin hp hq hsep hb (hδ n) (hδ' n)
  obtain ⟨β,hβ⟩ := limit_indexedLoop hs hp hq (loopBound S) γ hl he hi δ
    tendsto_one_div_add_atTop_nhds_zero_nat hδ' hn
  exact exists_simple_loop hs hp hq hβ.1 hβ.2.2.1 (range_subset_iff.mpr hβ.2.1) hβ.2.2.2


theorem Dissection.simple_separators {a : ℝ} (D : Dissection a)
    (p : Fin 4 → Plane) (hp : ∀ i, p i ∈ D.pieces i) (i j : Fin 4) (hij : i ≠ j) :
    Nonempty (SimpleLoop D.supportSet (p i) (p j)) := by
  apply simple_separator D.support_compact D.support_length
    (D.piece_outside_support i (hp i)) (D.piece_outside_support j (hp j))
  · rw [D.support_component i (hp i)]
    exact fun h => disjoint_left.mp (D.disjoint hij) h (hp j)
  · apply inner_component_bounded D.width subset_union_right
    have hi : p i ∈ interior (rectangle a) \ D.cuts := D.cover ▸ mem_iUnion.mpr ⟨i,hp i⟩
    exact ⟨hi.1,D.piece_outside_support i (hp i)⟩

end
end Ritangle2020
