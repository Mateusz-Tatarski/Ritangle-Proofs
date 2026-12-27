module

public import Ritangle2020.GreenTurn
public import Ritangle2020.ArcLift
public import Ritangle2020.Obstruction

@[expose] public section

/-! The two complementary components of a simple Lipschitz loop. -/
namespace Ritangle2020.Green
open Set MeasureTheory Metric Filter Excursions
open scoped Topology ENNReal
noncomputable section

variable (A : Arc)

def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

private theorem no_two_bounded (he : A.γ A.l = A.γ A.r) {p q r : Plane}
    (hp : p ∉ A.trace) (hq : q ∉ A.trace) (hr : r ∉ A.trace)
    (hpq : q ∉ connectedComponentIn A.traceᶜ p) (hpr : r ∉ connectedComponentIn A.traceᶜ p)
    (hqr : r ∉ connectedComponentIn A.traceᶜ q)
    (hb : Bornology.IsBounded (connectedComponentIn A.traceᶜ p))
    (hc : Bornology.IsBounded (connectedComponentIn A.traceᶜ q)) : False := by
  let H : Set Plane := {A.γ A.l}
  have hends : A.ends ⊆ H := by simp [Arc.ends,he,H]
  have hd : Disjoint A.core H := by
    rw [disjoint_left]
    rintro _ ⟨s,ht,rfl⟩ h
    exact ht.1.ne' (A.inj (Ioo_subset_Ico_self ht) ⟨le_rfl,A.lt⟩ h)
  have hH : H ∪ A.trace = A.trace :=
    union_eq_self_of_subset_left (singleton_subset_iff.mpr ⟨_,left_mem_Icc.mpr A.lt.le,rfl⟩)
  have hf (s : Plane) (hs : s ∉ A.trace) : ContinuousOn (phase s r) (H ∪ A.trace) := by
    rw [hH]
    exact (phase_continuous _ _).mono fun x hx e =>
      e.elim (fun e' => hs (e' ▸ hx)) (fun e' => hr (e' ▸ hx))
  let f := fun _ : Plane => (phase p r (A.γ A.l) : ℂ).arg
  let g := fun _ : Plane => (phase q r (A.γ A.l) : ℂ).arg
  obtain ⟨n,m,hn,k,hk,ek⟩ := arc_lift A isClosed_singleton hends hd
    (show ContinuousOn f H from continuousOn_const) (show ContinuousOn g H from continuousOn_const)
    (hf p hp) (hf q hq)
    (fun x hx => (Circle.exp_arg _).trans (congrArg (phase p r) (show x = _ from hx).symm))
    (fun x hx => (Circle.exp_arg _).trans (congrArg (phase q r) (show x = _ from hx).symm))
  rw [hH] at hk ek
  rcases hn with hn|hm
  · exact no_phase_product_lift A.compact.isClosed hp hq hr hpq hpr hb n m hn k hk ek
  · have hqp : p ∉ connectedComponentIn A.traceᶜ q := fun h =>
      hpq (by rw [← connectedComponentIn_eq h]; exact mem_connectedComponentIn hq)
    exact no_phase_product_lift A.compact.isClosed hq hp hr hqp hqr hc m n hm k hk
      (fun x hx => (ek x hx).trans (mul_comm _ _))

private def outside (R : ℝ) : Set Plane :=
  {x | x 0 < -R ∨ R < x 0 ∨ x 1 < -R ∨ R < x 1}

private theorem outside_connected (R : ℝ) : IsPreconnected (outside R) := by
  let L := {x : Plane | x 0 < -R}
  let D := {x : Plane | x 1 < -R}
  let W := {x : Plane | R < x 0}
  let U := {x : Plane | R < x 1}
  have h (i : Fin 2) : IsLinearMap ℝ (fun x : Plane => x i) :=
    (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) i).isLinear
  have hl : IsPreconnected L := (convex_halfSpace_lt (h 0) (-R)).isPreconnected
  have hd : IsPreconnected D := (convex_halfSpace_lt (h 1) (-R)).isPreconnected
  have hw : IsPreconnected W := (convex_halfSpace_gt (h 0) R).isPreconnected
  have hu : IsPreconnected U := (convex_halfSpace_gt (h 1) R).isPreconnected
  have he : outside R = ((L ∪ D) ∪ W) ∪ U := by
    ext x
    simp only [outside,mem_ofPred_eq,mem_union,L,D,W,U]
    tauto
  rw [he]
  exact IsPreconnected.union (pt (R+1) (R+1)) (Or.inr (show R < R+1 by linarith))
    (show R < R+1 by linarith)
    (IsPreconnected.union (pt (R+1) (-R-1)) (Or.inr (show -R-1 < -R by linarith))
      (show R < R+1 by linarith)
      (IsPreconnected.union (pt (-R-1) (-R-1)) (show -R-1 < -R by linarith)
        (show -R-1 < -R by linarith) hl hd) hw) hu

private theorem bounded_inside (R : ℝ) : Bornology.IsBounded (outside R)ᶜ := by
  apply (isBounded_closedBall (x := (0:Plane)) (r := 2*|R|)).subset
  intro x hx
  have h : ¬ (x 0 < -R ∨ R < x 0 ∨ x 1 < -R ∨ R < x 1) := hx
  push Not at h
  rw [mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq,Fin.sum_univ_two,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.sqrt_le_iff]
  have h₁ : |x 0| ≤ |R| := abs_le.mpr ⟨by linarith [le_abs_self R,h.1],h.2.1.trans (le_abs_self R)⟩
  have h₂ : |x 1| ≤ |R| := abs_le.mpr ⟨by linarith [le_abs_self R,h.2.2.1],h.2.2.2.trans (le_abs_self R)⟩
  exact ⟨by positivity,by nlinarith [abs_nonneg R,abs_nonneg (x 0),abs_nonneg (x 1)]⟩

theorem exterior_zero (he : A.γ A.l = A.γ A.r) {p : Plane} (hp : p ∉ A.trace)
    (hb : Bornology.IsBounded (connectedComponentIn A.traceᶜ p))
    {q : Plane} (hq : q ∉ A.trace) (hqp : q ∉ connectedComponentIn A.traceᶜ p) :
    wind A q = 0 := by
  obtain ⟨R,hR⟩ := (A.compact.isBounded.union hb).subset_closedBall 0
  have hO : outside R ⊆ (A.trace ∪ connectedComponentIn A.traceᶜ p)ᶜ := by
    intro x hx h
    have h' := mem_closedBall.mp (hR h)
    have h₁ (i : Fin 2) : |x i| ≤ R := by
      have h₂ := (PiLp.dist_apply_le x 0 i).trans h'
      simpa [Real.dist_eq] using h₂
    rcases hx with h|h|h|h
    · linarith [(abs_le.mp (h₁ 0)).1]
    · linarith [(abs_le.mp (h₁ 0)).2]
    · linarith [(abs_le.mp (h₁ 1)).1]
    · linarith [(abs_le.mp (h₁ 1)).2]
  have hsub : outside R ⊆ A.traceᶜ := fun x hx h => hO hx (Or.inl h)
  obtain ⟨y,hy⟩ := (ae_regular (coordinate_lip A 1).choose_spec).exists
  let z := pt (R+1) y
  have hz : z ∈ outside R := Or.inr (Or.inl (show R < R+1 by linarith))
  have hqz : z ∈ connectedComponentIn A.traceᶜ q := by
    by_contra hn
    have hc : connectedComponentIn A.traceᶜ q ⊆ (outside R)ᶜ := by
      intro w hw hw'
      apply hn
      rw [connectedComponentIn_eq hw]
      exact (outside_connected R).subset_connectedComponentIn hw' hsub hz
    exact no_two_bounded A he hp hq (hsub hz) hqp (fun h => hO hz (Or.inr h)) hn hb
      ((bounded_inside R).subset hc)
  rw [wind_const A he hq hqz]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_zero,wind_count A he (hsub hz) hy]
  apply Finset.sum_eq_zero
  intro t ht
  have h := (regular_finite (y_continuous A) hy).mem_toFinset.mp ht
  have hx : |A.γ t 0| ≤ R := by
    have h' := mem_closedBall.mp (hR (Or.inl ⟨t,h.1,rfl⟩))
    simpa [Real.dist_eq] using (PiLp.dist_apply_le (A.γ t) 0 0).trans h'
  exact ite_eq_right (by change ¬ R+1 < A.γ t 0; linarith [(abs_le.mp hx).2])

private theorem hit_level {p : Plane} (hp : p ∉ A.trace)
    (hb : Bornology.IsBounded (connectedComponentIn A.traceᶜ p)) :
    ∃ y, regular A.l A.r (yCoord A) y ∧ ∃ t ∈ Icc A.l A.r, yCoord A t = y := by
  let S := connectedComponentIn A.traceᶜ p
  have ho : IsOpen S := A.compact.isClosed.isOpen_compl.connectedComponentIn
  have hF : Continuous (fun y => pt (p 0) y) := by
    unfold pt
    fun_prop
  have hp' : pt (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
  have hne : ((fun y => pt (p 0) y) ⁻¹' S).Nonempty :=
    ⟨p 1,show pt (p 0) (p 1) ∈ S from hp'.symm ▸ mem_connectedComponentIn hp⟩
  obtain ⟨y,hy,hy'⟩ := (Measure.dense_of_ae (ae_regular (coordinate_lip A 1).choose_spec))
    |>.inter_open_nonempty _ (ho.preimage hF) hne
  refine ⟨y,hy',?_⟩
  by_contra hn
  let T := range (fun x => pt x y)
  have hc : IsPreconnected T := isPreconnected_range (by unfold pt; fun_prop)
  have hsub : T ⊆ A.traceᶜ := by
    rintro _ ⟨x,rfl⟩ ⟨t,ht,he⟩
    exact hn ⟨t,ht,congrArg (fun w => w 1) he⟩
  have hS : T ⊆ S := by
    rw [show S = _ from connectedComponentIn_eq hy]
    exact hc.subset_connectedComponentIn (mem_range_self (p 0)) hsub
  obtain ⟨R,hR⟩ := hb.subset_closedBall 0
  have hh := mem_closedBall.mp (hR (hS (mem_range_self (R+1))))
  have h := (PiLp.dist_apply_le (pt (R+1) y) 0 0).trans hh
  change dist (R+1) 0 ≤ R at h
  rw [Real.dist_eq,sub_zero] at h
  linarith [le_abs_self (R+1)]

/-- A regular level meeting a simple loop has a unique rightmost
intersection. Immediately to its left the winding number is ±1. -/
theorem interior_unit (he : A.γ A.l = A.γ A.r) {p : Plane} (hp : p ∉ A.trace)
    (hb : Bornology.IsBounded (connectedComponentIn A.traceᶜ p)) :
    |(wind A p : ℝ)| = 1 := by
  obtain ⟨y,hy,t,ht,hyt⟩ := hit_level A hp hb
  let T := (regular_finite (y_continuous A) hy).toFinset
  have hT (u : ℝ) : u ∈ T ↔ u ∈ Icc A.l A.r ∧ yCoord A u = y :=
    (regular_finite (y_continuous A) hy).mem_toFinset
  obtain ⟨c,hc,hmax⟩ := T.exists_max_image (xCoord A) ⟨t,(hT t).mpr ⟨ht,hyt⟩⟩
  have hlt (u : ℝ) (hu : u ∈ T.erase c) : xCoord A u < xCoord A c := by
    obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hu
    refine (hmax u hu).lt_of_ne ?_
    intro h
    have hu' := (hy u ((hT u).mp hu).1 ((hT u).mp hu).2).1
    have hc' := (hy c ((hT c).mp hc).1 ((hT c).mp hc).2).1
    apply hne (A.inj (Ioo_subset_Ico_self hu') (Ioo_subset_Ico_self hc') ?_)
    ext i
    fin_cases i
    · exact h
    · exact ((hT u).mp hu).2.trans ((hT c).mp hc).2.symm
  obtain ⟨x,hx,hx'⟩ : ∃ x : ℝ, x < xCoord A c ∧ ∀ u ∈ T.erase c, xCoord A u < x := by
    have h₁ : ∀ᶠ x in 𝓝[<] (xCoord A c), ∀ u ∈ T.erase c, xCoord A u < x :=
      (T.erase c).eventually_all.mpr fun u hu =>
        (eventually_gt_nhds (hlt u hu)).filter_mono nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and h₁).exists
  let z := pt x y
  have hz : z ∉ A.trace := by
    rintro ⟨u,hu,eq⟩
    have h : u ∈ T := (hT u).mpr ⟨hu,congrArg (fun w => w 1) eq⟩
    have h' : xCoord A u = x := congrArg (fun w => w 0) eq
    by_cases e : u = c
    · exact hx.ne' (e ▸ h')
    exact (hx' u (Finset.mem_erase.mpr ⟨e,h⟩)).ne h'
  have hw : |(wind A z : ℝ)| = 1 := by
    rw [wind_count A he hz hy]
    change |∑ u ∈ T, if x < xCoord A u then orientation (deriv (yCoord A) u) else 0| = 1
    rw [Finset.sum_eq_single_of_mem c hc,ite_eq_left hx]
    · unfold orientation
      split <;> norm_num
    · exact fun u hu hne => ite_eq_right (hx' u (Finset.mem_erase.mpr ⟨hne,hu⟩)).not_gt
  have hz' : z ∈ connectedComponentIn A.traceᶜ p := by
    by_contra h
    simp [exterior_zero A he hp hb hz h] at hw
  rw [wind_const A he hp hz']
  exact hw

end
end Ritangle2020.Green
