module

public import Ritangle2020.Excursions
public import Ritangle2020.Phase

@[expose] public section

/-! A single added arc imposes at most one integer obstruction to lifting
circle-valued maps to the real line. -/
namespace Ritangle2020.Excursions
open Set

/-- Continue the given starting angle along the arc, recording how many
full turns separate the final angle from the prescribed one. -/
theorem lift_parameter {H : Set Plane} (A : Arc) (hends : A.ends ⊆ H)
    {f : Plane → ℝ} {P : Plane → Circle} (hP : ContinuousOn P (H ∪ A.trace))
    (ef : ∀ x ∈ H, Circle.exp (f x) = P x) :
    ∃ u : ℝ → ℝ, Continuous u ∧ u A.l = f (A.γ A.l) ∧
      (∀ t ∈ Icc A.l A.r, Circle.exp (u t) = P (A.γ t)) ∧
      ∃ d : ℤ, u A.r = f (A.γ A.r) + d * (2 * Real.pi) := by
  let s : ℝ → ℝ := fun t => projIcc A.l A.r A.lt.le t
  have hs : Continuous s := continuous_subtypeVal.comp continuous_projIcc
  have hs' (t : ℝ) : s t ∈ Icc A.l A.r := (projIcc A.l A.r A.lt.le t).property
  have he (t : ℝ) (ht : t ∈ Icc A.l A.r) : s t = t :=
    congrArg Subtype.val (projIcc_of_mem _ ht)
  have hc : Continuous (fun t => P (A.γ (s t))) :=
    hP.comp_continuous (A.cont.comp_continuous hs hs')
      (fun t => Or.inr ⟨s t,hs' t,rfl⟩)
  have hl : Circle.exp (f (A.γ A.l)) = P (A.γ (s A.l)) := by
    rw [he _ (left_mem_Icc.mpr A.lt.le)]
    exact ef _ (hends (Or.inl rfl))
  obtain ⟨u,⟨hu,hu'⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨_,hc⟩ A.l (f (A.γ A.l)) hl
  have h (t : ℝ) (ht : t ∈ Icc A.l A.r) : Circle.exp (u t) = P (A.γ t) := by
    exact (congrFun hu' t).trans (congrArg (fun x => P (A.γ x)) (he t ht))
  refine ⟨u,u.continuous,hu,h,Circle.exp_eq_exp.mp ?_⟩
  exact (h _ (right_mem_Icc.mpr A.lt.le)).trans (ef _ (hends (Or.inr rfl))).symm

/-- A continuous function on the parameter interval descends to the trace
if its endpoint values agree whenever the endpoints coincide. -/
private theorem descend (A : Arc) {u : ℝ → ℝ} (hu : Continuous u)
    (he : A.γ A.l = A.γ A.r → u A.l = u A.r) :
    ∃ v : Plane → ℝ, ContinuousOn v A.trace ∧
      ∀ t ∈ Icc A.l A.r, v (A.γ t) = u t := by
  classical
  let T := Icc A.l A.r
  let γ : T → A.trace := fun t => ⟨A.γ t, t.val,t.property,rfl⟩
  have hc : Continuous γ := A.cont.domRestrict.subtype_mk _
  have hs : Function.Surjective γ := by
    rintro ⟨_,t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,rfl⟩
  have hq := Topology.IsQuotientMap.of_surjective_continuous hs hc
  let v : Plane → ℝ := fun x => if hx : x ∈ A.trace then u (hs ⟨x,hx⟩).choose else 0
  have hv (t : ℝ) (ht : t ∈ T) : v (A.γ t) = u t := by
    have hx : A.γ t ∈ A.trace := ⟨t,ht,rfl⟩
    rw [show v (A.γ t) = u (hs ⟨A.γ t,hx⟩).choose from dite_eq_left hx]
    let s := (hs ⟨A.γ t,hx⟩).choose
    have e : A.γ s = A.γ t := congrArg Subtype.val (hs ⟨A.γ t,hx⟩).choose_spec
    rcases s.property.2.eq_or_lt with hs'|hs' <;> rcases ht.2.eq_or_lt with ht'|ht'
    · exact congrArg u (hs'.trans ht'.symm)
    · rw [hs'] at e
      rcases ht.1.eq_or_lt with h|h
      · rw [hs',← h]
        rw [← h] at e
        exact (he e.symm).symm
      · exact (A.last t ⟨h,ht'⟩ e.symm).elim
    · rw [ht'] at e
      rcases s.property.1.eq_or_lt with h|h
      · rw [← h,ht']
        rw [← h] at e
        exact he e
      · exact (A.last s ⟨h,hs'⟩ e).elim
    · exact congrArg u (A.inj ⟨s.property.1,hs'⟩ ⟨ht.1,ht'⟩ e)
  refine ⟨v,continuousOn_iff_continuous_domRestrict.mpr (hq.continuous_iff.mpr ?_),hv⟩
  exact (hu.comp continuous_subtypeVal).congr (fun t => (hv t t.property).symm)



theorem glue {H : Set Plane} (A : Arc) (hc : IsClosed H) (hd : Disjoint A.core H)
    {f : Plane → ℝ} (hf : ContinuousOn f H)
    {u : ℝ → ℝ} (hu : Continuous u)
    (hl : u A.l = f (A.γ A.l)) (hr : u A.r = f (A.γ A.r)) :
    ∃ k : Plane → ℝ, ContinuousOn k (H ∪ A.trace) ∧
      (∀ x ∈ H, k x = f x) ∧ (∀ t ∈ Icc A.l A.r, k (A.γ t) = u t) := by
  classical
  obtain ⟨v,hv,hv'⟩ := descend A hu (fun e => hl.trans ((congrArg f e).trans hr.symm))
  let k : Plane → ℝ := fun x => if x ∈ H then f x else v x
  have hk (x : Plane) (hx : x ∈ H) : k x = f x := ite_eq_left hx
  have hk' (x : Plane) (hx : x ∈ A.trace) : k x = v x := by
    by_cases h : x ∈ H
    · rw [hk x h]
      rw [Arc.trace_eq] at hx
      rcases hx with hx|hx
      · exact (disjoint_left.mp hd hx h).elim
      · rcases hx with rfl|rfl
        · exact hl.symm.trans (hv' _ (left_mem_Icc.mpr A.lt.le)).symm
        · exact hr.symm.trans (hv' _ (right_mem_Icc.mpr A.lt.le)).symm
    · exact ite_eq_right h
  exact ⟨k,(hf.congr hk).union_of_isClosed (hv.congr hk') hc A.compact.isClosed,hk,
    fun t ht => (hk' _ ⟨t,ht,rfl⟩).trans (hv' t ht)⟩

/-- Adding an arc whose interior misses the old set imposes at most one
integer obstruction. Two circle-valued functions lifting on the old set
therefore have a nontrivial product of powers lifting on the enlarged set. -/
theorem arc_lift {H : Set Plane} (A : Arc) (hc : IsClosed H) (hends : A.ends ⊆ H)
    (hd : Disjoint A.core H) {f g : Plane → ℝ} {P Q : Plane → Circle}
    (hf : ContinuousOn f H) (hg : ContinuousOn g H)
    (hP : ContinuousOn P (H ∪ A.trace)) (hQ : ContinuousOn Q (H ∪ A.trace))
    (ef : ∀ x ∈ H, Circle.exp (f x) = P x) (eg : ∀ x ∈ H, Circle.exp (g x) = Q x) :
    ∃ n m : ℤ, (n ≠ 0 ∨ m ≠ 0) ∧ ∃ k : Plane → ℝ, ContinuousOn k (H ∪ A.trace) ∧
      ∀ x ∈ H ∪ A.trace, Circle.exp (k x) = (P x)^n * (Q x)^m := by
  obtain ⟨u,hu,hu₀,hu',d,hu₁⟩ := lift_parameter A hends hP ef
  obtain ⟨v,hv,hv₀,hv',e,hv₁⟩ := lift_parameter A hends hQ eg
  have h : ∃ n m : ℤ, (n ≠ 0 ∨ m ≠ 0) ∧ n*d + m*e = 0 := by
    by_cases h : d = 0 ∧ e = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [h.1]⟩
    · exact ⟨e,-d,by grind,by ring⟩
  obtain ⟨n,m,hnm,he⟩ := h
  let F := fun x => (n : ℝ) * f x + (m : ℝ) * g x
  let U := fun t => (n : ℝ) * u t + (m : ℝ) * v t
  have hF : ContinuousOn F H := (hf.const_mul _).add (hg.const_mul _)
  have hU : Continuous U := (hu.const_mul _).add (hv.const_mul _)
  have hl : U A.l = F (A.γ A.l) := by simp [U,F,hu₀,hv₀]
  have hr : U A.r = F (A.γ A.r) := by
    have he' : (n : ℝ)*d + (m : ℝ)*e = 0 := by exact_mod_cast he
    unfold U F
    rw [hu₁,hv₁]
    linear_combination (2 * Real.pi) * he'
  obtain ⟨k,hk,hk₀,hk₁⟩ := glue A hc hd hF hU hl hr
  refine ⟨n,m,hnm,k,hk,?_⟩
  rintro x (hx|⟨t,ht,rfl⟩)
  · rw [hk₀ x hx]
    unfold F
    rw [Circle.exp_add,← zsmul_eq_mul,← zsmul_eq_mul,Circle.exp_zsmul,Circle.exp_zsmul,
      ef x hx,eg x hx]
  · rw [hk₁ t ht]
    unfold U
    rw [Circle.exp_add,← zsmul_eq_mul,← zsmul_eq_mul,Circle.exp_zsmul,Circle.exp_zsmul,
      hu' t ht,hv' t ht]

end Ritangle2020.Excursions
