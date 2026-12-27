module

public import Ritangle2020.Green
public import Ritangle2020.PathIntegral
public import Ritangle2020.InteriorCycle
public import Ritangle2020.JoinLift

@[expose] public section

/-! The two sides of a simple crosscut and the area enclosed by
closing it along one of the two arcs of the rectangle boundary. -/
namespace Ritangle2020
open Set Metric MeasureTheory Excursions
open scoped ENNReal
noncomputable section

namespace Curve
variable {a : ℝ} {P Q : Curve}

theorem trace_compact (P : Curve) : IsCompact P.trace :=
  isCompact_Icc.image_of_continuousOn P.lip.continuousOn

theorem as_arc (P : Curve) (hp : InjOn P.f (Icc 0 1)) :
    ∃ A : Arc, A.γ = P.f ∧ A.l = 0 ∧ A.r = 1 := by
  exact ⟨⟨P.f,0,1,zero_lt_one,P.lip.continuousOn,⟨P.K,P.lip⟩,
    hp.mono Ico_subset_Icc_self,fun _ ht h => ht.2.ne
      (hp (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one) h)⟩,rfl,rfl,rfl⟩

/-- The union of two simple arcs sharing only their two endpoints is a loop. -/
theorem glue_loop (he : P.finish = Q.start) (he' : Q.finish = P.start)
    (hp : InjOn P.f (Icc 0 1)) (hq : InjOn Q.f (Icc 0 1))
    (hd : P.trace ∩ Q.trace ⊆ {P.start,P.finish}) :
    ∃ A : Arc, A.γ = (P.glue Q he).f ∧ A.l = 0 ∧ A.r = 1 ∧
      A.γ A.l = A.γ A.r ∧ A.trace = P.trace ∪ Q.trace := by
  let B := P.glue Q he
  have hB : B.f 0 = B.f 1 := by
    change B.start = B.finish
    simp [B,he']
  have hi : InjOn B.f (Ico 0 1) := by
    intro s hs t ht h
    wlog hst : s ≤ t generalizing s t
    · exact (this ht hs h.symm (le_of_not_ge hst)).symm
    by_cases ht' : t ≤ 1/2
    · rw [glue_left he _ (hst.trans ht'),glue_left he _ ht'] at h
      have e := hp (show 2*s ∈ Icc (0:ℝ) 1 from ⟨by linarith [hs.1],by linarith⟩)
        (show 2*t ∈ Icc (0:ℝ) 1 from ⟨by linarith [ht.1],by linarith⟩) h
      linarith
    by_cases hs' : 1/2 ≤ s
    · rw [glue_right he _ hs',glue_right he _ (hs'.trans hst)] at h
      have e := hq (show 2*s-1 ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith [hs.2]⟩)
        (show 2*t-1 ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith [ht.2]⟩) h
      linarith
    rw [glue_left he _ (le_of_not_ge hs'),glue_right he _ (le_of_not_ge ht')] at h
    have hs₀ : 2*s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith⟩
    have ht₀ : 2*t-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩
    rcases hd ⟨⟨_,hs₀,rfl⟩,⟨_,ht₀,h.symm⟩⟩ with e|e
    · have b := hq ht₀ (by simp) (h.symm.trans ((show P.f (2*s) = P.start from e).trans he'.symm))
      linarith [ht.2]
    · have a := hp hs₀ (by simp) e
      have b := hq ht₀ (by simp) (h.symm.trans ((show P.f (2*s) = P.finish from e).trans he))
      linarith
  let A : Arc := ⟨B.f,0,1,zero_lt_one,B.lip.continuousOn,⟨B.K,B.lip⟩,hi,
    fun _ ht h => ht.1.ne' (hi (Ioo_subset_Ico_self ht) ⟨le_rfl,zero_lt_one⟩ (h.trans hB.symm))⟩
  exact ⟨A,rfl,rfl,rfl,hB,glue_trace he⟩

theorem closed_moment (P : Curve) (he : P.start = P.finish) :
    P.moment = -(∫ t in (0:ℝ)..1, P.f t 0 * deriv (fun u => P.f u 1) t) := by
  have h := P.hy.integral_mul_deriv_eq_deriv_mul P.hx
  have hx : P.x 0 = P.x 1 := congrArg (fun z => z 0) he
  have hy : P.y 0 = P.y 1 := congrArg (fun z => z 1) he
  rw [hx,hy,sub_self,zero_sub] at h
  simp_rw [mul_comm (deriv P.y _) (P.x _)] at h
  exact h

private theorem rect_closed (a : ℝ) : IsClosed (rectangle a) := by
  have x : Continuous (fun p : Plane => p 0) := by fun_prop
  have y : Continuous (fun p : Plane => p 1) := by fun_prop
  exact (isClosed_le continuous_const x).inter ((isClosed_le x continuous_const).inter
    ((isClosed_le continuous_const y).inter (isClosed_le y continuous_const)))

private theorem rect_bounded (a : ℝ) (ha : 1 ≤ a) : Bornology.IsBounded (rectangle a) := by
  apply (Metric.isBounded_closedBall (x := (0:Plane)) (r := a+1)).subset
  intro x h
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h.1, abs_of_nonneg h.2.2.1,
    Real.sqrt_le_iff]
  exact ⟨by linarith,by nlinarith [h.1,h.2.1,h.2.2.1,h.2.2.2]⟩

private theorem wall_core {Q : Curve} (hq : InjOn Q.f (Icc 0 1)) :
    Q.trace \ Q.core = {Q.start,Q.finish} := by
  rw [Q.trace_eq]
  refine Subset.antisymm (fun x hx => hx.1.resolve_left hx.2) ?_
  intro x hx
  refine ⟨Or.inr hx,?_⟩
  rintro ⟨t,ht,rfl⟩
  rcases hx with h|h
  · exact ht.1.ne' (hq (Ioo_subset_Icc_self ht) (left_mem_Icc.mpr zero_le_one) h)
  · exact ht.2.ne (hq (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one) h)

/-- A simple arc cannot enclose a bounded complementary component. -/
private theorem no_enclosure (hp : InjOn P.f (Icc 0 1)) {p : Plane} (hp' : p ∉ P.trace)
    (hb : Bornology.IsBounded (connectedComponentIn P.traceᶜ p)) : False := by
  let U := connectedComponentIn P.traceᶜ p
  obtain ⟨r,hr⟩ := (P.trace_compact.isBounded.union hb).subset_closedBall 0
  let q := Green.pt (r+1) 0
  have hq : q ∉ P.trace ∪ U := by
    intro h
    have h' := (PiLp.dist_apply_le q 0 0).trans (mem_closedBall.mp (hr h))
    change dist (r+1) 0 ≤ r at h'
    rw [Real.dist_eq,sub_zero] at h'
    linarith [le_abs_self (r+1)]
  obtain ⟨A,hγ,hl,hu⟩ := as_arc P hp
  have hA : A.trace = P.trace := by rw [Arc.trace,hγ,hl,hu]; rfl
  let H := A.ends
  have hH : H.Finite := (finite_singleton _).insert _
  have hh : H ⊆ A.trace := by rw [A.trace_eq]; exact subset_union_right
  have hd : Disjoint A.core H := by
    rw [disjoint_left]
    rintro _ ⟨t,ht,rfl⟩ h
    rcases h with h|h
    · exact ht.1.ne' (A.inj (Ioo_subset_Ico_self ht) (left_mem_Ico.mpr A.lt) h)
    · exact A.last t ht h
  have hj : ¬ JoinedIn H (A.γ A.l) (A.γ A.r) := by
    intro h
    have hn : A.γ A.l ≠ A.γ A.r := by
      rw [hγ,hl,hu]
      exact fun e => zero_ne_one (hp (by simp) (by simp) e)
    let T := pathComponentIn H (A.γ A.l)
    have hc := (isPathConnected_pathComponentIn h.source_mem).isConnected.isPreconnected
    have ht : T ⊆ ({A.γ A.l} : Set Plane)ᶜ ∪ ({A.γ A.r} : Set Plane)ᶜ :=
      fun x hx => by by_cases e : x = A.γ A.l
                     · exact Or.inr (e.symm ▸ hn)
                     · exact Or.inl e
    obtain ⟨z,hz,hz₁,hz₂⟩ := hc _ _ isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl
      ht ⟨_,h,hn.symm⟩ ⟨_,mem_pathComponentIn_self h.source_mem,hn⟩
    exact (show z ∈ H from pathComponentIn_subset hz).elim hz₁ hz₂
  have hpc : ∀ x ∈ H, IsClosed (pathComponentIn H x) ∧ IsClosed (H \ pathComponentIn H x) :=
    fun _ _ => ⟨(hH.subset pathComponentIn_subset).isClosed,hH.sdiff.isClosed⟩
  have he : H ∪ A.trace = P.trace := (union_eq_self_of_subset_left hh).trans hA
  have hP : ContinuousOn (phase p q) (H ∪ A.trace) := by
    rw [he]
    exact (phase_continuous _ _).mono fun x hx h =>
      h.elim (fun e => hp' (e ▸ hx)) (fun e => hq (Or.inl (e ▸ hx)))
  let f := fun x => (phase p q x : ℂ).arg
  have hf : ContinuousOn f H := hH.continuousOn _
  obtain ⟨g,hg,eg⟩ := join_lift A hH.isClosed subset_rfl hd hj hpc hf hP
    (fun _ _ => Circle.exp_arg _)
  rw [he] at hg eg
  exact no_phase_lift P.trace_compact.isClosed hp' (fun h => hq (Or.inl h))
    (fun h => hq (Or.inr h)) hb g hg eg

/-- At an open piece of the wall away from the cut the incident face is
locally constant, since the interior of a ball in the rectangle is convex. -/
private theorem nearby_wall {E : Set Plane}
    (hE : E ∈ innerFaces a P.trace) {x : Plane} (hx : x ∈ frontier E)
    (hx' : x ∉ P.trace) :
    ∃ r > 0, ∀ z ∈ ball x r, z ∈ frontier (rectangle a) → z ∈ frontier E := by
  obtain ⟨p,hp',rfl⟩ := hE
  let U := interior (rectangle a) \ P.trace
  let V := connectedComponentIn U p
  have ho : IsOpen U := isOpen_interior.sdiff P.trace_compact.isClosed
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp P.trace_compact.isClosed.isOpen_compl x hx'
  let T := ball x r ∩ interior (rectangle a)
  have hconv : Convex ℝ (rectangle a) := by
    have h (i : Fin 2) : IsLinearMap ℝ (fun x : Plane => x i) :=
      (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) i).isLinear
    exact (convex_halfSpace_ge (h 0) 0).inter ((convex_halfSpace_le (h 0) a).inter
      ((convex_halfSpace_ge (h 1) 0).inter (convex_halfSpace_le (h 1) 1)))
  have hT : IsPreconnected T := ((convex_ball x r).inter hconv.interior).isPreconnected
  have hsub : T ⊆ U := fun _ h => ⟨h.2,hb h.1⟩
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff.mp hx.1 _ isOpen_ball (mem_ball_self hr)
  have htw : w ∈ T := ⟨hw,(connectedComponentIn_subset _ _ hw').1⟩
  have hTV : T ⊆ V := by
    rw [show V = _ from connectedComponentIn_eq hw']
    exact hT.subset_connectedComponentIn htw hsub
  refine ⟨r,hr,fun z hz hz' => ⟨closure_mono hTV ?_,?_⟩⟩
  · have hne : (interior (rectangle a)).Nonempty := ⟨p,hp'.1⟩
    apply isOpen_ball.inter_closure
    exact ⟨hz,(hconv.closure_interior_eq_closure_of_nonempty_interior hne).symm ▸ hz'.1⟩
  · exact fun h => hz'.2 (connectedComponentIn_subset _ _ (interior_subset h)).1

/-- A bounded component of the loop in the rectangle is also a component
of the interior with the open crosscut removed. -/
private theorem get_side (ha : 1 ≤ a) (he : P.finish = Q.start) (he' : Q.finish = P.start)
    (hp : InjOn P.f (Icc 0 1)) (hq : InjOn Q.f (Icc 0 1))
    (hi : P.core ⊆ interior (rectangle a)) (hw : Q.trace ⊆ frontier (rectangle a)) :
    ∃ E ∈ innerFaces a P.trace, frontier E ⊆ P.trace ∪ Q.trace ∧
      |(P.glue Q he).moment| = (volume E).toReal := by
  have hd : P.trace ∩ Q.trace ⊆ {P.start,P.finish} := by
    rintro x ⟨hx,hx'⟩
    rw [P.trace_eq] at hx
    exact hx.resolve_left (fun h => (hw hx').2 (hi h))
  obtain ⟨A,hγ,hl,hr,hb,hA⟩ := glue_loop he he' hp hq hd
  have hs : A.trace ⊆ rectangle a := by
    have hw' : Q.trace ⊆ rectangle a := fun x h => ((frontier_coords _ _).mp (hw h)).1
    rw [hA,P.trace_eq]
    refine union_subset (union_subset (hi.trans interior_subset) ?_) hw'
    rintro x (h|h)
    · exact hw' ⟨1,by simp,he'.trans h.symm⟩
    · exact hw' ⟨0,by simp,he.symm.trans h.symm⟩
  obtain ⟨p,hp',hr'⟩ := A.bounded_side hb hs
  let E := connectedComponentIn A.traceᶜ p
  have hE : p ∈ E := mem_connectedComponentIn hp'
  have ho : IsOpen E := A.compact.isClosed.isOpen_compl.connectedComponentIn
  have hsub : E ⊆ interior (rectangle a) \ P.trace := fun x hx =>
    ⟨interior_maximal hr' ho hx,fun h => (connectedComponentIn_subset _ _ hx) (hA.symm ▸ Or.inl h)⟩
  have hsub' : interior (rectangle a) \ P.trace ⊆ A.traceᶜ := by
    rw [hA]
    exact fun x hx h => h.elim hx.2 (fun h' => (hw h').2 hx.1)
  have heq : E = connectedComponentIn (interior (rectangle a) \ P.trace) p :=
    Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hE hsub)
      (connectedComponentIn_mono _ hsub')
  refine ⟨E,⟨p,hsub hE,heq.symm⟩,?_,?_⟩
  · intro x hx
    rw [← hA]
    exact (closure_component_subset_union A.compact.isClosed p hx.1).resolve_left
      (fun h => hx.2 (ho.interior_eq.symm ▸ h))
  · have hgreen := A.green hb hp' ((rect_bounded a ha).subset hr')
    rw [hγ,hl,hr] at hgreen
    rw [closed_moment _ (by simp [he']),abs_neg]
    exact hgreen

private theorem wall_incident (he : P.finish = Q.start) (he' : Q.finish = P.start)
    (hp : InjOn P.f (Icc 0 1)) (hq : InjOn Q.f (Icc 0 1))
    (hi : P.core ⊆ interior (rectangle a)) (hw : Q.trace ⊆ frontier (rectangle a))
    {E : Set Plane} (hE : E ∈ innerFaces a P.trace) (hsub : frontier E ⊆ P.trace ∪ Q.trace) :
    Q.core ⊆ frontier E := by
  have hc : Q.core ⊆ Q.trace := image_mono Ioo_subset_Icc_self
  have hdis : Disjoint Q.core P.trace := by
    rw [disjoint_left,P.trace_eq]
    rintro x hx (h|h)
    · exact (hw (hc hx)).2 (hi h)
    · have h' : x ∈ ({Q.start,Q.finish} : Set Plane) := by
        rcases h with h|h
        · exact Or.inr (h.trans he'.symm)
        · exact Or.inl (h.trans he)
      exact ((wall_core hq).symm ▸ h' : x ∈ Q.trace \ Q.core).2 hx
  have hpc : IsPreconnected Q.core :=
    isPreconnected_Ioo.image _ (Q.lip.continuousOn.mono Ioo_subset_Icc_self)
  have hs : ¬ frontier E ⊆ P.trace := by
    intro hn
    obtain ⟨p,hp',rfl⟩ := hE
    let U := interior (rectangle a) \ P.trace
    let V := connectedComponentIn U p
    have ho : IsOpen V := (isOpen_interior.sdiff P.trace_compact.isClosed).connectedComponentIn
    have hcomp := isPreconnected_connectedComponentIn (F := P.traceᶜ) (x := p)
    have hcover : connectedComponentIn P.traceᶜ p ⊆ V ∪ (closure V)ᶜ := by
      intro x hx
      by_cases h : x ∈ V
      · exact Or.inl h
      exact Or.inr fun hz => (connectedComponentIn_subset _ _ hx)
        (hn ⟨hz,fun h' => h (interior_subset h')⟩)
    have hsub' := hcomp.subset_left_of_subset_union ho isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hcover
      ⟨p,mem_connectedComponentIn hp'.2,mem_connectedComponentIn hp'⟩
    have hbound : Bornology.IsBounded V := by
      have h' : V ⊆ closedBall 0 (|a|+1) := by
        intro x hx
        have hh := interior_subset (connectedComponentIn_subset _ _ hx).1
        rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh.1, abs_of_nonneg hh.2.2.1,
          Real.sqrt_le_iff]
        exact ⟨by positivity,by nlinarith [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,le_abs_self a]⟩
      exact isBounded_closedBall.subset h'
    exact no_enclosure hp hp'.2 (hbound.subset hsub')
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hs
  have hxQ : x ∈ Q.core := by
    by_contra hn
    have h := (hsub hx).resolve_left hx'
    have h' := (wall_core hq).subset ⟨h,hn⟩
    apply hx'
    rw [P.trace_eq]
    rcases h' with h'|h'
    · exact Or.inr (Or.inr (h'.trans he.symm))
    · exact Or.inr (Or.inl (h'.trans he'))
  let W := ⋃ z : ↥(Q.core ∩ frontier E), ball z.val
    (nearby_wall hE z.property.2 (disjoint_left.mp hdis z.property.1)).choose
  have ho : IsOpen W := isOpen_iUnion fun _ => isOpen_ball
  have hW : Q.core ∩ W ⊆ frontier E := by
    rintro x ⟨hx',hx⟩
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    exact (nearby_wall hE z.property.2 (disjoint_left.mp hdis z.property.1)).choose_spec.2
      x hz (hw (hc hx'))
  have hcover : Q.core ⊆ W ∪ (frontier E)ᶜ := by
    intro z hz
    by_cases h : z ∈ frontier E
    · let w : ↥(Q.core ∩ frontier E) := ⟨z,hz,h⟩
      exact Or.inl (mem_iUnion.mpr ⟨w,mem_ball_self
        (nearby_wall hE w.property.2 (disjoint_left.mp hdis w.property.1)).choose_spec.1⟩)
    exact Or.inr h
  intro z hz
  by_contra hn
  obtain ⟨u,hu,hu',hu''⟩ := hpc W _ ho isClosed_frontier.isOpen_compl hcover
    ⟨x,hxQ,(hcover hxQ).resolve_right (not_not.mpr hx)⟩ ⟨z,hz,hn⟩
  exact hu'' (hW ⟨hu,hu'⟩)

private theorem at_most_two (ha : 1 ≤ a) (hp : InjOn P.f (Icc 0 1))
    (hi : P.core ⊆ interior (rectangle a))
    (hs : P.start ∈ frontier (rectangle a)) (hf : P.finish ∈ frontier (rectangle a))
    {E F G : Set Plane} (hE : E ∈ innerFaces a P.trace) (hF : F ∈ innerFaces a P.trace)
    (hG : G ∈ innerFaces a P.trace) (hne : E ≠ F) : G = E ∨ G = F := by
  obtain ⟨A,hγ,hl,hr⟩ := as_arc P hp
  let H := frontier (rectangle a)
  let B := H ∪ A.trace
  have he : A.trace = P.trace := by rw [Arc.trace,hγ,hl,hr]; rfl
  have hb : interior (rectangle a) \ B = interior (rectangle a) \ P.trace := by
    rw [show B = H ∪ A.trace from rfl,he]
    ext x
    exact ⟨fun h => ⟨h.1,fun h' => h.2 (Or.inr h')⟩,
      fun h => ⟨h.1,fun h' => h'.elim (fun u => u.2 h.1) h.2⟩⟩
  have hends : A.ends ⊆ H := by
    rw [Arc.ends,hγ,hl,hr]
    exact fun x h => h.elim (fun e => e.symm ▸ hs) (fun e => e.symm ▸ hf)
  have hd : Disjoint A.core H := by
    rw [Arc.core,hγ,hl,hr,disjoint_left]
    exact fun x hx hz => hz.2 (hi hx)
  obtain ⟨p,hp',rfl⟩ := hE
  obtain ⟨q,hq',rfl⟩ := hF
  obtain ⟨r,hr',rfl⟩ := hG
  rw [← hb] at hp' hq' hr' hne ⊢
  have hw : frontier (rectangle a) ⊆ B := subset_union_left
  have hc : interior (rectangle a) ⊆ Hᶜ := fun _ h e => e.2 h
  have hcon : IsPreconnected (interior (rectangle a)) := by
    have h (i : Fin 2) : IsLinearMap ℝ (fun x : Plane => x i) :=
      (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) i).isLinear
    exact ((convex_halfSpace_ge (h 0) 0).inter ((convex_halfSpace_le (h 0) a).inter
      ((convex_halfSpace_ge (h 1) 0).inter (convex_halfSpace_le (h 1) 1)))).interior.isPreconnected
  by_contra hn
  push Not at hn
  exact no_triple_split ha hw isClosed_frontier A rfl hends hd hp' hq' hr'
    (hcon.subset_connectedComponentIn hr'.1 hc hp'.1)
    (hcon.subset_connectedComponentIn hr'.1 hc hq'.1)
    (face_points_separated hw hp' hne) (face_points_separated hw hp' hn.1.symm)
    (face_points_separated hw hq' hn.2.symm)

/-- The boundary of each of the two sides contains the entire crosscut.
For each interior point one may use a transverse segment on an arbitrarily
short subarc. The rest of the cut together with the walls joins its ends. -/
private theorem cut_incidence (ha : 1 ≤ a) (hp : InjOn P.f (Icc 0 1))
    (hi : P.core ⊆ interior (rectangle a))
    (hs : P.start ∈ frontier (rectangle a)) (hf : P.finish ∈ frontier (rectangle a))
    {E F : Set Plane} (hE : E ∈ innerFaces a P.trace) (hF : F ∈ innerFaces a P.trace)
    (hne : E ≠ F) : P.trace ⊆ frontier E ∩ frontier F := by
  obtain ⟨A,hγ,hl,hr⟩ := as_arc P hp
  have hA : A.trace = P.trace := by rw [Arc.trace,hγ,hl,hr]; rfl
  have hAi : A.core ⊆ interior (rectangle a) := by rw [Arc.core,hγ,hl,hr]; exact hi
  let W := frontier (rectangle a)
  let G := W ∪ A.trace
  have hG : interior (rectangle a) \ G = interior (rectangle a) \ P.trace := by
    rw [show G = W ∪ A.trace from rfl,hA]
    ext x
    exact ⟨fun h => ⟨h.1,fun h' => h.2 (Or.inr h')⟩,
      fun h => ⟨h.1,fun h' => h'.elim (fun u => u.2 h.1) h.2⟩⟩
  have hcore : A.core ⊆ frontier E ∩ frontier F := by
    rintro _ ⟨t,ht,rfl⟩
    rw [← (isClosed_frontier.inter isClosed_frontier).closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hnear := A.cont t (Ioo_subset_Icc_self ht) (isOpen_ball.mem_nhds (mem_ball_self hε))
    obtain ⟨r,hr',hr''⟩ := Metric.mem_nhdsWithin_iff.mp hnear
    let d := min (r/2) (min (t-A.l) (A.r-t))/2
    have hd₁ : 0 < d := by
      unfold d
      exact div_pos (lt_min (by linarith) (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))) (by norm_num)
    have hd₂ : d < r := by unfold d; linarith [min_le_left (r/2) (min (t-A.l) (A.r-t))]
    have hd₃ : A.l < t-d := by
      unfold d
      linarith [min_le_right (r/2) (min (t-A.l) (A.r-t)),min_le_left (t-A.l) (A.r-t),ht.1]
    have hd₄ : t+d < A.r := by
      unfold d
      linarith [min_le_right (r/2) (min (t-A.l) (A.r-t)),min_le_right (t-A.l) (A.r-t),ht.2]
    have hlt : t-d < t+d := by linarith
    have hsub := Icc_subset_Icc hd₃.le hd₄.le
    obtain ⟨K,hK⟩ := A.lip
    let C : Arc := ⟨A.γ,t-d,t+d,hlt,A.cont.mono hsub,⟨K,hK.mono hsub⟩,
      A.inj.mono (Ico_subset_Ico hd₃.le hd₄.le),by
        intro s hs' h
        exact hs'.2.ne (A.inj ⟨hd₃.le.trans hs'.1.le,hs'.2.trans hd₄⟩
          ⟨hd₃.le.trans hlt.le,hd₄⟩ h)⟩
    let H := W ∪ (A.γ '' Icc A.l (t-d) ∪ A.γ '' Icc (t+d) A.r)
    have hleft : IsCompact (A.γ '' Icc A.l (t-d)) :=
      isCompact_Icc.image_of_continuousOn (A.cont.mono (Icc_subset_Icc le_rfl (hlt.trans hd₄).le))
    have hright : IsCompact (A.γ '' Icc (t+d) A.r) :=
      isCompact_Icc.image_of_continuousOn (A.cont.mono (Icc_subset_Icc (hd₃.trans hlt).le le_rfl))
    have hh : IsClosed H := isClosed_frontier.union (hleft.isClosed.union hright.isClosed)
    have hC : C.trace ⊆ A.trace := image_mono hsub
    have hEq : G = H ∪ C.trace := by
      refine Subset.antisymm ?_ (union_subset (union_subset subset_union_left
        (union_subset ((image_mono (Icc_subset_Icc le_rfl (hlt.trans hd₄).le)).trans subset_union_right)
          ((image_mono (Icc_subset_Icc (hd₃.trans hlt).le le_rfl)).trans subset_union_right)))
        (hC.trans subset_union_right))
      rintro x (hx|⟨s,hs',rfl⟩)
      · exact Or.inl (Or.inl hx)
      by_cases h : s ≤ t-d
      · exact Or.inl (Or.inr (Or.inl ⟨s,⟨hs'.1,h⟩,rfl⟩))
      by_cases h' : t+d ≤ s
      · exact Or.inl (Or.inr (Or.inr ⟨s,⟨h',hs'.2⟩,rfl⟩))
      exact Or.inr ⟨s,⟨le_of_not_ge h,le_of_not_ge h'⟩,rfl⟩
    have hD : Disjoint C.core H := by
      rw [disjoint_left]
      rintro _ ⟨s,hs',rfl⟩ (hw|⟨u,hu,eq⟩|⟨u,hu,eq⟩)
      · exact hw.2 (hAi ⟨s,Ioo_subset_Ioo hd₃.le hd₄.le hs',rfl⟩)
      · exact hs'.1.not_ge ((A.inj ⟨hu.1,hu.2.trans_lt (hlt.trans hd₄)⟩
          ⟨hd₃.le.trans hs'.1.le,hs'.2.trans hd₄⟩ eq) ▸ hu.2)
      · rcases hu.2.eq_or_lt with h|h
        · exact A.last s (Ioo_subset_Ioo hd₃.le hd₄.le hs') (eq.symm.trans (congrArg A.γ h))
        · exact hs'.2.not_ge ((A.inj ⟨hd₃.le.trans (hlt.le.trans hu.1),h⟩
            ⟨hd₃.le.trans hs'.1.le,hs'.2.trans hd₄⟩ eq) ▸ hu.1)
    obtain ⟨B,_,hb⟩ := wall_cycle ha
    have hw : IsPathConnected W := by unfold W; rw [← hb]; exact B.pathConnected
    have hl' : A.γ A.l ∈ W := by rw [hγ,hl]; exact hs
    have hr' : A.γ A.r ∈ W := by rw [hγ,hr]; exact hf
    have hls := ((convex_Icc A.l (t-d)).isPathConnected (nonempty_Icc.mpr hd₃.le)).image'
      (A.cont.mono (Icc_subset_Icc le_rfl (hlt.trans hd₄).le))
    have hrs := ((convex_Icc (t+d) A.r).isPathConnected (nonempty_Icc.mpr hd₄.le)).image'
      (A.cont.mono (Icc_subset_Icc (hd₃.trans hlt).le le_rfl))
    have hj : JoinedIn H (C.γ C.l) (C.γ C.r) := by
      have h₁ := hls.joinedIn _ ⟨_,right_mem_Icc.mpr hd₃.le,rfl⟩ _ ⟨_,left_mem_Icc.mpr hd₃.le,rfl⟩
      have h₂ := hrs.joinedIn _ ⟨_,right_mem_Icc.mpr hd₄.le,rfl⟩ _ ⟨_,left_mem_Icc.mpr hd₄.le,rfl⟩
      exact (h₁.mono (subset_union_left.trans subset_union_right)).trans
        (((hw.joinedIn _ hl' _ hr').mono subset_union_left).trans
          (h₂.mono (subset_union_right.trans subset_union_right)))
    obtain ⟨T⟩ := C.transverse hh hD
    have hTc : T.c ∈ Icc (t-d) (t+d) := Ioo_subset_Icc_self T.hc
    have hT := hr'' ⟨mem_ball.mpr (by rw [Real.dist_eq,abs_lt]; constructor <;>
      linarith [hTc.1,hTc.2]),hsub hTc⟩
    obtain ⟨U,hU,V,hV,hne',hu,hv⟩ := T.two_faces hEq (subset_union_left : W ⊆ G)
      (hAi ⟨_,Ioo_subset_Ioo hd₃.le hd₄.le T.hc,rfl⟩) hj
    rw [innerFaces,hG] at hU hV
    refine ⟨_,?_,by rw [dist_comm]; exact mem_ball.mp hT⟩
    rcases at_most_two ha hp hi hs hf hE hF hU hne with rfl|rfl <;>
      rcases at_most_two ha hp hi hs hf hE hF hV hne with rfl|rfl
    · contradiction
    · exact ⟨hu,hv⟩
    · exact ⟨hv,hu⟩
    · contradiction
  rw [← hA,Arc.trace,← closure_Ioo A.lt.ne]
  exact (ContinuousOn.image_closure (s := Ioo A.l A.r)
    (show ContinuousOn A.γ (closure (Ioo A.l A.r)) by rw [closure_Ioo A.lt.ne]; exact A.cont)).trans
    (closure_minimal hcore (isClosed_frontier.inter isClosed_frontier))


private theorem two_sides (ha : 1 ≤ a) (hp : InjOn P.f (Icc 0 1))
    (hi : P.core ⊆ interior (rectangle a))
    (hs : P.start ∈ frontier (rectangle a)) (hf : P.finish ∈ frontier (rectangle a)) :
    ∃ E ∈ innerFaces a P.trace, ∃ F ∈ innerFaces a P.trace, E ≠ F := by
  obtain ⟨A,hγ,hl,hr⟩ := as_arc P hp
  let H := frontier (rectangle a)
  let G := H ∪ A.trace
  have hA : A.trace = P.trace := by rw [Arc.trace,hγ,hl,hr]; rfl
  have hG : interior (rectangle a) \ G = interior (rectangle a) \ P.trace := by
    rw [show G = H ∪ A.trace from rfl,hA]
    ext x
    exact ⟨fun h => ⟨h.1,fun h' => h.2 (Or.inr h')⟩,
      fun h => ⟨h.1,fun h' => h'.elim (fun u => u.2 h.1) h.2⟩⟩
  have hd : Disjoint A.core H := by
    rw [Arc.core,hγ,hl,hr,disjoint_left]
    exact fun x hx hz => hz.2 (hi hx)
  obtain ⟨B,_,hb⟩ := wall_cycle ha
  have hw : IsPathConnected H := by unfold H; rw [← hb]; exact B.pathConnected
  have hj : JoinedIn H (A.γ A.l) (A.γ A.r) := by
    rw [hγ,hl,hr]
    exact hw.joinedIn _ hs _ hf
  obtain ⟨T⟩ := A.transverse isClosed_frontier hd
  have hx : A.γ T.c ∈ interior (rectangle a) := by
    rw [hγ]
    exact hi ⟨_,by rw [← hl,← hr]; exact T.hc,rfl⟩
  obtain ⟨E,hE,F,hF,hne,_⟩ := T.two_faces (show G = _ from rfl)
    (subset_union_left : H ⊆ G) hx hj
  rw [innerFaces,hG] at hE hF
  exact ⟨E,hE,F,hF,hne⟩

private theorem face_frontier {E : Set Plane} (hE : E ∈ innerFaces a P.trace) :
    frontier E ⊆ P.trace ∪ frontier (rectangle a) := by
  obtain ⟨p,hp,rfl⟩ := hE
  let U := interior (rectangle a) \ P.trace
  let V := connectedComponentIn U p
  have ho : IsOpen U := isOpen_interior.sdiff P.trace_compact.isClosed
  have hv : IsOpen V := ho.connectedComponentIn
  intro x hx
  by_contra hx'
  have hr : x ∈ closure (rectangle a) :=
    closure_mono ((connectedComponentIn_subset U p).trans (sdiff_subset.trans interior_subset)) hx.1
  have hu : x ∈ U := ⟨by_contra fun hn => hx' (Or.inr ⟨hr,hn⟩),fun h => hx' (Or.inl h)⟩
  have hb : x ∈ connectedComponentIn U x := mem_connectedComponentIn hu
  obtain ⟨z,hz,hzv⟩ := mem_closure_iff.mp hx.1 _ ho.connectedComponentIn hb
  have he : V = connectedComponentIn U x :=
    (connectedComponentIn_eq hzv).trans (connectedComponentIn_eq hz).symm
  exact hx.2 (hv.interior_eq.symm ▸ (he.symm ▸ hb : x ∈ V))

private theorem face_cover
    {E F : Set Plane} (hE : E ∈ innerFaces a P.trace)
    (hu : E ∪ F = interior (rectangle a) \ P.trace) :
    frontier (rectangle a) ⊆ frontier E ∪ frontier F := by
  let U := interior (rectangle a) \ P.trace
  have hne : (interior (rectangle a)).Nonempty := by
    obtain ⟨p,hp',_⟩ := hE
    exact ⟨p,hp'.1⟩
  have hconv : Convex ℝ (rectangle a) := by
    have h (i : Fin 2) : IsLinearMap ℝ (fun x : Plane => x i) :=
      (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) i).isLinear
    exact (convex_halfSpace_ge (h 0) 0).inter ((convex_halfSpace_le (h 0) a).inter
      ((convex_halfSpace_ge (h 1) 0).inter (convex_halfSpace_le (h 1) 1)))
  have hn : volume P.trace = 0 := by
    have h : (fun t => Wide.point (P.x t) (P.y t)) = P.f := funext P.xy
    have hh := hausdorff_le_armLength P.hx P.hy
    rw [h] at hh
    exact finite_length_zero_area (hh.trans_lt ENNReal.ofReal_lt_top)
  have hsub : closure (rectangle a) ⊆ closure U := by
    rw [← hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra h
    let V := interior (rectangle a) ∩ (closure U)ᶜ
    have ho : IsOpen V := isOpen_interior.inter isClosed_closure.isOpen_compl
    have hv : V ⊆ P.trace := fun z hz => by
      by_contra h'
      exact hz.2 (subset_closure ⟨hz.1,h'⟩)
    exact (ho.measure_pos volume ⟨x,hx,h⟩).ne' (measure_mono_null hv hn)
  intro x hx
  have h := hsub hx.1
  rw [show U = E ∪ F from hu.symm,closure_union] at h
  rcases h with h|h
  · exact Or.inl ⟨h,fun e => hx.2 (hu ▸ (Or.inl (interior_subset e) : x ∈ E ∪ F) : x ∈ interior (rectangle a) \ P.trace).1⟩
  · exact Or.inr ⟨h,fun e => hx.2 (hu ▸ (Or.inr (interior_subset e) : x ∈ E ∪ F) : x ∈ interior (rectangle a) \ P.trace).1⟩

/-- A simple crosscut and a wall arc determine both faces, their boundaries,
and the unsigned area of the side incident to that wall arc. -/
theorem crosscut (ha : 1 ≤ a) (P Q : Curve) (he : P.finish = Q.start) (he' : Q.finish = P.start)
    (hp : InjOn P.f (Icc 0 1)) (hq : InjOn Q.f (Icc 0 1))
    (hi : P.core ⊆ interior (rectangle a)) (hw : Q.trace ⊆ frontier (rectangle a)) :
    ∃ E ∈ innerFaces a P.trace, ∃ F ∈ innerFaces a P.trace, E ≠ F ∧
      E ∪ F = interior (rectangle a) \ P.trace ∧
      frontier E = P.trace ∪ Q.trace ∧
      frontier F = P.trace ∪ (frontier (rectangle a) \ Q.core) ∧
      |(P.glue Q he).moment| = (volume E).toReal := by
  obtain ⟨E,hE,he₁,he₂⟩ := get_side ha he he' hp hq hi hw
  have hs : P.start ∈ frontier (rectangle a) := hw ⟨1,by simp,he'⟩
  have hf : P.finish ∈ frontier (rectangle a) := hw ⟨0,by simp,he.symm⟩
  obtain ⟨U,hU,V,hV,hne⟩ := two_sides ha hp hi hs hf
  have hF : ∃ F ∈ innerFaces a P.trace, E ≠ F := by
    by_cases h : E = U
    · exact ⟨V,hV,h.trans_ne hne⟩
    exact ⟨U,hU,h⟩
  obtain ⟨F,hF,hne'⟩ := hF
  have hcover : E ∪ F = interior (rectangle a) \ P.trace := by
    refine Subset.antisymm ?_ ?_
    · obtain ⟨p,hp',rfl⟩ := hE
      obtain ⟨q,hq',rfl⟩ := hF
      exact union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
    · intro x hx
      have h : connectedComponentIn (interior (rectangle a) \ P.trace) x ∈ innerFaces a P.trace :=
        ⟨x,hx,rfl⟩
      have hx' := mem_connectedComponentIn hx
      rcases at_most_two ha hp hi hs hf hE hF h hne' with e|e
      · exact Or.inl (e ▸ hx')
      · exact Or.inr (e ▸ hx')
  have hcut := cut_incidence ha hp hi hs hf hE hF hne'
  have hQ := wall_incident he he' hp hq hi hw hE he₁
  have hQ' : Q.trace ⊆ frontier E := by
    rw [Q.trace_eq]
    refine union_subset hQ ?_
    rintro x (h|h)
    · exact (hcut (P.trace_eq.symm ▸ (Or.inr (Or.inr (h.trans he.symm)) :
        x ∈ P.core ∪ {P.start,P.finish}))).1
    · exact (hcut (P.trace_eq.symm ▸ (Or.inr (Or.inl (h.trans he')) :
        x ∈ P.core ∪ {P.start,P.finish}))).1
  refine ⟨E,hE,F,hF,hne',hcover,Subset.antisymm he₁ (union_subset (hcut.trans inter_subset_left) hQ'),
    ?_,he₂⟩
  refine Subset.antisymm ?_ (union_subset (hcut.trans inter_subset_right) ?_)
  · intro x hx
    rcases face_frontier hF hx with h|h
    · exact Or.inl h
    refine Or.inr ⟨h,fun hxQ => ?_⟩
    have hn : x ∉ P.trace := by
      intro hxP
      rw [P.trace_eq] at hxP
      have h' := hxP.resolve_left (fun h' => h.2 (hi h'))
      have h'' : x ∈ ({Q.start,Q.finish} : Set Plane) := by
        rcases h' with e|e
        · exact Or.inr (e.trans he'.symm)
        · exact Or.inl (e.trans he)
      exact ((wall_core hq).symm ▸ h'' : x ∈ Q.trace \ Q.core).2 hxQ
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp P.trace_compact.isClosed.isOpen_compl x hn
    let T := ball x r ∩ interior (rectangle a)
    have hc : IsPreconnected T := by
      have h' (i : Fin 2) : IsLinearMap ℝ (fun x : Plane => x i) :=
        (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) i).isLinear
      have hconv : Convex ℝ (rectangle a) :=
        (convex_halfSpace_ge (h' 0) 0).inter ((convex_halfSpace_le (h' 0) a).inter
          ((convex_halfSpace_ge (h' 1) 0).inter (convex_halfSpace_le (h' 1) 1)))
      exact ((convex_ball _ _).inter hconv.interior).isPreconnected
    have hsub : T ⊆ interior (rectangle a) \ P.trace := fun _ hz => ⟨hz.2,hball hz.1⟩
    obtain ⟨u,hu,hu'⟩ := mem_closure_iff.mp (hQ hxQ).1 _ isOpen_ball (mem_ball_self hr)
    obtain ⟨v,hv,hv'⟩ := mem_closure_iff.mp hx.1 _ isOpen_ball (mem_ball_self hr)
    obtain ⟨p,hp',rfl⟩ := hE
    obtain ⟨q,hq',rfl⟩ := hF
    have hut : u ∈ T := ⟨hu,(connectedComponentIn_subset _ _ hu').1⟩
    have hvt : v ∈ T := ⟨hv,(connectedComponentIn_subset _ _ hv').1⟩
    exact hne' ((connectedComponentIn_eq hu').trans
      ((connectedComponentIn_eq (hc.subset_connectedComponentIn hut hsub hvt)).trans
        (connectedComponentIn_eq hv').symm))
  · rintro x ⟨hx,hx'⟩
    rcases face_cover hE hcover hx with h|h
    · rcases he₁ h with h|h
      · exact (hcut h).2
      have hh := (wall_core hq).subset ⟨h,hx'⟩
      rcases hh with e|e
      · exact (hcut (P.trace_eq.symm ▸ (Or.inr (Or.inr (e.trans he.symm)) :
          x ∈ P.core ∪ {P.start,P.finish}))).2
      · exact (hcut (P.trace_eq.symm ▸ (Or.inr (Or.inl (e.trans he')) :
          x ∈ P.core ∪ {P.start,P.finish}))).2
    exact h

/-- A wall path is counterclockwise if its concatenation with the
complementary wall path has the counterclockwise moment of the rectangle. -/
def CCW (Q : Curve) (a : ℝ) : Prop :=
  ∃ R : Curve, R.start = Q.finish ∧ R.finish = Q.start ∧
    InjOn R.f (Icc 0 1) ∧ R.trace ⊆ frontier (rectangle a) ∧
    R.core = frontier (rectangle a) \ Q.trace ∧ Q.moment + R.moment = -a

theorem rectangle_area (ha : 1 ≤ a) : volume (interior (rectangle a)) = ENNReal.ofReal a := by
  have h : volume (frontier (rectangle a)) = 0 := finite_length_zero_area (walls_finite_length a ha)
  have he : rectangle a \ frontier (rectangle a) = interior (rectangle a) := by
    rw [frontier,(rect_closed a).closure_eq]
    ext x
    exact ⟨fun hx => by_contra fun h' => hx.2 ⟨hx.1,h'⟩,fun hx => ⟨interior_subset hx,fun h => h.2 hx⟩⟩
  rw [← he,measure_sdiff_null h]
  let f : Plane → ℝ × ℝ := fun x => (x 0,x 1)
  have hf : MeasurePreserving f volume volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre : rectangle a = f ⁻¹' (Icc 0 a ×ˢ Icc 0 1) := by
    ext x
    simp [rectangle,f,and_assoc]
    tauto
  rw [hpre,hf.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change (volume.prod volume) (Icc 0 a ×ˢ Icc 0 1) = _
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
  simp

private theorem face_area_sum (ha : 1 ≤ a) {E F : Set Plane} (hE : E ∈ innerFaces a P.trace)
    (hF : F ∈ innerFaces a P.trace) (hne : E ≠ F)
    (hu : E ∪ F = interior (rectangle a) \ P.trace) :
    (volume E).toReal + (volume F).toReal = a := by
  have h₁ : volume E ≠ ∞ := measure_ne_top_of_subset
    ((subset_union_left.trans hu.subset).trans (sdiff_subset.trans interior_subset))
    (rect_bounded a ha).measure_lt_top.ne
  have h₂ : volume F ≠ ∞ := measure_ne_top_of_subset
    ((subset_union_right.trans hu.subset).trans (sdiff_subset.trans interior_subset))
    (rect_bounded a ha).measure_lt_top.ne
  have hd : Disjoint E F := by
    obtain ⟨p,hp,rfl⟩ := hE
    obtain ⟨q,hq,rfl⟩ := hF
    exact disjoint_left.mpr fun x hx hx' =>
      hne ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm)
  have hm : MeasurableSet F := by
    obtain ⟨q,hq,rfl⟩ := hF
    exact (isOpen_interior.sdiff P.trace_compact.isClosed).connectedComponentIn.measurableSet
  have hn : volume P.trace = 0 := by
    have h : (fun t => Wide.point (P.x t) (P.y t)) = P.f := funext P.xy
    have hh := hausdorff_le_armLength P.hx P.hy
    rw [h] at hh
    exact finite_length_zero_area (hh.trans_lt ENNReal.ofReal_lt_top)
  rw [← ENNReal.toReal_add h₁ h₂,← measure_union hd hm,hu,measure_sdiff_null hn,rectangle_area ha,
    ENNReal.toReal_ofReal (by linarith)]


/-- A counterclockwise wall closure contributes the negative area. -/
theorem crosscut_ccw (ha : 1 ≤ a) (P Q : Curve) (he : P.finish = Q.start)
    (he' : Q.finish = P.start) (hp : InjOn P.f (Icc 0 1)) (hq : InjOn Q.f (Icc 0 1))
    (hi : P.core ⊆ interior (rectangle a)) (hw : Q.trace ⊆ frontier (rectangle a))
    (hccw : Q.CCW a) :
    ∃ E ∈ innerFaces a P.trace, ∃ F ∈ innerFaces a P.trace, E ≠ F ∧
      E ∪ F = interior (rectangle a) \ P.trace ∧
      frontier E = P.trace ∪ Q.trace ∧
      frontier F = P.trace ∪ (frontier (rectangle a) \ Q.core) ∧
      (P.glue Q he).moment = -(volume E).toReal := by
  obtain ⟨E,hE,F,hF,hne,hu,hfe,hff,ham⟩ := crosscut ha P Q he he' hp hq hi hw
  obtain ⟨R,hr₁,hr₂,hr,hrw,hrc,hrm⟩ := hccw
  have hr₁' : P.reverse.finish = R.start := by rw [reverse_finish,hr₁,he']
  have hr₂' : R.finish = P.reverse.start := by rw [reverse_start,hr₂,he]
  have hri : P.reverse.core ⊆ interior (rectangle a) := by
    rintro _ ⟨t,ht,rfl⟩
    exact hi ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩
  obtain ⟨B,hB,_,_,_,_,hfb,_,hbm⟩ := crosscut ha P.reverse R hr₁' hr₂'
    (P.reverse_simple hp) hr hri hrw
  rw [P.reverse_trace] at hB hfb
  have hne' : E ≠ B := by
    intro h
    let z := R.f (1/2)
    have hz : z ∈ R.core := ⟨_,by norm_num,rfl⟩
    have hz' : z ∈ frontier (rectangle a) \ Q.trace := hrc ▸ hz
    have hz'' : z ∈ frontier E := h.symm ▸ (hfb.symm ▸
      (Or.inr (image_mono Ioo_subset_Icc_self hz) : z ∈ P.trace ∪ R.trace) : z ∈ frontier B)
    have ht := (show z ∈ P.trace ∪ Q.trace from hfe ▸ hz'').resolve_right hz'.2
    rw [P.trace_eq] at ht
    rcases ht.resolve_left (fun h' => hz'.1.2 (hi h')) with h'|h'
    · exact hz'.2 ⟨1,by simp,he'.trans h'.symm⟩
    · exact hz'.2 ⟨0,by simp,he.symm.trans h'.symm⟩
  have hs : P.start ∈ frontier (rectangle a) := hw ⟨1,by simp,he'⟩
  have hf : P.finish ∈ frontier (rectangle a) := hw ⟨0,by simp,he.symm⟩
  have hbf := (at_most_two ha hp hi hs hf hE hF hB hne).resolve_left hne'.symm
  rw [hbf] at hbm
  have hsum := face_area_sum ha hE hF hne hu
  have hm : (P.glue Q he).moment + (P.reverse.glue R hr₁').moment = -a := by
    rw [glue_moment,glue_moment,reverse_moment]
    linarith
  refine ⟨E,hE,F,hF,hne,hu,hfe,hff,?_⟩
  have hm' : (P.glue Q he).moment ≤ 0 := by
    linarith [neg_le_abs (P.reverse.glue R hr₁').moment, le_abs_self (P.glue Q he).moment]
  rw [abs_of_nonpos hm'] at ham
  exact neg_eq_iff_eq_neg.mp ham

end Curve
end
end Ritangle2020

