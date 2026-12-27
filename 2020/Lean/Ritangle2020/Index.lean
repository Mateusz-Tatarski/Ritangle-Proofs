module

public import Ritangle2020.Phase
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Winding indices from the lift of a direction to the real line. -/
namespace Ritangle2020
open unitInterval Set Metric
noncomputable section

namespace Winding
abbrev Ang := AddCircle (1:ℝ)
def modOne : ℝ → Ang := fun x => x
theorem covering : IsCoveringMap modOne := (AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)).isCoveringMap _ _


theorem exists_lift (f : I → Ang) (hf : Continuous f) :
    ∃ l : I → ℝ, Continuous l ∧ ∀ t, modOne (l t) = f t := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (f 0)
  let g : C(I,Ang) := ⟨f,hf⟩
  have h : g 0 = modOne x := hx.symm
  exact ⟨covering.liftPath g x h, (covering.liftPath g x h).continuous,
    fun t => congrFun (covering.liftPath_lifts g x h) t⟩

open Classical in
def lift (f : I → Ang) : I → ℝ :=
  if hf : Continuous f then (exists_lift f hf).choose else fun _ => 0

theorem lift_spec {f : I → Ang} (hf : Continuous f) :
    Continuous (lift f) ∧ ∀ t, modOne (lift f t) = f t := by
  rw [lift, dite_eq_left hf]
  exact (exists_lift f hf).choose_spec

def turn (f : I → Ang) : ℤ := ⌊lift f 1 - lift f 0⌋

theorem turn_eq {f : I → Ang} (hf : Continuous f) (he : f 0 = f 1)
    (l : I → ℝ) (hl : Continuous l) (hl' : ∀ t, modOne (l t) = f t) :
    (turn f : ℝ) = l 1 - l 0 := by
  have h := lift_spec hf
  have hc : ∀ s t, modOne (lift f s - l s) = modOne (lift f t - l t) := by
    intro s t
    unfold modOne
    rw [AddCircle.coe_sub, AddCircle.coe_sub]
    exact (sub_eq_zero.mpr ((h.2 s).trans (hl' s).symm)).trans
      (sub_eq_zero.mpr ((h.2 t).trans (hl' t).symm)).symm
  have hdiff := covering.const_of_comp (h.1.sub hl) hc 1 0
  have hzero : modOne (lift f 1 - lift f 0) = 0 := by
    unfold modOne
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr ((h.2 1).trans (he.symm.trans (h.2 0).symm))
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hzero
  unfold turn
  rw [← hn, zsmul_eq_mul, mul_one, Int.floor_intCast]
  change lift f 1 - l 1 = lift f 0 - l 0 at hdiff
  rw [zsmul_eq_mul,mul_one] at hn
  linarith

theorem turn_homotopy {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (f : I × A → Ang) (hf : Continuous f) (he : ∀ a, f (0,a) = f (1,a))
    (a b : A) : turn (fun t => f (t,a)) = turn (fun t => f (t,b)) := by
  let g : C(I × A,Ang) := ⟨fun ta => f ta - f (0,ta.2), hf.sub
    (hf.comp (continuous_const.prodMk continuous_snd))⟩
  let x := ContinuousMap.const A (0:ℝ)
  have hs : ∀ u, g (0,u) = modOne (x u) := by intro u; simp [g,x,modOne]
  let l := covering.liftHomotopy g x hs
  have hl (t : I) (u : A) : modOne (l (t,u)) = f (t,u) - f (0,u) :=
    congrFun (covering.liftHomotopy_lifts g x hs) (t,u)
  have h₁ (u : A) : modOne (l (1,u)) = 0 := by rw [hl,he,sub_self]
  have h₂ (u : A) : (turn (fun t => f (t,u)) : ℝ) = l (1,u) := by
    obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (f (0,u))
    have hl' : ∀ t, modOne (l (t,u) + v) = f (t,u) := by
      intro t
      unfold modOne
      rw [AddCircle.coe_add, show (v:Ang) = f (0,u) from hv, show (l (t,u):Ang) = _ from hl t u]
      exact sub_add_cancel _ _
    rw [turn_eq (f := fun t => f (t,u)) (hf.comp (continuous_id.prodMk continuous_const)) (he u)
      _ ((l.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const) hl']
    have hz : l (0,u) = 0 := covering.liftHomotopy_zero g x hs u
    change l (1,u)+v-(l (0,u)+v)=_ 
    rw [hz]
    ring
  apply Int.cast_injective (α := ℝ)
  rw [h₂,h₂]
  exact covering.const_of_comp (l.continuous.comp (continuous_const.prodMk continuous_id))
    (fun u v => (h₁ u).trans (h₁ v).symm) a b

def clamp (x : ℝ) : I := ⟨max 0 (min x 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clamp_continuous : Continuous clamp :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

theorem clamp_coe (x : I) : clamp x = x := Subtype.ext (by
  change max 0 (min x.val 1) = x.val
  rw [min_eq_left x.property.2,max_eq_right x.property.1])

/-- The lifts of the two loops in the split are restrictions of the original
lift, with one full turn added to the part after the parameter wraps. -/
theorem turn_split {f f₁ f₂ : I → Ang} (hf : Continuous f)
    (he : f 0 = f 1) (s t : I) (_hst : (s:ℝ) < t) (hs : f s = f t)
    (h₁ : ∀ u : I, ∃ v : I, (v:ℝ) = s + ((t:ℝ)-s)*u ∧ f₁ u = f v)
    (h₂ : ∀ u : I, ∃ v : I, ((v:ℝ) = t + (1-(t:ℝ)+s)*u ∨
      (v:ℝ)+1 = t + (1-(t:ℝ)+s)*u) ∧ f₂ u = f v) :
    turn f = turn f₁ + turn f₂ := by
  let L := lift f
  have hL : Continuous L := (lift_spec hf).1
  have hmod : ∀ u, modOne (L u) = f u := (lift_spec hf).2
  let B := L ∘ clamp
  have hB : Continuous B := hL.comp clamp_continuous
  have hBc (x : I) : B x = L x := congrArg L (clamp_coe x)
  let d := L 1 - L 0
  have hd : modOne d = 0 := by
    unfold d modOne
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr ((hmod 1).trans (he.symm.trans (hmod 0).symm))
  let G := fun x : ℝ => if x ≤ 1 then B x else B (x-1) + d
  have hG : Continuous G := by
    apply hB.if_le ((hB.comp (continuous_id.sub continuous_const)).add continuous_const)
      continuous_id continuous_const
    intro x hx
    change x = 1 at hx
    subst x
    change B 1 = B (1-1) + d
    rw [sub_self, show B 1 = L 1 from hBc 1, show B 0 = L 0 from hBc 0]
    unfold d
    ring
  have hGe (x : I) : G x = L x := by
    rw [show G x = B x from ite_eq_left x.property.2, hBc]
  have hGe' (x : I) : G (x+1) = L x + d := by
    unfold G
    split_ifs with hx
    · have hx0 : x = 0 := Subtype.ext (by change (x:ℝ) = 0; linarith [x.property.1])
      subst x
      change B (0+1) = L 0 + d
      rw [zero_add,show B 1 = L 1 from hBc 1]
      unfold d
      ring
    · rw [add_sub_cancel_right,hBc]
  let L₁ := fun u : I => B (s + ((t:ℝ)-s)*u)
  let L₂ := fun u : I => G (t + (1-(t:ℝ)+s)*u)
  have hL₁ : Continuous L₁ := hB.comp (by fun_prop)
  have hL₂ : Continuous L₂ := hG.comp (by fun_prop)
  have hm₁ (u : I) : modOne (L₁ u) = f₁ u := by
    obtain ⟨v,hv,e⟩ := h₁ u
    unfold L₁
    rw [← hv,hBc,hmod,e]
  have hm₂ (u : I) : modOne (L₂ u) = f₂ u := by
    obtain ⟨v,hv,e⟩ := h₂ u
    unfold L₂
    rw [e,← hmod v]
    rcases hv with hv | hv
    · rw [← hv,hGe]
    · rw [← hv,hGe']
      unfold modOne
      rw [AddCircle.coe_add,show (d:Ang) = 0 from hd,add_zero]
  have h0₁ : L₁ 0 = L s := by
    change B (s + ((t:ℝ)-s)*0) = _
    rw [mul_zero,add_zero,hBc]
  have h1₁ : L₁ 1 = L t := by
    change B (s + ((t:ℝ)-s)*1) = _
    rw [mul_one,add_sub_cancel,hBc]
  have h0₂ : L₂ 0 = L t := by
    change G (t + (1-(t:ℝ)+s)*0) = _
    rw [mul_zero,add_zero,hGe]
  have h1₂ : L₂ 1 = L s + d := by
    change G (t + (1-(t:ℝ)+s)*1) = _
    rw [show (t:ℝ)+(1-(t:ℝ)+s)*1 = s+1 by ring,hGe']
  have h₁' : f₁ 0 = f₁ 1 := by rw [← hm₁,← hm₁,h0₁,h1₁,hmod,hmod,hs]
  have h₂' : f₂ 0 = f₂ 1 := by
    rw [← hm₂,← hm₂,h0₂,h1₂]
    unfold modOne
    rw [AddCircle.coe_add,show (d:Ang) = 0 from hd,add_zero]
    exact (hmod t).trans (hs.symm.trans (hmod s).symm)
  apply Int.cast_injective (α := ℝ)
  have hf₁ : Continuous f₁ := by
    rw [← show modOne ∘ L₁ = f₁ from funext hm₁]
    exact covering.continuous.comp hL₁
  have hf₂ : Continuous f₂ := by
    rw [← show modOne ∘ L₂ = f₂ from funext hm₂]
    exact covering.continuous.comp hL₂
  rw [Int.cast_add,turn_eq hf he L hL hmod,turn_eq hf₁ h₁' L₁ hL₁ hm₁,
    turn_eq hf₂ h₂' L₂ hL₂ hm₂,h0₁,h1₁,h0₂,h1₂]
  unfold d
  ring

def cir : Ang ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

def circleIndex (f : I → Circle) : ℤ := turn (cir.symm ∘ f)

theorem cir_modOne (x : ℝ) : cir (modOne x) = Circle.exp (2 * Real.pi * x) := by
  rw [cir, AddCircle.homeomorphCircle_apply, modOne, AddCircle.toCircle_apply_mk, div_one]

theorem circleIndex_eq_zero_iff {f : I → Circle} (hf : Continuous f) (he : f 0 = f 1) :
    circleIndex f = 0 ↔ ∃ g : I → ℝ, Continuous g ∧ g 0 = g 1 ∧ ∀ t, Circle.exp (g t) = f t := by
  have hc := cir.symm.continuous.comp hf
  have he' : (cir.symm ∘ f) 0 = (cir.symm ∘ f) 1 := congrArg cir.symm he
  constructor
  · intro h
    obtain ⟨l,hl,hl'⟩ := exists_lift _ hc
    have hd := turn_eq hc he' l hl hl'
    change (circleIndex f : ℝ) = _ at hd
    rw [h,Int.cast_zero] at hd
    refine ⟨fun t => 2*Real.pi*l t,continuous_const.mul hl,by dsimp; rw [sub_eq_zero.mp hd.symm],fun t => ?_⟩
    rw [← cir_modOne,hl',Function.comp_apply,cir.apply_symm_apply]
  · rintro ⟨g,hg,hg',heq⟩
    let l := fun t => g t/(2*Real.pi)
    have hl : Continuous l := hg.div_const _
    have hl' : ∀ t, modOne (l t) = (cir.symm ∘ f) t := by
      intro t
      apply cir.injective
      rw [cir_modOne, Function.comp_apply,cir.apply_symm_apply,← heq t]
      congr 1
      unfold l
      field_simp
    apply Int.cast_injective (α := ℝ)
    rw [circleIndex,turn_eq hc he' l hl hl',Int.cast_zero]
    simp [l,hg']

theorem circleIndex_homotopy {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (f : I × A → Circle) (hf : Continuous f) (he : ∀ a, f (0,a) = f (1,a))
    (a b : A) : circleIndex (fun t => f (t,a)) = circleIndex (fun t => f (t,b)) :=
  turn_homotopy (cir.symm ∘ f) (cir.symm.continuous.comp hf) (fun u => congrArg cir.symm (he u)) a b

theorem circleIndex_split {f f₁ f₂ : I → Circle} (hf : Continuous f)
    (he : f 0 = f 1) (s t : I) (hst : (s:ℝ) < t) (hs : f s = f t)
    (h₁ : ∀ u : I, ∃ v : I, (v:ℝ) = s + ((t:ℝ)-s)*u ∧ f₁ u = f v)
    (h₂ : ∀ u : I, ∃ v : I, ((v:ℝ) = t + (1-(t:ℝ)+s)*u ∨
      (v:ℝ)+1 = t + (1-(t:ℝ)+s)*u) ∧ f₂ u = f v) :
    circleIndex f = circleIndex f₁ + circleIndex f₂ := by
  apply turn_split (cir.symm.continuous.comp hf) (congrArg cir.symm he) s t hst
    (congrArg cir.symm hs)
  · intro u
    obtain ⟨v,hv,eq⟩ := h₁ u
    exact ⟨v,hv,congrArg cir.symm eq⟩
  · intro u
    obtain ⟨v,hv,eq⟩ := h₂ u
    exact ⟨v,hv,congrArg cir.symm eq⟩

theorem circleIndex_const (x : Circle) : circleIndex (fun _ => x) = 0 :=
  (circleIndex_eq_zero_iff continuous_const rfl).mpr ⟨fun _ => (x:ℂ).arg, continuous_const, rfl,
    fun _ => Circle.exp_arg x⟩

/-- Winding number about p minus winding number about q. -/
def index (p q : Plane) (γ : I → Plane) : ℤ :=
  circleIndex (fun t => phase p q (γ t))

theorem phase_along {p q : Plane} {γ : I → Plane}
    (hγ : Continuous γ) (hp : p ∉ range γ) (hq : q ∉ range γ) :
    Continuous (fun t => phase p q (γ t)) := by
  apply (phase_continuous p q).comp_continuous hγ
  intro t h
  rcases h with h|h
  · exact hp ⟨t,h⟩
  · exact hq ⟨t,h⟩

theorem index_ne_zero_iff {p q : Plane} {γ : I → Plane} (hγ : Continuous γ)
    (he : γ 0 = γ 1) (hp : p ∉ range γ) (hq : q ∉ range γ) :
    index p q γ ≠ 0 ↔ ¬ ∃ g : I → ℝ, Continuous g ∧ g 0 = g 1 ∧
      ∀ t, Circle.exp (g t) = phase p q (γ t) :=
  not_congr (circleIndex_eq_zero_iff (phase_along hγ hp hq) (congrArg (phase p q) he))

theorem index_homotopy {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (p q : Plane) (f : I × A → Plane) (hf : Continuous f)
    (he : ∀ a, f (0,a) = f (1,a)) (h : ∀ ta, f ta ∈ ({p,q}ᶜ : Set Plane))
    (a b : A) : index p q (fun t => f (t,a)) = index p q (fun t => f (t,b)) :=
  circleIndex_homotopy _ ((phase_continuous p q).comp_continuous hf h)
    (fun u => congrArg (phase p q) (he u)) a b

theorem index_split {p q : Plane} {γ γ₁ γ₂ : I → Plane} (hγ : Continuous γ)
    (hp : p ∉ range γ) (hq : q ∉ range γ) (he : γ 0 = γ 1)
    (s t : I) (hst : (s:ℝ) < t) (hs : γ s = γ t)
    (h₁ : ∀ u : I, ∃ v : I, (v:ℝ) = s + ((t:ℝ)-s)*u ∧ γ₁ u = γ v)
    (h₂ : ∀ u : I, ∃ v : I, ((v:ℝ) = t + (1-(t:ℝ)+s)*u ∨
      (v:ℝ)+1 = t + (1-(t:ℝ)+s)*u) ∧ γ₂ u = γ v) :
    index p q γ = index p q γ₁ + index p q γ₂ := by
  apply circleIndex_split (phase_along hγ hp hq) (congrArg (phase p q) he) s t hst
    (congrArg (phase p q) hs)
  · intro u
    obtain ⟨v,hv,eq⟩ := h₁ u
    exact ⟨v,hv,congrArg (phase p q) eq⟩
  · intro u
    obtain ⟨v,hv,eq⟩ := h₂ u
    exact ⟨v,hv,congrArg (phase p q) eq⟩

theorem direction_sub (p x : Plane) : direction p x = direction 0 (x-p) := by
  have h : asComplex (x-p) - asComplex 0 = asComplex x - asComplex p := by
    apply Complex.ext <;> simp [asComplex]
  by_cases e : x = p
  · simp [e,direction]
  · apply Subtype.ext
    simp [direction,e,sub_ne_zero.mpr e,h]

theorem index_separates {p q : Plane} {γ : I → Plane} (hγ : Continuous γ)
    (he : γ 0 = γ 1) (hp : p ∉ range γ) (_hq : q ∉ range γ) (hi : index p q γ ≠ 0) :
    q ∉ connectedComponentIn (range γ)ᶜ p := by
  intro h
  have hc := mem_connectedComponentIn (show p ∈ (range γ)ᶜ from hp)
  have ho := (isCompact_range hγ).isClosed.isOpen_compl.connectedComponentIn (x := p)
  have hd := ho.isConnected_iff_isPathConnected.mp
    ⟨⟨p,hc⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨α,hα⟩ := hd.joinedIn p hc q h
  let g := fun ta : I × I => phase p (α ta.2) (γ ta.1)
  have hg : Continuous g := by
    have h₁ := (direction_continuous p).comp_continuous (hγ.comp (continuous_fst (X := I) (Y := I)))
      (fun t h' => hp ⟨t.1,h'⟩)
    have h₂ := (direction_continuous 0).comp_continuous
      ((hγ.comp continuous_fst).sub (α.continuous.comp continuous_snd))
      (fun t h' => (connectedComponentIn_subset _ _ (hα t.2)) ⟨t.1,sub_eq_zero.mp h'⟩)
    have hh := h₁.mul h₂.inv
    refine hh.congr fun t => ?_
    change direction p (γ t.1) * (direction 0 (γ t.1 - α t.2))⁻¹ = phase p (α t.2) (γ t.1)
    rw [← direction_sub, phase, div_eq_mul_inv]
  have h' := circleIndex_homotopy g hg (fun u => congrArg (phase p (α u)) he) 1 0
  apply hi
  simpa [g,phase,index,circleIndex_const] using h'

/-- Two sufficiently close closed loops have the same index. -/
theorem index_stable {p q : Plane}
    (γ : BoundedContinuousFunction I Plane) (he : γ 0 = γ 1)
    (hp : p ∉ range γ) (hq : q ∉ range γ) :
    ∃ ε > 0, ∀ β : BoundedContinuousFunction I Plane, β 0 = β 1 →
      dist β γ < ε → index p q β = index p q γ := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (show Continuous (fun t => dist (γ t) p) by fun_prop).continuousOn
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (show Continuous (fun t => dist (γ t) q) by fun_prop).continuousOn
  have hpx : 0 < dist (γ x) p := dist_pos.mpr (fun h => hp ⟨x,h⟩)
  have hqy : 0 < dist (γ y) q := dist_pos.mpr (fun h => hq ⟨y,h⟩)
  refine ⟨_,lt_min hpx hqy,?_⟩
  intro β hβ hclose
  let H := fun z : I × I => γ z.1 + (z.2:ℝ) • (β z.1 - γ z.1)
  have hc : Continuous H := by unfold H; fun_prop
  have hloop : ∀ t, H (0,t) = H (1,t) := by intro t; simp [H,he,hβ]
  have havoid : ∀ z, H z ∈ ({p,q}ᶜ : Set Plane) := by
    intro z
    have hd : dist (H z) (γ z.1) ≤ dist β γ := by
      unfold H
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg z.2.property.1,
        ← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg z.2.property.2).trans
        (BoundedContinuousFunction.dist_coe_le_dist z.1)
    intro e
    rcases e with e|e
    · rw [e,dist_comm] at hd
      exact (lt_min_iff.mp hclose).1.not_ge ((hx (mem_univ _)).trans hd)
    · rw [e,dist_comm] at hd
      exact (lt_min_iff.mp hclose).2.not_ge ((hy (mem_univ _)).trans hd)
  have hh := index_homotopy p q H hc hloop havoid 1 0
  simpa [H] using hh

def indexedLoops (S : Set Plane) (p q : Plane) (K : NNReal) :
    Set (BoundedContinuousFunction I Plane) :=
  {γ | LipschitzWith K γ ∧ (∀ t, γ t ∈ S) ∧ γ 0 = γ 1 ∧ index p q γ ≠ 0}

theorem indexedLoops_compact {S : Set Plane} (hs : IsCompact S) {p q : Plane}
    (hp : p ∉ S) (hq : q ∉ S) (K : NNReal) : IsCompact (indexedLoops S p q K) := by
  let T := {γ : BoundedContinuousFunction I Plane | ∀ t, γ t ∈ S}
  have ht : IsClosed T := by
    unfold T
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun t => hs.isClosed.preimage (by fun_prop)
  have hl : IsClosed {γ : BoundedContinuousFunction I Plane | γ 0 = γ 1} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hz : IsClosed (indexedLoops S p q K) := by
    rw [isClosed_iff_frequently]
    intro γ h
    have h₁ := (isClosed_setOfPred_lipschitzWith (α := I) (β := Plane) K).preimage
      (BoundedContinuousFunction.continuous_coe (α := I) (β := Plane))
    have hc := h₁.mem_of_frequently_of_tendsto (h.mono fun x hx => hx.1) Filter.tendsto_id
    have hS := ht.mem_of_frequently_of_tendsto (h.mono fun x hx => hx.2.1) Filter.tendsto_id
    have he := hl.mem_of_frequently_of_tendsto (h.mono fun x hx => hx.2.2.1) Filter.tendsto_id
    have hsub : range γ ⊆ S := range_subset_iff.mpr hS
    obtain ⟨ε,hε,hclose⟩ := index_stable γ he (fun h => hp (hsub h)) (fun h => hq (hsub h))
    obtain ⟨β,hβ,hβ'⟩ := (h.and_eventually (Metric.ball_mem_nhds γ hε)).exists
    refine ⟨hc,hS,he,?_⟩
    rw [← hclose β hβ.2.2.1 hβ']
    exact hβ.2.2.2
  refine (compact_separatingLoops hs p q K).of_isClosed_subset hz ?_
  intro γ hγ
  have hsub : range γ ⊆ S := range_subset_iff.mpr hγ.2.1
  exact ⟨hγ.1,hγ.2.1,hγ.2.2.1,index_separates γ.continuous hγ.2.2.1
    (fun h => hp (hsub h)) (fun h => hq (hsub h)) hγ.2.2.2⟩

/-- Uniformly Lipschitz loops with nonzero index approaching a compact set
admit a subsequential limit with nonzero index in that set. -/
theorem limit_indexedLoop {S : Set Plane} (hs : IsCompact S) {p q : Plane}
    (hp : p ∉ S) (hq : q ∉ S) (K : NNReal)
    (γ : ℕ → BoundedContinuousFunction I Plane)
    (hL : ∀ n, LipschitzWith K (γ n)) (hloop : ∀ n, γ n 0 = γ n 1)
    (hi : ∀ n, index p q (γ n) ≠ 0)
    (δ : ℕ → ℝ) (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hδ' : ∀ n, δ n ≤ 1)
    (hnear : ∀ n t, ∃ x ∈ S, dist (γ n t) x ≤ δ n) :
    (indexedLoops S p q K).Nonempty := by
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (0:Plane)).mp hs.isBounded
  let B := closedBall (0:Plane) (r+1)
  let T := {f : BoundedContinuousFunction I Plane |
    LipschitzWith K f ∧ (∀ t, f t ∈ B) ∧ f 0 = f 1}
  have hT : IsCompact T := by
    have hb := isCompact_closedBall (0:Plane) (r+1)
    apply BoundedContinuousFunction.arzela_ascoli₂ B hb
    · have hl := (isClosed_setOfPred_lipschitzWith (α := I) (β := Plane) K).preimage
        (BoundedContinuousFunction.continuous_coe (α := I) (β := Plane))
      have hm : IsClosed {f : BoundedContinuousFunction I Plane | ∀ t, f t ∈ B} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun t => hb.isClosed.preimage (by fun_prop)
      exact hl.inter (hm.inter (isClosed_eq (by fun_prop) (by fun_prop)))
    · exact fun _ x hf => hf.2.1 x
    · refine Metric.equicontinuous_of_continuity_modulus (fun x => K*x) ?_ _
        (fun x y f => f.property.1.dist_le_mul x y)
      simpa using (show Continuous (fun x : ℝ => (K:ℝ)*x) by fun_prop).tendsto 0
  have hB : ∀ n, γ n ∈ T := by
    intro n
    refine ⟨hL n, fun t => ?_, hloop n⟩
    obtain ⟨x,hx,hxt⟩ := hnear n t
    apply mem_closedBall.mpr
    linarith [dist_triangle (γ n t) x 0, mem_closedBall.mp (hr hx), hδ' n]
  obtain ⟨L,hL',φ,hφ,hlim⟩ := hT.tendsto_subseq hB
  have hS : range L ⊆ S := by
    apply range_subset_iff.mpr
    intro t
    rw [← hs.isClosed.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,hn,hδn⟩ := ((Metric.tendsto_nhds.mp hlim (ε/2) (by linarith)).and
      ((hδ.comp hφ.tendsto_atTop).eventually_lt_const (show 0 < ε/2 by linarith))).exists
    obtain ⟨x,hx,hxt⟩ := hnear (φ n) t
    refine ⟨x,hx,?_⟩
    have ht := BoundedContinuousFunction.dist_coe_le_dist (f := γ (φ n)) (g := L) t
    change dist (γ (φ n)) L < ε/2 at hn
    change δ (φ n) < ε/2 at hδn
    linarith [dist_triangle_left (L t) x (γ (φ n) t)]
  obtain ⟨ε,hε,hclose⟩ := index_stable L hL'.2.2 (fun h => hp (hS h)) (fun h => hq (hS h))
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  refine ⟨L,hL'.1,range_subset_iff.mp hS,hL'.2.2,?_⟩
  rw [← hclose _ (hloop (φ n)) hn]
  exact hi _

theorem min_indexedLoop {S : Set Plane} (hs : IsCompact S) {p q : Plane}
    (hp : p ∉ S) (hq : q ∉ S) {K : NNReal} (h : (indexedLoops S p q K).Nonempty) :
    ∃ k : NNReal, (indexedLoops S p q k).Nonempty ∧
      ∀ b : NNReal, (indexedLoops S p q b).Nonempty → k ≤ b := by
  let T := {z : NNReal × BoundedContinuousFunction I Plane |
    ∀ s t, dist (z.2 s) (z.2 t) ≤ (z.1 : ℝ) * dist s t}
  have ht : IsClosed T := by
    unfold T
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro s
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_le (by fun_prop) (by fun_prop)
  let D := (Icc 0 K ×ˢ indexedLoops S p q K) ∩ T
  have hD : IsCompact D := (isCompact_Icc.prod (indexedLoops_compact hs hp hq K)).inter_right ht
  obtain ⟨γ,hγ⟩ := h
  have hd : D.Nonempty := ⟨(K,γ), ⟨right_mem_Icc.mpr bot_le,hγ⟩, hγ.1.dist_le_mul⟩
  obtain ⟨z,hz,hmin⟩ := hD.exists_isMinOn hd continuous_fst.continuousOn
  refine ⟨z.1,⟨z.2,LipschitzWith.of_dist_le_mul hz.2,hz.1.2.2⟩,?_⟩
  rintro b ⟨β,hβ⟩
  rcases le_total b K with hb | hb
  · exact hmin (show (b,β) ∈ D from
      ⟨⟨⟨bot_le,hb⟩,hβ.1.weaken hb,hβ.2⟩, hβ.1.dist_le_mul⟩)
  · exact hz.1.1.2.trans hb

theorem simple_of_minimal {S : Set Plane} {p q : Plane} (hp : p ∉ S) (hq : q ∉ S)
    {K : NNReal} {γ : BoundedContinuousFunction I Plane} (hγ : γ ∈ indexedLoops S p q K)
    (hmin : ∀ b : NNReal, (indexedLoops S p q b).Nonempty → K ≤ b)
    (s t : I) (hst : (s:ℝ) < t) (he : γ s = γ t) : s = 0 ∧ t = 1 := by
  have hpos : 0 < K := by
    by_contra! hk
    have eq : ∀ t, γ t = γ 0 := fun t =>
      dist_le_zero.mp ((hγ.1.dist_le_mul t 0).trans (by simp [show K = 0 by exact le_antisymm hk bot_le]))
    apply hγ.2.2.2
    rw [index,show (fun t => phase p q (γ t)) = (fun _ => phase p q (γ 0)) from
      funext (fun t => congrArg (phase p q) (eq t))]
    exact circleIndex_const _
  by_contra hn
  have hn' : (s:ℝ) ≠ 0 ∨ (t:ℝ) ≠ 1 := by
    by_contra h
    exact hn ⟨Subtype.ext (not_not.mp (fun h' => h (Or.inl h'))),
      Subtype.ext (not_not.mp (fun h' => h (Or.inr h')))⟩
  obtain ⟨γ₁,γ₂,k₁,k₂,hK₁,hK₂,_,hk,hl₁,hl₂,hs₁,hs₂,hu₁,hu₂⟩ :=
    split_repeated_loop hγ.1 hγ.2.2.1 s t hst hn' he
  have hsub : range γ ⊆ S := range_subset_iff.mpr hγ.2.1
  have hsplit := index_split γ.continuous (fun h => hp (hsub h)) (fun h => hq (hsub h))
    hγ.2.2.1 s t hst he hu₁ hu₂
  have hzero : ∀ (β : I → Plane) (k : NNReal), LipschitzWith k β → β 0 = β 1 →
      range β ⊆ range γ → k < K → index p q β = 0 := by
    intro β k hkβ heβ hsβ hlt
    by_contra h
    let x := BoundedContinuousFunction.mkOfCompact ⟨β,hkβ.continuous⟩
    exact hlt.not_ge (hmin k ⟨x,hkβ,range_subset_iff.mp (hsβ.trans hsub),heβ,h⟩)
  exact hγ.2.2.2 (by rw [hsplit,hzero γ₁ k₁ hK₁ hl₁ hs₁ (hk hpos).1,
    hzero γ₂ k₂ hK₂ hl₂ hs₂ (hk hpos).2,add_zero])


/-- A simple closed curve in a compact set, with nonzero winding difference. -/
structure SimpleLoop (S : Set Plane) (p q : Plane) where
  γ : BoundedContinuousFunction I Plane
  K : NNReal
  lip : LipschitzWith K γ
  loop : γ 0 = γ 1
  sub : range γ ⊆ S
  nonzero : index p q γ ≠ 0
  separates : q ∉ connectedComponentIn (range γ)ᶜ p
  simple : ∀ s t : I, (s:ℝ) < t → γ s = γ t → s = 0 ∧ t = 1

theorem exists_simple_loop {S : Set Plane} (hs : IsCompact S) {p q : Plane}
    (hp : p ∉ S) (hq : q ∉ S) {K : NNReal} {γ : I → Plane}
    (hγ : LipschitzWith K γ) (he : γ 0 = γ 1) (hsub : range γ ⊆ S)
    (hi : index p q γ ≠ 0) : Nonempty (SimpleLoop S p q) := by
  let x := BoundedContinuousFunction.mkOfCompact ⟨γ,hγ.continuous⟩
  obtain ⟨k,⟨β,hβ⟩,hmin⟩ := min_indexedLoop hs hp hq
    (K := K) ⟨x,hγ,range_subset_iff.mp hsub,he,hi⟩
  have hsub' : range β ⊆ S := range_subset_iff.mpr hβ.2.1
  exact ⟨⟨β,k,hβ.1,hβ.2.2.1,hsub',hβ.2.2.2,index_separates β.continuous hβ.2.2.1
    (fun h => hp (hsub' h)) (fun h => hq (hsub' h)) hβ.2.2.2,
    simple_of_minimal hp hq hβ hmin⟩⟩

theorem simple_loop_of_no_lift {S : Set Plane} (hs : IsCompact S) {p q : Plane}
    (hp : p ∉ S) (hq : q ∉ S) {K : NNReal} {γ : I → Plane}
    (hγ : LipschitzWith K γ) (he : γ 0 = γ 1) (hsub : range γ ⊆ S)
    (hi : ¬ ∃ g : I → ℝ, Continuous g ∧ g 0 = g 1 ∧
      ∀ t, Circle.exp (g t) = phase p q (γ t)) : Nonempty (SimpleLoop S p q) := by
  apply exists_simple_loop hs hp hq hγ he hsub
  exact (index_ne_zero_iff hγ.continuous he (fun h => hp (hsub h)) (fun h => hq (hsub h))).mpr hi

end Winding
end
end Ritangle2020
