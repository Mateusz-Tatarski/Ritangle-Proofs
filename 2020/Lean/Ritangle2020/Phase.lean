module

public import Ritangle2020.Graph
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-! The obstruction to choosing a continuous angle on a planar separator.
We use the quotient of the two directions from the marks. -/
namespace Ritangle2020
noncomputable section
open Set Metric
open scoped Topology

def asComplex (x : Plane) : ℂ := ⟨x 0,x 1⟩

theorem asComplex_continuous : Continuous asComplex := by
  have h : asComplex = fun x => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp [asComplex]
  rw [h]
  fun_prop

theorem asComplex_injective : Function.Injective asComplex := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

def direction (p x : Plane) : Circle :=
  if h : x = p then 1 else
    ⟨(asComplex x - asComplex p) / (‖asComplex x - asComplex p‖ : ℂ), by
      change _ ∈ sphere (0:ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (asComplex_injective.ne h)))⟩

theorem direction_continuous (p : Plane) : ContinuousOn (direction p) {p}ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_induced_rng.mpr
  have hf : Continuous (fun x : ({p}ᶜ : Set Plane) => asComplex x - asComplex p) :=
    (asComplex_continuous.comp continuous_subtypeVal).sub continuous_const
  have h := hf.div (Complex.continuous_ofReal.comp hf.norm) (fun x => by
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (asComplex_injective.ne x.property))))
  exact h.congr fun x => by
    change _ = (direction p x : ℂ)
    simp [direction, show (x : Plane) ≠ p from x.property]

def phase (p q x : Plane) : Circle := direction p x / direction q x

theorem phase_continuous (p q : Plane) : ContinuousOn (phase p q) ({p,q}ᶜ) := by
  have hp : ({p,q}ᶜ : Set Plane) ⊆ {p}ᶜ := fun _ h hx => h (Or.inl hx)
  have hq : ({p,q}ᶜ : Set Plane) ⊆ {q}ᶜ := fun _ h hx => h (Or.inr hx)
  rw [show phase p q = direction p * (direction q)⁻¹ by funext x; exact div_eq_mul_inv _ _]
  exact ((direction_continuous p).mono hp).mul ((direction_continuous q).mono hq).inv

def around (p : Plane) (r : ℝ) (z : Circle) : Plane :=
  p + WithLp.toLp 2 ![r * (z : ℂ).re, r * (z : ℂ).im]

theorem around_continuous (p : Plane) (r : ℝ) : Continuous (around p r) := by
  unfold around
  refine continuous_const.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  · exact continuous_const.mul (Complex.continuous_re.comp continuous_subtypeVal)
  · exact continuous_const.mul (Complex.continuous_im.comp continuous_subtypeVal)

theorem around_asComplex (p : Plane) (r : ℝ) (z : Circle) :
    asComplex (around p r z) - asComplex p = r * (z : ℂ) := by
  apply Complex.ext <;> simp [asComplex,around]

theorem around_dist (p : Plane) (r : ℝ) (z : Circle) : dist (around p r z) p = |r| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe,Complex.normSq_apply] at h
  simp [around,Real.norm_eq_abs]
  rw [← abs_mul,← abs_mul,sq_abs,sq_abs, show (r * (z : ℂ).re)^2 + (r * (z : ℂ).im)^2 = r^2 by
    nlinarith [congrArg (fun t => r^2*t) h],Real.sqrt_sq_eq_abs]

theorem around_direction (p : Plane) {r : ℝ} (hr : 0 < r) (z : Circle) :
    direction p (around p r z) = z := by
  have hn : around p r z ≠ p := by
    rw [← dist_ne_zero,around_dist,abs_of_pos hr]
    exact hr.ne'
  apply Circle.ext
  simp [direction, hn, around_asComplex, Complex.norm_real, Real.norm_of_nonneg hr.le,
    hr.ne', mul_div_cancel_left₀]

/-- The identity on the unit circle has no real lift. -/
theorem no_circle_lift (f : Circle → ℝ) (hf : Continuous f)
    (h : ∀ z, Circle.exp (f z) = z) : False := by
  let γ : C(unitInterval,Circle) :=
    ⟨fun t => Circle.exp (2*Real.pi*t), Circle.exp.continuous.comp (by fun_prop)⟩
  have h₀ : γ 0 = Circle.exp (f 1) := by simp [γ,h]
  have h₁ : (fun t => f (γ t)) = ⇑(Circle.isCoveringMap_exp.liftPath γ (f 1) h₀) := by
    exact (Circle.isCoveringMap_exp.eq_liftPath_iff h₀).mpr
      ⟨hf.comp γ.continuous, funext (fun _ => h _), by simp [γ]⟩
  have h₂ : (fun t : unitInterval => 2*Real.pi*t+f 1) =
      ⇑(Circle.isCoveringMap_exp.liftPath γ (f 1) h₀) := by
    refine (Circle.isCoveringMap_exp.eq_liftPath_iff h₀).mpr ⟨by fun_prop, ?_, by simp⟩
    ext t
    simp [γ, Circle.exp_add,h]
  have he := congrFun (h₁.trans h₂.symm) 1
  simp [γ] at he

theorem plane_lift (f : Plane → Circle) (hf : Continuous f) :
    ∃ g : Plane → ℝ, Continuous g ∧ ∀ x, Circle.exp (g x) = f x := by
  obtain ⟨v,hv⟩ := Circle.exp_surjective (f 0)
  obtain ⟨g,⟨_,he⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨f,hf⟩ 0 v hv
  exact ⟨g,g.continuous,congrFun he⟩

theorem closure_component_subset_union {S : Set Plane} (hs : IsClosed S) (p : Plane) :
    closure (connectedComponentIn Sᶜ p) ⊆ connectedComponentIn Sᶜ p ∪ S := by
  intro x hx
  by_cases h : x ∈ S
  · exact Or.inr h
  have ho : IsOpen (connectedComponentIn Sᶜ x) := hs.isOpen_compl.connectedComponentIn
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hx _ ho (mem_connectedComponentIn h)
  exact Or.inl (by rw [connectedComponentIn_eq hy',← connectedComponentIn_eq hy]; exact mem_connectedComponentIn h)

/-- A component of the complement, bounded and containing just one of the
marks, obstructs a continuous real lift of the quotient of directions. -/
theorem no_phase_lift {S : Set Plane} (hs : IsClosed S) {p q : Plane}
    (hp : p ∉ S) (hq : q ∉ S) (hsep : q ∉ connectedComponentIn Sᶜ p)
    (hb : Bornology.IsBounded (connectedComponentIn Sᶜ p))
    (f : Plane → ℝ) (hf : ContinuousOn f S)
    (h : ∀ x ∈ S, Circle.exp (f x) = phase p q x) : False := by
  classical
  let U := connectedComponentIn Sᶜ p
  have hu : IsOpen U := hs.isOpen_compl.connectedComponentIn
  have hpU : p ∈ U := mem_connectedComponentIn hp
  have hcl : closure U ⊆ U ∪ S := closure_component_subset_union hs p
  have hqcl : q ∉ closure U := fun hx => (hcl hx).elim hsep hq
  obtain ⟨g, hg⟩ := (ContinuousMap.mk (S.domRestrict f) hf.domRestrict).exists_extension'
    hs.isClosedEmbedding_subtypeVal
  have hg' : ∀ x ∈ S, Circle.exp (g x) = phase p q x := by
    intro x hx
    exact (congrArg Circle.exp (congrFun hg ⟨x,hx⟩)).trans (h x hx)
  let F := fun x : Plane => if x ∈ U then (direction q x)⁻¹ * (Circle.exp (g x))⁻¹
                            else (direction p x)⁻¹
  have hc₁ : ContinuousOn F (closure U) := by
    have hdir : ContinuousOn (direction q) (closure U) :=
      (direction_continuous q).mono (fun x hx he => hqcl ((show x = q from he) ▸ hx))
    apply (hdir.inv.mul (Circle.exp.continuous.comp g.continuous).continuousOn.inv).congr
    intro x hx
    dsimp [F]
    split
    · rfl
    · next hxu =>
      have hx' := (hcl hx).resolve_left hxu
      rw [hg' x hx', phase]
      simp [div_eq_mul_inv, mul_comm]
  have hc₂ : ContinuousOn F Uᶜ := by
    have hdir : ContinuousOn (direction p) Uᶜ :=
      (direction_continuous p).mono (fun x hx he => hx ((show x = p from he).symm ▸ hpU))
    exact hdir.inv.congr (fun x hx => ite_eq_right hx)
  have hc : Continuous F := by
    rw [← continuousOn_univ, ← show closure U ∪ Uᶜ = univ from
      eq_univ_of_forall (fun x => by by_cases hx : x ∈ U; exact Or.inl (subset_closure hx); exact Or.inr hx)]
    exact hc₁.union_of_isClosed hc₂ isClosed_closure hu.isClosed_compl
  obtain ⟨G, hG, hF⟩ := plane_lift F hc
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall p).mp hb
  let r := |R| + 1
  have hr : 0 < r := by unfold r; positivity
  apply no_circle_lift (fun z => -G (around p r z)) (hG.comp (around_continuous p r)).neg
  intro z
  have hz : around p r z ∉ U := by
    intro he
    have hh := mem_closedBall.mp (hR he)
    rw [around_dist,abs_of_pos hr] at hh
    unfold r at hh
    linarith [le_abs_self R]
  rw [Circle.exp_neg,hF,show F (around p r z) = (direction p (around p r z))⁻¹ from ite_eq_right hz,
    inv_inv, around_direction p hr]

end
end Ritangle2020
