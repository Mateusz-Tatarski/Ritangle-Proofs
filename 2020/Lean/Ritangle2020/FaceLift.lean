module

public import Ritangle2020.Index
public import Ritangle2020.Separators

@[expose] public section

/-! A path between two marks off a closed graph gives a continuous
choice of angle difference on the graph. -/
namespace Ritangle2020
open Set
open scoped unitInterval

theorem phase_lift_of_joined {H : Set Plane} {p q : Plane} (hj : JoinedIn Hᶜ p q) :
    ∃ f : Plane → ℝ, ContinuousOn f H ∧ ∀ x ∈ H, Circle.exp (f x) = phase p q x := by
  classical
  let α := hj.somePath
  let z := fun t : unitInterval × H => (t.2 : Plane) - α t.1
  have hz : Continuous z := (continuous_subtypeVal.comp continuous_snd).sub
    (α.continuous.comp continuous_fst)
  have hn : ∀ t, z t ∈ ({0}ᶜ : Set Plane) := fun t e =>
    hj.somePath_mem t.1 ((sub_eq_zero.mp e) ▸ t.2.property)
  have hd : Continuous (fun t : unitInterval × H => direction (α t.1) t.2) := by
    exact ((direction_continuous 0).comp_continuous hz hn).congr fun t =>
      (Winding.direction_sub (α t.1) t.2).symm
  have hp : Continuous (fun t : unitInterval × H => direction p t.2) :=
    (direction_continuous p).comp_continuous (continuous_subtypeVal.comp continuous_snd)
      (fun t e => hj.source_mem (e ▸ t.2.property))
  let F : C(unitInterval × H,Circle) := ⟨fun t => phase p (α t.1) t.2, by simp_rw [phase, div_eq_mul_inv]; exact hp.mul hd.inv⟩
  let v := ContinuousMap.const H (0:ℝ)
  have he : ∀ x, F (0,x) = Circle.exp (v x) := by intro x; simp [F,α,phase,v]
  let L := Circle.isCoveringMap_exp.liftHomotopy F v he
  let g := fun x : H => L (1,x)
  have hg : Continuous g := L.continuous.comp (continuous_const.prodMk continuous_id)
  let f := fun x => if hx : x ∈ H then g ⟨x,hx⟩ else 0
  refine ⟨f,continuousOn_iff_continuous_domRestrict.mpr (hg.congr ?_),?_⟩
  · intro x
    simp [f,x.property]
  · intro x hx
    rw [show f x = g ⟨x,hx⟩ from dite_eq_left hx]
    have h := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts F v he) (1,⟨x,hx⟩)
    simpa [g,L,F,α] using h

end Ritangle2020
