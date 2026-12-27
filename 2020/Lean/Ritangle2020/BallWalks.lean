module

public import Ritangle2020.Walks
public import Ritangle2020.Index

@[expose] public section

/-! A finite cover by balls gives a uniform travel-time bound on each
component. If every loop within three times that bound has index zero,
continuation of an angle along short walks is single valued. -/
namespace Ritangle2020
open Set Metric
noncomputable section

def ballUnion (c : ℕ → Plane) (r : ℕ → ℝ) (t : Finset ℕ) :=
  ⋃ i ∈ t, ball (c i) (r i)

theorem ballUnion_open (c : ℕ → Plane) (r : ℕ → ℝ) (t : Finset ℕ) :
    IsOpen (ballUnion c r t) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem ballUnion_reach (c : ℕ → Plane) (r : ℕ → ℝ) (t : Finset ℕ)
    (hr : ∀ i, 0 < r i) {b y : Plane} (hb : b ∈ ballUnion c r t)
    (hy : y ∈ connectedComponentIn (ballUnion c r t) b) :
    Nonempty (Walk (ballUnion c r t) b y (2 * ∑ i ∈ t, r i)) := by
  classical
  let U := ballUnion c r t
  let B := fun i => ball (c i) (r i)
  let L := fun s : Finset ℕ => 2 * ∑ i ∈ s, r i
  let good := fun s : Finset ℕ => ∀ i ∈ s, ∀ x ∈ B i, Nonempty (Walk U b x (L s))
  obtain ⟨s,hs,hm⟩ := Finset.exists_max_image (t.powerset.filter good) Finset.card
    ⟨∅, by simp [good]⟩
  obtain ⟨hst,hg⟩ := Finset.mem_filter.mp hs
  have hst' := Finset.mem_powerset.mp hst
  have hL : 0 ≤ L s := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => (hr i).le)
  have hnew (i : ℕ) (hi : i ∈ t) (hn : i ∉ s) (z : Plane) (hz : z ∈ B i)
      (hw : Nonempty (Walk U b z (L s))) : False := by
    have he : L (insert i s) = L s + 2 * r i := by
      simp [L,Finset.sum_insert hn]; ring
    have h : good (insert i s) := by
      intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl|hj
      · obtain ⟨w⟩ := hw
        let a := Walk.segmentWalk (convex_ball (c j) (r j)) hz hx
        have hsub : B j ⊆ U := subset_biUnion_of_mem hi
        let d : Walk U z x (dist x z) := { a with mem := fun u => hsub (a.mem u) }
        have hd : dist x z ≤ 2 * r j := by
          have h₁ := mem_ball.mp hx
          have h₂ := mem_ball.mp hz
          linarith [dist_triangle_right x z (c j)]
        exact ⟨(w.append d).extend (by rw [he]; gcongr)⟩
      · obtain ⟨w⟩ := hg j hj x hx
        exact ⟨w.extend (by rw [he]; linarith [hr i])⟩
    have hcard := hm (insert i s) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi hst'),h⟩)
    simp [Finset.card_insert_of_notMem hn] at hcard

  have hV : b ∈ ballUnion c r s := by
    obtain ⟨i,hi,hbi⟩ := mem_iUnion₂.mp hb
    by_cases he : i ∈ s
    · exact mem_iUnion₂.mpr ⟨i,he,hbi⟩
    exact (hnew i hi he b hbi ⟨(Walk.stationary hb).extend hL⟩).elim
  have hd : Disjoint (ballUnion c r s) (ballUnion c r (t \ s)) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hz'
    obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp hz
    exact hnew i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2 z hzi (hg j hj z hzj)
  have hcov : U ⊆ ballUnion c r s ∪ ballUnion c r (t \ s) := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
    by_cases he : i ∈ s
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,he,hxi⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,he⟩,hxi⟩)
  have h := IsPreconnected.subset_left_of_subset_union (ballUnion_open c r s)
    (ballUnion_open c r (t \ s)) hd ((connectedComponentIn_subset _ _).trans hcov)
    ⟨b,mem_connectedComponentIn hb,hV⟩ isPreconnected_connectedComponentIn hy
  obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp h
  obtain ⟨w⟩ := hg i hi y hyi
  exact ⟨w.extend (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hst' fun j _ _ => (hr j).le) (by norm_num))⟩

namespace Walk
variable {U : Set Plane} {p q x y z : Plane} {L M : ℝ}

theorem lift_exists (a : Walk U x y L) (h : U ⊆ {p,q}ᶜ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t, Circle.exp (g t) = phase p q (a.f t) := by
  have hc := (phase_continuous p q).comp_continuous a.lip.continuous (fun t => h (a.mem t))
  obtain ⟨v,hv⟩ := Circle.exp_surjective (phase p q (a.f 0))
  obtain ⟨g,⟨_,he⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨_,hc⟩ 0 v hv
  exact ⟨g,g.continuous,congrFun he⟩

def increment (a : Walk U x y L) (h : U ⊆ {p,q}ᶜ) :=
  (a.lift_exists h).choose L - (a.lift_exists h).choose 0

theorem increment_eq (a : Walk U x y L) (h : U ⊆ {p,q}ᶜ) (g : ℝ → ℝ)
    (hg : Continuous g) (he : ∀ t ∈ Icc 0 L, Circle.exp (g t) = phase p q (a.f t)) :
    a.increment h = g L - g 0 := by
  let f := (a.lift_exists h).choose
  have hf := (a.lift_exists h).choose_spec
  let i : unitInterval → ℝ := fun t => L * t
  have hi : Continuous i := by unfold i; fun_prop
  have hi' : ∀ t, i t ∈ Icc 0 L := fun t =>
    ⟨mul_nonneg a.nonneg t.2.1, mul_le_of_le_one_right a.nonneg t.2.2⟩
  have hc : ∀ s t, Circle.exp (f (i s) - g (i s)) = Circle.exp (f (i t) - g (i t)) := by
    intro s t
    rw [Circle.exp_sub, Circle.exp_sub, hf.2, hf.2, he _ (hi' s), he _ (hi' t), div_self', div_self']
  have hd := Circle.isCoveringMap_exp.const_of_comp ((hf.1.comp hi).sub (hg.comp hi)) hc 1 0
  change f (i 1) - g (i 1) = f (i 0) - g (i 0) at hd
  simp [i] at hd
  change f L - f 0 = _
  linarith

theorem increment_append (a : Walk U x y L) (b : Walk U y z M) (h : U ⊆ {p,q}ᶜ) :
    (a.append b).increment h = a.increment h + b.increment h := by
  obtain ⟨g,hg,he⟩ := (a.append b).lift_exists h
  have h₁ := a.increment_eq h g hg (by
    intro t ht
    rw [he,show (a.append b).f t = a.f t from ite_eq_left ht.2])
  have h₂ := b.increment_eq h (fun t => g (L+t)) (hg.comp (continuous_const.add continuous_id)) (by
    intro t ht
    rw [he]
    change phase p q (if L+t ≤ L then a.f (L+t) else b.f (L+t-L)) = _
    rcases ht.1.eq_or_lt with e|e
    · simp [← e,a.finish L le_rfl,b.start 0 le_rfl]
    · rw [ite_eq_right (by linarith),add_sub_cancel_left])
  rw [increment_eq _ h g hg (fun t _ => he t),h₁,h₂,add_zero]
  ring

theorem increment_reverse (a : Walk U x y L) (h : U ⊆ {p,q}ᶜ) :
    a.reverse.increment h = -a.increment h := by
  obtain ⟨g,hg,he⟩ := a.lift_exists h
  rw [a.increment_eq h g hg (fun t _ => he t),
    a.reverse.increment_eq h (fun t => g (L-t)) (hg.comp (continuous_const.sub continuous_id))
      (fun t _ => he _)]
  simp

theorem increment_exp (a : Walk U x y L) (h : U ⊆ {p,q}ᶜ) :
    Circle.exp (a.increment h) = phase p q y / phase p q x := by
  unfold increment
  rw [Circle.exp_sub, (a.lift_exists h).choose_spec.2, (a.lift_exists h).choose_spec.2,
    a.finish L le_rfl,a.start 0 le_rfl]

theorem increment_zero (a : Walk U x x L) (h : U ⊆ {p,q}ᶜ)
    (hi : Winding.index p q a.reparam = 0) : a.increment h = 0 := by
  have he : a.reparam 0 = a.reparam 1 := by
    simp [reparam,a.start 0 le_rfl,a.finish L le_rfl]
  have hp : p ∉ range a.reparam := by
    rintro ⟨t,ht⟩
    exact h (a.mem (L*t)) (Or.inl ht)
  have hq : q ∉ range a.reparam := by
    rintro ⟨t,ht⟩
    exact h (a.mem (L*t)) (Or.inr ht)
  obtain ⟨g,hg,hg',hg''⟩ := not_not.mp (mt
    (Winding.index_ne_zero_iff a.reparam_lip.continuous he hp hq).mpr (not_not.mpr hi))
  let f := (a.lift_exists h).choose
  have hf := (a.lift_exists h).choose_spec
  let i : unitInterval → ℝ := fun t => L * t
  have hc : ∀ s t, Circle.exp (f (i s) - g s) = Circle.exp (f (i t) - g t) := by
    intro s t
    rw [Circle.exp_sub, Circle.exp_sub, hf.2, hf.2, hg'', hg'']
    simp [i,reparam]
  have hd := Circle.isCoveringMap_exp.const_of_comp
    ((hf.1.comp (show Continuous i by unfold i; fun_prop)).sub hg) hc 1 0
  change f (i 1) - g 1 = f (i 0) - g 0 at hd
  simp [i,hg'] at hd
  change f L - f 0 = _
  linarith

theorem increment_reverse_to (a : Walk U x y L) (h : U ⊆ {p,q}ᶜ) (e : x = z) :
    (e ▸ a.reverse : Walk U y z L).increment h = -a.increment h := by
  subst z
  exact a.increment_reverse h

end Walk

theorem local_phase_lift {B : Set Plane} (ho : IsOpen B) (hb : Convex ℝ B) (hne : B.Nonempty)
    {p q : Plane} (h : B ⊆ {p,q}ᶜ) :
    ∃ g : B → ℝ, Continuous g ∧ ∀ x, Circle.exp (g x) = phase p q x := by
  let := hb.contractibleSpace hne
  let := ho.locallyPathConnectedSpace
  let x : B := ⟨hne.some,hne.some_mem⟩
  obtain ⟨v,hv⟩ := Circle.exp_surjective (phase p q x)
  obtain ⟨g,⟨_,he⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨_,continuousOn_iff_continuous_domRestrict.mp ((phase_continuous p q).mono h)⟩ x v hv
  exact ⟨g,g.continuous,congrFun he⟩

/-- A bound on travel time to a common base in each component suffices.
The local comparison uses a third walk in a single convex ball. -/
theorem ballUnion_lift (c : ℕ → Plane) (r : ℕ → ℝ) (t : Finset ℕ)
    (hr : ∀ i, 0 < r i) {p q : Plane} (h : ballUnion c r t ⊆ {p,q}ᶜ)
    (hz : ∀ (x : Plane) (M : ℝ) (w : Walk (ballUnion c r t) x x M),
      M ≤ 3 * (2 * ∑ i ∈ t, r i) → Winding.index p q w.reparam = 0) :
    ∃ g : Plane → ℝ, ContinuousOn g (ballUnion c r t) ∧
      ∀ x ∈ ballUnion c r t, Circle.exp (g x) = phase p q x := by
  classical
  let U := ballUnion c r t
  let L := 2 * ∑ i ∈ t, r i
  let rep := fun s : Set Plane => if h' : s.Nonempty then h'.some else 0
  let base (x : U) := rep (connectedComponentIn U x)
  have hb (x : U) : base x ∈ connectedComponentIn U x := by
    have hne : (connectedComponentIn U x).Nonempty := ⟨x,mem_connectedComponentIn x.property⟩
    rw [show base x = hne.some by simp [base,rep,hne]]
    exact hne.some_mem
  have hreach (x : U) : Nonempty (Walk U (base x) x L) := by
    apply ballUnion_reach c r t hr (connectedComponentIn_subset _ _ (hb x))
    change (x : Plane) ∈ connectedComponentIn U (base x)
    rw [← connectedComponentIn_eq (hb x)]
    exact mem_connectedComponentIn x.property
  let a := fun x => (hreach x).some
  let f := fun x : U => (phase p q (base x) : ℂ).arg + (a x).increment h
  let F := fun x => if hx : x ∈ U then f ⟨x,hx⟩ else 0
  have hF (x : U) : F x = f x := dite_eq_left x.property
  refine ⟨F,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
    let B := ball (c i) (r i)
    have hs : B ⊆ U := fun z hz => mem_iUnion₂.mpr ⟨i,hi,hz⟩
    have hc : Convex ℝ B := convex_ball _ _
    obtain ⟨g,hg,he⟩ := local_phase_lift isOpen_ball hc ⟨x,hxi⟩ (hs.trans h)
    let X : U := ⟨x,hx⟩
    let x' : B := ⟨x,hxi⟩
    have hloc : ContinuousOn F B := by
      rw [continuousOn_iff_continuous_domRestrict]
      apply ((continuous_const (y := f X - g x')).add hg).congr
      intro y
      let Y : U := ⟨y,hs y.property⟩
      have H : (y : Plane) ∈ connectedComponentIn U x :=
        (hc.isPathConnected ⟨x,hxi⟩).isConnected.isPreconnected.subset_connectedComponentIn
          hxi hs y.property
      have eb : base Y = base X := congrArg rep (connectedComponentIn_eq H).symm
      let d := Walk.segmentWalk hc hxi y.property
      let b : Walk U x y (dist (y : Plane) x) := { d with mem := fun u => hs (d.mem u) }
      have hd : b.increment h = g y - g x' := by
        let m : ℝ → B := fun u => ⟨d.f u,d.mem u⟩
        have hm : Continuous m := d.lip.continuous.subtype_mk _
        rw [b.increment_eq h (g ∘ m) (hg.comp hm) (fun u _ => he (m u))]
        exact congrArg₂ (fun v w => g v - g w)
          (Subtype.ext (d.finish _ le_rfl)) (Subtype.ext (d.start _ le_rfl))
      have hl : dist (y : Plane) x ≤ L := by
        have h₁ := mem_ball.mp hxi
        have h₂ := mem_ball.mp y.property
        have h₃ : r i ≤ ∑ j ∈ t, r j := Finset.single_le_sum (fun j _ => (hr j).le) hi
        unfold L
        linarith [dist_triangle_right (y : Plane) x (c i)]
      let w := (a X).append b
      have hw : (w.append (eb ▸ (a Y).reverse : Walk U y (base X) L)).increment h = 0 :=
        Walk.increment_zero _ h (hz _ _ _ (by change L + dist (y : Plane) x + L ≤ 3*L; linarith))
      rw [Walk.increment_append,Walk.increment_append] at hw
      rw [(a Y).increment_reverse_to h eb,hd] at hw
      change f X - g x' + g y = F y
      rw [hF Y]
      unfold f
      rw [congrArg (fun w => (phase p q w : ℂ).arg) eb]
      linarith
    exact ((hloc x hxi).continuousAt (isOpen_ball.mem_nhds hxi)).continuousWithinAt
  · intro x hx
    rw [hF (⟨x,hx⟩ : U)]
    simp [f,Circle.exp_add,Circle.exp_arg,Walk.increment_exp]

end
end Ritangle2020
