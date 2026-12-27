module

public import Ritangle2020.ChainCurves
public import Ritangle2020.TreeOrder
public import Ritangle2020.FrameCCW

@[expose] public section

/-! Signed areas of the sides of a route in a tree. -/
namespace Ritangle2020
open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

namespace Curve
variable {a s t : ℝ}

theorem side (ha : 1 ≤ a) (P : Curve) (hp : InjOn P.f (Icc 0 1))
    (hi : P.core ⊆ interior (rectangle a)) (hs : s ∈ Ico 0 4) (hst : s < t)
    (ht : t < s+4) (hs' : P.start = frame a s) (ht' : P.finish = frame a t) :
    ∃ E ∈ innerFaces a P.trace, ∃ F ∈ innerFaces a P.trace,
      E ≠ F ∧ E ∪ F = interior (rectangle a) \ P.trace ∧
      frontier E = P.trace ∪ frame a '' Icc s t ∧
      frontier F = P.trace ∪ (frontier (rectangle a) \ frame a '' Ioo s t) ∧
      P.moment - (wallPrimitive a t - wallPrimitive a s) = (volume E).toReal := by
  have h₈ : t ≤ 8 := by linarith [hs.2]
  have hrev : P.reverse.core ⊆ interior (rectangle a) := by
    rintro _ ⟨u,hu,rfl⟩
    exact hi ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,rfl⟩
  obtain ⟨E,hE,F,hF,hne,hu,hfe,hff,hm⟩ := crosscut_ccw ha P.reverse (wallPath ha s t)
    (by simp [hs']) (by simp [ht']) (P.reverse_simple hp) (wallPath_simple ha hs.1 hst ht h₈)
    hrev (wallPath_subset ha hs.1 hst h₈) (wallPath_ccw ha hs hst ht)
  rw [glue_moment,reverse_moment,wallPath_moment ha hs.1 hst h₈] at hm
  rw [reverse_trace,wallPath_trace ha hst] at hfe
  rw [reverse_trace,wallPath_core ha hst] at hff
  rw [reverse_trace] at hu hE hF
  exact ⟨E,hE,F,hF,hne,hu,hfe,hff,by linarith⟩


/-- The other path cannot pass between the two open sides. -/
theorem no_alternation (ha : 1 ≤ a) (P Q : Curve) (hp : InjOn P.f (Icc 0 1))
    (hi : P.core ⊆ interior (rectangle a)) (hq : Q.core ⊆ interior (rectangle a))
    (hd : Disjoint P.trace Q.trace) (hs : s ∈ Ico 0 4) (hst : s < t)
    (ht : t < s+4) (hs' : P.start = frame a s) (ht' : P.finish = frame a t)
    (h₁ : Q.start ∈ frame a '' Ioo s t)
    (h₂ : Q.finish ∈ frontier (rectangle a) \ frame a '' Ioo s t) : False := by
  obtain ⟨E,hE,F,hF,hne,hu,hfe,hff,_⟩ := P.side ha hp hi hs hst ht hs' ht'
  have hsub : Q.core ⊆ interior (rectangle a) \ P.trace :=
    fun x hx => ⟨hq hx,fun h => disjoint_left.mp hd h (Q.trace_eq.symm ▸
      (show x ∈ Q.core ∪ {Q.start,Q.finish} from Or.inl hx))⟩
  have hconn : IsPreconnected Q.core := isPreconnected_Ioo.image _ (Q.lip.continuousOn.mono
    Ioo_subset_Icc_self)
  have hcl : Q.trace ⊆ closure Q.core := by
    rw [trace,← closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact ContinuousOn.image_closure (by rw [closure_Ioo (by norm_num)]; exact Q.lip.continuousOn)
  have h₀ : Q.start ∈ Q.trace := ⟨0,by simp,rfl⟩
  have h₃ : Q.finish ∈ Q.trace := ⟨1,by simp,rfl⟩
  have hside (A : Set Plane) (hA : A ∈ innerFaces a P.trace) (x : Plane)
      (hx : x ∈ Q.core) (hx' : x ∈ A) : Q.trace ⊆ closure A := by
    obtain ⟨p,hp,rfl⟩ := hA
    dsimp at hx' ⊢
    rw [connectedComponentIn_eq hx']
    exact hcl.trans (closure_mono (hconn.subset_connectedComponentIn hx hsub))
  have hwall (A : Set Plane) (hA : A ∈ innerFaces a P.trace) (x : Plane)
      (hx : x ∈ frontier (rectangle a)) (hx' : x ∈ closure A) : x ∈ frontier A := by
    obtain ⟨p,hp,rfl⟩ := hA
    exact ⟨hx',fun h => hx.2 ((connectedComponentIn_subset _ _ (interior_subset h)).1)⟩
  have hc : Q.f (1/2) ∈ Q.core := ⟨_,by norm_num,rfl⟩
  have hmem := hsub hc
  rw [← hu] at hmem
  rcases hmem with h|h
  · have h := hwall E hE _ h₂.1 (hside E hE _ hc h h₃)
    rw [hfe] at h
    obtain ⟨u,hu,he⟩ := h.resolve_left (fun h => disjoint_left.mp hd h h₃)
    exact h₂.2 ⟨u,⟨lt_of_le_of_ne hu.1 (fun e => disjoint_left.mp hd
      (show Q.finish ∈ P.trace from ⟨0,by simp,by rw [← he,← e,← hs'];rfl⟩) h₃),
      lt_of_le_of_ne hu.2 (fun e => disjoint_left.mp hd
      (show Q.finish ∈ P.trace from ⟨1,by simp,by rw [← he,e,← ht'];rfl⟩) h₃)⟩,he⟩
  · have h := hwall F hF _ (by
      obtain ⟨u,hu,he⟩ := h₁
      rw [← he]
      exact frame_mem ha ⟨hs.1.trans hu.1.le,by linarith [hu.2,hs.2]⟩)
      (hside F hF _ hc h h₀)
    rw [hff] at h
    exact (h.resolve_left (fun h => disjoint_left.mp hd h h₀)).2 h₁

end Curve

namespace ReducedGraph
variable {a : ℝ} {D : Dissection a} {R : ReducedGraph D}
    {U : R.forest.ConnectedComponent} {l m : R.Leaf}

theorem gap_frame (s t : R.Param U) : frame a (R.gap_end U s t) = frame a t.val := by
  unfold gap_end
  split
  · rfl
  · exact frame_period a (Ico_subset_Icc_self (R.leafParams_subset U t.property))

theorem gap_primitive (s t : R.Param U) (hne : s ≠ t) :
    wallPrimitive a (R.gap_end U s t) + wallPrimitive a (R.gap_end U t s) =
      wallPrimitive a s.val + wallPrimitive a t.val - a := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [gap_end,gap_end,ite_eq_left h,ite_eq_right h.not_gt,
      wallPrimitive_period a (Ico_subset_Icc_self (R.leafParams_subset U s.property))]
    ring
  · rw [gap_end,gap_end,ite_eq_left h,ite_eq_right h.not_gt,
      wallPrimitive_period a (Ico_subset_Icc_self (R.leafParams_subset U t.property))]
    ring

theorem Route.area_lower (A : R.Route U (.inr l) (.inr m)) (hwall : R.WallContact)
    (s t : R.Param U) (hs : s.val = R.leafParam l) (ht : t.val = R.leafParam m)
    (hne : s ≠ t) :
    (R.gap U s t).card * (a/4) ≤ A.P.moment -
      (wallPrimitive a (R.gap_end U s t) - wallPrimitive a s.val) := by
  have hb := R.gap_bounds U s t hne
  obtain ⟨E,hE,F,hF,_,hu,hfe,_,hm⟩ := A.P.side D.width A.simple A.inside
    (R.leafParams_subset U s.property) hb.1 hb.2
    (by rw [A.start,hs,(R.leafParam_spec l).2])
    (by rw [A.finish,gap_frame,ht,(R.leafParam_spec m).2])
  rw [hm]
  have hlt : volume E ≠ ∞ := by
    apply measure_ne_top_of_subset (subset_union_left.trans (hu.subset.trans sdiff_subset))
    rw [Curve.rectangle_area D.width]
    exact ENNReal.ofReal_ne_top
  have hbound := R.gap_area U hwall s t hne A.trace hE
    (by rw [hfe]; exact (image_mono Ioo_subset_Icc_self).trans subset_union_right)
  have ha := D.width
  have hh := ENNReal.toReal_mono hlt hbound
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  exact hh

theorem Route.area_bounds (A : R.Route U (.inr l) (.inr m)) (hwall : R.WallContact)
    (s t : R.Param U) (hs : s.val = R.leafParam l) (ht : t.val = R.leafParam m)
    (hne : s ≠ t) :
    (R.gap U s t).card * (a/4) ≤ A.P.moment -
      (wallPrimitive a (R.gap_end U s t) - wallPrimitive a s.val) ∧
    A.P.moment - (wallPrimitive a (R.gap_end U s t) - wallPrimitive a s.val) ≤
      a - (R.gap U t s).card * (a/4) := by
  refine ⟨A.area_lower hwall s t hs ht hne,?_⟩
  have h := A.rev.area_lower hwall t s ht hs hne.symm
  change _ ≤ A.P.reverse.moment - _ at h
  rw [Curve.reverse_moment] at h
  linarith [gap_primitive s t hne]

theorem Route.area_exact (A : R.Route U (.inr l) (.inr m)) (hwall : R.WallContact)
    (s t : R.Param U) (hs : s.val = R.leafParam l) (ht : t.val = R.leafParam m)
    (hne : s ≠ t) (hcard : (R.gap U s t).card + (R.gap U t s).card = 4) :
    A.P.moment = (R.gap U s t).card * (a/4) +
      (wallPrimitive a (R.gap_end U s t) - wallPrimitive a s.val) := by
  have h := A.area_bounds hwall s t hs ht hne
  have h' : ((R.gap U s t).card : ℝ) + (R.gap U t s).card = 4 := by exact_mod_cast hcard
  linarith [congrArg (· * (a/4)) h']

theorem Route.area_four (A : R.Route U (.inr l) (.inr m)) (hwall : R.WallContact)
    (f : Fin 4 ≃ R.Param U) (hf : StrictMono (fun i => (f i).val))
    {i j : Fin 4} (hij : i < j) (hi : (f i).val = R.leafParam l)
    (hj : (f j).val = R.leafParam m) :
    A.P.moment = (j.val - i.val : ℝ) * (a/4) + wallPrimitive a (f j).val -
      wallPrimitive a (f i).val := by
  have h := A.area_exact hwall (f i) (f j) hi hj (f.injective.ne hij.ne) (by
    rw [R.gap_count U f hf,R.gap_count U f hf,ite_eq_left hij,ite_eq_right hij.not_gt]
    omega)
  rw [R.gap_count U f hf,ite_eq_left hij,Nat.cast_sub hij.le,gap_end,ite_eq_left (show f i < f j from hf hij)] at h
  linarith
