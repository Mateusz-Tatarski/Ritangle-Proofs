module

public import Ritangle2020.SpeedLength
public import Ritangle2020.Cycles
public import Ritangle2020.Network
public import Ritangle2020.FaceBoundary

@[expose] public section

/-! Subdivide closed edges and use the linear rescaling of each internal
edge as an absolutely continuous arm on the unit interval. -/
namespace Ritangle2020.Excursions
open Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {a : ℝ} {D : Dissection a} {G : Set Plane}

theorem CyclicGraph.refine_edges (hg : CyclicGraph G) :
    ∃ E : Set Arc, E.Finite ∧ G = ⋃ A ∈ E, A.trace ∧
      E.Pairwise (fun A B => Disjoint A.core B.trace) ∧
      ∀ A ∈ E, A.γ A.l ≠ A.γ A.r ∧
        ∃ B : Arc, B.γ B.l = B.γ B.r ∧ A.trace ⊆ B.trace ∧ B.trace ⊆ G := by
  obtain ⟨E,hE,he,hd,hcyc⟩ := hg
  let V := ⋃ A ∈ E, insert (A.γ ((A.l+A.r)/2)) A.ends
  have hv : V.Finite := hE.biUnion fun A _ =>
    ((finite_singleton _).insert _).insert _
  have hp : E.Pairwise (fun A B => Disjoint A.core B.core) :=
    fun _ ha _ hb hne => (hd ha hb hne).mono_right (image_mono Ioo_subset_Icc_self)
  obtain ⟨hf,hf',hpair⟩ := subdivide hE hp hv (fun A hA _ hz =>
    mem_iUnion₂.mpr ⟨A,hA,Or.inr hz⟩)
  refine ⟨_,hf,he.trans hf',hpair,?_⟩
  intro B hB
  obtain ⟨A,hA,hsub⟩ := mem_iUnion₂.mp hB
  obtain ⟨C,hc,hc',hc''⟩ := hcyc A hA
  refine ⟨?_,C,hc,(Arc.subdivision_properties hsub).1.trans hc',hc''⟩
  intro eq
  obtain ⟨u,hu,v,hv',hγ,hl,hr,hdis⟩ := hsub
  rw [hγ,hl,hr] at eq
  have huv : u < v := by rw [← hl,← hr]; exact B.lt
  rcases hv'.1.2.eq_or_lt with h|h
  · rw [h] at eq huv hdis
    rcases hu.1.1.eq_or_lt with h|h
    · subst u
      have hm : (A.l+A.r)/2 ∈ A.marks V :=
        ⟨⟨by linarith [A.lt],by linarith [A.lt]⟩,mem_iUnion₂.mpr ⟨A,hA,Or.inl rfl⟩⟩
      exact disjoint_left.mp hdis ⟨by linarith [A.lt],by linarith [A.lt]⟩ hm
    · exact A.last u ⟨h,huv⟩ eq
  · exact huv.ne (A.inj ⟨hu.1.1,huv.trans h⟩ ⟨hv'.1.1,h⟩ eq)

theorem Arc.inj_closed (A : Arc) (hne : A.γ A.l ≠ A.γ A.r) :
    InjOn A.γ (Icc A.l A.r) := by
  have hlast : ∀ u ∈ Ico A.l A.r, A.γ u ≠ A.γ A.r := by
    intro u hu
    rcases hu.1.eq_or_lt with e|e
    · rw [← e]; exact hne
    · exact A.last u ⟨e,hu.2⟩
  intro u hu v hv e
  rcases hu.2.eq_or_lt with rfl|h
  · rcases hv.2.eq_or_lt with rfl|h'
    · rfl
    · exact (hlast v ⟨hv.1,h'⟩ e.symm).elim
  · rcases hv.2.eq_or_lt with rfl|h'
    · exact (hlast u ⟨hu.1,h⟩ e).elim
    · exact A.inj ⟨hu.1,h⟩ ⟨hv.1,h'⟩ e


theorem Arc.as_cutArc (A : Arc) (hne : A.γ A.l ≠ A.γ A.r)
    (hsub : A.core ⊆ D.cuts ∩ interior (rectangle a)) :
    ∃ γ : CutArc D, γ.core = A.core ∧
      Wide.point (γ.x 0) (γ.y 0) = A.γ A.l ∧ Wide.point (γ.x 1) (γ.y 1) = A.γ A.r := by
  let f := fun t : ℝ => A.l + (A.r-A.l)*t
  have hm : MapsTo f (Icc 0 1) (Icc A.l A.r) := by
    intro t ht
    have h := sub_pos.mpr A.lt
    exact ⟨by unfold f; nlinarith [ht.1],by unfold f; nlinarith [ht.2]⟩
  have hmi : MapsTo f (Ioo 0 1) (Ioo A.l A.r) := by
    intro t ht
    have h := sub_pos.mpr A.lt
    exact ⟨by unfold f; nlinarith [ht.1],by unfold f; nlinarith [ht.2]⟩
  have hl : LipschitzWith ⟨A.r-A.l,sub_nonneg.mpr A.lt.le⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    change _ ≤ (A.r-A.l) * dist u v
    simp [f,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (sub_pos.mpr A.lt)]
  obtain ⟨K,hK⟩ := A.lip
  have hf := hK.comp hl.lipschitzOnWith hm
  have hc (i : Fin 2) : AbsolutelyContinuousOnInterval (fun t => A.γ (f t) i) 0 1 := by
    have h : LipschitzOnWith (K*⟨A.r-A.l,sub_nonneg.mpr A.lt.le⟩)
        (fun t => A.γ (f t) i) (Icc 0 1) :=
      LipschitzOnWith.of_dist_le_mul fun u hu v hv =>
        (PiLp.dist_apply_le _ _ _).trans (hf.dist_le_mul u hu v hv)
    rw [← uIcc_of_le zero_le_one] at h
    exact h.absolutelyContinuousOnInterval
  have hp (t : ℝ) : Wide.point (A.γ (f t) 0) (A.γ (f t) 1) = A.γ (f t) := by
    ext i; fin_cases i <;> rfl
  let γ : CutArc D := ⟨_,_,hc 0,hc 1,by
    intro u hu v hv e
    simp only [hp] at e
    have eq := A.inj_closed hne (hm hu) (hm hv) e
    exact mul_left_cancel₀ (sub_pos.mpr A.lt).ne' (add_left_cancel eq),by
    intro t ht
    rw [hp]
    exact hsub ⟨f t,hmi ht,rfl⟩⟩
  refine ⟨γ,?_,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨f t,hmi ht,(hp t).symm⟩
    · rintro _ ⟨t,ht,rfl⟩
      let u := (t-A.l)/(A.r-A.l)
      have hu : u ∈ Ioo (0:ℝ) 1 :=
        ⟨div_pos (sub_pos.mpr ht.1) (sub_pos.mpr A.lt),
          (div_lt_one (sub_pos.mpr A.lt)).mpr (sub_lt_sub_right ht.2 _)⟩
      have h : f u = t := by
        unfold f u
        rw [mul_div_cancel₀ _ (sub_pos.mpr A.lt).ne',add_sub_cancel]
      exact ⟨u,hu,(hp u).trans (congrArg _ h)⟩
  · exact (hp 0).trans (congrArg _ (by simp [f]))
  · exact (hp 1).trans (congrArg _ (by simp [f]))

end
end Ritangle2020.Excursions
