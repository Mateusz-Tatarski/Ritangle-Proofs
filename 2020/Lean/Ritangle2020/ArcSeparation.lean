module

public import Ritangle2020.Transverse
public import Ritangle2020.Crossing

@[expose] public section

/-! If the endpoints of an excursion can be joined in the old graph,
close the excursion by any such path. The transverse segment sees a
single crossing of this loop, even if the return path has repetitions. -/
namespace Ritangle2020.Excursions
open Set Filter
open scoped Topology unitInterval
noncomputable section

variable {A : Arc} {G : Set Plane}

theorem Transverse.on_segment (T : Transverse A G) (x : Plane)
    (hy : x T.j = T.p T.j) (hl : T.p T.i ≤ x T.i) (hr : x T.i ≤ T.q T.i) :
    x ∈ segment ℝ T.p T.q := by
  have h := T.hlo.trans T.hhi
  let u := (x T.i - T.p T.i) / (T.q T.i - T.p T.i)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h.le)
  have hu' : u ≤ 1 := (div_le_one (sub_pos.mpr h)).mpr (by linarith)
  have hv : u * (T.q T.i - T.p T.i) = x T.i - T.p T.i :=
    div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  rw [segment_eq_image]
  refine ⟨u,⟨hu,hu'⟩,?_⟩
  ext k
  have hk : k = T.i ∨ k = T.j := by
    exact (show ∀ i j k : Fin 2, i ≠ j → k = i ∨ k = j by decide) T.i T.j k T.hij
  rcases hk with rfl|rfl
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy,T.hp,T.hq]
    ring

theorem Transverse.separates (T : Transverse A G) (hj : JoinedIn G (A.γ A.l) (A.γ A.r)) :
    T.q ∉ connectedComponentIn (G ∪ A.trace)ᶜ T.p := by
  let f := fun t : unitInterval => A.l + (A.r - A.l) * t
  have hf (t : unitInterval) : f t ∈ Icc A.l A.r := by
    unfold f
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr A.lt.le) t.2.1),
      by linarith [mul_le_of_le_one_right (sub_nonneg.mpr A.lt.le) t.2.2]⟩
  let a : Path (A.γ A.l) (A.γ A.r) :=
    ⟨⟨fun t => A.γ (f t), A.cont.comp_continuous (by unfold f; fun_prop) hf⟩,
      by simp [f], by simp [f]⟩
  let b := hj.symm.somePath
  let γ := a.trans b
  let d := (T.c-A.l)/(2*(A.r-A.l))
  have hd : 0 < d := div_pos (sub_pos.mpr T.hc.1) (by linarith [A.lt])
  have hd' : d < 1/2 := (div_lt_iff₀ (by linarith [A.lt])).mpr (by linarith [T.hc.2])
  let c : unitInterval := ⟨d,hd.le,by linarith⟩
  let φ := fun t : unitInterval => A.l + (A.r - A.l) * (2 * t)
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hφc : φ c = T.c := by
    have h : d * (2*(A.r-A.l)) = T.c-A.l := div_mul_cancel₀ _ (by linarith [A.lt])
    change A.l + (A.r - A.l) * (2*d) = _
    linarith
  have he (t : unitInterval) (ht : (t : ℝ) ≤ 1/2) : γ t = A.γ (φ t) := by
    rw [show γ = a.trans b from rfl, Path.trans_apply, dite_eq_left ht]
    rfl

  have hsub : range γ ⊆ G ∪ A.trace := by
    rw [show γ = a.trans b from rfl, Path.trans_range]
    apply union_subset
    · rintro _ ⟨t,rfl⟩
      exact Or.inr ⟨f t,hf t,rfl⟩
    · rintro _ ⟨t,rfl⟩
      exact Or.inl (hj.symm.somePath_mem t)
  have huniq (t : unitInterval) (hy : γ t T.j = T.p T.j)
      (hl : T.p T.i ≤ γ t T.i) (hr : γ t T.i ≤ T.q T.i) : t = c := by
    by_cases ht : (t : ℝ) ≤ 1/2
    · rw [he t ht] at hy hl hr
      have hmem : φ t ∈ Icc A.l A.r := hf ⟨2*t,⟨mul_nonneg zero_le_two t.2.1,by linarith⟩⟩
      have h := T.unique _ hmem hy hl hr
      rw [← hφc] at h
      apply Subtype.ext
      have h' := mul_left_cancel₀ (sub_pos.mpr A.lt).ne'
        (add_left_cancel h : (A.r-A.l)*(2*(t:ℝ)) = (A.r-A.l)*(2*(c:ℝ)))
      linarith
    · have h : γ t ∈ G := by
        rw [show γ = a.trans b from rfl, Path.trans_apply, dite_eq_right ht]
        exact hj.symm.somePath_mem _
      exact (disjoint_left.mp T.avoid (T.on_segment _ hy hl hr) h).elim
  have hleft : Tendsto φ (𝓝[<] c) (𝓝[<] T.c) := by
    rw [← hφc]
    refine tendsto_nhdsWithin_iff.mpr ⟨hφ.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact add_lt_add_right (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ht zero_lt_two)
      (sub_pos.mpr A.lt)) _
  have hright : Tendsto φ (𝓝[>] c) (𝓝[>] T.c) := by
    rw [← hφc]
    refine tendsto_nhdsWithin_iff.mpr ⟨hφ.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact add_lt_add_right (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ht zero_lt_two)
      (sub_pos.mpr A.lt)) _
  have hnear : ∀ᶠ t : unitInterval in 𝓝 c, (t : ℝ) ≤ 1/2 := by
    have hc : ContinuousAt (fun t : unitInterval => (t : ℝ)) c := continuous_subtypeVal.continuousAt
    exact (hc.eventually (gt_mem_nhds hd')).mono fun _ h => h.le
  have hs (s : Set unitInterval) (P : ℝ → Prop)
      (e : ∀ᶠ t in 𝓝[s] c, P (A.γ (φ t) T.j)) : ∀ᶠ t in 𝓝[s] c, P (γ t T.j) := by
    filter_upwards [e,hnear.filter_mono nhdsWithin_le_nhds] with t ht ht'
    rw [he t ht']
    exact ht
  intro h
  apply Winding.separates_of_crossing γ.continuous (γ.source.trans γ.target.symm)
    T.i T.j T.hij (T.hlo.trans T.hhi) (T.hp.trans T.hq.symm)
    (c := c) hd (show d < 1 by linarith) _ huniq _
    (connectedComponentIn_mono _ (compl_subset_compl.mpr hsub) h)
  · rw [he c hd'.le,hφc]
    exact ⟨T.hlo,T.hhi,T.hp.symm⟩
  · rcases T.crossing with ⟨e,e'⟩|⟨e,e'⟩
    · exact Or.inl ⟨hs _ (· < T.p T.j) (hleft.eventually e),hs _ (T.p T.j < ·) (hright.eventually e')⟩
    · exact Or.inr ⟨hs _ (T.p T.j < ·) (hleft.eventually e),hs _ (· < T.p T.j) (hright.eventually e')⟩

theorem Transverse.avoids_ends (T : Transverse A G) :
    T.p ∉ G ∪ A.trace ∧ T.q ∉ G ∪ A.trace := by
  constructor
  · rintro (hp|⟨t,ht,h⟩)
    · exact disjoint_left.mp T.avoid (left_mem_segment ℝ _ _) hp
    · have e := T.unique t ht (by rw [h]) (by rw [h]) (by rw [h]; exact (T.hlo.trans T.hhi).le)
      rw [e] at h
      exact T.hlo.ne (congrArg (fun x => x T.i) h.symm)
  · rintro (hq|⟨t,ht,h⟩)
    · exact disjoint_left.mp T.avoid (right_mem_segment ℝ _ _) hq
    · have e := T.unique t ht (by rw [h,T.hp,T.hq]) (by rw [h]; exact (T.hlo.trans T.hhi).le)
        (by rw [h])
      rw [e] at h
      exact T.hhi.ne (congrArg (fun x => x T.i) h)

theorem excursion_separation {a : ℝ} (D : Dissection a) : ExcursionSeparation D := by
  intro G A hG hwall _ hA hd hj
  obtain ⟨T⟩ := A.transverse hG hd
  have hx : A.γ T.c ∈ interior (rectangle a) := by
    have h := hA ⟨T.c,Ioo_subset_Icc_self T.hc,rfl⟩
    have hn := disjoint_left.mp hd (show A.γ T.c ∈ A.core from ⟨T.c,T.hc,rfl⟩)
    have hcut : A.γ T.c ∈ D.cuts := h.resolve_right (fun h => hn (hwall h))
    by_contra h'
    exact hn (hwall ⟨subset_closure (D.contained hcut),h'⟩)
  have hseg : segment ℝ T.p T.q ⊆ interior (rectangle a) \ G := by
    have hsub : segment ℝ T.p T.q ⊆ interior (rectangle a) ∪ (closure (rectangle a))ᶜ := by
      intro z hz
      by_contra he
      exact disjoint_left.mp T.avoid hz (hwall
        ⟨by by_contra hn; exact he (Or.inr hn), fun hn => he (Or.inl hn)⟩)
    have hc := (convex_segment T.p T.q).isPathConnected ⟨T.p,left_mem_segment ℝ _ _⟩
    have hi := IsPreconnected.subset_left_of_subset_union isOpen_interior
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left (interior_subset.trans subset_closure))
      hsub ⟨_, T.on_segment _ T.hp.symm T.hlo.le T.hhi.le,hx⟩ hc.isConnected.isPreconnected
    exact fun _ hz => ⟨hi hz,disjoint_left.mp T.avoid hz⟩
  have h₁ := hseg (left_mem_segment ℝ T.p T.q)
  have h₂ := hseg (right_mem_segment ℝ T.p T.q)
  refine ⟨T.p,T.q,⟨h₁.1,T.avoids_ends.1⟩,⟨h₂.1,T.avoids_ends.2⟩,?_,?_⟩
  · exact ((convex_segment T.p T.q).isConnected ⟨_,left_mem_segment ℝ _ _⟩).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ _ _) hseg (right_mem_segment ℝ _ _)
  · exact fun h => T.separates hj (connectedComponentIn_mono _ (sdiff_subset_compl _ _) h)

end
end Ritangle2020.Excursions
