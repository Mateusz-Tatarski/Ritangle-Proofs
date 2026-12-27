import GlobalOptimality.InitialFlorian

/-! # Packing after an additive increase of the radii

An allowed increase at the left endpoint stays valid throughout
the interval. This keeps the large-radius term quadratic.
-/

namespace GlobalOptimality.Initial
open Real Finset
noncomputable section

def shift (a c t : ℚ) : Bool :=
  decide (h₀ < t ∧ t ≤ c ∧ (a+t)^2 ≤ (a+c)^2-(c+h₀)^2)

theorem shift_bound {a c t : ℚ} {z : ℝ} (ha : (a:ℝ) ≤ z) (hs : shift a c t = true) :
    z+h₀ < z+(t:ℝ) ∧ z+(t:ℝ) ≤ grownRadius z c h₀ := by
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true hs
  have h₂' : (t:ℝ) ≤ c := by exact_mod_cast h₂
  have h₃' : ((a:ℝ)+t)^2 ≤ ((a:ℝ)+c)^2-((c:ℝ)+h₀)^2 := by exact_mod_cast h₃
  refine ⟨add_lt_add_right (by exact_mod_cast h₁) z,Real.le_sqrt_of_sq_le ?_⟩
  linarith only [h₃',mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h₂')]

variable {A : Arrangement} (C : Classes A)

private theorem bigger {d e : DiscAddress A} (hne : d ≠ e) {a b c t w : ℚ}
    (ha : (a:ℝ) ≤ d.size) (hb : (b:ℝ) ≤ e.size) (hc : (c:ℝ) ≤ C.s)
    (ht : forbiddenTriple h₀ a b c = true)
    (hg : shift a c t = true) (hg' : shift b c w = true) :
    (d.size+t)+(e.size+w) ≤ dist d.position e.position := by
  obtain ⟨hh,_,_,hc',_⟩ := forbiddenTriple_sound ht
  have hp := hh.trans hc'
  obtain ⟨h₁,h₂⟩ := shift_bound ha hg
  obtain ⟨h₃,h₄⟩ := shift_bound hb hg'
  have hsep := A.enlarged_separation_of_forbidden_third hne fun f hfd hfe => by
    simpa only [h₀,Rat.cast_div,Rat.cast_ofNat] using
      A.no_triple_of_forbidden hne hfe.symm hfd ht ha hb (hc.trans (C.radius_min f))
  apply (add_le_add h₂ h₄).trans
  have h := h₁.trans_le h₂
  have h' := h₃.trans_le h₄
  simp only [h₀,Rat.cast_div,Rat.cast_ofNat] at h h' ⊢
  exact A.grown_separation hp (fun f => hc.trans (C.radius_min f)) hsep h h'

theorem shifted_packing {a b c t w : ℚ} {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (ha : (a:ℝ) ≤ C.r) (hb : (b:ℝ) ≤ C.R) (hc : (c:ℝ) ≤ C.s)
    (ht : forbiddenTriple h₀ a b c = true) (ht' : forbiddenTriple h₀ b b c = true)
    (hg : shift a c t = true) (hg' : shift b c w = true)
    (hm : u ≤ C.r+t) (hL : v ≤ C.R+w) (h₁ : u ≤ C.r ∨ forbiddenTriple h₀ a a c = true) :
    π*u^2*C.J + π*v^2*C.K ≤ florian (u/v) := by
  apply Florian.verified A C u v hu huv
  intro d e hd he hne
  have mid (f : DiscAddress A) (hf : f.index ∈ C.middle) : f.size = C.r :=
    (mem_filter.mp hf).2
  have big (f : DiscAddress A) (hf : f.index ∈ C.middle ∪ C.large)
      (hf' : f.index ∉ C.middle) : f.size = C.R := (mem_filter.mp ((mem_union.mp hf).resolve_left hf')).2
  by_cases hd' : d.index ∈ C.middle
  · rw [ite_eq_left hd']
    by_cases he' : e.index ∈ C.middle
    · rw [ite_eq_left he']
      rcases h₁ with h | h
      · exact (add_le_add (h.trans_eq (mid d hd').symm) (h.trans_eq (mid e he').symm)).trans
          (DiscAddress.separation hne)
      · have H := bigger C hne (ha.trans_eq (mid d hd').symm)
          (ha.trans_eq (mid e he').symm) hc h hg hg
        rw [mid d hd',mid e he'] at H
        exact (add_le_add hm hm).trans H
    · rw [ite_eq_right he']
      have H := bigger C hne (ha.trans_eq (mid d hd').symm)
        (hb.trans_eq (big e he he').symm) hc ht hg hg'
      rw [mid d hd',big e he he'] at H
      exact (add_le_add hm hL).trans H
  · rw [ite_eq_right hd']
    by_cases he' : e.index ∈ C.middle
    · rw [ite_eq_left he',dist_comm,add_comm]
      have H := bigger C hne.symm (ha.trans_eq (mid e he').symm)
        (hb.trans_eq (big d hd hd').symm) hc ht hg hg'
      rw [mid e he',big d hd hd'] at H
      exact (add_le_add hm hL).trans H
    · rw [ite_eq_right he']
      have H := bigger C hne (hb.trans_eq (big d hd hd').symm)
        (hb.trans_eq (big e he he').symm) hc ht' hg' hg'
      rw [big d hd hd',big e he he'] at H
      exact (add_le_add hL hL).trans H

theorem plain_packing {u : ℝ} (hu : 0 < u) (hur : u ≤ C.r) :
    π*u^2*C.J + π*C.R^2*C.K ≤ florian (u/C.R) := by
  apply Florian.verified A C u C.R hu (hur.trans C.hrR.le)
  intro d e hd he hne
  have hsize (f : DiscAddress A) (hf : f.index ∈ C.middle ∪ C.large) :
      (if f.index ∈ C.middle then u else C.R) ≤ f.size := by
    split_ifs with hm
    · exact hur.trans_eq (mem_filter.mp hm).2.symm
    · exact le_of_eq (mem_filter.mp ((mem_union.mp hf).resolve_left hm)).2.symm
  exact (add_le_add (hsize d hd) (hsize e he)).trans (DiscAddress.separation hne)

theorem forced_zero {a b : ℚ} (ha : (a:ℝ) ≤ C.R) (hb : (b:ℝ) ≤ C.s)
    (ht : forbiddenTriple h₀ a b b = true) : C.K = 0 := by
  have hempty : C.large = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    let d : DiscAddress A := ⟨i,0,0⟩
    have he : d.size = C.R := (mem_filter.mp hi).2
    exact (A.radius_lt_of_forbidden_pair d ht (fun f => hb.trans (C.radius_min f))).not_ge
      (ha.trans_eq he.symm)
  change C.large.card/A.cellArea = 0
  simp [hempty]

end
end GlobalOptimality.Initial
