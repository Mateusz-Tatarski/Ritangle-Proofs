import GlobalOptimality.ChordAssembly

/-! # Cutting at an exact lattice jump

At a critical norm split the half-open interval for z, intersect
with the four-index box, and apply the lens tests again. A witness
can then use a site whose squared excess approaches zero from above.
-/

namespace GlobalOptimality.FourIndices.Arc
noncomputable section

def Slice (N : ℕ) (k : Quad) (b S l u : ℚ) : Prop :=
  ∀ {R s r : ℝ} {I : Indices R s}, 345 ≤ R → R ≤ 460 →
    0.78 ≤ s → 3.535 ≤ r → r ≤ 11.5 →
    HasIndices I N k → (b:ℝ) ≤ s → s ≤ (S:ℝ) →
    (l:ℝ) ≤ I.z → I.z < (u:ℝ) → DirectionCheck R r s I

variable {N : ℕ} {k : Quad} {b S l u : ℚ}

theorem bySlices (h : Slice N k b S 0 1) : Bound N k b S := by
  intro R s r I hR hR' hs ha hA hk hb hS
  apply h hR hR' hs ha hA hk hb hS
  · rw [Rat.cast_zero]
    linarith [I.bottom.thick,I.top.thick,I.z_bounds.1]
  rw [Rat.cast_one]
  linarith [I.top.thin,I.bottom.thin,I.z_bounds.2]

theorem cutSlice (m : ℚ) (hl : Slice N k b S l m) (hr : Slice N k b S m u) :
    Slice N k b S l u := by
  intro R s r I hR hR' hs ha hA hk hb hS h₁ h₂
  rcases lt_or_ge I.z (m:ℝ) with hm|hm
  · exact hl hR hR' hs ha hA hk hb hS h₁ hm
  exact hr hR hR' hs ha hA hk hb hS hm h₂

def sliceFrame (N : ℕ) (k : Quad) (S Y l u : ℚ) : Frame :=
  let f := narrow N k S Y 3
  let g := { f with zl := max l f.zl, zh := min u f.zh }
  tighten k S Y (tighten k S Y g)

theorem slice_closed {R s : ℝ} {I : Indices R s} {Y : ℚ}
    (hk : HasIndices I N k) (hr : 345 ≤ R) (hr' : R ≤ 460) (hs : 0.78 ≤ s)
    (hu : s ≤ (S:ℝ)) (ht : yTest S Y = true) (h₁ : (l:ℝ) ≤ I.z) (h₂ : I.z < (u:ℝ)) :
    Closed (sliceFrame N k S Y l u) I := by
  have hf := narrow_sound hk hr hr' hs hu ht 3
  apply tighten_sound hk hr hr' hs hu ht
  apply tighten_sound hk hr hr' hs hu ht
  refine ⟨hf.n_eq,hf.radius,hf.x,hf.y,?_,?_⟩
  · simp only [Rat.cast_max]
    exact max_le h₁ hf.z.1
  simp only [Rat.cast_min]
  exact le_min h₂.le hf.z.2

def capZ (g : Frame) (u : ℚ) : Frame := { g with zh := min u g.zh }

theorem sliceEmpty (Y : ℚ)
    (hc : (yTest S Y && (sliceFrame N k S Y l u).empty) = true) : Slice N k b S l u := by
  intro R s r I hr hr' hs _ _ h _ hu h₁ h₂
  obtain ⟨ht,hf⟩ := Bool.and_eq_true_iff.mp hc
  exact ((slice_closed h hr hr' hs hu ht h₁ h₂).contradiction hf).elim

theorem sliceLocal (Y : ℚ) (w : ℕ)
    (hc : (yTest S Y && (sliceFrame N k S Y l u).within (Encoding.frame w)) = true)
    (hl : Local (capZ (Encoding.frame w) u) b S 3.535 11.5) : Slice N k b S l u := by
  intro R s r I hr hr' hs ha hA h hb hu h₁ h₂
  obtain ⟨ht,hf⟩ := Bool.and_eq_true_iff.mp hc
  have he := (slice_closed h hr hr' hs hu ht h₁ h₂).fits hf
  refine hl hs hA ⟨he.n_eq,he.radius,he.x,he.y,he.z.1,?_⟩ hb hu ?_ ?_
  · simp only [capZ,Rat.cast_min]
    exact lt_min h₂ he.z.2
  · norm_num at ha ⊢; exact ha
  norm_num at hA ⊢; exact hA

end
end GlobalOptimality.FourIndices.Arc
