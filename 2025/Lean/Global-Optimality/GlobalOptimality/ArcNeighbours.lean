module

public import GlobalOptimality.ArcGeometry

@[expose] public section

namespace GlobalOptimality.MovingArc

open Real Set

noncomputable section

/-- Disjoint large discs meeting the expanded central disc cannot have
directions separated by 2π/7 or less. -/
theorem neighbour_separation {R c d θ : ℝ} (hR : 75 ≤ R)
    (hc : 2*R ≤ c) (hc' : c ≤ 2*R+2*0.97)
    (hd : 2*R ≤ d) (hd' : d ≤ 2*R+2*0.97)
    (hsep : (2*R)^2 ≤ polarSq c d θ) : 2*π/7 < |θ| := by
  by_contra! h
  have h0 : 0 < R := by linarith
  have h1 : c*d ≤ (2*R+2*0.97)^2 := by
    nlinarith [mul_le_mul hc' hd' (show 0 ≤ d by linarith) (show 0 ≤ 2*R+2*0.97 by linarith)]
  have h2 : (c-d)^2 ≤ (2*0.97)^2 := by
    rw [← sq_abs, sq_le_sq₀ (abs_nonneg _) (by norm_num)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h3 : 2*(1-cos θ) ≤ 0.9^2 := by
    have h4 : |θ| ≤ 0.9 := by linarith [pi_lt_d6]
    have hs := sin_sq_le_sq (x := θ/2)
    rw [sin_sq_eq_half_sub, show 2*(θ/2) = θ by ring] at hs
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) h4 2, sq_abs θ]
  unfold polarSq at hsep
  have h4 : c*d ≤ (2.03*R)^2 := by
    apply h1.trans
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ c*d by
    exact mul_nonneg (by linarith) (by linarith)), sq_nonneg (R-75)]

/-- Seven directions in one revolution would have a short consecutive
gap, counting the wrap-around gap. -/
theorem at_most_six_directions (s : Finset ℝ)
    (hr : ∀ x ∈ s, 0 ≤ x ∧ x < 2*π)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*π/7 < |x-y| ∧ 2*π/7 < |x-y+2*π|) :
    s.card ≤ 6 := by
  by_contra! h
  obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq (show 7 ≤ s.card by omega)
  let f := t.orderEmbOfFin htc
  have hm (i : Fin 7) : f i ∈ s := ht (t.orderEmbOfFin_mem htc i)
  have hd (i j : Fin 7) (hij : i < j) : 2*π/7 < f j - f i := by
    have hl := f.strictMono hij
    have h1 := (hsep _ (hm j) _ (hm i) (ne_of_gt hl)).1
    rw [abs_of_pos (sub_pos.mpr hl)] at h1
    exact h1
  have h1 := (hsep _ (hm 0) _ (hm 6) (ne_of_lt (f.strictMono (by decide : (0:Fin 7) < 6)))).2
  rw [abs_of_pos (by linarith [(hr _ (hm 0)).1, (hr _ (hm 6)).2])] at h1
  linarith [hd 0 1 (by decide), hd 1 2 (by decide), hd 2 3 (by decide),
    hd 3 4 (by decide), hd 4 5 (by decide), hd 5 6 (by decide)]

theorem at_most_six {ι : Type*} (s : Finset ι) (direction distCentre : ι → ℝ)
    {R : ℝ} (hR : 75 ≤ R)
    (hr : ∀ i ∈ s, 0 ≤ direction i ∧ direction i < 2*π)
    (hd : ∀ i ∈ s, 2*R ≤ distCentre i ∧ distCentre i ≤ 2*R+2*0.97)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (2*R)^2 ≤ polarSq (distCentre i) (distCentre j) (direction i-direction j)) :
    s.card ≤ 6 := by
  have h (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hne : i ≠ j) :
      2*π/7 < |direction i-direction j| ∧ 2*π/7 < |direction i-direction j+2*π| := by
    have h0 := hsep i hi j hj hne
    have h1 := neighbour_separation hR (hd i hi).1 (hd i hi).2 (hd j hj).1 (hd j hj).2 h0
    refine ⟨h1, neighbour_separation hR (hd i hi).1 (hd i hi).2 (hd j hj).1 (hd j hj).2 ?_⟩
    unfold polarSq
    rw [cos_add_two_pi]
    exact h0
  have hinj : InjOn direction ↑s := by
    intro i hi j hj he
    by_contra hn
    have h0 := (h i hi j hj hn).1
    rw [he, sub_self, abs_zero] at h0
    linarith [pi_pos]
  rw [← Finset.card_image_iff.mpr hinj]
  apply at_most_six_directions
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hr i hi
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact h i hi j hj (fun he => hxy (congrArg direction he))

/-- A point in two expanded discs lies in the narrow angular window
about the line of centres. -/
theorem Band.overlap_angle (b : Band) {R l d θ : ℝ}
    (hR : (b.A:ℝ) ≤ R) (hl : 2*R ≤ l)
    (hd : 0 < d) (hd' : d ≤ R+0.97)
    (hcover : polarSq l d θ ≤ (R+0.97)^2) :
    arccos (cos θ) ≤ b.eta := by
  have hA := b.lower_radius
  have hR0 : 0 < R := by linarith
  have hl0 : 0 < l := by linarith
  have hp : 0 < R+0.97 := by linarith
  have h3 : 2*l*d*(R/(R+0.97)) ≤ l^2+d^2-(R+0.97)^2 := by
    have h4 : 0 ≤ (R+0.97-d)*(l^2-(R+0.97)^2-d*(R+0.97)) := by
      apply mul_nonneg (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hd' hp.le,
        pow_le_pow_left₀ (show 0 ≤ 2*R by linarith) hl 2]
    have h5 := mul_nonneg (show 0 ≤ l-2*R by linarith) (show 0 ≤ l*d by positivity)
    rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith
  have h4 : R/(R+0.97) ≤ cos θ := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*l*d by positivity)
    unfold polarSq at hcover
    linarith
  have h5 : (b.A:ℝ)/(b.A+0.97) ≤ R/(R+0.97) := by
    rw [div_le_div_iff₀ (by linarith) hp]
    linarith
  have h6 := arccos_le_arccos ((b.eta_bound.trans_le (h5.trans h4)).le)
  have he : b.eta ≤ π := by
    have h0 := div_pos b.ell_pos (show 0 < (b.A:ℝ) by linarith)
    linarith [b.delta_upper]
  rw [arccos_cos b.eta_pos.le he] at h6
  exact h6


theorem angle_triangle (x y : ℝ) :
    arccos (cos (x+y)) ≤ arccos (cos x) + arccos (cos y) := by
  have hx := arccos_nonneg (cos x)
  have hy := arccos_nonneg (cos y)
  by_cases h : arccos (cos x) + arccos (cos y) ≤ π
  · have he (a : ℝ) : sin (arccos (cos a)) = |sin a| := by
      rw [sin_arccos, ← sin_sq, Real.sqrt_sq_eq_abs]
    have hc : cos (arccos (cos x) + arccos (cos y)) ≤ cos (x+y) := by
      rw [cos_add, cos_add, cos_arccos (neg_one_le_cos _) (cos_le_one _),
        cos_arccos (neg_one_le_cos _) (cos_le_one _), he, he, ← abs_mul]
      exact sub_le_sub_left (le_abs_self _) _
    exact (arccos_le_arccos hc).trans_eq (arccos_cos (by linarith) h)
  · exact (arccos_le_pi _).trans (le_of_not_ge h)

/-- Once the midpoint is retained, the tested site can belong to
only one expanded disc. -/
theorem Band.unique_site (b : Band) {R l d α θ β : ℝ}
    (hR : (b.A:ℝ) ≤ R) (hl : 2*R ≤ l)
    (hd : 0 < d) (hd' : d ≤ R+0.97)
    (hsite : inWindow α (b.ell/R) θ)
    (hgood : ¬ inWindow β (b.eta + b.ell/(b.A:ℝ)) θ) :
    (R+0.97)^2 < polarSq l d (α-β) := by
  by_contra! h
  have ha := b.overlap_angle hR hl hd hd' h
  have htri := angle_triangle (θ-α) (α-β)
  rw [show θ-α+(α-β) = θ-β by ring] at htri
  apply hgood
  apply htri.trans
  have h0 := div_le_div_of_nonneg_left b.ell_pos.le (show 0 < (b.A:ℝ) by
    linarith [b.lower_radius]) hR
  exact (add_le_add (hsite.trans h0) ha).trans_eq (add_comm _ _)

end
end GlobalOptimality.MovingArc
