import GlobalOptimality.InitialProfile

/-! # The two-radius comparison

For t = x/(1+x), the derivative of the density function has sign
opposite to that of G. The derivative of G is t times a decreasing
function. This proves monotonicity using G(0) = G(1/2) = 0.
-/

namespace GlobalOptimality.Florian
open Real Set
noncomputable section

def G (t : ℝ) : ℝ :=
  (1-2*t^2+2*t^3)*arcsin t - t*(1-2*t)*√(1-t^2) - π*t^2/2

def B (t : ℝ) : ℝ :=
  4*√(1-t^2) - (4-6*t)*arcsin t - π

private theorem root_pos {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    0 < 1-t^2 := by nlinarith [ht.1,ht.2]

theorem B_deriv {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    HasDerivAt B (6*arcsin t-(4-2*t)/√(1-t^2)) t := by
  have h := root_pos ht
  have ha := hasDerivAt_arcsin (show t ≠ -1 by linarith [ht.1]) (show t ≠ 1 by linarith [ht.2])
  have hr := ((hasDerivAt_id' t).pow 2).const_sub 1
  have hs := hr.sqrt h.ne'
  have hd := ((hs.const_mul 4).sub
    (((hasDerivAt_id' t).const_mul 6).const_sub 4 |>.mul ha)).sub_const π
  unfold B
  convert hd using 1
  · simp only [Pi.pow_apply]
    field_simp
    ring

theorem B_antitone : AntitoneOn B (Icc 0 (1/2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun t ht => (B_deriv ht).continuousAt.continuousWithinAt
  · exact fun t ht => (B_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    rw [(B_deriv ht').deriv]
    have hs := sqrt_pos.mpr (root_pos ht')
    have ha : arcsin t ≤ t/√(1-t^2) := by
      rw [arcsin_eq_arctan ⟨by linarith [ht'.1],by linarith [ht'.2]⟩]
      exact arctan_le_self (div_nonneg ht'.1 hs.le)
    rw [sub_nonpos,le_div_iff₀ hs]
    linarith [(le_div_iff₀ hs).mp ha,ht'.2]

theorem G_deriv {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) : HasDerivAt G (t*B t) t := by
  have h := root_pos ht
  have ha := hasDerivAt_arcsin (show t ≠ -1 by linarith [ht.1]) (show t ≠ 1 by linarith [ht.2])
  have hw := hasDerivAt_id' t
  have hs := ((hw.pow 2).const_sub 1).sqrt h.ne'
  have hd := (((((hw.pow 2).const_mul 2).const_sub 1).add ((hw.pow 3).const_mul 2)).mul ha).sub
    ((hw.mul ((hw.const_mul 2).const_sub 1)).mul hs)
  unfold G
  convert hd.sub (((hw.pow 2).const_mul π).div_const 2) using 1
  · unfold B
    simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply]
    field_simp
    ring_nf
    rw [Real.sq_sqrt h.le]
    ring

theorem G_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) : 0 ≤ G t := by
  have hc : ContinuousOn G (Icc 0 (1/2)) :=
    fun x hx => (G_deriv hx).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ G (Icc 0 (1/2)) :=
    fun x hx => (G_deriv hx).differentiableAt.differentiableWithinAt
  by_cases h : 0 ≤ B t
  · have hs : Icc 0 t ⊆ Icc 0 (1/2) := Icc_subset_Icc le_rfl ht.2
    have hm : MonotoneOn G (Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hc.mono hs)
        (hd.mono (interior_subset.trans hs))
      intro x hx
      have hx' := interior_subset hx
      rw [(G_deriv (hs hx')).deriv]
      exact mul_nonneg hx'.1 (h.trans (B_antitone (hs hx') ht hx'.2))
    simpa [G] using hm (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  · have hs : Icc t (1/2) ⊆ Icc 0 (1/2) := Icc_subset_Icc ht.1 le_rfl
    have hm : AntitoneOn G (Icc t (1/2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.mono hs)
        (hd.mono (interior_subset.trans hs))
      intro x hx
      have hx' := interior_subset hx
      rw [(G_deriv (hs hx')).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (hs hx').1
        ((B_antitone ht (hs hx') hx'.1).trans (le_of_not_ge h))
    have he := hm (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2) ht.2
    have hsin : arcsin (1/2) = π/6 := by
      rw [← sin_pi_div_six,arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
    rw [show G (1/2) = 0 by unfold G; rw [hsin]; ring] at he
    exact he

def density (t : ℝ) : ℝ :=
  ((1-2*t)*arcsin t + π*t^2/2)/(t*√(1-t^2))

theorem density_deriv {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (1/2)) :
    HasDerivAt density (-G t/(t^2*√(1-t^2)^3)) t := by
  have h := root_pos (show t ∈ Icc 0 (1/2) from ⟨ht.1.le,ht.2⟩)
  have hs := sqrt_pos.mpr h
  have hp := ht.1
  have ha := hasDerivAt_arcsin (show t ≠ -1 by linarith [ht.1]) (show t ≠ 1 by linarith [ht.2])
  have hw := hasDerivAt_id' t
  have hd := (((hw.const_mul 2).const_sub 1).mul ha).add (((hw.pow 2).const_mul π).div_const 2)
  have hn := hw.mul (((hw.pow 2).const_sub 1).sqrt h.ne')
  unfold density
  convert hd.fun_div hn (show t*√(1-t^2) ≠ 0 by positivity) using 1
  · unfold G
    simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply]
    field_simp
    ring_nf
    rw [Real.sq_sqrt h.le]
    ring

theorem density_antitone : AntitoneOn density (Ioc 0 (1/2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
  · exact fun _ ht => (density_deriv ht).continuousAt.continuousWithinAt
  · exact fun _ ht => (density_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    rw [(density_deriv ht').deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (G_nonneg ⟨ht'.1.le,ht'.2⟩))
      (by positivity)

theorem density_eq {x : ℝ} (hx : 0 < x) : density (x/(1+x)) = florian x := by
  have h : 1-(x/(1+x))^2 = (1+2*x)/(1+x)^2 := by field_simp; ring
  unfold density florian
  rw [h,sqrt_div (by positivity),sqrt_sq (by positivity : 0 ≤ 1+x)]
  field_simp
  ring

theorem antitone : AntitoneOn florian (Ioc 0 1) := by
  intro x hx y hy hxy
  have hm {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : t/(1+t) ∈ Ioc (0:ℝ) (1/2) := by
    have hp := ht.1
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith [ht.2])⟩
  rw [← density_eq hx.1,← density_eq hy.1]
  apply density_antitone (hm hx) (hm hy)
  rw [div_le_div_iff₀ (by linarith [hx.1]) (by linarith [hy.1])]
  linarith

theorem eighth (h : Initial.FlorianPacking) : FlorianEighth := by
  intro A C hr
  have hpack := h A C C.r C.R C.hs' C.hrR.le (by
    intro d e hd he hne
    have hr' (a : DiscAddress A) (ha : a.index ∈ C.middle ∪ C.large) :
        (if a.index ∈ C.middle then C.r else C.R) = a.size := by
      split
      · next h => exact (Finset.mem_filter.mp h).2.symm
      · next hn => exact (Finset.mem_filter.mp ((Finset.mem_union.mp ha).resolve_left hn)).2.symm
    rw [hr' d hd,hr' e he]
    exact DiscAddress.separation hne)
  have hq : 1/8 ≤ C.r/C.R := by rw [le_div_iff₀ C.hR]; linarith
  exact hpack.trans (antitone (by norm_num)
    ⟨by linarith,(div_le_one C.hR).mpr C.hrR.le⟩ hq)

end
end GlobalOptimality.Florian
