module

public import Ritangle2020.ArcLength

@[expose] public section

/-! The integral of speed bounds the Hausdorff length from above by
factoring a path through the accumulated speed. For a simple cut arc
the opposite inequality is proved in ArcLength. -/
namespace Ritangle2020
open Set MeasureTheory Wide
open scoped ENNReal
noncomputable section

theorem speed_bound_chord {x y : ℝ → ℝ}
    (hx : AbsolutelyContinuousOnInterval x 0 1)
    (hy : AbsolutelyContinuousOnInterval y 0 1)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v) :
    dist (point (x v) (y v)) (point (x u) (y u)) ≤
      ∫ t in u..v, Real.sqrt (deriv x t ^ 2 + deriv y t ^ 2) := by
  let a := x v - x u
  let b := y v - y u
  let d := Real.sqrt (a^2+b^2)
  have he : dist (point (x v) (y v)) (point (x u) (y u)) = d := by
    rw [dist_eq_norm,EuclideanSpace.norm_eq,Fin.sum_univ_two]
    simp [d,a,b,Real.norm_eq_abs,sq_abs]
  rw [he]
  have hs : uIcc u v ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le huv, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hu.1 hv.2
  have hi := (arm_speed_integrable hy hx).mono_set hs
  rcases (Real.sqrt_nonneg (a^2+b^2)).eq_or_lt with hd|hd
  · rw [show d = 0 from hd.symm]
    exact intervalIntegral.integral_nonneg huv (fun _ _ => Real.sqrt_nonneg _)
  apply le_of_mul_le_mul_left _ hd
  have h := intervalIntegral.integral_mono_on huv
    ((((hx.mono hs).intervalIntegrable_deriv.const_mul a).add
      ((hy.mono hs).intervalIntegrable_deriv.const_mul b))) (hi.const_mul d)
    (fun t _ => by
      have h' := real_inner_le_norm (point a b) (point (deriv x t) (deriv y t))
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Fin.sum_univ_two] at h'
      simpa [d,PiLp.inner_apply,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,
        real_inner_comm,mul_comm (deriv x t) a,mul_comm (deriv y t) b] using h')
  rw [intervalIntegral.integral_add ((hx.mono hs).intervalIntegrable_deriv.const_mul a)
    ((hy.mono hs).intervalIntegrable_deriv.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, (hx.mono hs).integral_deriv_eq_sub,
    (hy.mono hs).integral_deriv_eq_sub] at h
  have hd' : d^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  rw [← sq,hd']
  simpa [a,b,d,sq] using h

theorem hausdorff_le_armLength {x y : ℝ → ℝ}
    (hx : AbsolutelyContinuousOnInterval x 0 1)
    (hy : AbsolutelyContinuousOnInterval y 0 1) :
    μH[1] ((fun t => point (x t) (y t)) '' Icc 0 1) ≤ ENNReal.ofReal (armLength y x) := by
  classical
  let f := fun t => point (x t) (y t)
  let s := fun u => ∫ t in (0:ℝ)..u, Real.sqrt (deriv x t ^ 2 + deriv y t ^ 2)
  let I := Icc (0:ℝ) 1
  have hi (u : ℝ) (hu : u ∈ I) :
      IntervalIntegrable (fun t => Real.sqrt (deriv x t ^ 2 + deriv y t ^ 2)) volume 0 u :=
    (arm_speed_integrable hy hx).mono_set (by
      rw [uIcc_of_le hu.1,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hu.2)
  have hd (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I) (huv : u ≤ v) :
      dist (f v) (f u) ≤ s v - s u := by
    have he := speed_bound_chord hx hy hu hv huv
    have h := intervalIntegral.integral_add_adjacent_intervals (hi u hu)
      ((arm_speed_integrable hy hx).mono_set (by
        rw [uIcc_of_le huv,uIcc_of_le zero_le_one]
        exact Icc_subset_Icc hu.1 hv.2))
    unfold s f
    linarith
  have hl (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I) : dist (f u) (f v) ≤ dist (s u) (s v) := by
    rw [Real.dist_eq]
    rcases le_total u v with huv|huv
    · rw [dist_comm,abs_sub_comm]
      exact (hd u v hu hv huv).trans (le_abs_self _)
    · exact (hd v u hv hu huv).trans (le_abs_self _)
  let g := fun r => if h : ∃ t ∈ I, s t = r then f h.choose else 0
  have hg : LipschitzOnWith 1 g (s '' I) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    have h₁ : ∃ t ∈ I, s t = s u := ⟨u,hu,rfl⟩
    have h₂ : ∃ t ∈ I, s t = s v := ⟨v,hv,rfl⟩
    simp only [g,dite_eq_left h₁,dite_eq_left h₂,NNReal.coe_one,one_mul]
    exact (hl _ _ h₁.choose_spec.1 h₂.choose_spec.1).trans
      (by rw [h₁.choose_spec.2,h₂.choose_spec.2])
  have hsub : f '' I ⊆ g '' (s '' I) := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨s u,⟨u,hu,rfl⟩,?_⟩
    have h₁ : ∃ t ∈ I, s t = s u := ⟨u,hu,rfl⟩
    rw [show g (s u) = f h₁.choose from dite_eq_left h₁]
    apply dist_le_zero.mp
    exact (hl _ _ h₁.choose_spec.1 hu).trans (by rw [h₁.choose_spec.2,dist_self])
  have hI : s '' I ⊆ Icc 0 (armLength y x) := by
    rintro _ ⟨u,hu,rfl⟩
    have hx' := hd 0 u (by simp [I]) hu hu.1
    have hy' := hd u 1 hu (by simp [I]) hu.2
    refine ⟨?_,sub_nonneg.mp (dist_nonneg.trans hy')⟩
    simpa [s] using (dist_nonneg.trans hx')
  apply (measure_mono hsub).trans
  apply (hg.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1)).trans
  rw [ENNReal.coe_one,ENNReal.one_rpow,one_mul,hausdorffMeasure_real]
  simpa [Real.volume_Icc] using (measure_mono hI (μ := volume))

theorem CutArc.length_eq {a : ℝ} {D : Dissection a} (γ : CutArc D) :
    armLength γ.y γ.x = (μH[1] γ.core).toReal := by
  apply le_antisymm γ.length_le
  have h := (measure_mono (image_mono Ioo_subset_Icc_self)).trans (hausdorff_le_armLength γ.hx γ.hy)
  have hp : 0 ≤ armLength γ.y γ.x :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal hp).le

end
end Ritangle2020
