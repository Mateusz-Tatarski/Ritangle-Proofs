import GlobalOptimality.Periodization

/-! # Fourier coefficients of the periodization -/

namespace GlobalOptimality.DiscFourier
open Set MeasureTheory UnitAddTorus

noncomputable section

def cell : Set ℂ := {z | z.re ∈ Ioc 0 1 ∧ z.im ∈ Ioc 0 1}

theorem cell_measurable : MeasurableSet cell :=
  (measurableSet_Ioc.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ioc.preimage Complex.continuous_im.measurable)

theorem cell_bound {z : ℂ} (hz : z ∈ cell) : ‖z‖ ≤ 2 := by
  have h := planeDot_norm_sq z
  unfold planeDot at h
  have h₁ := hz.1
  have h₂ := hz.2
  nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]

def shifts : Site →+ ℂ := ⟨⟨shift, by apply Complex.ext <;> simp [shift, grid, point]⟩, shift_add⟩

@[implicit_reducible] def action : AddAction Site ℂ := AddAction.compHom ℂ shifts

theorem cell_fundamental :
    letI := action
    IsAddFundamentalDomain Site cell volume := by
  let : AddAction Site ℂ := action
  refine IsAddFundamentalDomain.mk' cell_measurable.nullMeasurableSet ?_
  intro x
  have hcoord (g : Site) : g +ᵥ x ∈ cell ↔
      (g.1:ℝ)+x.re ∈ Ioc 0 1 ∧ (g.2:ℝ)+x.im ∈ Ioc 0 1 := by
    change shift g + x ∈ cell ↔ _
    simp [cell, shift, grid, point]
  let m := ⌈x.re⌉
  let n := ⌈x.im⌉
  have hm : x.re ≤ (m:ℝ) := Int.le_ceil _
  have hm' : (m:ℝ)-1 < x.re := by linarith [Int.ceil_lt_add_one x.re]
  have hn : x.im ≤ (n:ℝ) := Int.le_ceil _
  have hn' : (n:ℝ)-1 < x.im := by linarith [Int.ceil_lt_add_one x.im]
  refine ⟨(1-m, 1-n), (hcoord _).mpr ?_, ?_⟩
  · simp only [mem_Ioc, Int.cast_sub, Int.cast_one]
    exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩
  · intro g hg
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := (hcoord g).mp hg
    have ha : (0:ℝ) < (g.1:ℝ)+m ∧ (g.1:ℝ)+m < 2 := by constructor <;> linarith
    have hb : (0:ℝ) < (g.2:ℝ)+n ∧ (g.2:ℝ)+n < 2 := by constructor <;> linarith
    have ha' : (0:ℤ) < g.1+m ∧ g.1+m < 2 := by exact_mod_cast ha
    have hb' : (0:ℤ) < g.2+n ∧ g.2+n < 2 := by exact_mod_cast hb
    exact Prod.ext (by change g.1 = 1-m; omega) (by change g.2 = 1-n; omega)

def plane : (Fin 2 → ℝ) ≃ᵐ ℂ :=
  MeasurableEquiv.finTwoArrow.trans Complex.measurableEquivRealProd.symm

theorem plane_preserving : MeasurePreserving plane volume volume :=
  Complex.volume_preserving_equiv_real_prod.symm.comp (volume_preserving_finTwoArrow ℝ)

theorem cell_integral (F : Torus → ℂ) (n : Freq) :
    mFourierCoeff F n = ∫ z in cell, wave (freq n) z * F (proj z) := by
  rw [mFourierCoeff_eq_integral F n (fun _ => 0)]
  have h := plane_preserving.setIntegral_preimage_emb plane.measurableEmbedding
    (fun z => wave (freq n) z * F (proj z)) cell
  rw [← h]
  have he : plane ⁻¹' cell = {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc 0 (0+1)} := by
    ext x
    simp [cell, Fin.forall_fin_two, plane, MeasurableEquiv.finTwoArrow]
  rw [he]
  apply setIntegral_congr_fun (by exact he ▸ cell_measurable.preimage plane.measurable)
  intro x _
  dsimp only
  rw [← wave_eq, smul_eq_mul]
  have hp : proj (plane x) = fun i => (x i : AddCircle (1:ℝ)) := by
    funext i
    fin_cases i <;> rfl
  rw [hp]

theorem wave_shift (n : Freq) (z : ℂ) (p : Site) :
    wave (freq n) (z+shift p) = wave (freq n) z := by
  have hp : proj (z+shift p) = proj z := by
    funext i
    fin_cases i <;> simp [proj, shift, grid, point]
  rw [← wave_eq, hp, wave_eq]

theorem periodize_integral {f : ℂ → ℂ} (hi : Integrable f)
    {B : ℝ} (hf : ∀ x, B < ‖x‖ → f x = 0) :
    (∫ z in cell, periodize f z) = ∫ z, f z := by
  let : AddAction Site ℂ := action
  let : MeasurableConstVAdd Site ℂ := ⟨fun p => by
    change Measurable (fun x : ℂ => shift p+x)
    fun_prop⟩
  let : VAddInvariantMeasure Site ℂ volume := ⟨fun p _ hs => by
    change volume ((fun x : ℂ => shift p+x) ⁻¹' _) = _
    exact (measurePreserving_add_left volume (shift p)).measure_preimage hs.nullMeasurableSet⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (B+2)
  let s := Finset.Icc (-(N:ℤ)) N ×ˢ Finset.Icc (-(N:ℤ)) N
  have hN' : ∀ z ∈ cell, B+‖z‖ ≤ N := fun z hz =>
    (add_le_add_right (cell_bound hz) B).trans hN.le
  have he : ∀ z ∈ cell, periodize f z = ∑ p ∈ s, f (z+shift p) :=
    fun z hz => periodize_sum hf (hN' z hz)
  have hI (p : Site) : IntegrableOn (fun z => f (z+shift p)) cell volume :=
    ((measurePreserving_add_right volume (shift p)).integrable_comp
      hi.aestronglyMeasurable |>.mpr hi).integrableOn
  rw [setIntegral_congr_fun cell_measurable he, integral_finsetSum s (fun p _ => hI p)]
  have hfund := cell_fundamental.integral_eq_tsum'' f hi
  rw [hfund]
  symm
  calc
    _ = ∑' p, ∫ z in cell, f (z+shift p) := by
      apply tsum_congr
      intro p
      change (∫ z in cell, f (shift p+z)) = _
      simp only [add_comm (shift p)]
    _ = _ := by
      apply tsum_eq_sum
      intro p hp
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro z hz
      apply hf
      by_contra! hu
      have h := norm_sub_le (z+shift p) z
      rw [show z+shift p-z=shift p by abel] at h
      have hs : ‖shift p‖ ≤ N := by linarith [hN' z hz]
      apply hp
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have h₁ := (Complex.abs_re_le_norm (shift p)).trans hs
      have h₂ := (Complex.abs_im_le_norm (shift p)).trans hs
      simp only [shift, grid, point, abs_le] at h₁ h₂
      exact_mod_cast And.intro h₁ h₂

theorem periodize_coefficient {f : ℂ → ℂ} (hc : Continuous f) (hi : Integrable f)
    {B : ℝ} (hf : ∀ x, B < ‖x‖ → f x = 0)
    {F : Torus → ℂ} (hF : ∀ z, F (proj z) = periodize f z) (n : Freq) :
    mFourierCoeff F n = ∫ z, wave (freq n) z * f z := by
  let g := fun z => wave (freq n) z * f z
  have hg : Continuous g := (wave_continuous _).mul hc
  have hgi : Integrable g := hi.norm.mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by simp [g, norm_wave])
  have hgb : ∀ z, B < ‖z‖ → g z = 0 := fun z hz => by simp [g, hf z hz]
  rw [cell_integral, ← periodize_integral hgi hgb]
  apply setIntegral_congr_fun cell_measurable
  intro z _
  dsimp only
  rw [hF, periodize, periodize, ← tsum_mul_left]
  exact tsum_congr fun p => by simp only [g, wave_shift]

end
end GlobalOptimality.DiscFourier
