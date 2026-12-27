module

public import Mathlib

@[expose] public section

namespace GlobalOptimality.MovingArc

open MeasureTheory Set Real

noncomputable section

/-- Half-width of a circular window, measured in radians. -/
def inWindow (a δ θ : ℝ) : Prop := arccos (cos (θ-a)) ≤ δ

def window (a δ : ℝ) : ℝ → ℝ :=
  {θ | inWindow a δ θ}.indicator (fun _ => 1)

theorem window_integrable (a δ : ℝ) {b c : ℝ} (h : b ≤ c) :
    IntervalIntegrable (window a δ) volume b c := by
  have hm : MeasurableSet {θ | inWindow a δ θ} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le h |>.mp
    (intervalIntegrable_const (c := (1 : ℝ)))).indicator hm

theorem window_integral (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hπ : δ < π) :
    (∫ θ in 0..2*π, window a δ θ) = 2*δ := by
  have hp : Function.Periodic (window a δ) (2*π) := by
    intro x
    simp [window, indicator, inWindow, show x+2*π-a = x-a+2*π by ring, cos_add_two_pi]
    rfl
  have he : {θ | inWindow a δ θ} ∩ Ioc (a-π) (a+π) = Icc (a-δ) (a+δ) := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_Icc, inWindow]
    constructor
    · rintro ⟨hx,hx₁,hx₂⟩
      rw [← cos_abs, arccos_cos (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith)),
        abs_le] at hx
      constructor <;> linarith
    · rintro ⟨hx₁,hx₂⟩
      refine ⟨?_, by linarith, by linarith⟩
      have h := abs_le.mpr (show -δ ≤ x-a ∧ x-a ≤ δ by constructor <;> linarith)
      rw [← cos_abs, arccos_cos (abs_nonneg _) (h.trans hπ.le)]
      exact h
  have hm : MeasurableSet {θ | inWindow a δ θ} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← zero_add (2*π), hp.intervalIntegral_add_eq 0 (a-π),
      show a-π+2*π = a+π by ring, intervalIntegral.integral_of_le (by linarith [pi_pos])]
  unfold window
  rw [MeasureTheory.integral_indicator hm, Measure.restrict_restrict hm, he, setIntegral_const,
      Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
  ring

/-- Angular cost of discarding every midpoint within δ of a neighbour.
The estimate allows overlap between the discarded intervals. -/
theorem angular_loss {ι : Type*} (s : Finset ι) (direction : ι → ℝ)
    {δ k : ℝ} (hδ : 0 ≤ δ) (hπ : δ < π) (hk : 0 ≤ k) (hs : s.card ≤ 6)
    (f g : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 (2*π))
    (hg : IntervalIntegrable g volume 0 (2*π))
    (hclip : ∀ θ, f θ ≤ k) (hnonneg : ∀ θ, 0 ≤ g θ)
    (hgood : ∀ θ ∈ Icc 0 (2*π), (∀ i ∈ s, ¬inWindow (direction i) δ θ) → f θ ≤ g θ) :
    (∫ θ in 0..2*π, f θ) - 12*k*δ ≤ ∫ θ in 0..2*π, g θ := by
  let loss := fun i θ => k * window (direction i) δ θ
  have h0 : 0 ≤ 2*π := by positivity
  have hl (i : ι) : IntervalIntegrable (loss i) volume 0 (2*π) :=
    (window_integrable _ _ h0).const_mul k
  have hls : IntervalIntegrable (fun θ => ∑ i ∈ s, loss i θ) volume 0 (2*π) := by
    rw [show (fun θ => ∑ i ∈ s, loss i θ) = ∑ i ∈ s, loss i by ext θ; exact (Finset.sum_apply _ _ _).symm]
    exact IntervalIntegrable.sum s (fun i _ => hl i)
  have hp (θ : ℝ) (i : ι) : 0 ≤ loss i θ := by
    unfold loss window
    apply mul_nonneg hk
    simp only [indicator]
    split <;> norm_num
  have h : (∫ θ in 0..2*π, f θ) ≤ ∫ θ in 0..2*π, (g θ + ∑ i ∈ s, loss i θ) := by
    apply intervalIntegral.integral_mono_on h0 hf (hg.add hls)
    intro θ hθ
    by_cases he : ∀ i ∈ s, ¬inWindow (direction i) δ θ
    · exact (hgood θ hθ he).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hp θ i))
    · push Not at he
      obtain ⟨i,hi,hw⟩ := he
      have hli : loss i θ = k := by simp [loss, window, indicator, hw]
      exact (hclip θ).trans (le_add_of_nonneg_of_le (hnonneg θ)
        (hli ▸ Finset.single_le_sum (f := fun j => loss j θ) (fun j _ => hp θ j) hi))
  rw [intervalIntegral.integral_add hg hls, intervalIntegral.integral_finsetSum (fun i _ => hl i)] at h
  have hle : (∑ i ∈ s, ∫ θ in 0..2*π, loss i θ) ≤ 12*k*δ := by
    simp only [loss, intervalIntegral.integral_const_mul, window_integral _ hδ hπ,
      Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ 6 * (k * (2*δ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
      _ = _ := by ring
  linarith

def slopeAngle (i : ℕ) : ℝ := arctan (i/256 : ℝ)

/-- Lower endpoint of the integral of the arctangent derivative over
a single slope bin of width 1/256. -/
theorem slopeAngle_step (i : ℕ) :
    256 / (256^2 + (i+1 : ℝ)^2) ≤ slopeAngle (i+1) - slopeAngle i := by
  let a := (i : ℝ)/256
  let b := ((i : ℝ)+1)/256
  have hab : a ≤ b := by unfold a b; linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := ha.trans hab
  have hc : Continuous (fun x : ℝ => 1/(1+x^2)) :=
    continuous_const.div (by fun_prop) (by intro x; positivity)
  have hm := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => 1/(1+b^2)) hab
    intervalIntegrable_const (hc.intervalIntegrable a b) (fun x hx =>
      one_div_le_one_div_of_le (by positivity)
        (add_le_add_right (pow_le_pow_left₀ (ha.trans hx.1) hx.2 2) 1))
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_arctan x) (hc.intervalIntegrable a b)] at hm
  unfold slopeAngle
  push_cast
  convert hm using 1
  unfold a b
  field_simp
  ring

def octant (j : ℕ) (α : ℝ) : ℝ :=
  if j % 2 = 0 then j*(π/4) + α else (j+1 : ℝ)*(π/4) - α

theorem octant_integral (f : ℝ → ℝ) (j : ℕ) :
    (∫ α in 0..π/4, f (octant j α)) =
      ∫ θ in (j:ℝ)*(π/4)..(j+1:ℝ)*(π/4), f θ := by
  unfold octant
  split
  · simp_rw [add_comm ((j:ℝ)*(π/4))]
    rw [intervalIntegral.integral_comp_add_right, zero_add, show
      π/4 + j*(π/4) = (j+1 : ℝ)*(π/4) by ring]
  · rw [intervalIntegral.integral_comp_sub_left, sub_zero, show
      (j+1 : ℝ)*(π/4) - π/4 = j*(π/4) by ring]

/-- The moving arc may be reflected and rotated into the first octant.
The minimum for each slope bin applies on all eight copies. -/
theorem slope_integral (f : ℝ → ℝ) (m : ℕ → ℕ)
    (hf : IntervalIntegrable f volume 0 (2*π))
    (h : ∀ j < 8, ∀ i < 256, ∀ α ∈ Icc (slopeAngle i) (slopeAngle (i+1)),
      (m i : ℝ) ≤ f (octant j α)) :
    8 * (∑ i ∈ Finset.range 256, (m i:ℝ)*256/(256^2+(i+1:ℝ)^2)) ≤
      ∫ θ in 0..2*π, f θ := by
  have hs : Monotone slopeAngle := fun i j hij =>
    arctan_mono (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by norm_num))
  have ha : slopeAngle 0 = 0 := by simp [slopeAngle]
  have hb : slopeAngle 256 = π/4 := by norm_num [slopeAngle, arctan_one]
  have hi (j : ℕ) (hj : j < 8) (i : ℕ) (hi : i < 256) :
      IntervalIntegrable (fun α => f (octant j α)) volume (slopeAngle i) (slopeAngle (i+1)) := by
    have hsub : uIcc (slopeAngle i) (slopeAngle (i+1)) ⊆ Icc 0 (π/4) := by
      rw [uIcc_of_le (hs (Nat.le_succ _)), ← ha, ← hb]
      exact Icc_subset_Icc (hs (Nat.zero_le _)) (hs hi)
    have h0 : 0 ≤ 2*π := by positivity
    have h1 : 0 ≤ (j:ℝ)*(π/4) := by positivity
    have h2 : (j+1:ℝ)*(π/4) ≤ 2*π := by
      have : (j:ℝ) ≤ 7 := by exact_mod_cast (show j ≤ 7 by omega)
      nlinarith [pi_pos]
    have h3 : (j:ℝ)*(π/4) ≤ (j+1:ℝ)*(π/4) := by linarith [pi_pos]
    have hf' := hf.mono_set (show uIcc (j*(π/4)) ((j+1:ℝ)*(π/4)) ⊆ uIcc 0 (2*π) by
      rw [uIcc_of_le h0, uIcc_of_le h3]
      exact Icc_subset_Icc h1 h2)
    rw [← uIcc_of_le (show 0 ≤ π/4 by positivity)] at hsub
    apply IntervalIntegrable.mono_set _ hsub
    unfold octant
    split
    · simp_rw [add_comm ((j:ℝ)*(π/4))]
      simpa [show (j+1:ℝ)*(π/4) - j*(π/4) = π/4 by ring] using
        hf'.comp_add_right (j*(π/4))
    · rw [IntervalIntegrable.symm_iff]
      simpa [show (j+1:ℝ)*(π/4) - j*(π/4) = π/4 by ring] using
        hf'.comp_sub_left ((j+1)*(π/4))
  have hsum (j : ℕ) (hj : j < 8) :
      (∑ i ∈ Finset.range 256, (m i:ℝ)*256/(256^2+(i+1:ℝ)^2)) ≤
        ∫ θ in (j:ℝ)*(π/4)..(j+1:ℝ)*(π/4), f θ := by
    rw [← octant_integral, ← ha, ← hb, ← intervalIntegral.sum_integral_adjacent_intervals (hi j hj)]
    apply Finset.sum_le_sum
    intro i hi'
    have hi'' := Finset.mem_range.mp hi'
    apply le_trans _ (intervalIntegral.integral_mono_on (hs (Nat.le_succ _))
        intervalIntegrable_const (hi j hj i hi'') (h j hj i hi''))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (slopeAngle _ - _), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (slopeAngle_step i) (Nat.cast_nonneg _)
  have hseg (j : ℕ) (hj : j < 8) :
      IntervalIntegrable f volume (j*(π/4)) ((j+1:ℕ)*(π/4)) := by
    apply hf.mono_set
    have : (j:ℝ) ≤ 7 := by exact_mod_cast (show j ≤ 7 by omega)
    push_cast
    rw [uIcc_of_le (show 0 ≤ 2*π by positivity), uIcc_of_le (by linarith [pi_pos])]
    exact Icc_subset_Icc (by positivity) (by nlinarith [pi_pos])
  have ho := intervalIntegral.sum_integral_adjacent_intervals (a := fun j => j*(π/4)) hseg
  have hh := Finset.sum_le_sum (s := Finset.range 8) (fun j hj => hsum j (Finset.mem_range.mp hj))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] at hh
  push_cast at ho
  rw [zero_mul, show (8:ℝ)*(π/4) = 2*π by ring] at ho
  exact hh.trans_eq ho

end
end GlobalOptimality.MovingArc
