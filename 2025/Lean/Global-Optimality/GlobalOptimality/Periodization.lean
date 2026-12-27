import GlobalOptimality.DiscIntegral
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! # Periodization over the integer grid

For a continuous compactly supported function on the plane, only a
finite set of translates can meet a fixed bounded region. The Fourier
series is taken on the two-dimensional unit torus.
-/

namespace GlobalOptimality.DiscFourier
open Set MeasureTheory UnitAddTorus

noncomputable section

abbrev Torus := UnitAddTorus (Fin 2)
abbrev Freq := Fin 2 → ℤ
abbrev Site := ℤ × ℤ

def proj (x : ℂ) : Torus := ![(x.re : AddCircle (1:ℝ)), (x.im : AddCircle (1:ℝ))]
def freq (n : Freq) := grid (n 0) (n 1)
def shift (p : Site) := grid p.1 p.2

theorem proj_quotient : Topology.IsQuotientMap proj := by
  let f : (Fin 2 → ℝ) → Torus := fun x i => (x i : AddCircle (1:ℝ))
  have h₀ : Topology.IsQuotientMap (fun x : ℝ => (x : AddCircle (1:ℝ))) :=
    QuotientAddGroup.isQuotientMap_mk _
  have h₁ : IsOpenMap f := IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => h₀.surjective)
  have h₂ : Continuous f := continuous_pi (fun i => h₀.continuous.comp (continuous_apply i))
  have h₃ : Function.Surjective f := by
    intro x
    choose z hz using fun i => h₀.surjective (x i)
    exact ⟨z, funext hz⟩
  let e := Complex.equivRealProdCLM.toHomeomorph.trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.toHomeomorph
  have he : f ∘ e = proj := by
    funext x i
    fin_cases i <;> rfl
  rw [← he]
  exact (h₁.isQuotientMap h₂ h₃).comp e.isQuotientMap

theorem proj_eq {x y : ℂ} (h : proj x = proj y) : ∃ p : Site, x = y + shift p := by
  have h₀ : ((x.re-y.re : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub, show (x.re : AddCircle (1:ℝ)) = y.re from congrFun h 0, sub_self]
  have h₁ : ((x.im-y.im : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub, show (x.im : AddCircle (1:ℝ)) = y.im from congrFun h 1, sub_self]
  obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff _).mp h₀
  obtain ⟨b, hb⟩ := (AddCircle.coe_eq_zero_iff _).mp h₁
  refine ⟨(a,b), Complex.ext ?_ ?_⟩
  · simp [shift, grid, point, zsmul_eq_mul] at ha ⊢
    linarith
  · simp [shift, grid, point, zsmul_eq_mul] at hb ⊢
    linarith

theorem wave_eq (n : Freq) (z : ℂ) : mFourier (-n) (proj z) = wave (freq n) z := by
  simp only [mFourier, ContinuousMap.coe_mk, proj, Fin.prod_univ_two, Pi.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, AddCircle.fourier_coe_apply, Int.cast_neg,
    wave, freq, grid, point, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_intCast, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one,
    div_one]
  congr 1
  ring

theorem shift_add (p q : Site) : shift (p+q) = shift p + shift q := by
  apply Complex.ext <;> simp [shift, grid, point]

def periodize (f : ℂ → ℂ) (x : ℂ) := ∑' p : Site, f (x + shift p)

theorem periodize_add (f : ℂ → ℂ) (x : ℂ) (p : Site) :
    periodize f (x + shift p) = periodize f x := by
  unfold periodize
  rw [← (Equiv.addLeft p).tsum_eq (fun q => f (x + shift q))]
  simp [shift_add, add_assoc]

theorem periodize_sum {f : ℂ → ℂ} {B : ℝ} (hf : ∀ x, B < ‖x‖ → f x = 0)
    {x : ℂ} {N : ℕ} (hx : B + ‖x‖ ≤ N) :
    periodize f x = ∑ p ∈ Finset.Icc (-(N:ℤ)) N ×ˢ Finset.Icc (-(N:ℤ)) N, f (x+shift p) := by
  apply tsum_eq_sum
  intro p hp
  apply hf
  by_contra! hu
  have hs : ‖shift p‖ ≤ N := by
    have h := norm_sub_le (x+shift p) x
    rw [show x+shift p-x=shift p by abel] at h
    linarith
  apply hp
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have h₁ := (Complex.abs_re_le_norm (shift p)).trans hs
  have h₂ := (Complex.abs_im_le_norm (shift p)).trans hs
  simp only [shift, grid, point, abs_le] at h₁ h₂
  exact_mod_cast And.intro h₁ h₂

theorem periodize_continuous {f : ℂ → ℂ} (hc : Continuous f) {B : ℝ}
    (hf : ∀ x, B < ‖x‖ → f x = 0) : Continuous (periodize f) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨N,hN⟩ := exists_nat_gt (B+‖x‖+1)
  have h : ∀ᶠ z in nhds x, B+‖z‖ ≤ N :=
    ((continuous_const (y := B) |>.add continuous_norm).continuousAt (x := x)).eventually
      (ge_mem_nhds (show B+‖x‖ < (N:ℝ) by linarith))
  refine ContinuousAt.congr ?_ (h.mono fun z hz => (periodize_sum hf hz).symm)
  exact (continuous_finsetSum _ (fun p _ => hc.comp (continuous_id.add continuous_const))).continuousAt

theorem periodize_lift {f : ℂ → ℂ} (hc : Continuous f) {B : ℝ}
    (hf : ∀ x, B < ‖x‖ → f x = 0) :
    ∃ F : C(Torus, ℂ), ∀ x, F (proj x) = periodize f x := by
  let g : Torus → ℂ := fun y => periodize f (proj_quotient.surjective.hasRightInverse.choose y)
  have hg : ∀ x, g (proj x) = periodize f x := by
    intro x
    obtain ⟨p,hp⟩ := proj_eq (proj_quotient.surjective.hasRightInverse.choose_spec (proj x))
    unfold g
    rw [hp, periodize_add]
  have hcg : Continuous g := proj_quotient.continuous_iff.mpr
    ((show g ∘ proj = periodize f from funext hg).symm ▸ periodize_continuous hc hf)
  exact ⟨⟨g,hcg⟩,hg⟩

end
end GlobalOptimality.DiscFourier
