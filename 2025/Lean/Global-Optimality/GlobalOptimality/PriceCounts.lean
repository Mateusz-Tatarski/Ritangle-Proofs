import GlobalOptimality.PriceRate
import GlobalOptimality.GapBound
import GlobalOptimality.CollarRatio
import GlobalOptimality.RatioCertificates

/-! # The site caps used in the two density estimates -/
namespace GlobalOptimality.Prices
open Cells Mixed Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {A : Arrangement} {C : Candidate A} {b : Band} {q : Terms} {v : Column}

private theorem final_gamma {R : ℝ} {t : FinalDensity.Band}
    (ht : t ∈ FinalDensity.bands) (hR : t.Contains R)
    (h : 200 ≤ R ∧ 0.372 ≤ (v.γ:ℝ) ∨ 300 ≤ R ∧ 0.285 ≤ (v.γ:ℝ) ∨
      330 ≤ R ∧ 0.272 ≤ (v.γ:ℝ) ∨ 340 ≤ R ∧ 0.253 ≤ (v.γ:ℝ)) :
    (t.gamma:ℝ)/1000 ≤ v.γ := by
  simp only [FinalDensity.bands,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl <;>
    norm_num [FinalDensity.Band.Contains,FinalDensity.band200,FinalDensity.band300,
      FinalDensity.band330,FinalDensity.band340] at hR ⊢ <;>
    rcases h with h|h|h|h <;> linarith

namespace Window
variable (w : Window C b q v)
include w

theorem large (disc : BoundedCounts) :
    SiteCap C.classes.R (π*C.classes.R^2+v.γ*C.classes.R) := by
  have h := w.gamma
  simp only [Column.gammaOK,decide_eq_true_eq] at h
  have hπ := mul_le_mul_of_nonneg_right pi_gt_d6.le (sq_nonneg C.classes.R)
  rcases h with h | ⟨hu,h⟩
  · exact (disc.small C.radius_lower w.setup.bound).mono le_rfl
      (add_le_add hπ (mul_le_mul_of_nonneg_right ((Rat.cast_le (K := ℝ)).mpr h) C.classes.hR.le))
  have hh : 200 ≤ C.classes.R ∧ 0.372 ≤ (v.γ:ℝ) ∨ 300 ≤ C.classes.R ∧ 0.285 ≤ (v.γ:ℝ) ∨
      330 ≤ C.classes.R ∧ 0.272 ≤ (v.γ:ℝ) ∨ 340 ≤ C.classes.R ∧ 0.253 ≤ (v.γ:ℝ) := by
    rcases h with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
    · exact .inl ⟨le_trans (by exact_mod_cast ha) w.left,(Rat.cast_le (K := ℝ)).mpr hb⟩
    · exact .inr (.inl ⟨le_trans (by exact_mod_cast ha) w.left,(Rat.cast_le (K := ℝ)).mpr hb⟩)
    · exact .inr (.inr (.inl ⟨le_trans (by exact_mod_cast ha) w.left,(Rat.cast_le (K := ℝ)).mpr hb⟩))
    exact .inr (.inr (.inr ⟨le_trans (by exact_mod_cast ha) w.left,(Rat.cast_le (K := ℝ)).mpr hb⟩))
  have h₁ : 200 ≤ C.classes.R := by rcases hh with h|h|h|h <;> linarith
  have h₂ : C.classes.R < 345 := w.right.trans_le (by exact_mod_cast hu)
  obtain ⟨t,ht,hR,_⟩ := FinalDensity.bands_cover h₁ h₂
  exact (disc.final h₁ h₂ ht hR).mono le_rfl
    (add_le_add hπ (mul_le_mul_of_nonneg_right (final_gamma ht hR hh) C.classes.hR.le))

theorem direct {r : MeshWords.Raster} {n : ℕ} (h : Basis.check b q (.disc r n) = true) :
    SiteCap C.classes.r (b.k+(q.mu:ℝ)*3.464101*C.classes.r^2) := by
  simp only [Basis.check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hp := w.mu_pos
  have hm : 0 < (r.m:ℝ) := by exact_mod_cast (mesh_valid h.2).pos
  have ht : ((r.m:ℝ)*C.classes.r)^2 < r.q+1 := by
    have h₁ : (q.hi:ℝ)*r.m*r.m ≤ 262144*((r.q:ℝ)+1) := by exact_mod_cast h.1.1
    have h₂ := w.hi
    simp [Terms.high,lt_div_iff₀ (by norm_num : (0:ℝ)<262144)] at h₂
    linarith only [h₁,mul_lt_mul_of_pos_right h₂ (sq_pos_of_pos hm)]
  apply (site_bound h.2 ht).mono le_rfl
  have h₃ := (Rat.cast_le (K := ℝ)).mpr h.1.2
  push_cast at h₃
  exact h₃.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left w.lo (by positivity)))

theorem tail (disc : BoundedCounts) {t : ℕ} (h : Basis.check b q (.ratio t) = true) :
    SiteCap C.classes.r (b.k+(q.mu:ℝ)*3.464101*C.classes.r^2) := by
  simp only [Basis.check,decide_eq_true_eq] at h
  obtain ⟨hk,hl,h₁,h₂⟩ := h
  have ha : (9.375:ℝ)^2 ≤ q.low := by simpa using (Rat.cast_le (K := ℝ)).mpr hl
  have hb : 3.179 ≤ (t:ℝ)/100000 := by simpa using (Rat.cast_le (K := ℝ)).mpr h₁
  have hc : (t:ℝ)/100000 ≤ q.mu*(3.464101:ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr h₂
  have hr := le_of_sq_le_sq (ha.trans w.lo) C.classes.hs'.le
  have hcap : SiteCap C.classes.r (b.k+(t:ℝ)/100000*C.classes.r^2) := by
    by_cases h' : C.classes.r < 20
    · exact ratio_mesh_cap MeshCount.ratioMesh hk hr h'
    have hu := le_of_not_gt h'
    have h₀ : 4 ≤ (b.k:ℝ) := by exact_mod_cast w.setup.k
    by_cases hh : C.classes.r < 75
    · apply (SiteCap.packing_20 hu hh).mono le_rfl
      have hdiff : 0.0025 ≤ (t:ℝ)/100000-0.91562*(2*√3) := by
        linarith only [hb,Collar.sqrt_bounds.2]
      linarith only [h₀,mul_le_mul_of_nonneg_right hdiff (sq_nonneg C.classes.r),
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20) hu 2]
    have h₁ := le_of_not_gt hh
    apply (disc.small h₁ (C.classes.hrR.trans w.setup.bound)).mono le_rfl
    linarith only [h₀,mul_le_mul_of_nonneg_right hb (sq_nonneg C.classes.r),
      mul_le_mul_of_nonneg_right h₁ C.classes.hs'.le,C.classes.hs']
  exact hcap.mono le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg _)))

end Window
end
end GlobalOptimality.Prices
