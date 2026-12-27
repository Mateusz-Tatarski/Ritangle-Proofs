import GlobalOptimality.PriceGrid
import GlobalOptimality.Pricing

/-! # Selection of a certified rectangle for the actual radii -/
namespace GlobalOptimality.Prices
open Cells Mixed Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {A : Arrangement} {C : Candidate A} {b : Band} {q : Terms} {v : Column}

structure Setup (C : Candidate A) (b : Band) : Prop where
  k : 4 ≤ b.k
  bottom : 707 ≤ b.S
  top : b.S ≤ 1700
  s : (b.S:ℝ)/1000 ≤ C.classes.s
  cap : SiteCap C.classes.s b.k
  four : b.k = 4 → C.classes.s < 1
  ratio : 8*C.classes.r ≤ C.classes.R
  upper : C.classes.R < b.upper
  bound : C.classes.R < 900

theorem Setup.lower (h : Setup C b) : 707/1000 ≤ C.classes.s :=
  le_trans (div_le_div_of_nonneg_right (by exact_mod_cast h.bottom) (by norm_num)) h.s

structure Window (C : Candidate A) (b : Band) (q : Terms) (v : Column) : Prop where
  setup : Setup C b
  positive : 0 < q.p
  W : 3.464102 ≤ q.W
  lo : (q.low:ℝ) ≤ C.classes.r^2
  hi : C.classes.r^2 < q.high
  left : v.L ≤ C.classes.R
  right : C.classes.R < v.U
  gamma : v.gammaOK = true
  clear : v.clear b = true
  geometry : v.geometry q = true
  prices : v.endpoints b q = true
  fee : v.d.certified = true

theorem select {l h : ℕ} (hc : Complete b l h) (s : Setup C b)
    (hl : l ≤ 262144*C.classes.r^2) (hh : 262144*C.classes.r^2 < h) :
    ∃ (q : Terms) (v : Column) (e : Basis), Window C b q v ∧ e.evidence b ∧
      e.check b q = true ∧ e.suitable v = true := by
  obtain ⟨rows,hc,hr⟩ := hc
  obtain ⟨x,hx,hx₁,hx₂⟩ := spans_sound hl hh hc
  obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hx
  obtain ⟨he,hc'⟩ := hr r hr'
  simp only [Row.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc'
  obtain ⟨⟨⟨⟨hp,hW⟩,hcheck⟩,hspan⟩,hall⟩ := hc'
  obtain ⟨z,hz,hz₁,hz₂⟩ := spans_sound (by exact_mod_cast C.radius_lower) s.upper hspan
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hs,hv'⟩ := hall v hv
  simp only [Column.check,Bool.and_eq_true] at hv'
  obtain ⟨⟨⟨⟨hg,hd⟩,hgeo⟩,hend⟩,hf⟩ := hv'
  refine ⟨r.q,v,r.source,⟨s,hp,hW,?_,?_,hz₁,hz₂,hg,hd,hgeo,hend,hf⟩,he,hcheck,hs⟩
  · simpa [Terms.low,div_le_iff₀ (by norm_num : (0:ℝ)<262144),mul_comm] using hx₁
  simpa [Terms.high,lt_div_iff₀ (by norm_num : (0:ℝ)<262144),mul_comm] using hx₂

namespace Window
variable (w : Window C b q v)
include w

theorem mu_pos : 0 < (q.mu:ℝ) := by
  have := w.positive
  simp only [Terms.mu,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
  positivity

theorem W_bound : 3.464102 ≤ (q.W:ℝ) := (Rat.cast_le (K := ℝ)).mpr w.W

theorem clearance :
    0 ≤ (v.g:ℝ) ∧ ∀ a d : DiscAddress A, a.size = C.classes.R →
      d.size = C.classes.R → a ≠ d → 2*(C.classes.R+v.g) ≤ dist a.position d.position := by
  have h := w.clear
  simp only [Column.clear,decide_eq_true_eq] at h
  obtain ⟨hg,hg',hp⟩ := h
  have hg₀ : 0 ≤ (v.g:ℝ) := by exact_mod_cast hg
  have he : (v.g:ℝ) ≤ b.S/1000 := by simpa using (Rat.cast_le (K := ℝ)).mpr hg'
  have h₀ : (v.L+(v.g:ℝ))^2+((b.S:ℝ)/1000+0.708)^2 ≤ (v.L+(b.S:ℝ)/1000)^2 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hp
  refine ⟨hg₀,?_⟩
  intro a d ha hd hne
  have hs : 0.707 ≤ (b.S:ℝ)/1000 := by
    linarith only [show (707:ℝ) ≤ b.S by exact_mod_cast w.setup.bottom]
  have hs' : (b.S:ℝ)/1000 ≤ 1.7 := by
    linarith only [show (b.S:ℝ) ≤ 1700 by exact_mod_cast w.setup.top]
  have hgap := A.strip_gap C.radius_lower hs hs'
    (fun i => w.setup.s.trans (C.classes.radius_min ⟨i,0,0⟩)) ha hd hne
  change (C.classes.R+(b.S:ℝ)/1000)^2 ≤ _ at hgap
  have h₁ := mul_nonneg (sub_nonneg.mpr w.left) (sub_nonneg.mpr he)
  apply le_of_sq_le_sq _ dist_nonneg
  linarith only [h₀,h₁,hgap]

end Window
end
end GlobalOptimality.Prices
