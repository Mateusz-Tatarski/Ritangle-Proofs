import GlobalOptimality.CellLine
import GlobalOptimality.CellSurvey
import GlobalOptimality.RasterGrants

/-! # Radius intervals and validated grants -/
namespace GlobalOptimality.Cells
open MeshWords Real Finset
noncomputable section
set_option maxHeartbeats 1200000

theorem mesh_valid {r : Raster} {n : ℕ} (h : meshOK r n = true) : r.Valid := by
  simp only [meshOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2.1,h.1.2.2⟩

theorem mesh_capacity {r : Raster} {n : ℕ} (h : meshOK r n = true)
    {a : Lattice} (S : Finset Lattice) (hs : ∀ z ∈ S, r.has a z) : S.card ≤ n := by
  have hr := mesh_valid h
  have hp : (0:ℤ) < r.m := by exact_mod_cast hr.pos
  have part (x : ℤ) : ∃ i : ℕ, i < r.m ∧ x = i+r.m*(x/r.m) := by
    have h₁ := Int.emod_nonneg x hp.ne'
    have h₂ := Int.emod_lt_of_pos x hp
    exact ⟨(x%r.m).toNat,by omega,by rw [Int.toNat_of_nonneg h₁,Int.emod_def];ring⟩
  obtain ⟨i,hi,ei⟩ := part a.1
  obtain ⟨j,hj,ej⟩ := part a.2
  let t := (a.1/(r.m:ℤ),a.2/(r.m:ℤ))
  have he : ((i:ℤ)+r.m*t.1,(j:ℤ)+r.m*t.2) = a := Prod.ext ei.symm ej.symm
  rw [← card_image_of_injective S (show Function.Injective (fun p => p-t) from
    fun _ _ he => sub_left_inj.mp he)]
  apply le_trans (Raster.count hr hi hj _ ?_)
  · have ht := Raster.cap hr (Nat.zero_le i) (by omega : i ≤ r.m-1) (Nat.zero_le j)
      (by omega : j ≤ r.m-1) (Bool.and_eq_true_iff.mp h).2
    rwa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at ht
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  rw [← Raster.has_shift r _ _ t,he,sub_add_cancel]
  exact hs p hp

namespace Line
variable {w : Line} {r : ℝ}

/-- The mesh margin accounts for the whole diagonal of a cell. -/
private theorem diagonal {q l m : ℕ} (hr : 0 < r) (hl : l ≤ 4096*r^2)
    (h₁ : 40960000*(q+2) ≤ 10404*m*m*l)
    (h₂ : 8*q*40960000*40960000 ≤ (10404*m*m*l-40960000*(q+2))^2) :
    √q + √2 ≤ 1.02*m*r := by
  have ha : 40960000*((q:ℝ)+2) ≤ 10404*m*m*l := by exact_mod_cast h₁
  have hb : 8*(q:ℝ)*40960000*40960000 ≤
      (10404*(m:ℝ)*m*l-40960000*(q+2))^2 := by
    have h := Nat.cast_le (α := ℝ) |>.mpr h₂
    push_cast [Nat.cast_sub h₁] at h
    exact h
  have hc : 2*40960000*√q*√2 ≤ 10404*m*m*l-40960000*(q+2) := by
    apply le_of_sq_le_sq _ (sub_nonneg.mpr ha)
    rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (by norm_num)]
    linarith only [hb]
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (by norm_num)]
  linarith only [hc,mul_le_mul_of_nonneg_left hl (sq_nonneg (m:ℝ))]

def Guide (j : Job) : Prop :=
  ∀ {t n l D a b c}, ∀ s : Survey j t n, Peak.TriangleData t l D a b c →
    0 < l → (j.L:ℝ) ≤ j.factor*l^2 → 0 < j.factor → 0.931*(j.L:ℝ) ≤ j.factor*D →
      invoice j n s.direction (a/π) (b/π) (c/π) ≤ j.p*D+j.g*(t.sharedCount:ℝ)

structure Good (w : Line) (r : ℝ) : Prop where
  mesh : w.j.mesh.Fits r
  price : 0 < w.j.p
  factor : 0 < w.j.factor
  pos : 0 < w.j.L
  identity : w.j.L = w.lo*w.j.mesh.m*w.j.mesh.m
  scale : (w.j.L:ℝ) ≤ w.j.factor*(2*r)^2
  size : r ≤ 15
  gauge : Gauge w.j.mesh.m w.j.L w.R r
  cap : meshOK w.j.mesh w.j.N = true
  guide : Guide w.j
  tariff : w.j.T.rates.valid = true
  first : 60*w.j.mesh.m ≤ w.start
  last : w.start ≤ 66*w.j.mesh.m
  limit : w.j.mesh.m ≤ 512

theorem good (ht : w.sites = true) (hr : 0 < r) (hw : w.applies (r^2)) : w.Good r := by
  simp only [sites,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨h₁,_,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩,hv⟩,hf⟩,hc⟩ := ht
  have hm := mesh_valid hc
  have hm' := hm.pos
  have hL : (w.j.L:ℝ) ≤ 4096*(w.j.mesh.m:ℝ)^2*r^2 := by
    rw [h₈]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hw.1 (sq_nonneg (w.j.mesh.m:ℝ))]
  refine ⟨⟨hm,hr,?_,diagonal hr hw.1 h₁₀ h₁₁⟩,h₁₂,?_,?_,h₈,?_,?_,
    ⟨hm',h₄,?_,hL⟩,hc,fun s G a b c d => s.far G a b c d hf,hv,h₅,h₆,h₃⟩
  · have hu : (w.hi:ℝ)*w.j.mesh.m*w.j.mesh.m ≤ 4096*(w.j.mesh.q+1:ℝ) :=
      by exact_mod_cast h₉
    have hp : 0 < (w.j.mesh.m:ℝ) := by exact_mod_cast hm'
    linarith only [hu,mul_lt_mul_of_pos_right hw.2 (sq_pos_of_pos hp)]
  · unfold Job.factor;positivity
  · rw [h₈]; positivity
  · unfold Job.factor
    push_cast
    linarith only [hL]
  · have hu : (w.hi:ℝ) ≤ 4096*225 := by exact_mod_cast h₂
    nlinarith only [hu,hw.2]
  have hb : 4096*(w.R:ℝ)*w.R ≤ 100000000*w.lo := by exact_mod_cast h₇
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hb,hw.1]

end Line
end
end GlobalOptimality.Cells
