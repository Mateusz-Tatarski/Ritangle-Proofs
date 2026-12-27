module

public import Ritangle2020.Excursions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.MetricSpace
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! A coordinate segment crossing a Lipschitz arc exactly once. -/
namespace Ritangle2020.Excursions
open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section

structure Transverse (A : Arc) (G : Set Plane) where
  c : ℝ
  i : Fin 2
  j : Fin 2
  p : Plane
  q : Plane
  hc : c ∈ Ioo A.l A.r
  hij : i ≠ j
  hlo : p i < A.γ c i
  hhi : A.γ c i < q i
  hp : p j = A.γ c j
  hq : q j = A.γ c j
  crossing :
    ((∀ᶠ t in 𝓝[<] c, A.γ t j < p j) ∧ (∀ᶠ t in 𝓝[>] c, p j < A.γ t j)) ∨
    ((∀ᶠ t in 𝓝[<] c, p j < A.γ t j) ∧ (∀ᶠ t in 𝓝[>] c, A.γ t j < p j))
  unique : ∀ t ∈ Icc A.l A.r, A.γ t j = p j → p i ≤ A.γ t i → A.γ t i ≤ q i → t = c
  avoid : Disjoint (segment ℝ p q) G

/-- A nonconstant coordinate on a subinterval has nonzero derivative
at some interior parameter, by absolute continuity. -/
private theorem Arc.exists_deriv_ne (A : Arc) :
    ∃ c ∈ Ioo A.l A.r, ∃ j : Fin 2, deriv (fun t => A.γ t j) c ≠ 0 := by
  let m := (A.l + A.r) / 2
  have hl : A.l < m := by dsimp [m]; linarith [A.lt]
  have hr : m < A.r := by dsimp [m]; linarith [A.lt]
  have hne : A.γ m ≠ A.γ A.l := fun h =>
    hl.ne' (A.inj ⟨hl.le, hr⟩ ⟨le_rfl, A.lt⟩ h)
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, A.γ m j ≠ A.γ A.l j := by
    by_contra! he
    apply hne
    ext j
    exact he j
  let f := fun t => A.γ t j
  obtain ⟨K, hK⟩ := A.lip
  have hlip : LipschitzOnWith K f (uIcc A.l m) := by
    rw [uIcc_of_le hl.le]
    have hs : Icc A.l m ⊆ Icc A.l A.r := Icc_subset_Icc le_rfl hr.le
    exact LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (PiLp.dist_apply_le _ _ j).trans (hK.dist_le_mul x (hs hx) y (hs hy))
  obtain ⟨c, hc, hd⟩ : ∃ c ∈ Ioo A.l m, deriv f c ≠ 0 := by
    by_contra! he
    have hzero : (∫ t in A.l..m, deriv f t) = 0 := by
      rw [intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero he
    rw [hlip.absolutelyContinuousOnInterval.integral_deriv_eq_sub, sub_eq_zero] at hzero
    exact hj hzero
  exact ⟨c, ⟨hc.1, hc.2.trans hr⟩, j, hd⟩

private theorem crossing_at {f : ℝ → ℝ} {c : ℝ} (hd : deriv f c ≠ 0) :
    ((∀ᶠ t in 𝓝[<] c, f t < f c) ∧ (∀ᶠ t in 𝓝[>] c, f c < f t)) ∨
    ((∀ᶠ t in 𝓝[<] c, f c < f t) ∧ (∀ᶠ t in 𝓝[>] c, f t < f c)) := by
  have hs := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.tendsto_slope
  rcases hd.lt_or_gt with hn | hp
  · have h := eventually_nhdsWithin_iff.mp (hs.eventually (gt_mem_nhds hn))
    right
    constructor
    · apply eventually_nhdsWithin_iff.mpr
      filter_upwards [h] with t ht (hlt : t < c)
      have hneg : (f t - f c) / (t - c) < 0 := by simpa [slope_def_field] using ht hlt.ne
      exact sub_pos.mp ((div_neg_iff.mp hneg).resolve_right
        (fun h' => (sub_neg.mpr hlt).not_gt h'.2)).1
    · apply eventually_nhdsWithin_iff.mpr
      filter_upwards [h] with t ht (hgt : c < t)
      have hneg : (f t - f c) / (t - c) < 0 := by simpa [slope_def_field] using ht hgt.ne'
      exact sub_neg.mp ((div_neg_iff.mp hneg).resolve_left
        (fun h' => (sub_pos.mpr hgt).not_gt h'.2)).1
  · have h := eventually_nhdsWithin_iff.mp (hs.eventually (lt_mem_nhds hp))
    left
    constructor
    · apply eventually_nhdsWithin_iff.mpr
      filter_upwards [h] with t ht (hlt : t < c)
      have hpos : 0 < (f t - f c) / (t - c) := by simpa [slope_def_field] using ht hlt.ne
      exact sub_neg.mp ((div_pos_iff.mp hpos).resolve_left
        (fun h' => (sub_neg.mpr hlt).not_gt h'.2)).1
    · apply eventually_nhdsWithin_iff.mpr
      filter_upwards [h] with t ht (hgt : c < t)
      have hpos : 0 < (f t - f c) / (t - c) := by simpa [slope_def_field] using ht hgt.ne'
      exact sub_pos.mp ((div_pos_iff.mp hpos).resolve_right
        (fun h' => (sub_pos.mpr hgt).not_gt h'.2)).1

/-- Exclude the rest of the arc by compactness. This works also when
the two endpoint values agree. -/
private theorem Arc.crossing_ball (A : Arc) {G : Set Plane} (hG : IsClosed G)
    (hd : Disjoint A.core G) {c : ℝ} (hc : c ∈ Ioo A.l A.r) {j : Fin 2}
    (hj : deriv (fun t => A.γ t j) c ≠ 0) :
    ∃ δ > 0, Disjoint (ball (A.γ c) δ) G ∧
      ∀ t ∈ Icc A.l A.r, A.γ t ∈ ball (A.γ c) δ → A.γ t j = A.γ c j → t = c := by
  let f := fun t => A.γ t j
  have hs := (differentiableAt_of_deriv_ne_zero hj).hasDerivAt.tendsto_slope
  have hlocal : ∀ᶠ t in 𝓝 c, f t = f c → t = c := by
    filter_upwards [eventually_nhdsWithin_iff.mp (hs.eventually_ne hj)] with t ht he
    by_contra hne
    exact ht hne (by simp [slope_def_field, he, f])
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hlocal
  let T := Icc A.l A.r \ ball c ε
  have hT : IsCompact T := isCompact_Icc.diff isOpen_ball
  have hC := hT.image_of_continuousOn (A.cont.mono sdiff_subset)
  have hnot : A.γ c ∉ A.γ '' T := by
    rintro ⟨t, ht, he⟩
    rcases ht.1.2.eq_or_lt with hr | hr
    · exact A.last c hc (he.symm.trans (congrArg A.γ hr))
    · have htc := A.inj ⟨ht.1.1, hr⟩ ⟨hc.1.le, hc.2⟩ he
      exact ht.2 (htc.symm ▸ mem_ball_self hε)
  have hcG : A.γ c ∉ G := disjoint_left.mp hd ⟨c, hc, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hG.union hC.isClosed).isOpen_compl
    (A.γ c) (show A.γ c ∉ G ∪ A.γ '' T from fun h => h.elim hcG hnot)
  refine ⟨δ, hδ, disjoint_left.mpr (fun _ hx hxG => hball hx (Or.inl hxG)), ?_⟩
  intro t ht hγ he
  have hnear : t ∈ ball c ε := by
    by_contra hfar
    exact hball hγ (Or.inr ⟨t, ⟨ht, hfar⟩, rfl⟩)
  exact hb hnear he

private theorem dist_of_eq_coord {x y : Plane} {i j : Fin 2} (hij : i ≠ j)
    (hj : x j = y j) : dist x y = |x i - y i| := by
  have he : x - y = EuclideanSpace.single i (x i - y i) := by
    ext k
    have hk : k = i ∨ k = j := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    rcases hk with rfl | rfl
    · simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hj, hij.symm]
  rw [dist_eq_norm, he]
  simp [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

/-- A short coordinate segment through an interior point of the arc, disjoint
from the closed set and meeting the arc in one transverse crossing. -/
theorem Arc.transverse (A : Arc) {G : Set Plane} (hG : IsClosed G)
    (hd : Disjoint A.core G) : Nonempty (Transverse A G) := by
  obtain ⟨c, hc, j, hj⟩ := A.exists_deriv_ne
  obtain ⟨i, hij⟩ := exists_ne j
  obtain ⟨δ, hδ, havoid, hunique⟩ := A.crossing_ball hG hd hc hj
  let d : Plane := EuclideanSpace.single i (δ / 2)
  let p := A.γ c - d
  let q := A.γ c + d
  have hpi : p i = A.γ c i - δ / 2 := by simp [p, d, EuclideanSpace.single]
  have hqi : q i = A.γ c i + δ / 2 := by simp [q, d, EuclideanSpace.single]
  have hp : p j = A.γ c j := by simp [p, d, EuclideanSpace.single, hij.symm]
  have hq : q j = A.γ c j := by simp [q, d, EuclideanSpace.single, hij.symm]
  refine ⟨⟨c, i, j, p, q, hc, hij, by linarith, by linarith, hp, hq, ?_, ?_, ?_⟩⟩
  · rw [hp]
    exact crossing_at hj
  · intro t ht he hlo hhi
    rw [hp] at he
    apply hunique t ht _ he
    rw [mem_ball, dist_of_eq_coord hij he, abs_lt]
    constructor <;> linarith
  · apply havoid.mono_left ((convex_ball _ _).segment_subset _ _)
    · rw [mem_ball, dist_of_eq_coord hij hp, abs_lt]
      constructor <;> linarith
    · rw [mem_ball, dist_of_eq_coord hij hq, abs_lt]
      constructor <;> linarith

end
end Ritangle2020.Excursions
