import GlobalOptimality.LocalFiniteness
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.AffineSpace.Basis

/-! # Trapped discs

Section 13 of the global optimality paper. An affine basis represents the
three noncollinear middle centres. The trapping argument applies to a
closed disc meeting the open triangle, even for obtuse triangles.
-/

namespace GlobalOptimality

open Finset

noncomputable section

/-- A triangle with the two strict shortness inequalities of (13.2). -/
structure ShortFace where
  vertices : AffineBasis (Fin 3) ℝ ℂ
  r : ℝ
  s : ℝ
  r_pos : 0 < r
  s_pos : 0 < s
  circumcentre : ℂ
  circumradius : ℝ
  on_circle : ∀ i, dist circumcentre (vertices i) = circumradius
  short_side : ∀ i j, i ≠ j → dist (vertices i) (vertices j) ^ 2 < 4 * r ^ 2 + 8 * r * s
  short_radius : circumradius < 2 * r

namespace ShortFace

/-- Strict barycentric inequalities describe the open triangle. -/
def interior (F : ShortFace) : Set ℂ := {x | ∀ i, 0 < F.vertices.coord i x}

private theorem dist_sq (x y : ℂ) :
    dist x y ^ 2 = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, sq]

/-- A point on a side gives a weighted average of squared distances
to the two endpoints. This avoids a case split on the projection. -/
private theorem side_identity (a b c : ℂ) (u v : ℝ) (h : u + v = 1) :
    u * dist c a ^ 2 + v * dist c b ^ 2 =
      dist c (u • a + v • b) ^ 2 + u * v * dist a b ^ 2 := by
  rw [show v = 1 - u by linarith]
  simp only [dist_sq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- No point of a closed side can be covered by a fourth disc. -/
theorem avoids_side (F : ShortFace) {c : ℂ} {t u v : ℝ} (ht : F.s ≤ t)
    (sep : ∀ i, F.r + t ≤ dist c (F.vertices i))
    {i j : Fin 3} (hij : i ≠ j) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v = 1) :
    t < dist c (u • F.vertices i + v • F.vertices j) := by
  have hr := F.r_pos
  have ht₀ := F.s_pos.trans_le ht
  have hi := pow_le_pow_left₀ (by positivity : 0 ≤ F.r + t) (sep i) 2
  have hj := pow_le_pow_left₀ (by positivity : 0 ≤ F.r + t) (sep j) 2
  have havg := add_le_add (mul_le_mul_of_nonneg_left hi hu) (mul_le_mul_of_nonneg_left hj hv)
  rw [← add_mul, h, one_mul, side_identity _ _ _ _ _ h] at havg
  have hside := F.short_side i j hij
  have huv : u * v ≤ 1 / 4 := by nlinarith [sq_nonneg (u - v)]
  have hterm := mul_le_mul_of_nonneg_right huv (sq_nonneg (dist (F.vertices i) (F.vertices j)))
  by_contra! hdist
  have hd := pow_le_pow_left₀ dist_nonneg hdist 2
  nlinarith [mul_le_mul_of_nonneg_left ht hr.le]

private theorem avoid_zero_coord (F : ShortFace) {c z : ℂ} {t : ℝ} (ht : F.s ≤ t)
    (sep : ∀ i, F.r + t ≤ dist c (F.vertices i))
    (hz : ∀ i, 0 ≤ F.vertices.coord i z) (hzero : ∃ i, F.vertices.coord i z = 0) :
    t < dist c z := by
  have hs := F.vertices.sum_coord_apply_eq_one z
  have hl := F.vertices.linear_combination_coord_eq_self z
  rw [Fin.sum_univ_three] at hs hl
  obtain ⟨i, hi⟩ := hzero
  fin_cases i <;> norm_num at hi
  · simp only [hi, zero_smul, zero_add] at hs hl
    rw [← hl]
    exact F.avoids_side ht sep (i := 1) (j := 2) (by decide) (hz 1) (hz 2) hs
  · simp only [hi, zero_smul, add_zero] at hs hl
    rw [← hl]
    exact F.avoids_side ht sep (i := 0) (j := 2) (by decide) (hz 0) (hz 2) hs
  · simp only [hi, zero_smul, add_zero] at hs hl
    rw [← hl]
    exact F.avoids_side ht sep (i := 0) (j := 1) (by decide) (hz 0) (hz 1) hs

private def minCoord (F : ShortFace) (z : ℂ) : ℝ :=
  min (F.vertices.coord 0 z) (min (F.vertices.coord 1 z) (F.vertices.coord 2 z))

private theorem inside_iff (F : ShortFace) (z : ℂ) : z ∈ F.interior ↔ 0 < F.minCoord z := by
  simp only [interior, Set.mem_ofPred_eq, minCoord, lt_min_iff]
  constructor
  · exact fun h => ⟨h 0, h 1, h 2⟩
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2

/-- A disc meeting the open face lies wholly in the face. -/
theorem trapped (F : ShortFace) {c x : ℂ} {t : ℝ} (ht : F.s ≤ t)
    (sep : ∀ i, F.r + t ≤ dist c (F.vertices i)) (hx : x ∈ F.interior)
    (hcover : dist x c ≤ t) : Metric.closedBall c t ⊆ F.interior := by
  intro y hy
  rw [F.inside_iff] at hx ⊢
  by_contra! hbad
  let f (u : ℝ) := F.minCoord (AffineMap.lineMap x y u)
  have cont : Continuous f := by
    simp only [f, minCoord, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
    fun_prop
  have hm : 0 ∈ Set.Icc (f 1) (f 0) := by
    simp only [f, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
    exact ⟨hbad, hx.le⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' zero_le_one cont.continuousOn hm
  let z := AffineMap.lineMap x y u
  have hz : z ∈ Metric.closedBall c t :=
    (convex_closedBall c t).lineMap_mem (Metric.mem_closedBall.mpr hcover) hy hu
  have he' : F.minCoord z = 0 := he
  have hnonneg : ∀ i, 0 ≤ F.vertices.coord i z := by
    obtain ⟨h0, h1, h2⟩ := (le_min_iff.mp he'.ge).imp id (fun h => le_min_iff.mp h)
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hzero : ∃ i, F.vertices.coord i z = 0 := by
    unfold minCoord at he'
    rcases min_eq_iff.mp he' with h | h
    · exact ⟨0, h.1⟩
    · rcases min_eq_iff.mp h.1 with h' | h'
      · exact ⟨1, h'.1⟩
      · exact ⟨2, h'.1⟩
  exact (F.avoid_zero_coord ht sep hnonneg hzero).not_ge (by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp hz)

/-- Weighted squared distances from an interior point to the vertices.
The identity uses the actual circumcentre, which may lie outside the face. -/
theorem circumradius_identity (F : ShortFace) (x : ℂ) :
    ∑ i, F.vertices.coord i x * dist x (F.vertices i) ^ 2 =
      F.circumradius ^ 2 - dist x F.circumcentre ^ 2 := by
  let o := F.circumcentre
  let w := fun i => F.vertices.coord i x
  let v := fun i => F.vertices i
  have hs : ∑ i, w i = 1 := F.vertices.sum_coord_apply_eq_one x
  have hv : ∑ i, w i • v i = x := F.vertices.linear_combination_coord_eq_self x
  have hx : ∑ i, w i * (v i).re = x.re := by
    simpa [Complex.re_sum, Complex.real_smul, Complex.mul_re] using congrArg Complex.re hv
  have hy : ∑ i, w i * (v i).im = x.im := by
    simpa [Complex.im_sum, Complex.real_smul, Complex.mul_im] using congrArg Complex.im hv
  have hc : ∀ i, dist o (v i) = F.circumradius := F.on_circle
  change ∑ i, w i * dist x (v i) ^ 2 = _ - dist x o ^ 2
  calc
    _ = ∑ i, (w i * (F.circumradius ^ 2 + dist x o ^ 2 +
          2 * ((x.re - o.re) * o.re + (x.im - o.im) * o.im)) -
          2 * (x.re - o.re) * (w i * (v i).re) - 2 * (x.im - o.im) * (w i * (v i).im)) := by
      apply sum_congr rfl
      intro i _
      rw [← hc i]
      simp only [dist_sq]
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← mul_sum, hs, hx, hy]
      rw [dist_sq]
      ring

/-- The circumradius bounds the sum of the radii of the middle discs
and any additional disc that meets the face. -/
theorem radius_bound (F : ShortFace) {c x : ℂ} {t : ℝ} (ht : F.s ≤ t)
    (sep : ∀ i, F.r + t ≤ dist c (F.vertices i)) (hx : x ∈ F.interior)
    (hcover : dist x c ≤ t) : F.r + t ≤ F.circumradius := by
  have hp : c ∈ F.interior := F.trapped ht sep hx hcover (Metric.mem_closedBall_self
    (F.s_pos.le.trans ht))
  have h : ∑ i, F.vertices.coord i c * (F.r + t) ^ 2 ≤
      ∑ i, F.vertices.coord i c * dist c (F.vertices i) ^ 2 :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg F.r_pos.le (F.s_pos.le.trans ht)) (sep i) 2) (hp i).le
  rw [← sum_mul, F.vertices.sum_coord_apply_eq_one, one_mul, F.circumradius_identity] at h
  have hρ : 0 ≤ F.circumradius := (F.on_circle 0) ▸ dist_nonneg
  nlinarith [sq_nonneg (dist c F.circumcentre)]

/-- A fourth disc must be of the smallest size. -/
theorem size_eq (F : ShortFace) {c x : ℂ} {t : ℝ}
    (hmin : F.s ≤ t) (ht : t = F.s ∨ F.r ≤ t) (sep : ∀ i, F.r + t ≤ dist c (F.vertices i))
    (hx : x ∈ F.interior) (hcover : dist x c ≤ t) : t = F.s := by
  rcases ht with he | he
  · exact he
  · linarith [F.radius_bound hmin sep hx hcover, F.short_radius]
end ShortFace

/-- Four sites is a uniform cap, including tangencies, for radius below one. -/
theorem small_disc_capacity {c : ℂ} {s : ℝ} (hs : s < 1) (sites : Finset (ℤ × ℤ))
    (h : ∀ z ∈ sites, dist (grid z.1 z.2) c ≤ s) : sites.card ≤ 4 := by
  have one_coord (a : ℝ) (u : ℤ) (hu : |(u : ℝ) - a| < 1) :
      u ∈ ({⌈a - 1⌉, ⌈a - 1⌉ + 1} : Finset ℤ) := by
    have hlow : ⌈a - 1⌉ ≤ u := Int.ceil_le.mpr (by linarith [(abs_lt.mp hu).1])
    have hhigh : u < ⌈a - 1⌉ + 2 := by
      exact_mod_cast (show (u : ℝ) < (⌈a - 1⌉ : ℤ) + (2 : ℝ) by
        linarith [Int.le_ceil (a - 1), (abs_lt.mp hu).2])
    simp only [mem_insert, mem_singleton]
    omega
  let cols : Finset ℤ := {⌈c.re - 1⌉, ⌈c.re - 1⌉ + 1}
  let rows : Finset ℤ := {⌈c.im - 1⌉, ⌈c.im - 1⌉ + 1}
  have hsub : sites ⊆ cols ×ˢ rows := by
    intro z hz
    have hd := (h z hz).trans_lt hs
    rw [dist_eq_norm] at hd
    exact mem_product.mpr ⟨one_coord _ _ ((Complex.abs_re_le_norm _).trans_lt hd),
      one_coord _ _ ((Complex.abs_im_le_norm _).trans_lt hd)⟩
  apply (card_le_card hsub).trans
  rw [card_product]
  exact (Nat.mul_le_mul card_le_two card_le_two).trans (by decide)

/-- The single-site condition (13.4) at any shrunken radius σ. -/
theorem site_separation {a b x c : ℂ} {r s σ : ℝ} (hr : 0 ≤ r)
    (hσ : 0 ≤ σ) (hσs : σ ≤ s) (hx : dist x c ≤ s)
    (ha : r + s ≤ dist c a) (hb : r + s ≤ dist c b) :
    2 * r ^ 2 + 4 * r * σ - dist a x ^ 2 - dist b x ^ 2 ≤
      2 * σ * ‖a + b - 2 * x‖ := by
  obtain ⟨d, hd, hx'⟩ := shrink_toward c x hσ hσs (le_refl 0) (by simpa using hx)
  rw [add_zero] at hx'
  have hda : r + σ ≤ dist d a := by
    linarith [dist_triangle c d a, dist_comm c d]
  have hdb : r + σ ≤ dist d b := by
    linarith [dist_triangle c d b, dist_comm c d]
  have hp := pow_le_pow_left₀ (add_nonneg hr hσ) hda 2
  have hq := pow_le_pow_left₀ (add_nonneg hr hσ) hdb 2
  have he := pow_le_pow_left₀ dist_nonneg hx' 2
  have hh := mul_le_mul_of_nonneg_right hx' (norm_nonneg (a + b - 2 * x))
  rw [dist_eq_norm, ← norm_mul] at hh
  have hprod := Complex.re_le_norm ((x - d) * (star (a + b - 2 * x)))
  rw [norm_mul, norm_star, ← norm_mul] at hprod
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat] at hprod
  simp only [ShortFace.dist_sq] at hp hq he ⊢
  linarith only [hp, hq, he, hprod, hh]

/-- The distance to the farthest corner of a unit square. -/
private theorem square_corner_bound {o c : ℂ} {s : ℝ}
    (hc : ∀ ε δ : ℝ, |ε| = 1 → |δ| = 1 →
      dist c (o + point (ε / 2) (δ / 2)) ≤ s) :
    ‖c - o‖ ^ 2 + (|(c - o).re| + |(c - o).im|) + 1 / 2 ≤ s ^ 2 := by
  have sign_for (x : ℝ) : ∃ ε : ℝ, |ε| = 1 ∧ x * ε = -|x| := by
    rcases le_total 0 x with hx | hx
    · exact ⟨-1, by norm_num, by rw [abs_of_nonneg hx]; ring⟩
    · exact ⟨1, by norm_num, by rw [abs_of_nonpos hx]; ring⟩
  obtain ⟨ε, hε, hε'⟩ := sign_for (c.re - o.re)
  obtain ⟨δ, hδ, hδ'⟩ := sign_for (c.im - o.im)
  have he : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
  have hd : δ ^ 2 = 1 := by rw [← sq_abs, hδ, one_pow]
  have hb := pow_le_pow_left₀ dist_nonneg (hc ε δ hε hδ) 2
  rw [ShortFace.dist_sq] at hb
  rw [← dist_eq_norm, ShortFace.dist_sq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, point] at hb ⊢
  linarith only [hb, he, hd, hε', hδ']

/-- For a fixed choice of weights, the upper bound in (13.5). -/
def cornerTest (v : Fin 3 → ℂ) (w : Fin 3 → ℝ) (o : ℂ) (r s : ℝ) : ℝ :=
  let N := ∑ i, w i
  let D := ∑ i, w i * dist o (v i) ^ 2
  let z := ∑ i, w i • (o - v i)
  let M := max |z.re| |z.im|
  D - N * (r ^ 2 + 2 * r * s + 1 / 2) + max 0 (2 * M - N) * (Real.sqrt 2 * s - 1)

/-- A single disc covering the four square corners must pass every
nonnegative weighted test, including the tests used by the certificate. -/
theorem four_corner_separation {v : Fin 3 → ℂ} {w : Fin 3 → ℝ} {o c : ℂ} {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i)
    (sep : ∀ i, r + s ≤ dist c (v i))
    (hc : ∀ ε δ : ℝ, |ε| = 1 → |δ| = 1 →
      dist c (o + point (ε / 2) (δ / 2)) ≤ s) : 0 ≤ cornerTest v w o r s := by
  let u := c - o
  let x := |u.re| + |u.im|
  let z := ∑ i, w i • (o - v i)
  let M := max |z.re| |z.im|
  let N := ∑ i, w i
  let D := ∑ i, w i * dist o (v i) ^ 2
  have hn : 0 ≤ N := sum_nonneg fun i _ => hw i
  have hx : 0 ≤ x := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hcorner : ‖u‖ ^ 2 + x + 1 / 2 ≤ s ^ 2 := square_corner_bound hc
  have hnorm : x ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [x]
    nlinarith [sq_nonneg (|u.re| - |u.im|), sq_abs u.re, sq_abs u.im]
  have hbound : x ≤ Real.sqrt 2 * s - 1 := by
    have hsq : (x + 1) ^ 2 ≤ (Real.sqrt 2 * s) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      nlinarith
    nlinarith [Real.sqrt_nonneg 2, mul_nonneg (Real.sqrt_nonneg 2) hs]
  have sum_sep : N * (r + s) ^ 2 ≤ ∑ i, w i * dist c (v i) ^ 2 := by
    unfold N
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg hr hs) (sep i) 2) (hw i)
  have expansion : ∑ i, w i * dist c (v i) ^ 2 =
      D + N * ‖u‖ ^ 2 + 2 * (z.re * u.re + z.im * u.im) := by
    have e : ∀ i, w i * dist c (v i) ^ 2 = w i * dist o (v i) ^ 2 +
        w i * ‖u‖ ^ 2 + 2 * ((w i • (o - v i)).re * u.re + (w i • (o - v i)).im * u.im) := by
      intro i
      simp only [u, ← dist_eq_norm, ShortFace.dist_sq, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
      ring
    simp_rw [e]
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sum_add_distrib, ← sum_mul,
      ← sum_mul]
    simp only [D, N, z, Complex.re_sum, Complex.im_sum]
  have term (a b : ℝ) (ha : |a| ≤ M) : a * b ≤ M * |b| := by
    calc
      _ ≤ |a * b| := le_abs_self _
      _ = |a| * |b| := abs_mul _ _
      _ ≤ M * |b| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have hd : z.re * u.re + z.im * u.im ≤ M * x := by
    rw [show x = |u.re| + |u.im| from rfl, mul_add]
    exact add_le_add (term _ _ (le_max_left _ _)) (term _ _ (le_max_right _ _))
  have hcoef : (2 * M - N) * x ≤ max 0 (2 * M - N) * (Real.sqrt 2 * s - 1) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hx).trans
      (mul_le_mul_of_nonneg_left hbound (le_max_left _ _))
  change 0 ≤ D - N * (r ^ 2 + 2 * r * s + 1 / 2) + max 0 (2 * M - N) * (Real.sqrt 2 * s - 1)
  linarith only [sum_sep, expansion, hd, hcoef, mul_le_mul_of_nonneg_left hcorner hn]

/-- Negativity at both endpoints suffices for all radii in the tested range. -/
theorem cornerTest_negative {v : Fin 3 → ℂ} {w : Fin 3 → ℝ} {o : ℂ} {r s l h : ℝ}
    (hl : l ≤ s) (hh : s ≤ h)
    (h₁ : cornerTest v w o r l < 0) (h₂ : cornerTest v w o r h < 0) :
    cornerTest v w o r s < 0 := by
  rcases eq_or_lt_of_le (hl.trans hh) with he | he
  · rw [le_antisymm hh (he.ge.trans hl)]
    exact h₂
  have hcomb : (h - s) * cornerTest v w o r l + (s - l) * cornerTest v w o r h =
      (h - l) * cornerTest v w o r s := by
    unfold cornerTest
    dsimp only
    ring
  have hneg : (h - l) * cornerTest v w o r s < 0 := by
    rw [← hcomb]
    rcases eq_or_lt_of_le hl with he' | he'
    · subst s
      simpa using mul_neg_of_pos_of_neg (sub_pos.mpr he) h₁
    · exact add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) h₁.le)
        (mul_neg_of_pos_of_neg (sub_pos.mpr he') h₂)
  exact (neg_of_mul_neg_right hneg (sub_nonneg.mpr he.le))

namespace ShortFace

/-- All discs inside a short face are contained in a bounded region. -/
theorem interior_bounded (F : ShortFace) :
    F.interior ⊆ Metric.closedBall F.circumcentre F.circumradius := by
  intro x hx
  have hs := F.vertices.sum_coord_apply_eq_one x
  have hv := F.vertices.linear_combination_coord_eq_self x
  have he : x - F.circumcentre = ∑ i, F.vertices.coord i x • (F.vertices i - F.circumcentre) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hs, one_smul, hv]
  rw [Metric.mem_closedBall, dist_eq_norm, he]
  calc
    _ ≤ ∑ i, ‖F.vertices.coord i x • (F.vertices i - F.circumcentre)‖ :=
      norm_sum_le _ _
    _ = ∑ i, F.vertices.coord i x * F.circumradius := by
      apply sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hx i), ← dist_eq_norm, dist_comm, F.on_circle]
    _ = _ := by rw [← sum_mul, hs, one_mul]

/-- The small discs that can be charged to a given open face. -/
def occupants (F : ShortFace) (A : Arrangement) : Finset (DiscAddress A) :=
  (Set.Finite.subset (A.finite_positions_in_closedBall F.circumcentre F.circumradius)
    (show {d : DiscAddress A | d.size = F.s ∧ d.position ∈ F.interior} ⊆ _
      from fun _ h => F.interior_bounded h.2)).toFinset

theorem mem_occupants {F : ShortFace} {A : Arrangement} {d : DiscAddress A} :
    d ∈ F.occupants A ↔ d.size = F.s ∧ d.position ∈ F.interior := by
  simp [occupants]

/-- Open faces with disjoint interiors cannot charge the same disc. -/
theorem occupants_disjoint (F G : ShortFace) (A : Arrangement)
    (h : Disjoint F.interior G.interior) : Disjoint (F.occupants A) (G.occupants A) := by
  rw [Finset.disjoint_left]
  exact fun _ hd he => Set.disjoint_left.mp h (mem_occupants.mp hd).2 (mem_occupants.mp he).2

/-- An interior site missed by the vertex discs must be covered by a
small disc wholly inside the face. The vertex addresses are genuine
members of the original arrangement. -/
theorem missed_site (F : ShortFace) (A : Arrangement) (v : Fin 3 → DiscAddress A)
    (hv : ∀ i, (v i).position = F.vertices i) (hr : ∀ i, (v i).size = F.r)
    (hmin : ∀ d : DiscAddress A, F.s ≤ d.size)
    (hsizes : ∀ d : DiscAddress A, d.size = F.s ∨ F.r ≤ d.size)
    {z : ℤ × ℤ} (hz : grid z.1 z.2 ∈ F.interior)
    (hmiss : ∀ i, F.r < dist (grid z.1 z.2) (F.vertices i)) :
    ∃ d ∈ F.occupants A, dist (grid z.1 z.2) d.position ≤ d.size ∧
      Metric.closedBall d.position d.size ⊆ F.interior := by
  obtain ⟨d, hd⟩ := A.covered_by_address z.1 z.2
  have sep : ∀ i, F.r + d.size ≤ dist d.position (F.vertices i) := by
    intro i
    have hne : d ≠ v i := by
      intro he
      rw [he, hv, hr] at hd
      exact (hmiss i).not_ge hd
    rw [← hv, ← hr, add_comm]
    exact DiscAddress.separation hne
  have hball := F.trapped (hmin d) sep hz hd
  have hsize := F.size_eq (hmin d) (hsizes d) sep hz hd
  exact ⟨d, mem_occupants.mpr ⟨hsize, hball (Metric.mem_closedBall_self
    (F.s_pos.le.trans (hmin d)))⟩, hd, hball⟩

private theorem occupant_capacity (F : ShortFace) (A : Arrangement) (hs : F.s < 1)
    (sites : Finset (ℤ × ℤ)) (h : ∀ z ∈ sites,
      ∃ d ∈ F.occupants A, dist (grid z.1 z.2) d.position ≤ d.size) :
    sites.card ≤ 4 * (F.occupants A).card := by
  classical
  let covered (d : DiscAddress A) := sites.filter (fun z => dist (grid z.1 z.2) d.position ≤ d.size)
  have sub : sites ⊆ (F.occupants A).biUnion covered := by
    intro z hz
    obtain ⟨d, hd, hx⟩ := h z hz
    exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨hz, hx⟩⟩
  calc
    sites.card ≤ _ := card_le_card sub
    _ ≤ ∑ d ∈ F.occupants A, (covered d).card := card_biUnion_le
    _ ≤ ∑ _d ∈ F.occupants A, 4 := by
      apply sum_le_sum
      intro d hd
      have hs' : d.size < 1 := (mem_occupants.mp hd).1.trans_lt hs
      exact small_disc_capacity hs' (covered d) (fun _ hz => (mem_filter.mp hz).2)
    _ = _ := by simp [mul_comm]

/-- Any set of compulsory sites gives a lower bound on the number of
occupants. This is the ceiling test in Section 13.3. -/
theorem compulsory_count (F : ShortFace) (A : Arrangement) (v : Fin 3 → DiscAddress A)
    (hv : ∀ i, (v i).position = F.vertices i) (hr : ∀ i, (v i).size = F.r)
    (hmin : ∀ d : DiscAddress A, F.s ≤ d.size)
    (hsizes : ∀ d : DiscAddress A, d.size = F.s ∨ F.r ≤ d.size)
    (hs : F.s < 1) (sites : Finset (ℤ × ℤ))
    (h : ∀ z ∈ sites, grid z.1 z.2 ∈ F.interior ∧
      ∀ i, F.r < dist (grid z.1 z.2) (F.vertices i)) :
    sites.card ≤ 4 * (F.occupants A).card := by
  apply F.occupant_capacity A hs sites
  intro z hz
  obtain ⟨d, hd, hx, _⟩ := F.missed_site A v hv hr hmin hsizes (h z hz).1 (h z hz).2
  exact ⟨d, hd, hx⟩

end ShortFace

/-- The loss from the unused part of the four-site allowance, as in
(13.3). The actual new sites are bounded both by the number of available
sites and by the total capacities of the trapped discs. -/
theorem trapped_loss {t₀ t M newSites : ℕ} (ht : t₀ ≤ t)
    (hM : newSites ≤ M) (hcap : newSites ≤ 4 * t) :
    newSites + (4 * t₀ - M) ≤ 4 * t := by
  omega


namespace ShortFace

/-- The geometric data needed to use the compulsory-site tests on a face. -/
structure Realization (F : ShortFace) (A : Arrangement) where
  v : Fin 3 → DiscAddress A
  pos : ∀ i, (v i).position = F.vertices i
  radius : ∀ i, (v i).size = F.r
  least : ∀ d : DiscAddress A, F.s ≤ d.size
  sizes : ∀ d : DiscAddress A, d.size = F.s ∨ F.r ≤ d.size

/-- A nonempty set of compulsory sites forces at least one occupant.
If there is exactly one, that occupant covers all compulsory sites. -/
theorem sole_occupant {F : ShortFace} {A : Arrangement} (data : F.Realization A)
    (hcard : (F.occupants A).card < 2)
    (hsite : ∃ z : ℤ × ℤ, grid z.1 z.2 ∈ F.interior ∧
      ∀ i, F.r < dist (grid z.1 z.2) (F.vertices i)) :
    ∃ d ∈ F.occupants A, ∀ z : ℤ × ℤ, grid z.1 z.2 ∈ F.interior →
      (∀ i, F.r < dist (grid z.1 z.2) (F.vertices i)) →
      dist (grid z.1 z.2) d.position ≤ F.s := by
  obtain ⟨z, hz, hm⟩ := hsite
  obtain ⟨d, hd, _, _⟩ := F.missed_site A data.v data.pos data.radius data.least data.sizes hz hm
  have hc : (F.occupants A).card = 1 := by
    have := card_pos.mpr (show (F.occupants A).Nonempty from ⟨d, hd⟩)
    omega
  obtain ⟨e, he⟩ := card_eq_one.mp hc
  refine ⟨d, hd, ?_⟩
  intro z' hz' hm'
  obtain ⟨d', hd', hx, _⟩ := F.missed_site A data.v data.pos data.radius data.least data.sizes hz' hm'
  have hde : d' = d := (mem_singleton.mp (he ▸ hd')).trans (mem_singleton.mp (he ▸ hd)).symm
  rw [hde, (mem_occupants.mp hd).1] at hx
  exact hx

/-- A coordinate span of at least two forces at least two occupants. -/
theorem span_forces_two {F : ShortFace} {A : Arrangement} (data : F.Realization A)
    (hs : F.s < 1) {z z' : ℤ × ℤ}
    (hz : grid z.1 z.2 ∈ F.interior) (hz' : grid z'.1 z'.2 ∈ F.interior)
    (hm : ∀ i, F.r < dist (grid z.1 z.2) (F.vertices i))
    (hm' : ∀ i, F.r < dist (grid z'.1 z'.2) (F.vertices i))
    (hspan : 2 ≤ |z.1 - z'.1| ∨ 2 ≤ |z.2 - z'.2|) : 2 ≤ (F.occupants A).card := by
  by_contra! h
  obtain ⟨d, _, hd⟩ := sole_occupant data h ⟨z, hz, hm⟩
  let x := grid z.1 z.2
  let y := grid z'.1 z'.2
  have hdist : dist x y < 2 := by
    linarith [dist_triangle x d.position y, dist_comm d.position y, hd z hz hm, hd z' hz' hm']
  rw [dist_eq_norm] at hdist
  rcases hspan with hspan | hspan
  · have hx : 2 ≤ |(x - y).re| := by
      change 2 ≤ |(z.1 : ℝ) - (z'.1 : ℝ)|
      exact_mod_cast hspan
    exact (hx.trans (Complex.abs_re_le_norm _)).not_gt hdist
  · have hy : 2 ≤ |(x - y).im| := by
      change 2 ≤ |(z.2 : ℝ) - (z'.2 : ℝ)|
      exact_mod_cast hspan
    exact (hy.trans (Complex.abs_im_le_norm _)).not_gt hdist

/-- An unsuccessful four-corner test forces a second occupied disc. -/
theorem corners_force_two {F : ShortFace} {A : Arrangement} (data : F.Realization A)
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i) {o : ℂ}
    (hmiss : ∀ ε δ : ℝ, |ε| = 1 → |δ| = 1 →
      ∃ z : ℤ × ℤ, grid z.1 z.2 = o + point (ε / 2) (δ / 2) ∧
        grid z.1 z.2 ∈ F.interior ∧ ∀ i, F.r < dist (grid z.1 z.2) (F.vertices i))
    (hfail : cornerTest F.vertices w o F.r F.s < 0) : 2 ≤ (F.occupants A).card := by
  by_contra! h
  obtain ⟨z, _, hz⟩ := hmiss 1 1 (by norm_num) (by norm_num)
  obtain ⟨d, hd, hcover⟩ := sole_occupant data h ⟨z, hz⟩
  have hs := (mem_occupants.mp hd).1
  have hsep : ∀ i, F.r + F.s ≤ dist d.position (F.vertices i) := by
    intro i
    have hne : d ≠ data.v i := by
      intro he
      have hh := hcover z hz.1 hz.2
      rw [he, data.pos] at hh
      have hs' : F.r = F.s := (data.radius i).symm.trans (he ▸ hs)
      exact (hz.2 i).not_ge (hh.trans_eq hs'.symm)
    rw [← data.pos, ← data.radius, ← hs, add_comm]
    exact DiscAddress.separation hne
  apply hfail.not_ge
  apply four_corner_separation F.r_pos.le F.s_pos.le hw hsep
  intro ε δ hε hδ
  obtain ⟨z', he', hz'⟩ := hmiss ε δ hε hδ
  rw [← he', dist_comm]
  exact hcover z' hz'.1 hz'.2

/-- Applying (13.3) to a finite set of sites contributed by the occupants.
Only sites outside every vertex grant are eligible. -/
theorem loss_bound (F : ShortFace) (A : Arrangement) (hs : F.s < 1)
    (newSites : Finset (ℤ × ℤ)) (hnew : ∀ z ∈ newSites,
      ∃ d ∈ F.occupants A, dist (grid z.1 z.2) d.position ≤ d.size)
    {t₀ M : ℕ} (ht : t₀ ≤ (F.occupants A).card) (hM : newSites.card ≤ M) :
    newSites.card + (4 * t₀ - M) ≤ 4 * (F.occupants A).card := by
  exact trapped_loss ht hM (F.occupant_capacity A hs newSites hnew)

/-- Summing over distinct faces pays each loss at most once. The number of
new sites in their union is bounded by the sum of the local counts, and
the disjointness of the occupied discs gives the exact total capacity. -/
theorem sum_losses {ι : Type*} (faces : Finset ι) (F : ι → ShortFace) (A : Arrangement)
    (small : Finset (DiscAddress A))
    (hdis : (faces : Set ι).PairwiseDisjoint (fun i => (F i).interior))
    (hsmall : ∀ i ∈ faces, (F i).occupants A ⊆ small)
    (hs : ∀ i ∈ faces, (F i).s < 1)
    (newSites : ι → Finset (ℤ × ℤ))
    (hnew : ∀ i ∈ faces, ∀ z ∈ newSites i,
      ∃ d ∈ (F i).occupants A, dist (grid z.1 z.2) d.position ≤ d.size)
    (t₀ M : ι → ℕ) (ht : ∀ i ∈ faces, t₀ i ≤ ((F i).occupants A).card)
    (hM : ∀ i ∈ faces, (newSites i).card ≤ M i) :
    (faces.biUnion newSites).card + (∑ i ∈ faces, (4 * t₀ i - M i)) ≤ 4 * small.card := by
  classical
  let discs := fun i => (F i).occupants A
  have hd : (faces : Set ι).PairwiseDisjoint discs := by
    intro i hi j hj hij
    exact (F i).occupants_disjoint (F j) A (hdis hi hj hij)
  have hsub : faces.biUnion discs ⊆ small := by
    intro d hd'
    obtain ⟨i, hi, hdi⟩ := mem_biUnion.mp hd'
    exact hsmall i hi hdi
  calc
    _ ≤ (∑ i ∈ faces, (newSites i).card) + (∑ i ∈ faces, (4 * t₀ i - M i)) :=
      Nat.add_le_add_right card_biUnion_le _
    _ = ∑ i ∈ faces, ((newSites i).card + (4 * t₀ i - M i)) := (sum_add_distrib).symm
    _ ≤ ∑ i ∈ faces, 4 * (discs i).card :=
      sum_le_sum fun i hi => (F i).loss_bound A (hs i hi) (newSites i) (hnew i hi) (ht i hi) (hM i hi)
    _ = 4 * (faces.biUnion discs).card := by rw [card_biUnion hd, mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card hsub)

end ShortFace

end
end GlobalOptimality

