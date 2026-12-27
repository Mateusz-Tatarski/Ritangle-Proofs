import GlobalOptimality.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! # Interior triangles

The estimates in Section 9 use the largest angle to compare the weighted
site count with twice the area of a triangle. Angles are in radians.
-/

namespace GlobalOptimality.Interior

open Real

noncomputable section

open scoped EuclideanGeometry

/-- The minimum angle from the circumradius constraint. -/
def α : ℝ := arcsin (100/177)

theorem α_pos : 0 < α := arcsin_pos.mpr (by norm_num)

theorem α_ge : 34 * π / 180 < α := by
  have h : sin (34 * π / 180) < 100/177 := by
    have upper := sin_lt_sub_cube_add_pow_five (x := 0.5935) (by norm_num)
    have hsin := sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2) ≤ 34 * π / 180 by linarith [pi_pos])
      (show (0.5935:ℝ) ≤ π/2 by linarith [pi_gt_three])
      (by linarith [pi_lt_d4])
    linarith
  rw [← arcsin_sin (show -(π/2) ≤ 34 * π / 180 by linarith [pi_pos])
    (show 34 * π / 180 ≤ π/2 by linarith [pi_pos])]
  exact strictMonoOn_arcsin ⟨by linarith [neg_one_le_sin (34 * π / 180)], by linarith⟩
    ⟨by norm_num, by norm_num⟩ h

theorem sin_2α : 0.931 < sin (2 * α) := by
  rw [sin_two_mul, α, sin_arcsin (by norm_num) (by norm_num), cos_arcsin]
  have h : 0.824 < √(1 - (100/177:ℝ)^2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

theorem sin_73 : 0.956 < sin (73 * π / 180) := by
  have h := Real.sum_lt_sin_of_pos (x := 1.274) (by norm_num) (n := 4) (by decide) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hsin := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ 1.274 by linarith [pi_pos])
    (show 73 * π / 180 ≤ π/2 by linarith [pi_pos])
    (by linarith [pi_gt_d4])
  linarith

theorem sin_60 : 0.8660254 < sin (π / 3) := by
  rw [sin_pi_div_three]
  have h : 1.7320508 < √(3:ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- The circumradius constraint bounds every angle from below. -/
theorem angle_lower_bound (T : Affine.Triangle ℝ ℂ) {r : ℝ} (hr : 0 < r)
    (hρ : T.circumradius ≤ 1.77 * r) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hside : 2 * r ≤ dist (T.points i) (T.points k)) :
    α ≤ ∠ (T.points i) (T.points j) (T.points k) := by
  let a := ∠ (T.points i) (T.points j) (T.points k)
  have ha : 0 ≤ a := EuclideanGeometry.angle_nonneg _ _ _
  have hb : a ≤ π := EuclideanGeometry.angle_le_pi _ _ _
  have hs : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha hb
  have he : dist (T.points i) (T.points k) / sin a = 2 * T.circumradius :=
    T.dist_div_sin_angle_eq_two_mul_circumradius hij hik hjk
  have hs' : 0 < sin a := by
    by_contra! h
    rw [le_antisymm h hs, div_zero] at he
    have hpos := T.circumradius_pos
    linarith
  have hlow : 100/177 ≤ sin a := by
    apply le_of_mul_le_mul_left _ hr
    have h₁ := (div_eq_iff hs'.ne').mp he
    nlinarith [mul_le_mul_of_nonneg_right hρ hs]
  change α ≤ a
  by_cases h : a ≤ π/2
  · exact (arcsin_le_arcsin hlow).trans_eq (arcsin_sin (by linarith) h)
  · exact (arcsin_le_pi_div_two _).trans (le_of_not_ge h)

/-- On the first interval the sine lies above the chord joining the
two endpoint bounds. -/
theorem sine_chord {t : ℝ} (h₀ : π/3 ≤ t) (h₁ : t ≤ 73*π/180) :
    let u := (t - π/3) / (13*π/180)
    0.8660254 + (0.956 - 0.8660254) * u ≤ sin t := by
  let u := (t - π/3) / (13*π/180)
  have hp := pi_pos
  have hu₀ : 0 ≤ u := div_nonneg (sub_nonneg.mpr h₀) (by positivity)
  have hu₁ : u ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he : (1-u) * (π/3) + u * (73*π/180) = t := by
    dsimp [u]
    field_simp
    ring
  have hsin := strictConcaveOn_sin_Icc.concaveOn.2
    (show π/3 ∈ Set.Icc 0 π from ⟨by linarith, by linarith⟩)
    (show 73*π/180 ∈ Set.Icc 0 π from ⟨by linarith, by linarith⟩)
    (sub_nonneg.mpr hu₁) hu₀ (sub_add_cancel 1 u)
  simp only [smul_eq_mul, he] at hsin
  change 0.8660254 + (0.956 - 0.8660254) * u ≤ sin t
  linarith [mul_le_mul_of_nonneg_left sin_60.le (sub_nonneg.mpr hu₁),
    mul_le_mul_of_nonneg_left sin_73.le hu₀]

/-- On the remaining interval use the lower bound on the sine of
the supplementary angle. -/
theorem sine_far {t : ℝ} (h₀ : 73*π/180 ≤ t) (h₁ : t ≤ π - 2 * α) :
    0.931 ≤ sin t := by
  have hα := α_pos
  by_cases h : t ≤ π/2
  · exact (show (0.931:ℝ) ≤ 0.956 by norm_num).trans
      (sin_73.le.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h h₀))
  · rw [← sin_pi_sub t]
    exact sin_2α.le.trans (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos]) (by linarith) (by linarith))

/-- The geometric data used by the angular test. The side lower bound
and the circumradius bound refer to unscaled middle-centre distances. -/
structure Face where
  T : Affine.Triangle ℝ ℂ
  r : ℝ
  hr : 0 < r
  hρ : T.circumradius ≤ 1.77 * r
  hside : ∀ i j : Fin 3, i ≠ j → 2 * r ≤ dist (T.points i) (T.points j)

namespace Face

def θ (F : Face) : Fin 3 → ℝ :=
  ![∠ (F.T.points 2) (F.T.points 0) (F.T.points 1),
    ∠ (F.T.points 0) (F.T.points 1) (F.T.points 2),
    ∠ (F.T.points 1) (F.T.points 2) (F.T.points 0)]

/-- Twice the area, evaluated at vertex zero. -/
def D (F : Face) : ℝ :=
  dist (F.T.points 2) (F.T.points 0) * dist (F.T.points 1) (F.T.points 0) * sin (F.θ 0)

theorem θ_sum (F : Face) : F.θ 0 + F.θ 1 + F.θ 2 = π :=
  EuclideanGeometry.angle_add_angle_add_angle_eq_pi _ (F.T.independent.injective.ne (by decide))

theorem θ_min (F : Face) (i : Fin 3) : α ≤ F.θ i := by
  fin_cases i
  · exact angle_lower_bound F.T F.hr F.hρ (by decide) (by decide) (by decide)
      (F.hside 2 1 (by decide))
  · exact angle_lower_bound F.T F.hr F.hρ (by decide) (by decide) (by decide)
      (F.hside 0 2 (by decide))
  · exact angle_lower_bound F.T F.hr F.hρ (by decide) (by decide) (by decide)
      (F.hside 1 0 (by decide))

/-- The sine law gives the same area when evaluated at any vertex. -/
theorem area_at (F : Face) (j : Fin 3) :
    F.D = dist (F.T.points (j + 2)) (F.T.points j) *
      dist (F.T.points (j + 1)) (F.T.points j) * sin (F.θ j) := by
  let p := F.T.points
  have e₀ := EuclideanGeometry.law_sin (p 0) (p 1) (p 2)
  have e₁ := EuclideanGeometry.law_sin (p 1) (p 2) (p 0)
  have h₁ : dist (p 2) (p 0) * dist (p 1) (p 0) * sin (∠ (p 2) (p 0) (p 1)) =
      dist (p 0) (p 1) * dist (p 2) (p 1) * sin (∠ (p 0) (p 1) (p 2)) := by
    rw [dist_comm (p 1) (p 0), dist_comm (p 2) (p 1)]
    linear_combination -dist (p 0) (p 1) * e₀
  have h₂ : dist (p 0) (p 1) * dist (p 2) (p 1) * sin (∠ (p 0) (p 1) (p 2)) =
      dist (p 1) (p 2) * dist (p 0) (p 2) * sin (∠ (p 1) (p 2) (p 0)) := by
    rw [dist_comm (p 2) (p 1), dist_comm (p 0) (p 2)]
    linear_combination -dist (p 1) (p 2) * e₁
  fin_cases j
  · rfl
  · exact h₁
  · exact h₁.trans h₂

theorem area_lower (F : Face) {L : ℝ} (hL : L ≤ 4 * F.r ^ 2) (j : Fin 3) :
    L * sin (F.θ j) ≤ F.D := by
  rw [F.area_at j]
  have h := mul_le_mul (F.hside (j+2) j (by omega)) (F.hside (j+1) j (by omega))
    (by linarith [F.hr]) dist_nonneg
  apply mul_le_mul_of_nonneg_right (by linarith)
  have lo : 0 ≤ F.θ j := α_pos.le.trans (F.θ_min j)
  have hi : F.θ j ≤ π := by
    fin_cases j
    all_goals exact EuclideanGeometry.angle_le_pi _ _ _
  exact sin_nonneg_of_nonneg_of_le_pi lo hi

theorem largest_bounds (F : Face) {i : Fin 3} (h : ∀ j, F.θ j ≤ F.θ i) :
    π/3 ≤ F.θ i ∧ F.θ i ≤ π - 2 * α := by
  have h₀ := F.θ_sum
  constructor
  · linarith [h 0, h 1, h 2]
  · fin_cases i <;> norm_num
    · linarith [F.θ_min 1, F.θ_min 2]
    · linarith [F.θ_min 0, F.θ_min 2]
    · linarith [F.θ_min 0, F.θ_min 1]

/-- The largest angle gives a universal lower bound on doubled area. -/
theorem area_min (F : Face) {L : ℝ} (hL₀ : 0 ≤ L) (hL : L ≤ 4 * F.r ^ 2) :
    √3/2 * L ≤ F.D := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ F.θ Finset.univ_nonempty
  obtain ⟨ht, ht'⟩ := F.largest_bounds (fun j => hi j (Finset.mem_univ _))
  have hsin : √3/2 ≤ sin (F.θ i) := by
    by_cases h : F.θ i ≤ 73*π/180
    · rw [← sin_pi_div_three]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) ht
    · have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
      exact (show √3/2 ≤ 0.931 by nlinarith).trans (sine_far (le_of_not_ge h) ht')
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hsin hL₀).trans (F.area_lower hL i)

end Face

/-- Upper site counts indexed in decreasing order and the fixed correction
for one box. The angles need not occur in this order. -/
structure Charge where
  n : Fin 3 → ℝ
  n₀₁ : n 1 ≤ n 0
  n₁₂ : n 2 ≤ n 1
  g : ℝ
  hg : 0 < g
  k : ℝ
  H : ℝ

namespace Charge

def value (C : Charge) (F : Face) : ℝ :=
  C.g * (C.n 0 * F.θ 0 + C.n 1 * F.θ 1 + C.n 2 * F.θ 2) / π - C.k + C.H

def v (C : Charge) : ℝ := C.g * C.n 0 - C.k + C.H
def d (C : Charge) : ℝ := C.g * (2 * C.n 0 - C.n 1 - C.n 2)
def s₀ (C : Charge) : ℝ := C.v - C.d/3
def s₁ (C : Charge) : ℝ := C.v - 34 * C.d / 180

theorem d_nonneg (C : Charge) : 0 ≤ C.d :=
  mul_nonneg C.hg.le (by linarith [C.n₀₁, C.n₁₂])

theorem line_bound (C : Charge) (F : Face) {a : ℝ} (h₁ : a * π ≤ F.θ 1)
    (h₂ : a * π ≤ F.θ 2) : C.value F ≤ C.v - a * C.d := by
  have h₁' := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr C.n₀₁)
  have h₂' := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (C.n₁₂.trans C.n₀₁))
  have hsum := congrArg (fun t => C.n 0 * t) F.θ_sum
  have h : C.n 0 * F.θ 0 + C.n 1 * F.θ 1 + C.n 2 * F.θ 2 ≤
      (C.n 0 - a * (2 * C.n 0 - C.n 1 - C.n 2)) * π := by
    linarith only [h₁', h₂', hsum]
  unfold value v d
  have hh := (div_le_iff₀ pi_pos).mpr (show
      C.g * (C.n 0 * F.θ 0 + C.n 1 * F.θ 1 + C.n 2 * F.θ 2) ≤
      (C.g * C.n 0 - a * (C.g * (2 * C.n 0 - C.n 1 - C.n 2))) * π by
    linarith only [mul_le_mul_of_nonneg_left h C.hg.le])
  linarith

/-- The constant branch of (9.2) bounds the charge at every angle. -/
theorem constant_bound (C : Charge) (F : Face) : C.value F ≤ C.s₁ := by
  have h := C.line_bound F (a := 34/180)
    (by linarith [α_ge, F.θ_min 1]) (by linarith [α_ge, F.θ_min 2])
  unfold s₁
  linarith

/-- The linear branch of (9.2), with the angle parameter measured from 60 degrees. -/
theorem near_bound (C : Charge) (F : Face) {i : Fin 3} (hi : ∀ j, F.θ j ≤ F.θ i)
    {u : ℝ} (hu : F.θ i = π/3 + u * (13*π/180)) :
    C.value F ≤ C.s₀ + (C.s₁ - C.s₀) * u := by
  have hs := F.θ_sum
  have h := C.line_bound F (a := 1/3 - 26*u/180)
    (by linarith [hi 0, hi 2]) (by linarith [hi 0, hi 1])
  unfold s₀ s₁
  linarith only [h]

/-- The intersection of the two affine bounds in (9.3). -/
theorem intersection {a₀ a₁ b₀ b₁ u z : ℝ}
    (h₀ : 0 ≤ u) (h₁ : u ≤ 1) (hb : b₁ < a₁) (hmon : b₀ ≤ b₁)
    (harea : a₀ + (a₁ - a₀) * u ≤ z)
    (hcost : z < b₀ + (b₁ - b₀) * u) :
    a₀ < b₀ ∧ 0 < a₁ - a₀ - b₁ + b₀ ∧
    u < (b₀ - a₀) / (a₁ - a₀ - b₁ + b₀) ∧
    z < a₀ + (b₀ - a₀) * (a₁ - a₀) / (a₁ - a₀ - b₁ + b₀) := by
  have h : a₀ < b₀ := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr h₁),
      mul_nonneg (sub_nonneg.mpr hb.le) h₀]
  have hd : 0 < a₁ - a₀ - b₁ + b₀ := by linarith
  have hu : u < (b₀ - a₀) / (a₁ - a₀ - b₁ + b₀) :=
    (lt_div_iff₀ hd).mpr (by linarith)
  refine ⟨h, hd, hu, ?_⟩
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hd]
  have he := mul_lt_mul_of_pos_right hcost hd
  have ha := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hd).mp hu).le
    (sub_nonneg.mpr hmon)
  linarith only [he, ha]

/-- Sharp form of the angular test. A possible failure is confined to
the first angular interval, with both upper bounds from (9.3). -/
theorem failure_bounds (C : Charge) (F : Face) {p L : ℝ} (hp : 0 < p)
    (hL : 0 < L) (hside : L ≤ 4 * F.r ^ 2) (hs : C.s₁ < 0.931 * p * L)
    (hfail : p * F.D < C.value F) :
    ∃ i, (∀ j, F.θ j ≤ F.θ i) ∧ F.θ i < 73*π/180 ∧
      let u := (F.θ i - π/3) / (13*π/180)
      let a₀ := 0.8660254 * p * L
      let a₁ := 0.956 * p * L
      a₀ < C.s₀ ∧ u < (C.s₀ - a₀) / (a₁ - a₀ - C.s₁ + C.s₀) ∧
      p * F.D < a₀ + (C.s₀ - a₀) * (a₁ - a₀) / (a₁ - a₀ - C.s₁ + C.s₀) ∧
      F.D < 0.931 * L := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ F.θ Finset.univ_nonempty
  have hmax : ∀ j, F.θ j ≤ F.θ i := fun j => hi j (Finset.mem_univ _)
  obtain ⟨ht, ht'⟩ := F.largest_bounds hmax
  have hcost := C.constant_bound F
  have harea := F.area_lower hside i
  have ht₁ : F.θ i < 73*π/180 := by
    by_contra! hn
    have h := mul_le_mul_of_nonneg_left (sine_far hn ht') hL.le
    linarith only [hs, hcost, hfail, mul_le_mul_of_nonneg_left h hp.le,
      mul_le_mul_of_nonneg_left harea hp.le]
  let u := (F.θ i - π/3) / (13*π/180)
  have hu : F.θ i = π/3 + u * (13*π/180) := by
    rw [show u * (13*π/180) = F.θ i - π/3 from div_mul_cancel₀ _ (by positivity)]
    ring
  have hu₀ : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht) (by positivity)
  have hu₁ : u ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hsin := sine_chord ht ht₁.le
  have ha : 0.8660254 * p * L + (0.956 * p * L - 0.8660254 * p * L) * u ≤ p * F.D := by
    have h := mul_le_mul_of_nonneg_left hsin hL.le
    change L * (0.8660254 + (0.956 - 0.8660254) * u) ≤ _ at h
    linarith only [mul_le_mul_of_nonneg_left h hp.le, mul_le_mul_of_nonneg_left harea hp.le]
  have hb : C.s₁ < 0.956 * p * L := by nlinarith [mul_pos hp hL]
  have hmon : C.s₀ ≤ C.s₁ := by unfold s₀ s₁; linarith [C.d_nonneg]
  obtain ⟨h₀, _, h₁, h₂⟩ := intersection hu₀ hu₁ hb hmon ha
    (hfail.trans_le (C.near_bound F hmax hu))
  refine ⟨i, hmax, ht₁, h₀, h₁, h₂, ?_⟩
  exact lt_of_mul_lt_mul_left (by linarith only [hcost, hfail, hs]) hp.le

/-- The first branch of Lemma 9.1 proves the weighted inequality without
any information about the positions of the middle centres modulo the grid. -/
theorem angular_test (C : Charge) (F : Face) {p L : ℝ} (hp : 0 < p)
    (hL : 0 < L) (hside : L ≤ 4 * F.r ^ 2) (hs : C.s₁ < 0.931 * p * L)
    (hs₀ : C.s₀ ≤ 0.8660254 * p * L) : C.value F ≤ p * F.D := by
  by_contra! h
  obtain ⟨_, _, _, h₀, _⟩ := C.failure_bounds F hp hL hside hs h
  exact h₀.not_ge hs₀

end Charge

/-- Algebraic form of Heron's identity in terms of the squared sides. -/
def heron (x y z : ℝ) : ℝ := 2*x*y + 2*y*z + 2*z*x - x^2 - y^2 - z^2

theorem Face.heron_identity (F : Face) :
    4 * F.D ^ 2 = heron (dist (F.T.points 1) (F.T.points 2) ^ 2)
      (dist (F.T.points 2) (F.T.points 0) ^ 2) (dist (F.T.points 1) (F.T.points 0) ^ 2) := by
  let a := F.T.points 2
  let b := F.T.points 0
  let c := F.T.points 1
  have hcos := EuclideanGeometry.law_cos a b c
  rw [dist_comm a c] at hcos
  have h := sin_sq_add_cos_sq (∠ a b c)
  change 4 * (dist a b * dist c b * sin (∠ a b c)) ^ 2 =
    heron (dist c a ^ 2) (dist a b ^ 2) (dist c b ^ 2)
  unfold heron
  linear_combination (4 * dist a b ^ 2 * dist c b ^ 2) * h +
    (dist c a * dist c a - dist a b * dist a b - dist c b * dist c b -
       2 * dist a b * dist c b * cos (∠ a b c)) * hcos

/-- For an acute triangle, a largest squared side at least 2L forces
doubled area at least L. We argue with the algebraic Heron identity. -/
private theorem large_side {x y z L : ℝ} (hL : 0 < L)
    (hy : L ≤ y) (hz : L ≤ z) (hxy : y ≤ x) (hxz : z ≤ x)
    (ha : x < y + z) (hx : 2*L ≤ x) : 4*L^2 ≤ heron x y z := by
  have hu : 0 ≤ y + z - x := by linarith
  by_cases h : y + z - x ≤ 2 * L
  · unfold heron
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 4*z - (y+z-x) by linarith),
      mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 4*L - (y+z-x) by linarith),
      mul_nonneg hu (show 0 ≤ x - 2*L by linarith)]
  · have hy' : y + z - x ≤ y := by linarith
    have hz' : y + z - x ≤ z := by linarith
    unfold heron
    nlinarith only [mul_le_mul hy' hz' hu (hL.le.trans hy),
      pow_le_pow_left₀ (by linarith : 0 ≤ 2*L) (le_of_not_ge h) 2, sq_nonneg L]

private theorem bound_largest {x y z L D : ℝ} (hL : 0 < L)
    (hy : L ≤ y) (hz : L ≤ z) (hxy : y ≤ x) (hxz : z ≤ x)
    (ha : x < y + z) (hD : 0 ≤ D) (hsmall : D < 0.931 * L)
    (hheron : 4 * D^2 = heron x y z) :
    x < 1.28 * L ∧ x ≤ 2 * L - 2 * √(L^2-D^2) := by
  have hx : x < 2 * L := by
    by_contra! hn
    nlinarith [large_side hL hy hz hxy hxz ha hn]
  have h₁ : 4 * L * x - x^2 ≤ 4 * D^2 := by
    rw [hheron]
    unfold heron
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 2*x-y+z by linarith),
      mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 2*x-z+y by linarith)]
  have hsq : 0 ≤ L^2-D^2 := by nlinarith
  have h : √(L^2-D^2) ≤ (2*L-x)/2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  have h' : 0.36*L < √(L^2-D^2) := by
    rw [Real.lt_sqrt (by positivity)]
    nlinarith
  constructor <;> linarith

/-- Lemma 9.2. The three excesses are controlled by the smaller root of
the quadratic obtained from the doubled area. -/
theorem excess_bound {x y z L D : ℝ} (hL : 0 < L)
    (hx : L ≤ x) (hy : L ≤ y) (hz : L ≤ z)
    (ha : x < y + z) (hb : y < x + z) (hc : z < x + y)
    (hD : 0 ≤ D) (hsmall : D < 0.931 * L)
    (hheron : 4 * D^2 = heron x y z) :
    max x (max y z) < 1.28 * L ∧
      0 ≤ x+y+z-3*L ∧ x+y+z-3*L ≤ L - 2 * √(L^2-D^2) := by
  have hd : max x (max y z) < 1.28 * L := by
    rcases le_total x y with hxy | hxy
    · rcases le_total y z with hyz | hyz
      · rw [max_eq_right hyz, max_eq_right (hxy.trans hyz)]
        exact (bound_largest hL hx hy (hxy.trans hyz) hyz hc hD hsmall
          (by rw [hheron]; unfold heron; ring)).1
      · rw [max_eq_left hyz, max_eq_right hxy]
        exact (bound_largest hL hx hz hxy hyz hb hD hsmall
          (by rw [hheron]; unfold heron; ring)).1
    · rcases le_total x z with hxz | hxz
      · rw [max_eq_right (hxy.trans hxz), max_eq_right hxz]
        exact (bound_largest hL hx hy hxz (hxy.trans hxz) hc hD hsmall
          (by rw [hheron]; unfold heron; ring)).1
      · rw [max_eq_left (max_le hxy hxz)]
        exact (bound_largest hL hy hz hxy hxz ha hD hsmall hheron).1
  obtain ⟨h₁, h₂, h₃⟩ := max_lt_iff.mp hd |>.imp id max_lt_iff.mp
  refine ⟨hd, by linarith, ?_⟩
  have h : √(L^2-D^2) ≤ (4*L-x-y-z)/2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · unfold heron at hheron
      nlinarith only [hheron, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
        mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz),
        mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hx)]
  linarith

/-- The positive equilateral apex associated with the oriented edge AB. -/
def apex (a b : ℂ) : ℂ :=
  point ((a.re + b.re)/2 - √3/2 * (b.im - a.im))
    ((a.im + b.im)/2 + √3/2 * (b.re - a.re))

private theorem distance_sq (x y : ℂ) :
    dist x y ^ 2 = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, sq]

private theorem determinant_sq (a b c : ℂ) :
    4 * ((b.re-a.re)*(c.im-a.im) - (b.im-a.im)*(c.re-a.re)) ^ 2 =
    heron (dist b c ^ 2) (dist c a ^ 2) (dist b a ^ 2) := by
  simp only [heron, distance_sq]
  ring

private theorem apex_sq (a b c : ℂ) :
    dist c (apex a b) ^ 2 =
      (dist b c ^ 2 + dist c a ^ 2 + dist b a ^ 2)/2 -
        √3 * ((b.re-a.re)*(c.im-a.im) - (b.im-a.im)*(c.re-a.re)) := by
  simp only [distance_sq, apex, point]
  linear_combination ((b.re-a.re)^2 + (b.im-a.im)^2)/4 * Real.sq_sqrt
    (by norm_num : (0:ℝ) ≤ 3)

/-- The two possible orientations yield the two possible apex positions.
The radius of the resulting neighbourhood depends linearly on the sum
of the excesses, as in (9.5). -/
theorem projection {a b c : ℂ} {D L : ℝ} (hL : 0 < L)
    (hx : L ≤ dist b c ^ 2) (hy : L ≤ dist c a ^ 2) (hz : L ≤ dist b a ^ 2)
    (hD : √3/2 * L ≤ D)
    (hheron : 4*D^2 = heron (dist b c ^ 2) (dist c a ^ 2) (dist b a ^ 2)) :
    let E := dist b c ^ 2 + dist c a ^ 2 + dist b a ^ 2 - 3 * L
    dist c (apex a b) ≤ E / √(3*L) ∨ dist c (apex b a) ≤ E / √(3*L) := by
  let x := dist b c ^ 2
  let y := dist c a ^ 2
  let z := dist b a ^ 2
  let E := x + y + z - 3*L
  have hE : 0 ≤ E := by dsimp [E,x,y,z]; linarith
  have hD₀ : 0 ≤ D := (by positivity : 0 ≤ √3/2 * L).trans hD
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hconj : 3*L ≤ (x+y+z)/2 + √3*D := by
    have h := mul_le_mul_of_nonneg_left hD (Real.sqrt_nonneg 3)
    dsimp [x,y,z]
    nlinarith [congrArg (fun t => t*L) hsq]
  have hprod : ((x+y+z)/2 - √3*D) * ((x+y+z)/2 + √3*D) ≤ E^2 := by
    change 4*D^2 = heron x y z at hheron
    unfold heron at hheron
    have hxy := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    have hyz := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz)
    have hzx := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hx)
    dsimp [E,x,y,z] at hheron ⊢
    nlinarith only [hheron, hxy, hyz, hzx, congrArg (fun t => t*D^2) hsq]
  have hbound (d : ℝ) (hd : 0 ≤ d) (he : d^2 = (x+y+z)/2 - √3*D) :
      d ≤ E / √(3*L) := by
    rw [le_div_iff₀ (by positivity)]
    have hp : (d * √(3*L)) ^ 2 ≤ E ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), he]
      exact (mul_le_mul_of_nonneg_left hconj (by rw [← he]; exact sq_nonneg _)).trans hprod
    nlinarith [mul_nonneg hd (Real.sqrt_nonneg (3*L))]
  have he : ((b.re-a.re)*(c.im-a.im) - (b.im-a.im)*(c.re-a.re)) ^ 2 = D^2 := by
    linarith only [determinant_sq a b c, hheron]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · left
    apply hbound _ dist_nonneg
    dsimp [x,y,z]
    rw [apex_sq, he]
  · right
    apply hbound _ dist_nonneg
    dsimp [x,y,z]
    rw [apex_sq, dist_comm a c, dist_comm c b, dist_comm a b]
    linear_combination √3 * he

/-- Positivity of the numerator in the derivative test of Lemma 9.3.
The count opposite the varying side is arbitrary. -/
theorem derivative_numerator {x y z L p g nx ny nz nmin nmax : ℝ}
    (hL : 0 < L) (hp : 0 < p) (hg : 0 < g)
    (hx : L ≤ x) (hy : L ≤ y) (hz : L ≤ z)
    (hx' : x ≤ 3*L/2) (hy' : y ≤ 3*L/2) (hz' : z ≤ 3*L/2)
    (hmax : nx ≤ nmax) (hmin₁ : nmin ≤ ny) (hmin₂ : nmin ≤ nz)
    (h : 2*g*(nmax - nmin) ≤ p*L) :
    0 < p*(y+z-x) - g/π * (2*nx - ((x+y-z)*ny + (x+z-y)*nz)/x) := by
  have hpos : 0 < x := hL.trans_le hx
  have hnum : 2*nmin ≤ ((x+y-z)*ny + (x+z-y)*nz)/x := by
    apply (le_div_iff₀ hpos).mpr
    linarith only [mul_le_mul_of_nonneg_left hmin₁ (show 0 ≤ x+y-z by linarith),
      mul_le_mul_of_nonneg_left hmin₂ (show 0 ≤ x+z-y by linarith)]
  have hbr := mul_le_mul_of_nonneg_left (show
      2*nx - ((x+y-z)*ny + (x+z-y)*nz)/x ≤ 2*(nmax - nmin) by linarith) hg.le
  have hcost : g/π * (2*nx - ((x+y-z)*ny + (x+z-y)*nz)/x) ≤ p*L/π := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ pi_pos.le
    linarith
  have harea := mul_le_mul_of_nonneg_left (show L/2 ≤ y+z-x by linarith) hp.le
  have hsmall : p*L/π < p*(L/2) := by
    rw [div_lt_iff₀ pi_pos]
    nlinarith [mul_pos (mul_pos hp hL) (show 0 < π - 2 by linarith [pi_gt_three])]
  linarith


/-- A small-branch failure forces an acute triangle, irrespective of which
vertex has the largest grant count. -/
theorem Charge.acute_of_failure (C : Charge) (F : Face) {p L : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hside : L ≤ 4 * F.r ^ 2)
    (hs : C.s₁ < 0.931 * p * L) (hfail : p * F.D < C.value F) :
    ∀ j, F.θ j < π/2 := by
  obtain ⟨i, hi, ht, _⟩ := C.failure_bounds F hp hL hside hs hfail
  exact fun j => (hi j).trans_lt (ht.trans (by linarith [pi_pos]))

private theorem acute_squared {a b c : ℂ} (h : ∠ a b c < π/2)
    (ha : 0 < dist a b) (hc : 0 < dist c b) :
    dist a c ^ 2 < dist a b ^ 2 + dist c b ^ 2 := by
  have hcos : 0 < cos (∠ a b c) :=
    cos_pos_of_mem_Ioo ⟨by linarith [EuclideanGeometry.angle_nonneg a b c, pi_pos], h⟩
  linarith only [EuclideanGeometry.law_cos a b c, mul_pos (mul_pos ha hc) hcos]

/-- Direct connection between the angular test and the short-side
bounds for the middle-centre triangle. -/
theorem Charge.excess_of_failure (C : Charge) (F : Face) {p L : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hside : L ≤ 4 * F.r ^ 2)
    (hs : C.s₁ < 0.931 * p * L) (hfail : p * F.D < C.value F) :
    let x := dist (F.T.points 1) (F.T.points 2) ^ 2
    let y := dist (F.T.points 2) (F.T.points 0) ^ 2
    let z := dist (F.T.points 1) (F.T.points 0) ^ 2
    max x (max y z) < 1.28 * L ∧
      0 ≤ x+y+z-3*L ∧ x+y+z-3*L ≤ L - 2 * √(L^2-F.D^2) := by
  have ha := C.acute_of_failure F hp hL hside hs hfail
  have hd : 0 ≤ F.D := (by positivity : 0 ≤ √3/2 * L).trans (F.area_min hL.le hside)
  have hsmall : F.D < 0.931 * L :=
    lt_of_mul_lt_mul_left (by linarith only [C.constant_bound F, hfail, hs]) hp.le
  have hr := F.hr
  have ht (i j : Fin 3) (h : i ≠ j) : 0 < dist (F.T.points i) (F.T.points j) :=
    lt_of_lt_of_le (by positivity) (F.hside i j h)
  have hb (i j : Fin 3) (h : i ≠ j) : L ≤ dist (F.T.points i) (F.T.points j) ^ 2 := by
    nlinarith [F.hside i j h]
  apply excess_bound hL (hb 1 2 (by decide)) (hb 2 0 (by decide)) (hb 1 0 (by decide))
    _ _ _ hd hsmall F.heron_identity
  · rw [dist_comm (F.T.points 1) (F.T.points 2)]
    exact acute_squared (ha 0) (ht 2 0 (by decide)) (ht 1 0 (by decide))
  · rw [dist_comm (F.T.points 2) (F.T.points 0), dist_comm (F.T.points 1) (F.T.points 2),
      dist_comm (F.T.points 1) (F.T.points 0), add_comm (dist (F.T.points 2) (F.T.points 1) ^ 2)]
    exact acute_squared (ha 1) (ht 0 1 (by decide)) (ht 2 1 (by decide))
  · rw [dist_comm (F.T.points 2) (F.T.points 0)]
    exact acute_squared (ha 2) (ht 1 2 (by decide)) (ht 0 2 (by decide))

theorem Face.projection (F : Face) {L : ℝ} (hL : 0 < L) (hside : L ≤ 4 * F.r ^ 2) :
    let a := F.T.points 0
    let b := F.T.points 1
    let c := F.T.points 2
    let E := dist b c ^ 2 + dist c a ^ 2 + dist b a ^ 2 - 3 * L
    dist c (apex a b) ≤ E / √(3*L) ∨ dist c (apex b a) ≤ E / √(3*L) := by
  have hb (i j : Fin 3) (h : i ≠ j) : L ≤ dist (F.T.points i) (F.T.points j) ^ 2 := by
    nlinarith [F.hside i j h, F.hr]
  exact Interior.projection hL (hb 1 2 (by decide)) (hb 2 0 (by decide))
    (hb 1 0 (by decide)) (F.area_min hL.le hside) F.heron_identity



/-- The squared-side cosine rule and the resulting interior angle. -/
def cosine (x y z : ℝ) : ℝ := (y+z-x)/(2 * √(y*z))
def angle (x y z : ℝ) : ℝ := arccos (cosine x y z)

private theorem heron_pos {x y z L : ℝ} (hL : 0 < L)
    (hx : x ∈ Set.Icc L (3*L/2)) (hy : y ∈ Set.Icc L (3*L/2))
    (hz : z ∈ Set.Icc L (3*L/2)) : 0 < heron x y z := by
  have hx₀ := hL.trans_le hx.1
  have hy₀ := hL.trans_le hy.1
  have hz₀ := hL.trans_le hz.1
  have hxy : y + z - x < 2*y := by linarith [hx.1, hy.1, hz.2]
  have hxz : y + z - x < 2*z := by linarith [hx.1, hy.2, hz.1]
  have h₀ : 0 < y + z - x := by linarith [hx.2, hy.1, hz.1]
  unfold heron
  nlinarith only [mul_lt_mul hxy hxz.le h₀ (by positivity : 0 ≤ 2*y)]

private theorem sine_cosine {x y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (h : 0 < heron x y z) :
    √(1 - cosine x y z ^ 2) = √(heron x y z) / (2 * √(y*z)) ∧
      cosine x y z ≠ -1 ∧ cosine x y z ≠ 1 := by
  have hs : 0 < √(y*z) := by positivity
  have hsq := Real.sq_sqrt (mul_pos hy hz).le
  have hval : 1 - cosine x y z ^ 2 = heron x y z / (2 * √(y*z)) ^ 2 := by
    unfold cosine heron
    field_simp
    linear_combination 4 * hsq
  have hpos : 0 < 1 - cosine x y z ^ 2 := by rw [hval]; positivity
  rw [hval, Real.sqrt_div h.le, Real.sqrt_sq (by positivity)]
  exact ⟨rfl, by intro he; rw [he] at hpos; norm_num at hpos,
    by intro he; rw [he] at hpos; norm_num at hpos⟩

private theorem angle_own {x y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (h : 0 < heron x y z) :
    HasDerivAt (fun u => angle u y z) (1 / √(heron x y z)) x := by
  obtain ⟨hs, h₁, h₂⟩ := sine_cosine hy hz h
  have hd := ((hasDerivAt_id' x).const_sub (y+z)).div_const (2 * √(y*z))
  have hd' := (hasDerivAt_arccos h₁ h₂).comp x hd
  have hv : 0 < √(y*z) := by positivity
  have hH : 0 < √(heron x y z) := by positivity
  convert hd' using 1 <;> try rfl
  rw [hs]
  field_simp

private theorem angle_other {x y z : ℝ} (hx : 0 < x) (hz : 0 < z)
    (h : 0 < heron x y z) :
    HasDerivAt (fun u => angle y u z) (-(x+y-z) / (2 * x * √(heron x y z))) x := by
  have h' : 0 < heron y x z := by convert h using 1; unfold heron; ring
  obtain ⟨hs, h₁, h₂⟩ := sine_cosine hx hz h'
  have hn := ((hasDerivAt_id' x).add_const z).sub_const y
  have hd := (((hasDerivAt_id' x).mul_const z).sqrt (mul_pos hx hz).ne').const_mul 2
  have hdiv := hn.fun_div hd (by positivity)
  have hd' := (hasDerivAt_arccos h₁ h₂).comp x hdiv
  have hv : 0 < √(x*z) := by positivity
  have hH : 0 < √(heron x y z) := by positivity
  have hsq := Real.sq_sqrt (mul_pos hx hz).le
  convert hd' using 1 <;> try rfl
  rw [hs, show heron y x z = heron x y z by unfold heron; ring]
  field_simp
  linear_combination (x - y + z) * hsq

private theorem area_deriv {x y z : ℝ} (h : 0 < heron x y z) :
    HasDerivAt (fun u => √(heron u y z) / 2) ((y+z-x)/(2 * √(heron x y z))) x := by
  have hi := hasDerivAt_id' x
  have hd : HasDerivAt (fun u => heron u y z) (2 * (y+z-x)) x := by
    unfold heron
    convert ((((((hi.const_mul 2).mul_const y).add_const (2*y*z)).add
      (hi.const_mul (2*z))).sub (hi.pow 2)).sub_const (y^2)).sub_const (z^2) using 1
    ring
  convert (hd.sqrt h.ne').div_const 2 using 1
  ring

/-- The comparison function with the counts and correction held fixed. -/
def difference (p g nx ny nz H x y z : ℝ) : ℝ :=
  p * (√(heron x y z) / 2) -
    (g/π * (nx * angle x y z + ny * angle y x z + nz * angle z x y) + H)

theorem difference_deriv {x y z p g nx ny nz H : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (h : 0 < heron x y z) :
    HasDerivAt (fun u => difference p g nx ny nz H u y z)
      ((p*(y+z-x) - g/π * (2*nx - ((x+y-z)*ny + (x+z-y)*nz)/x)) /
        (2 * √(heron x y z))) x := by
  have h' : 0 < heron x z y := by convert h using 1; unfold heron; ring
  have hd := ((area_deriv h).const_mul p).sub
    ((((((angle_own hy hz h).const_mul nx).add ((angle_other hx hz h).const_mul ny)).add
      ((angle_other hx hy h').const_mul nz)).const_mul (g/π)).add_const H)
  have hH : 0 < √(heron x y z) := by positivity
  convert hd using 1 <;> try rfl
  rw [show heron x z y = heron x y z by unfold heron; ring]
  field_simp
  ring

/-- Monotonicity in the first squared side. Permuting the variables
and the counts gives the same result for the other two sides. -/
theorem difference_strictMono {p g nx ny nz H L y z : ℝ}
    (hL : 0 < L) (hp : 0 < p) (hg : 0 < g)
    (hy : y ∈ Set.Icc L (3*L/2)) (hz : z ∈ Set.Icc L (3*L/2))
    (h : 2*g*(max nx (max ny nz) - min nx (min ny nz)) ≤ p*L) :
    StrictMonoOn (fun x => difference p g nx ny nz H x y z) (Set.Icc L (3*L/2)) := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc L (3*L/2)) :=
    difference_deriv (p := p) (g := g) (nx := nx) (ny := ny) (nz := nz) (H := H)
      (hL.trans_le hx.1) (hL.trans_le hy.1) (hL.trans_le hz.1) (heron_pos hL hx hy hz)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    have hpos := heron_pos hL hx' hy hz
    exact div_pos (derivative_numerator hL hp hg hx'.1 hy.1 hz.1 hx'.2 hy.2 hz.2
      (le_max_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) h) (by positivity)

private theorem rotate_difference (p g nx ny nz H x y z : ℝ) :
    difference p g nx ny nz H x y z = difference p g ny nz nx H y z x := by
  have ha (a b c : ℝ) : angle a b c = angle a c b := by
    unfold angle cosine
    rw [add_comm b c, mul_comm b c]
  unfold difference
  rw [show heron x y z = heron y z x by unfold heron; ring, ha y x z, ha z x y, ha x y z]
  ring

/-- A negative difference at a point of the cube implies a negative
difference at any simultaneous lower bounds for the squared sides. -/
theorem difference_lower {p g nx ny nz H L x y z a b c : ℝ}
    (hL : 0 < L) (hp : 0 < p) (hg : 0 < g)
    (hx : x ∈ Set.Icc L (3*L/2)) (hy : y ∈ Set.Icc L (3*L/2))
    (hz : z ∈ Set.Icc L (3*L/2)) (ha : a ∈ Set.Icc L (3*L/2))
    (hb : b ∈ Set.Icc L (3*L/2)) (hc : c ∈ Set.Icc L (3*L/2))
    (hax : a ≤ x) (hby : b ≤ y) (hcz : c ≤ z)
    (h : 2*g*(max nx (max ny nz) - min nx (min ny nz)) ≤ p*L) :
    difference p g nx ny nz H a b c ≤ difference p g nx ny nz H x y z := by
  have h₁ : 2*g*(max ny (max nz nx) - min ny (min nz nx)) ≤ p*L := by
    simpa only [max_assoc, max_comm, max_left_comm, min_assoc, min_comm, min_left_comm] using h
  have h₂ : 2*g*(max nz (max nx ny) - min nz (min nx ny)) ≤ p*L := by
    simpa only [max_assoc, max_comm, max_left_comm, min_assoc, min_comm, min_left_comm] using h
  calc
    _ ≤ difference p g nx ny nz H x b c :=
      (difference_strictMono hL hp hg hb hc h).monotoneOn ha hx hax
    _ ≤ difference p g nx ny nz H x y c := by
      rw [rotate_difference, rotate_difference p g nx ny nz H x y c]
      exact (difference_strictMono hL hp hg hc hx h₁).monotoneOn hb hy hby
    _ ≤ _ := by
      rw [rotate_difference, rotate_difference p g nx ny nz H x y z,
        rotate_difference, rotate_difference p g ny nz nx H y z x]
      exact (difference_strictMono hL hp hg hx hy h₂).monotoneOn hc hz hcz


private theorem angle_of_sides (a b c : ℂ) (h : dist a b ≠ 0) (h' : dist c b ≠ 0) :
    angle (dist a c ^ 2) (dist a b ^ 2) (dist c b ^ 2) = ∠ a b c := by
  have hc := EuclideanGeometry.law_cos a b c
  have h₁ := EuclideanGeometry.angle_nonneg a b c
  have h₂ := EuclideanGeometry.angle_le_pi a b c
  unfold angle cosine
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg dist_nonneg dist_nonneg)]
  rw [show (dist a b ^ 2 + dist c b ^ 2 - dist a c ^ 2)/(2*(dist a b * dist c b)) =
        cos (∠ a b c) from (div_eq_iff (mul_ne_zero (by norm_num) (mul_ne_zero h h'))).mpr
      (by linarith only [hc])]
  exact arccos_cos h₁ h₂

/-- The monotonicity comparison is an actual lower bound on the
difference between area and charge for a failing middle triangle. -/
theorem Charge.lower_test (C : Charge) (F : Face) {p L : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hside : L ≤ 4 * F.r ^ 2)
    (hs : C.s₁ < 0.931 * p * L) (hcount : 2*C.g*(C.n 0 - C.n 2) ≤ p*L)
    {a b c : ℝ} (ha : L ≤ a) (hb : L ≤ b) (hc : L ≤ c)
    (ha' : a ≤ dist (F.T.points 1) (F.T.points 2) ^ 2)
    (hb' : b ≤ dist (F.T.points 2) (F.T.points 0) ^ 2)
    (hc' : c ≤ dist (F.T.points 1) (F.T.points 0) ^ 2)
    (htest : 0 ≤ difference p C.g (C.n 0) (C.n 1) (C.n 2) (C.H - C.k) a b c) :
    C.value F ≤ p * F.D := by
  by_contra! hfail
  let x := dist (F.T.points 1) (F.T.points 2) ^ 2
  let y := dist (F.T.points 2) (F.T.points 0) ^ 2
  let z := dist (F.T.points 1) (F.T.points 0) ^ 2
  obtain ⟨hmax, _⟩ := C.excess_of_failure F hp hL hside hs hfail
  obtain ⟨hx, hy, hz⟩ := (max_lt_iff.mp hmax).imp id max_lt_iff.mp
  have hbound (i j : Fin 3) (h : i ≠ j) : L ≤ dist (F.T.points i) (F.T.points j) ^ 2 := by
    nlinarith [F.hside i j h, F.hr]
  have hx' : x ∈ Set.Icc L (3*L/2) := ⟨hbound 1 2 (by decide), by dsimp [x]; linarith⟩
  have hy' : y ∈ Set.Icc L (3*L/2) := ⟨hbound 2 0 (by decide), by dsimp [y]; linarith⟩
  have hz' : z ∈ Set.Icc L (3*L/2) := ⟨hbound 1 0 (by decide), by dsimp [z]; linarith⟩
  have hh : 2*C.g*(max (C.n 0) (max (C.n 1) (C.n 2)) - min (C.n 0) (min (C.n 1) (C.n 2))) ≤ p*L := by
    rw [max_eq_left C.n₁₂, min_eq_right C.n₁₂, max_eq_left C.n₀₁, min_eq_right (C.n₁₂.trans C.n₀₁)]
    exact hcount
  have h := htest.trans (difference_lower hL hp C.hg hx' hy' hz'
    ⟨ha, ha'.trans hx'.2⟩ ⟨hb, hb'.trans hy'.2⟩ ⟨hc, hc'.trans hz'.2⟩ ha' hb' hc' hh)
  have hd : 0 ≤ F.D := (by positivity : 0 ≤ √3/2 * L).trans (F.area_min hL.le hside)
  have harea : √(heron x y z) = 2 * F.D := by
    rw [← F.heron_identity, show 4*F.D^2 = (2*F.D)^2 by ring, Real.sqrt_sq (by positivity)]
  have h₀ : angle x y z = F.θ 0 := by
    dsimp [x,y,z]
    rw [dist_comm (F.T.points 1) (F.T.points 2), angle_of_sides _ _ _ (dist_ne_zero.mpr (F.T.independent.injective.ne (by decide)))
      (dist_ne_zero.mpr (F.T.independent.injective.ne (by decide)))]
    rfl
  have h₁ : angle y x z = F.θ 1 := by
    dsimp [x,y,z]
    rw [dist_comm (F.T.points 2) (F.T.points 0), dist_comm (F.T.points 1) (F.T.points 2),
      dist_comm (F.T.points 1) (F.T.points 0), show angle (dist (F.T.points 0) (F.T.points 2) ^ 2) (dist (F.T.points 2) (F.T.points 1) ^ 2)
          (dist (F.T.points 0) (F.T.points 1) ^ 2) = angle (dist (F.T.points 0) (F.T.points 2) ^ 2)
          (dist (F.T.points 0) (F.T.points 1) ^ 2) (dist (F.T.points 2) (F.T.points 1) ^ 2) by
          unfold angle cosine; ring_nf,
      angle_of_sides _ _ _ (dist_ne_zero.mpr (F.T.independent.injective.ne (by decide)))
      (dist_ne_zero.mpr (F.T.independent.injective.ne (by decide)))]
    rfl
  have h₂ : angle z x y = F.θ 2 := by
    dsimp [x,y,z]
    rw [dist_comm (F.T.points 2) (F.T.points 0), angle_of_sides _ _ _ (dist_ne_zero.mpr (F.T.independent.injective.ne (by decide)))
      (dist_ne_zero.mpr (F.T.independent.injective.ne (by decide)))]
    rfl
  unfold difference at h
  rw [harea, h₀, h₁, h₂] at h
  unfold value at hfail
  linarith only [h, hfail, show C.g * (C.n 0 * F.θ 0 + C.n 1 * F.θ 1 + C.n 2 * F.θ 2) / π =
    C.g/π * (C.n 0 * F.θ 0 + C.n 1 * F.θ 1 + C.n 2 * F.θ 2) by ring]

end
end GlobalOptimality.Interior
