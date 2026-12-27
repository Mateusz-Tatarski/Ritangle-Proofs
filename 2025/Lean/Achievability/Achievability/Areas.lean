module

public import Achievability.Geometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Areas
Lebesgue measure of grid squares and the inner/outer disc area comparison.
-/

open MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace Achievability

noncomputable section

def rectangle (w h : ℝ) (c : ℂ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹'
    (Ico (c.re-w/2) (c.re+w/2) ×ˢ Ico (c.im-h/2) (c.im+h/2))

theorem rectangle_measurable (w h : ℝ) (c : ℂ) : MeasurableSet (rectangle w h c) :=
  (measurableSet_Ico.prod measurableSet_Ico).preimage Complex.measurableEquivRealProd.measurable

theorem rectangle_volume {w h : ℝ} (hw : 0 ≤ w) (_hh : 0 ≤ h) (c : ℂ) :
    volume (rectangle w h c) = ENNReal.ofReal (w*h) := by
  rw [rectangle, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet]
  change (volume.prod volume) (_ ×ˢ _) = _
  rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_mul]
  · congr 1; ring
  · linarith

theorem rectangle_dist {w h : ℝ} {c z : ℂ} (hz : z ∈ rectangle w h c) :
    dist z c ^ 2 ≤ (w/2)^2 + (h/2)^2 := by
  change (c.re-w/2 ≤ z.re ∧ z.re < c.re+w/2) ∧
    (c.im-h/2 ≤ z.im ∧ z.im < c.im+h/2) at hz
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := hz
  have he : dist z c ^ 2 = (z.re-c.re)^2+(z.im-c.im)^2 := by
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    change (z.re-c.re)*(z.re-c.re)+(z.im-c.im)*(z.im-c.im) = _
    ring
  nlinarith [mul_nonneg (show 0 ≤ w/2-(z.re-c.re) by linarith)
      (show 0 ≤ w/2+(z.re-c.re) by linarith),
    mul_nonneg (show 0 ≤ h/2-(z.im-c.im) by linarith)
      (show 0 ≤ h/2+(z.im-c.im) by linarith)]

theorem metric_ball_area (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball c r) = ENNReal.ofReal (Real.pi*r^2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1
  exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm

theorem metric_closedBall_area (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (Real.pi*r^2) := by
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hr, mul_comm,
    ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1
  exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm

theorem union_rectangle_volume {ι : Type*} (s : Finset ι) (f : ι → ℂ) {w h : ℝ}
    (hw : 0 ≤ w) (hh : 0 ≤ h)
    (hd : (↑s : Set ι).PairwiseDisjoint (fun i => rectangle w h (f i))) :
    volume (⋃ i ∈ s, rectangle w h (f i)) = ENNReal.ofReal ((s.card : ℝ)* (w*h)) := by
  rw [measure_biUnion_finset hd (fun i _ => rectangle_measurable w h (f i))]
  simp_rw [rectangle_volume hw hh]
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ s.card)]
  simp

theorem grid_rectangle_disjoint (z t : ℤ × ℤ) (h : z ≠ t) :
    Disjoint (rectangle 1 1 (grid z.1 z.2)) (rectangle 1 1 (grid t.1 t.2)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  change ((_ : ℝ) ≤ p.re ∧ p.re < _) ∧ ((_ : ℝ) ≤ p.im ∧ p.im < _) at hp hq
  simp only [grid, point] at hp hq
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hp
  obtain ⟨⟨h5,h6⟩,⟨h7,h8⟩⟩ := hq
  apply h
  apply Prod.ext
  · by_contra hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · have hh' : (z.1 : ℝ)+1 ≤ t.1 := by exact_mod_cast (show z.1+1 ≤ t.1 by omega)
      linarith
    · have hh' : (t.1 : ℝ)+1 ≤ z.1 := by exact_mod_cast (show t.1+1 ≤ z.1 by omega)
      linarith
  · by_contra hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · have hh' : (z.2 : ℝ)+1 ≤ t.2 := by exact_mod_cast (show z.2+1 ≤ t.2 by omega)
      linarith
    · have hh' : (t.2 : ℝ)+1 ≤ z.2 := by exact_mod_cast (show t.2+1 ≤ z.2 by omega)
      linarith


/-- The half-open unit squares of integer sites cover the plane. -/
theorem grid_rectangle_cover (p : ℂ) : ∃ z : ℤ × ℤ, p ∈ rectangle 1 1 (grid z.1 z.2) := by
  let x := ⌊p.re+1/2⌋
  let y := ⌊p.im+1/2⌋
  refine ⟨(x,y), ?_⟩
  change ((_ : ℝ) ≤ p.re ∧ p.re < _) ∧ ((_ : ℝ) ≤ p.im ∧ p.im < _)
  simp only [grid, point]
  have hx := Int.floor_le (p.re+1/2)
  have hx' := Int.lt_floor_add_one (p.re+1/2)
  have hy := Int.floor_le (p.im+1/2)
  have hy' := Int.lt_floor_add_one (p.im+1/2)
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private def squares (s : Finset (ℤ × ℤ)) : Set ℂ :=
  ⋃ z ∈ s, rectangle 1 1 (grid z.1 z.2)

private theorem mem_squares {s : Finset (ℤ × ℤ)} {x : ℂ} :
    x ∈ squares s ↔ ∃ z ∈ s, x ∈ rectangle 1 1 (grid z.1 z.2) := by
  simp [squares]

private theorem squares_measurable (s : Finset (ℤ × ℤ)) : MeasurableSet (squares s) := by
  exact MeasurableSet.iUnion (fun z => MeasurableSet.iUnion (fun _ : z ∈ s =>
    rectangle_measurable 1 1 (grid z.1 z.2)))

private theorem squares_area (s : Finset (ℤ × ℤ)) :
    volume (squares s) = ENNReal.ofReal (s.card : ℝ) := by
  unfold squares
  simpa using union_rectangle_volume s (fun z => grid z.1 z.2)
    (w := 1) (h := 1) (by norm_num) (by norm_num)
    (fun i _ j _ hij => grid_rectangle_disjoint i j hij)

private theorem unit_square_dist {p : ℂ} {z : ℤ × ℤ}
    (hp : p ∈ rectangle 1 1 (grid z.1 z.2)) :
    dist p (grid z.1 z.2) < 1 := by
  have h := rectangle_dist hp
  nlinarith [dist_nonneg (x := p) (y := grid z.1 z.2)]

/-- The paper's single area comparison, implemented by lifting one square
per deleted site class to the plane. The chosen lifts include every site
strictly in the large disc and one lift of each repair site. -/
theorem square_sandwich (u repairs : Finset (ℤ × ℤ)) {R : ℝ} (hR : 1 ≤ R)
    (hsub : repairs ⊆ u)
    (hinner : ∀ z : ℤ × ℤ, dist (grid z.1 z.2) 0 < R → z ∈ u)
    (houter : ∀ z ∈ u, dist (grid z.1 z.2) 0 < R+6)
    (hrepair : ∀ z ∈ repairs, R < dist (grid z.1 z.2) 0) :
    Real.pi*(R-1)^2 + (repairs.card : ℝ) ≤ (u.card : ℝ) ∧
      (u.card : ℝ) ≤ Real.pi*(R+7)^2 := by
  have hi : Metric.closedBall (0:ℂ) (R-1) ⊆ squares u := by
    intro p hp
    obtain ⟨z,hz⟩ := grid_rectangle_cover p
    have hd := unit_square_dist hz
    have hdist := Metric.mem_closedBall.mp hp
    have ht := dist_triangle (grid z.1 z.2) p 0
    rw [dist_comm (grid z.1 z.2) p] at ht
    exact mem_squares.mpr ⟨z,hinner z (by linarith),hz⟩
  have hr : squares repairs ⊆ squares u := by
    intro p hp
    obtain ⟨z,hz,hp⟩ := mem_squares.mp hp
    exact mem_squares.mpr ⟨z,hsub hz,hp⟩
  have hd : Disjoint (Metric.closedBall (0:ℂ) (R-1)) (squares repairs) := by
    rw [Set.disjoint_left]
    intro p hp hp'
    obtain ⟨z,hz,hpz⟩ := mem_squares.mp hp'
    have hb := unit_square_dist hpz
    have hc := Metric.mem_closedBall.mp hp
    have ht := dist_triangle (grid z.1 z.2) p 0
    rw [dist_comm (grid z.1 z.2) p] at ht
    linarith [hrepair z hz]
  have hlo := measure_mono (μ := volume) (union_subset hi hr)
  rw [measure_union hd (squares_measurable repairs),
    metric_closedBall_area _ (by linarith), squares_area, squares_area,
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hlo
  have houter' : squares u ⊆ Metric.ball (0:ℂ) (R+7) := by
    intro p hp
    obtain ⟨z,hz,hpz⟩ := mem_squares.mp hp
    exact Metric.mem_ball.mpr (by
      linarith [unit_square_dist hpz, houter z hz, dist_triangle p (grid z.1 z.2) 0])
  have hhi := measure_mono (μ := volume) houter'
  rw [squares_area, metric_ball_area _ (by linarith)] at hhi
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlo,
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hhi⟩

end

end Achievability

end
