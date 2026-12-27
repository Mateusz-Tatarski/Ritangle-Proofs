import GlobalOptimality.MixedTwo

/-! # Equal comparison circles with an auxiliary vertex

A real edge retains its full length after the middle radii have been
reduced. This improves the lower bound on the angle at the free vertex.
When a real angle is large we use the product of the two incident sides
instead of the equilateral area estimate.
-/

namespace GlobalOptimality.Mixed
open Real
open scoped EuclideanGeometry
noncomputable section
set_option maxHeartbeats 800000

/-- Triangle geometry shared by all the local tests. -/
structure Geometry where
  T : Affine.Triangle ℝ ℂ
  θ : Fin 3 → ℝ
  D : ℝ
  ang : ∀ i, θ i = ∠ (T.points (i+1)) (T.points i) (T.points (i+2))
  range : ∀ i, θ i ∈ Set.Ioo 0 π
  total : ∑ i, θ i = π
  area : ∀ i, D = dist (T.points (i+2)) (T.points i) *
      dist (T.points (i+1)) (T.points i) * sin (θ i)

theorem sum_three (a : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, a l = a i + a j + a k := by
  have h : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
    ext l
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    omega
  rw [h,Finset.sum_insert (by simp [hij,hik]),Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton,add_assoc]

namespace Geometry

variable (F : Geometry)

abbrev x (i : Fin 3) := F.T.points i

theorem angle {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    F.θ i = ∠ (F.x j) (F.x i) (F.x k) := by
  rw [F.ang]
  rcases (show j = i+1 ∧ k = i+2 ∨ j = i+2 ∧ k = i+1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact EuclideanGeometry.angle_comm _ _ _

theorem angles {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    F.θ i + F.θ j + F.θ k = π := (sum_three _ hij hik hjk).symm.trans F.total

theorem twice {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    F.D = dist (F.x i) (F.x j) * dist (F.x i) (F.x k) * sin (F.θ i) := by
  rw [F.area i,dist_comm (F.x i),dist_comm (F.x i)]
  rcases (show j = i+1 ∧ k = i+2 ∨ j = i+2 ∧ k = i+1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [mul_comm (dist (F.T.points (i+2)) (F.T.points i))]
  rfl

theorem radius {o : ℂ} {a : ℝ} (h : ∀ i, dist o (F.x i) = a) : F.T.circumradius = a := by
  symm
  apply F.T.eq_circumradius_of_dist_eq (p := o)
  · rw [F.T.affineSpan_eq_top Complex.finrank_real_complex]
    exact AffineSubspace.mem_top ℝ ℂ _
  · exact fun i => (dist_comm _ _).trans (h i)

theorem equilateral {a : ℝ} (ha : 0 < a) (hρ : F.T.circumradius ≤ 2*a)
    (hsep : ∀ i j, i ≠ j → 2*a ≤ dist (F.x i) (F.x j)) : 2*√3*a^2 ≤ F.D := by
  have h₁ := hsep 0 1 (by decide)
  have h₂ : dist (F.x 0) F.T.circumcenter = F.T.circumradius := F.T.dist_circumcenter_eq_circumradius _
  have h₃ : dist (F.x 1) F.T.circumcenter = F.T.circumradius := F.T.dist_circumcenter_eq_circumradius _
  refine Collar.equal_face F.T ha (s := F.T.circumradius-a)
    (by linarith [dist_triangle_right (F.x 0) (F.x 1) F.T.circumcenter])
    (by linarith) F.T.circumcenter (fun i => ?_) hsep F.θ F.ang F.range F.total F.area
  rw [dist_comm,F.T.dist_circumcenter_eq_circumradius]
  ring

theorem minimum {a : ℝ} (ha : 0 < a) (hρ : F.T.circumradius ≤ 2*a)
    (hsep : ∀ i j, i ≠ j → 2*a ≤ dist (F.x i) (F.x j)) (i : Fin 3) : π/6 ≤ F.θ i := by
  have he := F.T.dist_div_sin_angle_eq_two_mul_circumradius
    (show i+1 ≠ i by omega) (show i+1 ≠ i+2 by omega) (show i ≠ i+2 by omega)
  rw [← F.ang i] at he
  have hsin := sin_pos_of_pos_of_lt_pi (F.range i).1 (F.range i).2
  have h₁ := (div_eq_iff hsin.ne').mp he
  have h₂ := hsep (i+1) (i+2) (by omega)
  have h₃ : 1/2 ≤ sin (F.θ i) := by
    apply le_of_mul_le_mul_left _ ha
    unfold x at h₂
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right hρ hsin.le]
  by_contra! hn
  have ht := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [(F.range i).1,pi_pos])
      (by linarith [pi_pos] : π/6 ≤ π/2) hn
  rw [sin_pi_div_six] at ht
  linarith

private theorem steep {t : ℝ} (hl : 70*π/180 ≤ t) (hu : t ≤ 116*π/180) :
    0.89 ≤ sin t := by
  rw [← cos_pi_div_two_sub]
  have h : |π/2-t| ≤ 0.46 := abs_le.mpr (by constructor <;> linarith [pi_lt_d6,pi_pos])
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h₂
  linarith [one_sub_sq_div_two_le_cos (x := π/2-t)]

theorem single {r W : ℝ} {b : Scale} (hr : 0 < r) (hW : 0 ≤ W) (hW' : W ≤ b.top)
    (hρ : F.T.circumradius ≤ 2*(b.base*r))
    (hsep : ∀ i j, i ≠ j → 2*(b.base*r) ≤ dist (F.x i) (F.x j))
    {t : ℝ} (ht : t ≤ 2*π/3) : r^2*W*t/π ≤ F.D := by
  have hb := b.bounds
  have hpos : 0 < (b.base:ℝ) := by linarith [hb.1]
  apply le_trans _ (F.equilateral (by positivity) hρ hsep)
  have hu : W*(2/3) ≤ 2*√3*(b.base:ℝ)^2 := by
    have hsq := pow_le_pow_left₀ (by norm_num) hb.1 2
    linarith only [hW'.trans hb.2.2.1, hsq,
      mul_le_mul_of_nonneg_right Collar.sqrt_bounds.1 (sq_nonneg (b.base:ℝ))]
  apply (div_le_iff₀ pi_pos).mpr
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ r^2*W by positivity),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ r^2*π by positivity)]

private theorem high {r W : ℝ} (hr : 0 < r) (hW : 0 ≤ W) (hW' : W ≤ 3.81)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : 2*r ≤ dist (F.x i) (F.x j)) (hik' : 2*((177/200)*r) ≤ dist (F.x i) (F.x k))
    (hi : F.θ j ≤ F.θ i) (hi' : π/3 ≤ F.θ i) (hj : π/6 ≤ F.θ j)
    (hk : 34*π/180 ≤ F.θ k) : r^2*W*(F.θ i+F.θ j)/π ≤ F.D := by
  have hsum := F.angles hij hik hjk
  have ha := mul_le_mul hij' hik' (by positivity) dist_nonneg
  rw [F.twice hij hik hjk]
  apply (div_le_iff₀ pi_pos).mpr
  have hc : W*(F.θ i+F.θ j) ≤ (2*(2*0.885))*sin (F.θ i)*π := by
    rcases le_total (F.θ i) (70*π/180) with h|h
    · have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
        (show F.θ i ≤ π/2 by linarith [pi_pos]) hi'
      linarith only [mul_le_mul_of_nonneg_left (show F.θ i+F.θ j ≤ 140*π/180 by linarith) hW,
        mul_le_mul_of_nonneg_right hW' pi_pos.le,
        mul_le_mul_of_nonneg_right (Interior.sin_60.le.trans hs) pi_pos.le,pi_pos]
    have hs := steep h (by linarith)
    linarith only [mul_le_mul_of_nonneg_left (show F.θ i+F.θ j ≤ 146*π/180 by linarith) hW,
      mul_le_mul_of_nonneg_right hW' pi_pos.le, mul_le_mul_of_nonneg_right hs pi_pos.le,pi_pos]
  have hs := sin_pos_of_pos_of_lt_pi (F.range i).1 (F.range i).2
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg r),
    mul_le_mul_of_nonneg_right ha (show 0 ≤ sin (F.θ i)*π by positivity)]

theorem two {r W : ℝ} {b : Scale} (hr : 0 < r) (hW : 0 ≤ W) (hW' : W ≤ b.top)
    (hρ : F.T.circumradius ≤ 2*(b.base*r))
    (hsep : ∀ i j, i ≠ j → 2*(b.base*r) ≤ dist (F.x i) (F.x j))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : 2*r ≤ dist (F.x i) (F.x j)) :
    r^2*W*(F.θ i+F.θ j)/π ≤ F.D := by
  have hpos : 0 < (b.base:ℝ) := by linarith [b.bounds.1]
  have hmin := F.minimum (by positivity) hρ hsep
  have hsum := F.angles hij hik hjk
  cases b with
  | wide =>
    apply le_trans _ (F.equilateral (by positivity) hρ hsep)
    norm_num [Scale.base,Scale.top] at hW' ⊢
    apply (div_le_iff₀ pi_pos).mpr
    linarith only [mul_le_mul_of_nonneg_left
      (show F.θ i+F.θ j ≤ 5*π/6 by linarith [hmin k]) (show 0 ≤ r^2*W by positivity),
      mul_le_mul_of_nonneg_right hW' (show 0 ≤ r^2*π by positivity),
      mul_le_mul_of_nonneg_right Collar.sqrt_bounds.1 (show 0 ≤ r^2*π by positivity),
      mul_pos (sq_pos_of_pos hr) pi_pos]
  | weighted =>
    by_cases he : F.θ i+F.θ j ≤ 2*π/3
    · exact F.single hr hW hW' hρ hsep he
    norm_num [Scale.base,Scale.top] at hρ hsep hW'
    have hk : 34*π/180 ≤ F.θ k := by
      rw [F.angle hik.symm hjk.symm hij]
      exact Interior.α_ge.le.trans (Interior.angle_lower_bound F.T hr (by linarith) hik hij hjk.symm hij')
    rcases le_total (F.θ j) (F.θ i) with h|h
    · exact F.high hr hW (by linarith) hij hik hjk hij' (hsep _ _ hik) h (by linarith) (hmin j) hk
    rw [add_comm (F.θ i)]
    rw [dist_comm] at hij'
    exact F.high hr hW (by linarith) hij.symm hjk hik hij' (hsep _ _ hjk) h (by linarith) (hmin i) hk

end Geometry

end
end GlobalOptimality.Mixed
