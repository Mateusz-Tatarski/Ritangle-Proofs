import GlobalOptimality.ExcessAngles
import GlobalOptimality.MixedLabels
import GlobalOptimality.NearCore

/-! # Near-equilateral faces in arbitrary order

Lengths may be in physical or mesh units. The three variables x, y, z
are the excesses of the squared sides over L. Angles are fractions of π.
-/

namespace GlobalOptimality.Interior
open Real Mixed
open scoped EuclideanGeometry
noncomputable section
set_option maxHeartbeats 1000000

theorem Near.area {L x y z D a b c : ℝ} (F : Near L x y z D a b c) :
    4*D^2 = heron (L+x) (L+y) (L+z) := F.area_eq

private theorem cosine_law (a b c : ℂ) :
    2*(dist a b*dist a c)*cos (∠ b a c) =
      dist a b^2+dist a c^2-dist b c^2 := by
  have h := EuclideanGeometry.law_cos b a c
  rw [dist_comm b a,dist_comm c a] at h
  linarith

private theorem identity (a b c : ℂ) {D : ℝ}
    (hd : D = dist a b*dist a c*sin (∠ b a c)) :
    4*D^2 = heron (dist b c^2) (dist a c^2) (dist a b^2) := by
  have h := cosine_law a b c
  rw [hd]
  unfold heron
  linear_combination (4*dist a b^2*dist a c^2) * sin_sq_add_cos_sq (∠ b a c) -
    (2*(dist a b*dist a c)*cos (∠ b a c) + dist a b^2 + dist a c^2 - dist b c^2)*h

namespace Local

variable (F : Geometry) {L : ℝ} (hL : 0 < L)
    (hs : ∀ i j, i ≠ j → L ≤ dist (F.x i) (F.x j)^2)
    (hmin : ∀ i, α ≤ F.θ i)
    (hd : F.D < 0.931*L)

include hL hs hmin hd

theorem small_angle (i : Fin 3) : F.θ i < 73*π/180 := by
  let j := i+1
  let k := i+2
  have hij : i ≠ j := by unfold j;omega
  have hik : i ≠ k := by unfold k;omega
  have hjk : j ≠ k := by unfold j k;omega
  have hm : F.θ i ≤ π-2*α := by linarith only [F.angles hij hik hjk,hmin j,hmin k]
  by_contra! ht
  have hp : L ≤ dist (F.x i) (F.x j)*dist (F.x i) (F.x k) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq L]
    exact mul_le_mul (hs i j hij) (hs i k hik) hL.le (sq_nonneg _)
  rw [F.twice hij hik hjk] at hd
  have h := mul_le_mul hp (sine_far ht hm) (by norm_num) (by positivity)
  linarith

theorem acute {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    dist (F.x j) (F.x k)^2 < dist (F.x i) (F.x j)^2 + dist (F.x i) (F.x k)^2 := by
  have ht := small_angle F hL hs hmin hd i
  have hc := cosine_law (F.x i) (F.x j) (F.x k)
  rw [← F.angle hij hik hjk] at hc
  have hp := cos_pos_of_mem_Ioo (show F.θ i ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [(F.range i).1,pi_pos],by linarith [pi_pos]⟩)
  have hx := dist_pos.mpr (F.T.independent.injective.ne hij)
  have hy := dist_pos.mpr (F.T.independent.injective.ne hik)
  unfold Geometry.x at hc ⊢
  linarith only [hc,mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (mul_pos hx hy)) hp]

theorem near (hl : √3/2*L ≤ F.D) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Near L (dist (F.x j) (F.x k)^2-L) (dist (F.x i) (F.x k)^2-L)
      (dist (F.x i) (F.x j)^2-L) F.D (F.θ i/π) (F.θ j/π) (F.θ k/π) := by
  have hh := F.twice hij hik hjk
  rw [F.angle hij hik hjk] at hh
  have hheron := identity _ _ _ hh
  have ha := acute F hL hs hmin hd hij hik hjk
  have hb := acute F hL hs hmin hd hij.symm hjk hik
  have hc := acute F hL hs hmin hd hik.symm hjk.symm hij
  rw [dist_comm (F.x j) (F.x i)] at hb
  rw [dist_comm (F.x k) (F.x i),dist_comm (F.x k) (F.x j)] at hc
  have hD : 0 ≤ F.D := (show 0 ≤ √3/2*L by positivity).trans hl
  have hu := (excess_bound hL (hs _ _ hjk) (hs _ _ hik) (hs _ _ hij) (by linarith) (by linarith)
    (by linarith) hD hd hheron).2.2
  have hsq : 0.36*L ≤ √(L^2-F.D^2) := by
    rw [Real.le_sqrt (by positivity) (by nlinarith)]
    nlinarith [pow_le_pow_left₀ hD hd.le 2]
  have hsum : dist (F.x j) (F.x k)^2 + dist (F.x i) (F.x k)^2 +
      dist (F.x i) (F.x j)^2 ≤ 3.28*L := by linarith
  have hg (s u v : Fin 3) (hsu : s ≠ u) (hsv : s ≠ v) (huv : u ≠ v)
      (he : dist (F.x s) (F.x u)^2 + dist (F.x s) (F.x v)^2 ≤ 3*L) :
      L/3-0.092*(dist (F.x s) (F.x u)^2 + dist (F.x s) (F.x v)^2 + dist (F.x u) (F.x v)^2 - 3*L)
        + 0.262*(dist (F.x u) (F.x v)^2-L) ≤ L*(F.θ s/π) := by
    apply angular_excess hL (dist_pos.mpr (F.T.independent.injective.ne hsu))
      (dist_pos.mpr (F.T.independent.injective.ne hsv)) (hs _ _ hsu) (hs _ _ hsv) (hs _ _ huv) he
      (F.range s).1.le (by linarith [small_angle F hL hs hmin hd s,pi_pos])
    · rw [F.angle hsu hsv huv]
      exact cosine_law .. 
    rw [← F.twice hsu hsv huv]
    exact hd.le
  refine ⟨hL,sub_nonneg.mpr (hs _ _ hjk),sub_nonneg.mpr (hs _ _ hik),
    sub_nonneg.mpr (hs _ _ hij),by linarith,by simpa only [heron,add_sub_cancel] using hheron,
    hl,hd,?_,?_,?_,?_⟩
  · rw [← add_div,← add_div,F.angles hij hik hjk,div_self pi_ne_zero]
  · linarith only [hg _ _ _ hij hik hjk (by linarith [hs _ _ hjk])]
  · have h := hg _ _ _ hij.symm hjk hik (by rw [dist_comm (F.x j) (F.x i)];linarith [hs _ _ hik])
    rw [dist_comm (F.x j) (F.x i)] at h
    linarith only [h]
  · have h := hg _ _ _ hik.symm hjk.symm hij (by
      rw [dist_comm (F.x k) (F.x i),dist_comm (F.x k) (F.x j)];linarith [hs _ _ hij])
    rw [dist_comm (F.x k) (F.x i),dist_comm (F.x k) (F.x j)] at h
    linarith only [h]

end Local
end
end GlobalOptimality.Interior
