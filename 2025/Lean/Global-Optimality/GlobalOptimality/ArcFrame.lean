module

public import GlobalOptimality.ArcBins

@[expose] public section

namespace GlobalOptimality.MovingArc

open Real Complex
open scoped ComplexConjugate

noncomputable section

def ray (θ : ℝ) : ℂ := point (Real.cos θ) (Real.sin θ)

theorem ray_norm (θ : ℝ) : ‖ray θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
  change Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ = 1^2
  nlinarith [Real.cos_sq_add_sin_sq θ]

theorem ray_mul (x y : ℝ) : ray (x+y) = ray x * ray y := by
  apply Complex.ext <;> simp [ray, point, Real.cos_add, Real.sin_add, Complex.mul_re, Complex.mul_im]
  ring

theorem ray_conj (x : ℝ) : ray (-x) = conj (ray x) := by
  apply Complex.ext <;> simp [ray, point, Real.cos_neg, Real.sin_neg]

theorem ray_neg_half : ray (-(π/2)) = -I := by
  apply Complex.ext <;> simp [ray, point]

theorem ray_half : ray (π/2) = I := by
  apply Complex.ext <;> simp [ray, point]

theorem ray_zero : ray 0 = 1 := by
  apply Complex.ext <;> simp [ray, point]

theorem ray_pi : ray π = -1 := by
  apply Complex.ext <;> simp [ray, point]

theorem ray_three_half : ray (3*π/2) = -I := by
  rw [show 3*π/2 = π+π/2 by ring, ray_mul, ray_pi, ray_half, neg_one_mul]

theorem ray_two : ray (2*π) = 1 := by
  apply Complex.ext <;> simp [ray, point]

theorem ray_five_half : ray (5*π/2) = I := by
  rw [show 5*π/2 = 2*π+π/2 by ring, ray_mul, ray_two, ray_half, one_mul]

/-- A signed permutation of the coordinate axes. -/
structure Frame where
  e : ℂ
  sign : ℝ
  he : e = 1 ∨ e = I ∨ e = -1 ∨ e = -I
  hs : sign = 1 ∨ sign = -1

namespace Frame

def orient (F : Frame) (z : ℂ) : ℂ := if F.sign = 1 then z else conj z

def send (F : Frame) (z : ℂ) : ℂ := F.e * F.orient z

theorem norm_e (F : Frame) : ‖F.e‖ = 1 := by
  rcases F.he with he|he|he|he <;> rw [he] <;> simp

theorem send_norm (F : Frame) (z : ℂ) : ‖F.send z‖ = ‖z‖ := by
  rw [send, norm_mul, F.norm_e, one_mul]
  unfold orient
  split <;> simp

theorem send_inj (F : Frame) : Function.Injective F.send := by
  intro a b h
  have hn : F.e ≠ 0 := norm_ne_zero_iff.mp (by rw [F.norm_e]; norm_num)
  have h' := mul_left_cancel₀ hn h
  unfold orient at h'
  split at h'
  · exact h'
  · exact by simpa using congrArg conj h'

theorem send_add (F : Frame) (z w : ℂ) : F.send (z+w) = F.send z + F.send w := by
  unfold send orient
  split <;> simp [mul_add]

theorem send_sub (F : Frame) (z w : ℂ) : F.send (z-w) = F.send z - F.send w := by
  unfold send orient
  split <;> simp [mul_sub]

theorem send_mul (F : Frame) (z w : ℂ) : F.send (z*w) = F.send z * F.orient w := by
  unfold send orient
  split <;> simp [mul_assoc]

theorem send_real (F : Frame) (z : ℂ) (r : ℝ) : F.send ((r:ℂ)*z) = (r:ℂ)*F.send z := by
  unfold send orient
  split <;> simp [mul_left_comm]

theorem send_I (F : Frame) (z : ℂ) : F.send (I*z) = (F.sign:ℂ)*I*F.send z := by
  unfold send orient
  rcases F.hs with h|h <;> norm_num [h] <;> ring

theorem send_surj (F : Frame) : Function.Surjective F.send := by
  intro z
  let w := conj F.e * z
  refine ⟨F.orient w, ?_⟩
  have he : F.orient (F.orient w) = w := by unfold orient; split <;> simp
  rw [send, he, show w = conj F.e * z from rfl, ← mul_assoc, mul_comm F.e (conj F.e), Complex.conj_mul',
    F.norm_e]
  simp

theorem send_grid (F : Frame) (x y : ℤ) : ∃ a b : ℤ, F.send (grid x y) = grid a b := by
  rcases F.he with he|he|he|he <;> rcases F.hs with hs|hs
  · exact ⟨x,y,by simp [send, orient, he, hs]⟩
  · exact ⟨x,-y,by apply Complex.ext <;> norm_num [send, orient, he, hs, grid, point]⟩
  · exact ⟨-y,x,by apply Complex.ext <;> norm_num [send, orient, he, hs, grid, point]⟩
  · exact ⟨y,x,by apply Complex.ext <;> norm_num [send, orient, he, hs, grid, point]⟩
  · exact ⟨-x,-y,by apply Complex.ext <;> norm_num [send, orient, he, hs, grid, point]⟩
  · exact ⟨-x,y,by apply Complex.ext <;> norm_num [send, orient, he, hs, grid, point]⟩
  · exact ⟨y,-x,by apply Complex.ext <;> norm_num [send, orient, he, hs, grid, point]⟩
  · exact ⟨-y,-x,by apply Complex.ext <;> norm_num [send, orient, he, hs, grid, point]⟩

end Frame

theorem octant_frame {j : ℕ} (hj : j < 8) (α : ℝ) :
    ∃ F : Frame, F.send (ray (π/2+α)) = ray (octant j α) := by
  let φ := if j % 2 = 0 then j*(π/4)-π/2 else (j+1:ℝ)*(π/4)+π/2
  let σ : ℝ := if j % 2 = 0 then 1 else -1
  have he : ray φ = 1 ∨ ray φ = I ∨ ray φ = -1 ∨ ray φ = -I := by
    unfold φ
    interval_cases j <;> norm_num
    · rw [ray_neg_half]; simp
    · rw [show (2:ℝ)*(π/4)+π/2 = π by ring, ray_pi]; simp
    · rw [show (2:ℝ)*(π/4)-π/2 = 0 by ring, ray_zero]; simp
    · rw [show (4:ℝ)*(π/4)+π/2 = 3*π/2 by ring, ray_three_half]; simp
    · rw [show (4:ℝ)*(π/4)-π/2 = π/2 by ring, ray_half]; simp
    · rw [show (6:ℝ)*(π/4)+π/2 = 2*π by ring, ray_two]; simp
    · rw [show (6:ℝ)*(π/4)-π/2 = π by ring, ray_pi]; simp
    · rw [show (8:ℝ)*(π/4)+π/2 = 5*π/2 by ring, ray_five_half]; simp
  refine ⟨⟨ray φ, σ, he, by unfold σ; split <;> simp⟩, ?_⟩
  simp only [Frame.send, Frame.orient, σ, φ, octant]
  by_cases h : j % 2 = 0
  · simp only [h, ite_true, ← ray_mul]
    congr 1
    ring
  · norm_num [h, ← ray_conj, ← ray_mul]
    congr 1
    ring


/-- The normal and tangent in coordinates of the unrotated grid. -/
def tangent (v : ℝ) : ℂ := point (1/√(1+v^2)) (v/√(1+v^2))

def normal (v : ℝ) : ℂ := I*tangent v

theorem normal_ray (v : ℝ) : normal v = ray (π/2+Real.arctan v) := by
  rw [normal, ray_mul, ray_half]
  congr 1
  apply Complex.ext <;> simp [ray, tangent, point, cos_arctan, sin_arctan]

theorem tangent_reconstruct (v b : ℝ) (x y : ℤ) :
    let z := (y-(b+x*v))/√(1+v^2)
    let t := x*√(1+v^2)+v*z
    grid x y = point 0 b + (z:ℂ)*normal v + (t:ℂ)*tangent v := by
  have hd : 0 < √(1+v^2) := by positivity
  have he : √(1+v^2)^2 = 1+v^2 := Real.sq_sqrt (by positivity)
  dsimp only
  apply Complex.ext <;> simp [grid, point, normal, tangent, Complex.mul_re, Complex.mul_im]
  · field_simp
    ring
  · field_simp
    linear_combination ((y:ℝ)-b-(x:ℝ)*v)*he

/-- Translate the tangent point into the reference strip. The horizontal
rounding error is at most one half, hence at most .708 in tangent units. -/
theorem tangent_shift (p : ℂ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ∃ s t : ℤ, ∃ b t₀ : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ |t₀| ≤ 0.708 ∧
      p = grid s t + point 0 b + (t₀:ℂ)*tangent v := by
  let s := ⌊p.re+1/2⌋
  let y := p.im-v*(p.re-s)
  let t := ⌊y⌋
  have hs : |p.re-(s:ℝ)| ≤ 1/2 := by
    have h1 := Int.floor_le (p.re+1/2)
    have h2 := Int.lt_floor_add_one (p.re+1/2)
    unfold s
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd : 0 < √(1+v^2) := by positivity
  have h1 : √(1+v^2) ≤ 1.416 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · nlinarith
  refine ⟨s,t,y-t,(p.re-s)*√(1+v^2),sub_nonneg.mpr (Int.floor_le y),
    by linarith [Int.lt_floor_add_one y], ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hd]
    nlinarith [mul_le_mul hs h1 hd.le (by norm_num : (0:ℝ) ≤ 1/2)]
  · unfold y
    apply Complex.ext <;> simp [grid, point, tangent, Complex.mul_re, Complex.mul_im] <;>
      field_simp <;> ring

theorem relative_site (F : Frame) {c : ℂ} {R v b t₀ : ℝ} {s t : ℤ}
    (h : c + (R:ℂ)*F.send (normal v) =
      F.send (grid s t + point 0 b + (t₀:ℂ)*tangent v)) (x y : ℤ) :
    let z := (y-(b+x*v))/√(1+v^2)
    let a := x*√(1+v^2)+v*z-t₀
    F.send (grid (s+x) (t+y))-c =
      (↑(R+z):ℂ)*F.send (normal v) + (a:ℂ)*F.send (tangent v) := by
  have hg : grid (s+x) (t+y) = grid s t + grid x y := by
    apply Complex.ext <;> simp [grid, point]
  rw [hg, F.send_add, tangent_reconstruct v b x y]
  simp only [F.send_add, F.send_real] at h ⊢
  push_cast
  linear_combination -h

/-- Use the signed tangential direction in the axis frame. -/
def localPoint (F : Frame) (θ : ℝ) (z : ℂ) : ℂ :=
  F.orient (conj (ray θ)*z)

theorem localPoint_norm (F : Frame) (θ : ℝ) (z : ℂ) :
    ‖localPoint F θ z‖ = ‖z‖ := by
  unfold localPoint Frame.orient
  split <;> simp [ray_norm]

theorem localPoint_sub (F : Frame) (θ : ℝ) (z w : ℂ) :
    localPoint F θ (z-w) = localPoint F θ z - localPoint F θ w := by
  unfold localPoint Frame.orient
  split <;> simp [mul_sub]

theorem localPoint_site (F : Frame) {θ v : ℝ}
    (hn : F.send (normal v) = ray θ) (r a : ℝ) :
    localPoint F θ ((r:ℂ)*F.send (normal v) + (a:ℂ)*F.send (tangent v)) =
      point r (-a) := by
  have ht : F.send (tangent v) = -(F.sign:ℂ)*I*ray θ := by
    rw [← hn, normal, F.send_I]
    rcases F.hs with hs | hs <;> rw [hs] <;> push_cast <;> ring_nf <;> simp
  have h0 : conj (ray θ)*ray θ = 1 := by rw [Complex.conj_mul', ray_norm]; simp
  rw [hn, ht, localPoint, show conj (ray θ) * ((r:ℂ)*ray θ + (a:ℂ)*(-(F.sign:ℂ)*I*ray θ)) =
      (r:ℂ) - (a:ℂ)*(F.sign:ℂ)*I by linear_combination ((r:ℂ)-(a:ℂ)*(F.sign:ℂ)*I)*h0]
  unfold Frame.orient
  rcases F.hs with hs|hs <;> apply Complex.ext <;> norm_num [hs,point]

end
end GlobalOptimality.MovingArc
