import GlobalOptimality.FlorianFaces

/-! # Reduction of mixed triangles to two scalar variables

Write L for the half base, p for the semisum of the other two
sides, and t for the absolute half difference. The half-angle
coordinates q = √(L² − t²), Q = √(p² − L²) give twice the area
as 2qQ. The equal-radius vertices make the support centre lie
on the perpendicular bisector of the base.
-/

namespace GlobalOptimality.Florian
open Real Finset
open scoped EuclideanGeometry
noncomputable section
set_option maxHeartbeats 600000

/-- The doubled area and the angle at the singleton vertex. -/
theorem half_angle {a b L θ q Q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 < θ) (hθ' : θ < π)
    (hc : (2*L)^2 = a^2+b^2-2*a*b*cos θ)
    (hq : 0 ≤ q) (hQ : 0 < Q)
    (hq' : q^2 = L^2-((b-a)/2)^2) (hQ' : Q^2 = ((a+b)/2)^2-L^2) :
    θ = 2*arctan (q/Q) ∧ a*b*sin θ = 2*q*Q := by
  let x := θ/2
  have hx : 0 < x := by unfold x; linarith
  have hx' : x < π/2 := by unfold x; linarith
  have hs := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have hc' := cos_pos_of_mem_Ioo (show x ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hx'⟩)
  rw [show θ = 2*x by unfold x; ring, cos_two_mul] at hc
  have hsq := sin_sq_add_cos_sq x
  have h₁ : q^2 = a*b*sin x^2 := by linarith only [hq',hc,congrArg (fun y => a*b*y) hsq]
  have h₂ : Q^2 = a*b*cos x^2 := by linarith only [hQ',hc]
  have h₃ : q*cos x = Q*sin x := by
    apply (sq_eq_sq₀ (mul_nonneg hq hc'.le) (mul_nonneg hQ.le hs.le)).mp
    rw [mul_pow,mul_pow,h₁,h₂]
    ring
  constructor
  · have he : tan x = q/Q := by
      rw [tan_eq_sin_div_cos, div_eq_div_iff hc'.ne' hQ.ne']
      linarith only [h₃]
    rw [← he,arctan_tan (by linarith [pi_pos]) hx']
    unfold x
    ring
  · rw [show θ = 2*x by unfold x;ring,sin_two_mul]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    linear_combination -4*(q^2 * h₂ + a*b*cos x^2 * h₁)

/-- A closed-segment altitude test, using only the distances. -/
theorem altitude {x y z : ℂ} {r : ℝ} (hr : 0 < r) (hd : 0 < dist x y)
    (h : ∀ w ∈ segment ℝ x y, r < dist w z)
    (h₁ : dist y z ^ 2 ≤ dist x y ^ 2 + dist x z ^ 2)
    (h₂ : dist x z ^ 2 ≤ dist x y ^ 2 + dist y z ^ 2) :
    4*r^2*dist x y ^ 2 <
      4*dist x y ^ 2 * dist x z ^ 2 - (dist x y ^ 2 + dist x z ^ 2 - dist y z ^ 2)^2 := by
  let d := dist x y
  let t := (d^2 + dist x z^2 - dist y z^2)/(2*d^2)
  have ht : 0 ≤ t := div_nonneg (by unfold d;linarith) (by positivity)
  have ht' : t ≤ 1 := (div_le_one (by positivity : 0 < 2*d^2)).mpr (by unfold d;linarith)
  let w := (1-t) • x + t • y
  have hw : w ∈ segment ℝ x y := ⟨1-t,t,sub_nonneg.mpr ht',ht,by ring,rfl⟩
  have hs : dist w z ^ 2 = (1-t)*dist x z^2 + t*dist y z^2 - t*(1-t)*d^2 := by
    simp only [d,w,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have he : 2*d^2*t = d^2+dist x z^2-dist y z^2 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by positivity)
  have hpos := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (h w hw) hr.le (by decide : 2 ≠ 0))
    (show 0 < 4*d^2 by positivity)
  unfold d at hs he hpos
  nlinarith only [hpos,congrArg (fun k => 4*dist x y^2*k) hs,congrArg (· ^ 2) he,
    congrArg (fun k => 2*dist x y^2*t*k) he]

/-- A scalar sufficient condition. The common radius is r and the
singleton radius is R. The two possible orders are included. -/
def ShapeCheck : Prop :=
  ∀ (r R s p t L q Q : ℝ), 0 < r → 0 < R → 0 ≤ s → s ≤ r → s ≤ R →
    0 ≤ t → r + R + t ≤ p → p + t ≤ r + R + 2*s →
    r ≤ L → L ≤ r+s → 0 < q → 0 < Q →
    q^2 = L^2-t^2 → Q^2 = p^2-L^2 →
    (p^2-q^2+(r+s)^2-L^2-(R+s)^2)^2*L^2 =
      4*q^2*Q^2*((r+s)^2-L^2) →
    (p*t ≤ L^2 → R*L < q*Q) →
    (L^2 ≤ p*t → r*(p+t) < 2*q*Q) →
    π*r^2 + 2*(R^2-r^2)*arctan (q/Q) ≤
      florian (min r R / max r R) * (2*q*Q)

/-- Geometric hypotheses at the three vertices give the scalar shape
constraints with p and t taken from the two distances to the apex. -/
theorem scalar_bound (h : ShapeCheck) {x y z o : ℂ} {r R s : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hs : 0 ≤ s) (hs' : s ≤ r) (hs'' : s ≤ R)
    (hx : dist o x = r+s) (hy : dist o y = r+s) (hz : dist o z = R+s)
    (hxy : 2*r ≤ dist x y) (hza : R+r ≤ dist z x) (hzb : R+r ≤ dist z y)
    (hθ : 0 < ∠ x z y) (hθ' : ∠ x z y < π)
    (hopp : ∀ w ∈ segment ℝ x y, R < dist w z)
    (hopp' : ∀ w ∈ segment ℝ z y, r < dist w x)
    (hopp'' : ∀ w ∈ segment ℝ z x, r < dist w y) :
    π*r^2 + (R^2-r^2)*∠ x z y ≤
      florian (min r R / max r R) * (dist z x*dist z y*sin (∠ x z y)) := by
  let a := dist z x
  let b := dist z y
  let L := dist x y / 2
  let p := (a+b)/2
  let t := |b-a|/2
  let q := √(L^2-t^2)
  let Q := √(p^2-L^2)
  have ha : R+r ≤ a := hza
  have hb : R+r ≤ b := hzb
  have ha' : a ≤ R+r+2*s := by unfold a; linarith [dist_triangle z o x,dist_comm z o]
  have hb' : b ≤ R+r+2*s := by unfold b; linarith [dist_triangle z o y,dist_comm z o]
  have ht : 0 ≤ t := by unfold t; positivity
  have hp : r+R+t ≤ p := by
    unfold p t
    rcases le_total b a with hh|hh
    · rw [abs_of_nonpos (sub_nonpos.mpr hh)];linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hh)];linarith
  have hp' : p+t ≤ r+R+2*s := by
    unfold p t
    rcases le_total b a with hh|hh
    · rw [abs_of_nonpos (sub_nonpos.mpr hh)];linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hh)];linarith
  have ht' : t ≤ s := by linarith
  have hL : r ≤ L := by unfold L;linarith
  have hL' : L ≤ r+s := by unfold L;linarith [dist_triangle x o y,dist_comm x o]
  have hq : 0 ≤ q := sqrt_nonneg _
  have ht₂ : t^2 = ((b-a)/2)^2 := by unfold t;rw [div_pow,sq_abs,div_pow]
  have hq' : q^2 = L^2-t^2 := Real.sq_sqrt (by nlinarith)
  have hQ' : Q^2 = p^2-L^2 := Real.sq_sqrt (by nlinarith)
  have hc : (2*L)^2 = a^2+b^2-2*a*b*cos (∠ x z y) := by
    have he := EuclideanGeometry.law_cos x z y
    rw [dist_comm x z,dist_comm y z] at he
    unfold L a b
    linarith
  have hq₀ : 0 < q := by
    have h := cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ'.le hθ
    rw [cos_zero] at h
    have h₁ := mul_pos (show 0 < a*b by nlinarith) (sub_pos.mpr h)
    have h₂ : 0 < q^2 := by nlinarith only [h₁,hc,hq',ht₂]
    exact lt_of_le_of_ne hq (by intro he; rw [← he] at h₂; norm_num at h₂)
  have hQ : 0 < Q := by
    have h := cos_lt_cos_of_nonneg_of_le_pi hθ.le le_rfl hθ'
    rw [cos_pi] at h
    have h₁ := mul_pos (show 0 < a*b by nlinarith) (show 0 < 1+cos (∠ x z y) by linarith)
    have h₂ : 0 < Q^2 := by unfold p at hQ'; nlinarith only [h₁,hc,hQ']
    exact lt_of_le_of_ne (sqrt_nonneg _) (by intro he; rw [← he] at h₂; norm_num at h₂)
  have hproj : (p^2-q^2+(r+s)^2-L^2-(R+s)^2)^2*L^2 =
      4*q^2*Q^2*((r+s)^2-L^2) := by
    rw [hq',hQ',ht₂]
    have he := Collar.midpoint_projection x y z o (hx.trans hy.symm)
    dsimp at he
    rw [hx,hz] at he
    exact he
  have hheight : p*t ≤ L^2 → R*L < q*Q := by
    intro hh
    have h₁ : b^2 ≤ (2*L)^2+a^2 := by
      unfold p t at hh
      rcases le_total b a with h|h
      · nlinarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh
        nlinarith
    have h₂ : a^2 ≤ (2*L)^2+b^2 := by
      unfold p t at hh
      rcases le_total b a with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh
        nlinarith
      · nlinarith
    have hL₂ : 2*L = dist x y := by unfold L; ring
    rw [hL₂] at h₁ h₂
    have hd' := altitude hR (lt_of_lt_of_le (by positivity) hxy) hopp
      (by rw [dist_comm y z,dist_comm x z]; exact h₁)
      (by rw [dist_comm y z,dist_comm x z]; exact h₂)
    rw [dist_comm y z,dist_comm x z] at hd'
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,mul_pow,hq',hQ',ht₂]
    unfold p a b L
    linear_combination hd' / 16
  have hheight' : L^2 ≤ p*t → r*(p+t) < 2*q*Q := by
    intro hh
    unfold t at hh ⊢
    unfold p at hh ⊢
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,mul_pow,mul_pow,hQ',hq',ht₂]
    rcases le_total b a with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh ⊢
      have he := altitude hr (by exact lt_of_lt_of_le (by positivity) hza : 0 < dist z x) hopp''
        (by unfold a b L at hh; nlinarith only [hh,sq_nonneg (dist x y),sq_nonneg (dist z y),sq_nonneg (dist z x)])
        (by unfold a b L at hh; nlinarith only [hh,sq_nonneg (dist x y),sq_nonneg (dist z y),sq_nonneg (dist z x)])
      unfold a b L
      linear_combination he / 4
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh ⊢
      have he := altitude hr (by exact lt_of_lt_of_le (by positivity) hzb : 0 < dist z y) hopp'
        (by rw [dist_comm y x]; unfold a b L at hh; nlinarith only [hh,sq_nonneg (dist x y),sq_nonneg (dist z y),sq_nonneg (dist z x)])
        (by rw [dist_comm y x]; unfold a b L at hh; nlinarith only [hh,sq_nonneg (dist x y),sq_nonneg (dist z y),sq_nonneg (dist z x)])
      rw [dist_comm y x] at he
      unfold a b L
      linear_combination he / 4
  have hmain := h r R s p t L q Q hr hR hs hs' hs'' ht hp hp' hL hL' hq₀ hQ hq' hQ'
    hproj hheight hheight'
  obtain ⟨ha₁,ha₂⟩ := half_angle (show 0 < a by linarith) (show 0 < b by linarith)
    hθ hθ' hc hq hQ (by rw [hq',ht₂]) hQ'
  rw [← ha₂,ha₁] at hmain
  rw [ha₁]
  unfold a b at hmain
  linarith

/-- The doubled area is independent of the chosen corner. -/
theorem cyclic_area (a b c : ℂ) :
    dist c a * dist b a * sin (∠ b a c) =
      dist a b * dist c b * sin (∠ c b a) := by
  have h := EuclideanGeometry.law_sin b a c
  rw [dist_comm b a]
  rw [dist_comm a c] at h
  linear_combination dist a b * h

theorem mixed_of_scalar (h : ∀ {x y z o : ℂ} {r R s : ℝ},
    0 < r → 0 < R → 0 ≤ s → s ≤ r → s ≤ R →
    dist o x = r+s → dist o y = r+s → dist o z = R+s →
    2*r ≤ dist x y → R+r ≤ dist z x → R+r ≤ dist z y →
    ¬Collinear ℝ ({x,z,y} : Set ℂ) →
    (∀ w ∈ segment ℝ x y, R < dist w z) →
    (∀ w ∈ segment ℝ z y, r < dist w x) →
    (∀ w ∈ segment ℝ z x, r < dist w y) →
    π*r^2 + (R^2-r^2)*∠ x z y ≤
      florian (min r R / max r R) * (dist z x*dist z y*sin (∠ x z y))) : Mixed := by
  intro u v s T a z hu huv hs hs' ha hu' hv' htan hsep hopp
  let x := T.points
  let θ := fun i : Fin 3 => ∠ (x (i+1)) (x i) (x (i+2))
  let D := fun i : Fin 3 => dist (x (i+2)) (x i) * dist (x (i+1)) (x i) * sin (θ i)
  have hsum : ∑ i, θ i = π := by
    rw [Fin.sum_univ_three]
    change ∠ (x 1) (x 0) (x 2) + ∠ (x 2) (x 1) (x 0) + ∠ (x 0) (x 2) (x 1) = π
    have he := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (x 1)
      (p₁ := x 2) (p₂ := x 0) (T.independent.injective.ne (by decide))
    rw [EuclideanGeometry.angle_comm (x 2) (x 0) (x 1),
      EuclideanGeometry.angle_comm (x 0) (x 1) (x 2),
      EuclideanGeometry.angle_comm (x 1) (x 2) (x 0)] at he
    exact he
  have hD (i : Fin 3) : D i = D 0 := by
    fin_cases i
    · rfl
    · exact (cyclic_area (x 0) (x 1) (x 2)).symm
    · exact (cyclic_area (x 1) (x 2) (x 0)).symm.trans (cyclic_area (x 0) (x 1) (x 2)).symm
  have hmain (i : Fin 3) (r R : ℝ) (hr : 0 < r) (hR : 0 < R) (hr' : s ≤ r)
      (hR' : s ≤ R) (hm : min r R = u) (hM : max r R = v)
      (h₁ : a i = R) (h₂ : a (i+1) = r) (h₃ : a (i+2) = r) :
      π*r^2 + (R^2-r^2)*θ i ≤ florian (u/v)*D 0 := by
    have hcol := (affineIndependent_iff_not_collinear_of_ne
      (i₁ := i+1) (i₂ := i) (i₃ := i+2) (by fin_cases i <;> decide)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide)).mp T.independent
    rw [← hD i,← hm,← hM]
    unfold D θ
    rw [mul_comm (dist (x (i+2)) _),dist_comm (x (i+1)) _,dist_comm (x (i+2)) _]
    refine h (x := x (i+1)) (y := x (i+2)) (z := x i) (o := z) hr hR hs hr' hR'
      (by rw [htan,h₂]) (by rw [htan,h₃]) (by rw [htan,h₁])
      ?_ ?_ ?_ hcol ?_ ?_ ?_
    · simpa [h₂,h₃,← two_mul] using hsep (i+1) (i+2) (by fin_cases i <;> decide)
    · simpa [h₁,h₂] using hsep i (i+1) (by fin_cases i <;> decide)
    · simpa [h₁,h₃] using hsep i (i+2) (by fin_cases i <;> decide)
    · rw [← h₁]
      exact hopp i
    · rw [← h₂, segment_symm]
      simpa only [show i+1+1 = i+2 by fin_cases i <;> rfl, show i+1+2 = i by fin_cases i <;> rfl] using hopp (i+1)
    · rw [← h₃]
      simpa only [show i+2+1 = i by fin_cases i <;> rfl,show i+2+2 = i+1 by fin_cases i <;> rfl] using hopp (i+2)
  have hone (i : Fin 3) := hmain i u v hu (hu.trans_le huv) hs' (hs'.trans huv)
    (min_eq_left huv) (max_eq_right huv)
  have htwo (i : Fin 3) := hmain i v u (hu.trans_le huv) hu (hs'.trans huv) hs'
    (min_eq_right huv) (max_eq_left huv)
  change (∑ i, a i ^ 2 * θ i) ≤ florian (u/v)*D 0
  rw [Fin.sum_univ_three] at hsum ⊢
  rcases ha 0 with h₀|h₀ <;> rcases ha 1 with h₁|h₁ <;> rcases ha 2 with h₂|h₂
  · obtain ⟨i,hi⟩ := hv'
    have hv : u = v := by fin_cases i <;> grind
    rw [h₀,h₁,h₂]
    have he := hone 0 (h₀.trans hv) h₁ h₂
    rw [show v^2 = u^2 by rw [hv]] at he
    linarith [congrArg (fun x => u^2*x) hsum]
  · rw [h₀,h₁,h₂]
    linarith [hone 2 h₂ h₀ h₁,congrArg (fun x => u^2*x) hsum]
  · rw [h₀,h₁,h₂]
    linarith [hone 1 h₁ h₂ h₀,congrArg (fun x => u^2*x) hsum]
  · rw [h₀,h₁,h₂]
    linarith [htwo 0 h₀ h₁ h₂,congrArg (fun x => v^2*x) hsum]
  · rw [h₀,h₁,h₂]
    linarith [hone 0 h₀ h₁ h₂,congrArg (fun x => u^2*x) hsum]
  · rw [h₀,h₁,h₂]
    linarith [htwo 1 h₁ h₂ h₀,congrArg (fun x => v^2*x) hsum]
  · rw [h₀,h₁,h₂]
    linarith [htwo 2 h₂ h₀ h₁,congrArg (fun x => v^2*x) hsum]
  · obtain ⟨i,hi⟩ := hu'
    have hv : v = u := by fin_cases i <;> grind
    rw [h₀,h₁,h₂]
    have he := htwo 0 (h₀.trans hv) h₁ h₂
    rw [show u^2 = v^2 by rw [hv]] at he
    linarith [congrArg (fun x => v^2*x) hsum]

theorem mixed_bound (h : ShapeCheck) : Mixed := by
  apply mixed_of_scalar
  intro x y z o r R s hr hR hs hs' hs'' hx hy hz hxy hza hzb hcol
  exact scalar_bound h hr hR hs hs' hs'' hx hy hz hxy hza hzb
    (EuclideanGeometry.angle_pos_of_not_collinear hcol)
    (EuclideanGeometry.angle_lt_pi_of_not_collinear hcol)

end
end GlobalOptimality.Florian
