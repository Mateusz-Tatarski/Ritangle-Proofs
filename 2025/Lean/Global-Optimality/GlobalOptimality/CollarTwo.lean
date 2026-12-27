import GlobalOptimality.CollarOne
import Mathlib.Geometry.Euclidean.Angle.Sphere

/-! # The two-large collar estimate

The only numerical hypothesis is the scalar comparison on the
normalised interval domain of the two-large test in collar.cpp.
The support and opposite-edge properties give all domain constraints.
-/

namespace GlobalOptimality.Collar
open Real
open scoped EuclideanGeometry
noncomputable section

/-- Numerical input from the two-large interval check.
Here A is the large-to-unit ratio, g the half-gap, x the absolute
horizontal offset of the third centre, and y its height. -/
def TwoLargeCheck : Prop :=
  ∀ A g x y : ℝ, 8 ≤ A → 0 ≤ g → g ≤ 1 → 0 ≤ x → x ≤ 2 → 1 ≤ y →
    (A+1)^2 ≤ (A+g-x)^2 + y^2 → (A+g+x)^2 + y^2 ≤ (A+3)^2 →
    weight + cost A * (arctan (y/(A+g-x)) + arctan (y/(A+g+x))) ≤ 2*(A+g)*y

theorem angle_at_base {a b c : ℂ} {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hab : 0 < dist a b) (h₁ : dist a c ^ 2 = X^2 + Y^2)
    (h₂ : dist b c ^ 2 = (dist a b-X)^2 + Y^2) :
    ∠ b a c = arctan (Y/X) ∧ dist a c * sin (∠ b a c) = Y := by
  let θ := ∠ b a c
  have hp : 0 < dist a c := by nlinarith [dist_nonneg (x := a) (y := c)]
  have hc := EuclideanGeometry.law_cos b a c
  rw [dist_comm b a,dist_comm c a] at hc
  have he : dist a c * cos θ = X := by
    apply (mul_left_cancel₀ hab.ne')
    unfold θ
    linarith only [h₁,h₂,hc]
  have hsin : dist a c * sin θ = Y := by
    have hs := sin_sq_add_cos_sq θ
    have hθ : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi
      (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
    apply (sq_eq_sq₀ (mul_nonneg hp.le hθ) hY.le).mp
    rw [mul_pow]
    linarith only [congrArg (fun z => dist a c ^ 2 * z) hs, congrArg (· ^ 2) he,h₁]
  have hcos : 0 < cos θ := pos_of_mul_pos_right (he.symm ▸ hX) hp.le
  have hθ : θ < π/2 := by
    have h₃ : θ ∈ Set.Icc 0 π := ⟨EuclideanGeometry.angle_nonneg _ _ _,EuclideanGeometry.angle_le_pi _ _ _⟩
    by_contra! h
    exact hcos.not_ge (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [h₃.2]))
  have hθ₀ : -(π/2) < θ := by unfold θ;linarith [pi_pos,EuclideanGeometry.angle_nonneg b a c]
  refine ⟨?_,hsin⟩
  change θ = _
  rw [← hsin,← he,mul_div_mul_left _ _ hp.ne',← tan_eq_sin_div_cos,
    arctan_tan hθ₀ hθ]

theorem two_face (hnum : TwoLargeCheck)
    {a b c o : ℂ} {r R s D : ℝ}
    (hr : 0 < r) (hA : 8*r ≤ R) (hs : 0 ≤ s) (hs' : s ≤ r)
    (ha : dist o a = R+s) (hb : dist o b = R+s) (hc : dist o c = r+s)
    (hab : 2*R ≤ dist a b) (hac : R+r ≤ dist a c) (hbc : R+r ≤ dist b c)
    (hopp : ∀ x ∈ segment ℝ a b, r < dist x c)
    (hD : D = dist a b * dist a c * sin (∠ b a c)) :
    r^2*weight + (R^2 + 2*rate (R/r)*R*r - r^2*weight/π) *
      (∠ b a c + ∠ a b c) ≤ D := by
  have hR : 0 < R := by linarith
  have hp : 0 < dist a b := by linarith
  have hne := dist_pos.mp hp
  let f := normalFrame a b
  let H := dist a b / 2
  let X := (f c).re
  let Y := |(f c).im|
  let U := X-H
  have hfa : f a = 0 := normalFrame_center _ _
  have hfb : f b = point (dist a b) 0 := normalFrame_other hne
  have hfo : (f o).re = H := by
    have h₁ := dist_sq_coordinates (f o) (f a)
    have h₂ := dist_sq_coordinates (f o) (f b)
    have h₃ : dist (f o) (f a) = dist o a := normalFrame_dist hne _ _
    have h₄ : dist (f o) (f b) = dist o b := normalFrame_dist hne _ _
    rw [h₃,ha,hfa] at h₁
    rw [h₄,hb,hfb] at h₂
    simp only [point,Complex.zero_re,Complex.zero_im,sub_zero] at h₁ h₂
    apply (mul_left_cancel₀ hp.ne')
    unfold H
    linarith
  have hU : |U| ≤ 2*r := by
    have h := dist_sq_coordinates (f c) (f o)
    rw [show dist (f c) (f o) = dist c o from normalFrame_dist hne _ _,dist_comm c o,hc,hfo] at h
    rw [abs_le]
    unfold U X
    constructor <;> nlinarith [sq_nonneg ((f c).im-(f o).im)]
  have hH : R ≤ H := by unfold H;linarith
  have hH' : H ≤ R+r := by unfold H;linarith [dist_triangle a o b,dist_comm a o]
  have hX : 0 < X := by linarith [(abs_le.mp hU).1,show U = X-H from rfl]
  have hXX : 0 < dist a b - X := by
    have h := (abs_le.mp hU).2
    unfold U H at h
    linarith
  have hY : r ≤ Y := by
    let t := X / dist a b
    have ht : 0 ≤ t := div_nonneg hX.le hp.le
    have ht' : t ≤ 1 := (div_le_one hp).mpr (by linarith)
    let z := (1-t) • a + t • b
    have hz : z ∈ segment ℝ a b := ⟨1-t,t,sub_nonneg.mpr ht',ht,by ring,rfl⟩
    have hframe : f z = point X 0 := by
      unfold f z
      rw [normalFrame_convexCombo _ _ _ _ _ _ (by ring),normalFrame_center,normalFrame_other hne,
        smul_zero,zero_add]
      apply Complex.ext
      · rw [Complex.smul_re,smul_eq_mul]
        change t * dist a b = X
        exact div_mul_cancel₀ _ hp.ne'
      · rw [Complex.smul_im,smul_eq_mul]
        change t * 0 = 0
        ring
    have h := dist_sq_coordinates (f z) (f c)
    rw [show dist (f z) (f c) = dist z c from normalFrame_dist hne _ _,hframe] at h
    simp only [point,show (f c).re = X from rfl,sub_self,zero_sub,neg_sq] at h
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    nlinarith [hopp z hz]
  have h₁ : dist a c ^ 2 = X^2 + Y^2 := by
    have h := dist_sq_coordinates (f a) (f c)
    rw [show dist (f a) (f c) = dist a c from normalFrame_dist hne _ _,hfa] at h
    simpa [X,Y,sq_abs] using h
  have h₂ : dist b c ^ 2 = (dist a b-X)^2 + Y^2 := by
    have h := dist_sq_coordinates (f b) (f c)
    rw [show dist (f b) (f c) = dist b c from normalFrame_dist hne _ _,hfb] at h
    simpa [point,X,Y,sq_abs] using h
  obtain ⟨hθ,hθ'⟩ := angle_at_base hX (hr.trans_le hY) hp h₁ h₂
  have hφ := (angle_at_base hXX (hr.trans_le hY) (by rwa [dist_comm b a]) h₂
    (by rw [dist_comm b a,sub_sub_cancel];exact h₁)).1
  let A := R/r
  let g := (H-R)/r
  let x := |U|/r
  let y := Y/r
  have hA' : 8 ≤ A := (le_div_iff₀ hr).mpr hA
  have hg : 0 ≤ g := div_nonneg (sub_nonneg.mpr hH) hr.le
  have hg' : g ≤ 1 := (div_le_one hr).mpr (by linarith)
  have hx : 0 ≤ x := div_nonneg (abs_nonneg _) hr.le
  have hx' : x ≤ 2 := (div_le_iff₀ hr).mpr hU
  have hy : 1 ≤ y := (le_div_iff₀ hr).mpr (by linarith)
  have hH₁ : (A+g)*r = H := by unfold A g;field_simp; ring
  have hU₁ : x*r = |U| := div_mul_cancel₀ _ hr.ne'
  have hY₁ : y*r = Y := div_mul_cancel₀ _ hr.ne'
  have hA₁ : (A+1)*r = R+r := by unfold A;field_simp
  have hA₃ : (A+3)*r = R+3*r := by unfold A;field_simp
  have hmin : (A+1)^2 ≤ (A+g-x)^2 + y^2 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp
    rw [add_mul,← mul_pow,← mul_pow,← mul_pow,hA₁,sub_mul,hH₁,hU₁,hY₁]
    unfold U H
    rcases le_total X (dist a b/2) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith only [h₁,h₂,pow_le_pow_left₀ (show 0 ≤ R+r by positivity) hac 2]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith only [h₁,h₂,pow_le_pow_left₀ (show 0 ≤ R+r by positivity) hbc 2]
  have hmax : (A+g+x)^2 + y^2 ≤ (A+3)^2 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp
    rw [add_mul,← mul_pow,← mul_pow,← mul_pow,hA₃,add_mul,hH₁,hU₁,hY₁]
    have h₃ : dist a c ≤ R+3*r := by linarith [dist_triangle a o c,dist_comm a o]
    have h₄ : dist b c ≤ R+3*r := by linarith [dist_triangle b o c,dist_comm b o]
    unfold U H
    rcases le_total X (dist a b/2) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith only [h₁,h₂,pow_le_pow_left₀ dist_nonneg h₄ 2]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith only [h₁,h₂,pow_le_pow_left₀ dist_nonneg h₃ 2]
  have hangle : arctan (y/(A+g-x)) + arctan (y/(A+g+x)) = ∠ b a c + ∠ a b c := by
    have h₁' : y/(A+g-x) = Y/(H-|U|) := by
      rw [← mul_div_mul_right y (A+g-x) hr.ne',hY₁,sub_mul,hH₁,hU₁]
    have h₂' : y/(A+g+x) = Y/(H+|U|) := by
      rw [← mul_div_mul_right y (A+g+x) hr.ne',hY₁,add_mul,hH₁,hU₁]
    rw [hθ,hφ,h₁',h₂']
    unfold U H
    rcases le_total X (dist a b/2) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),show dist a b/2 - -(X-dist a b/2) = X by ring,
        show dist a b/2 + -(X-dist a b/2) = dist a b-X by ring]
    · rw [abs_of_nonneg (sub_nonneg.mpr h),show dist a b/2 - (X-dist a b/2) = dist a b-X by ring,
        show dist a b/2 + (X-dist a b/2) = X by ring,add_comm]
  have hmain := hnum A g x y hA' hg hg' hx hx' hy hmin hmax
  rw [hangle] at hmain
  have hmul := mul_le_mul_of_nonneg_right hmain (sq_nonneg r)
  rw [show 2*(A+g)*y*r^2 = dist a b * Y by
    rw [show dist a b = 2*H by unfold H;ring]
    linear_combination 2*y*r*hH₁ + 2*H*hY₁] at hmul
  rw [hD,mul_assoc (dist a b),hθ']
  unfold cost A at hmul
  apply (mul_le_mul_iff_right₀ pi_pos).mp
  field_simp at hmul ⊢
  linarith

/-- A face with three equal radii has an angle in [π/3,2π/3].
Its area is at least the area of an equilateral contact triangle. -/
theorem equal_face (T : Affine.Triangle ℝ ℂ) {a s : ℝ} (ha : 0 < a) (_hs : 0 ≤ s) (hs' : s ≤ a)
    (o : ℂ) (h : ∀ i, dist o (T.points i) = a+s)
    (hsep : ∀ i j, i ≠ j → 2*a ≤ dist (T.points i) (T.points j))
    (θ : Fin 3 → ℝ) (hθ : ∀ i, θ i = ∠ (T.points (i+1)) (T.points i) (T.points (i+2)))
    (hθ' : ∀ i, θ i ∈ Set.Ioo 0 π) (hθsum : ∑ i, θ i = π)
    {D : ℝ} (hD : ∀ i, D = dist (T.points (i+2)) (T.points i) *
      dist (T.points (i+1)) (T.points i) * sin (θ i)) :
    weight * a^2 ≤ D := by
  have hr : T.circumradius = a+s := by
    symm
    apply T.eq_circumradius_of_dist_eq (p := o)
    · rw [T.affineSpan_eq_top Complex.finrank_real_complex]
      exact AffineSubspace.mem_top ℝ ℂ _
    · exact fun i => (dist_comm _ _).trans (h i)
  have hmin (i : Fin 3) : π/6 ≤ θ i := by
    have he := T.dist_div_sin_angle_eq_two_mul_circumradius
      (show i+1 ≠ i by fin_cases i <;> decide) (show i+1 ≠ i+2 by fin_cases i <;> decide) (show i ≠ i+2 by fin_cases i <;> decide)
    rw [← hθ i,hr] at he
    have hsin := sin_pos_of_pos_of_lt_pi (hθ' i).1 (hθ' i).2
    have h₁ := (div_eq_iff hsin.ne').mp he
    have h₂ := hsep (i+1) (i+2) (by fin_cases i <;> decide)
    have h₃ : 1/2 ≤ sin (θ i) := by nlinarith [mul_nonneg (sub_nonneg.mpr hs') hsin.le]
    by_contra! hn
    have ht := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [(hθ' i).1,pi_pos])
      (by linarith [pi_pos] : π/6 ≤ π/2) hn
    rw [sin_pi_div_six] at ht
    linarith
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ θ (Finset.univ_nonempty)
  have hmax : π/3 ≤ θ i := by
    have h₁ : (∑ j, θ j) ≤ ∑ _j : Fin 3, θ i := Finset.sum_le_sum hi
    rw [hθsum, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
    norm_num at h₁
    linarith
  have hupper : θ i ≤ 2*π/3 := by
    rw [Fin.sum_univ_three] at hθsum
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl|rfl|rfl <;> linarith [hmin 0,hmin 1,hmin 2]
  have hsin : √3/2 ≤ sin (θ i) := by
    rw [← sin_pi_div_three]
    by_cases hc : θ i ≤ π/2
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hc hmax
    · rw [← sin_pi_sub (θ i)]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  rw [hD i]
  have h₁ := mul_le_mul (hsep (i+2) i (by fin_cases i <;> decide)) (hsep (i+1) i (by fin_cases i <;> decide))
    (by positivity) dist_nonneg
  have h₂ := mul_le_mul h₁ hsin (by positivity) (by positivity)
  unfold weight
  linarith only [h₂]

variable {A : Arrangement} {ι : Type} (P : SupportedPacking A ι)

def charge (r R a : ℝ) : ℝ :=
  if a = R then R^2 + 2*rate (R/r)*R*r else r^2*weight/π

theorem large_charge_bound {r R : ℝ} (hr : 0 < r) (hR : 8*r ≤ R) :
    π * charge r R R ≤ weight * R^2 := by
  have hR' : 0 < R := by linarith
  have h₁ : rate (R/r) ≤ 0.11 := by unfold rate; split <;> norm_num
  have h₂ : 2*rate (R/r)*R*r ≤ 0.028 * R^2 := by
    nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ R*r by positivity),
      mul_le_mul_of_nonneg_right hR hR'.le]
  rw [charge,ite_eq_left rfl]
  have h₃ : π * 1.028 ≤ weight := by unfold weight;linarith [pi_lt_d6,sqrt_bounds.1]
  linarith [mul_le_mul_of_nonneg_left h₂ pi_pos.le,mul_le_mul_of_nonneg_right h₃ (sq_nonneg R)]

theorem face_charge (hnum : TwoLargeCheck) {r R : ℝ} (hr : 0 < r) (hR : 8*r ≤ R)
    (hb : P.b = r) (hradii : ∀ i, P.radius i = r ∨ P.radius i = R) (f : P.Face) :
    (∑ i : Fin 3, charge r R (P.size (f.corner i)) * P.cornerAngle (f,i)) ≤ 2 * P.faceArea f := by
  let a := fun i => P.size (f.corner i)
  let θ := fun i => P.cornerAngle (f,i)
  let T := P.faceTriangle f
  let x := fun i => P.position (f.corner i)
  let s := P.clearance (f.corner 0) f.centre
  let D := 2*P.faceArea f
  have hR' : 0 < R := by linarith
  have hne : r ≠ R := by linarith
  have hs : 0 ≤ s := f.support.1.nonneg
  have hs' : s ≤ r := f.support.1.small.le.trans_eq hb
  have htan (i : Fin 3) : dist f.centre (x i) = a i + s := f.support.2 i
  have hsep (i j : Fin 3) (hij : i ≠ j) : a i + a j ≤ dist (x i) (x j) :=
    P.separate (fun he => hij (T.independent.injective (congrArg P.position he)))
  have hθ (i : Fin 3) : θ i = ∠ (x (i+1)) (x i) (x (i+2)) := rfl
  have hθ' (i : Fin 3) : θ i ∈ Set.Ioo 0 π := P.corner_angle_range (f,i)
  have hsum : ∑ i, θ i = π := by
    rw [Fin.sum_univ_three]
    change ∠ (x 1) (x 0) (x 2) + ∠ (x 2) (x 1) (x 0) + ∠ (x 0) (x 2) (x 1) = π
    have he := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (x 1)
      (p₁ := x 2) (p₂ := x 0) (T.independent.injective.ne (by decide))
    rw [EuclideanGeometry.angle_comm (x 2) (x 0) (x 1),
      EuclideanGeometry.angle_comm (x 0) (x 1) (x 2),
      EuclideanGeometry.angle_comm (x 1) (x 2) (x 0)] at he
    exact he
  have hD (i : Fin 3) : D = dist (x (i+2)) (x i) * dist (x (i+1)) (x i) * sin (θ i) :=
    P.faceArea_at f i
  have hsame (b : ℝ) (hb : 0 < b) (hb' : r ≤ b) (h₁ : ∀ i, a i = b) :
      weight * b^2 ≤ D := by
    apply equal_face T hb hs (hs'.trans hb') f.centre
      (fun i => (htan i).trans (by rw [h₁])) _ θ hθ hθ' hsum hD
    intro i j hij
    have h₂ := hsep i j hij
    rw [h₁,h₁,← two_mul] at h₂
    exact h₂
  have hunit : charge r R r = r^2*weight/π := by rw [charge,ite_eq_right hne]
  have hlarge : charge r R R = R^2 + 2*rate (R/r)*R*r := by rw [charge,ite_eq_left rfl]
  have hone (i : Fin 3) (h₁ : a i = R) (h₂ : a (i+1) = r) (h₃ : a (i+2) = r) :
      r^2 * weight + (charge r R R - charge r R r) * θ i ≤ D := by
    rw [hunit,hlarge,hθ]
    have hd := hD i
    rw [hθ,dist_comm (x (i+2)) (x i),dist_comm (x (i+1)) (x i),
      mul_comm (dist (x i) (x (i+2)))] at hd
    apply one_face (x := x (i+1)) (y := x (i+2)) (z := x i) (o := f.centre) hr hR hs hs' (by rw [htan,h₂]) (by rw [htan,h₃]) (by rw [htan,h₁])
      _ _ _ (hθ' i).1 (hθ' i).2 hd
    · simpa [h₂,h₃,← two_mul] using hsep (i+1) (i+2) (by fin_cases i <;> decide)
    · rw [← h₁,← h₂]
      exact hsep _ _ (by fin_cases i <;> decide)
    · rw [← h₁,← h₃]
      exact hsep _ _ (by fin_cases i <;> decide)
  have htwo (i : Fin 3) (h₁ : a i = R) (h₂ : a (i+1) = R) (h₃ : a (i+2) = r) :
      r^2 * weight + (charge r R R - charge r R r) * (θ i + θ (i+1)) ≤ D := by
    rw [hunit,hlarge,hθ,hθ]
    have hd := hD i
    rw [hθ,dist_comm (x (i+2)) (x i),dist_comm (x (i+1)) (x i),
      mul_comm (dist (x i) (x (i+2)))] at hd
    rw [show i+1+1 = i+2 by fin_cases i <;> rfl,show i+1+2 = i by fin_cases i <;> rfl,
      EuclideanGeometry.angle_comm (x (i+2)) (x (i+1)) (x i)]
    apply two_face (a := x i) (b := x (i+1)) (c := x (i+2)) (o := f.centre) hnum hr hR hs hs' (by rw [htan,h₁]) (by rw [htan,h₂]) (by rw [htan,h₃])
      _ _ _ _ hd
    · simpa [h₁,h₂,← two_mul] using hsep i (i+1) (by fin_cases i <;> decide)
    · rw [← h₁,← h₃]
      exact hsep _ _ (by fin_cases i <;> decide)
    · rw [← h₂,← h₃]
      exact hsep _ _ (by fin_cases i <;> decide)
    · intro z hz
      have hn := f.support
      have hne : f.corner (i+2) ≠ f.corner i := by
        have he := f.edge_distinct (i+2)
        rw [show i+2+1 = i by fin_cases i <;> rfl] at he
        exact he
      have hne' : f.corner (i+2) ≠ f.corner (i+1) := by
        have he := f.edge_distinct (i+1)
        rw [show i+1+1 = i+2 by fin_cases i <;> rfl] at he
        exact he.symm
      have h₄ := P.opposite_segment hn.1 hne hne'
        (hn.2 (i+2)) (hn.2 i) (hn.2 (i+1)) hz
      exact h₃.symm.trans_lt h₄
  change ∑ i, charge r R (a i) * θ i ≤ D
  have hw : charge r R r * π = r^2 * weight := by rw [hunit,div_mul_cancel₀ _ pi_ne_zero]
  have hw' := congrArg (fun x => charge r R r * x) hsum
  rw [hw,Fin.sum_univ_three] at hw'
  rw [Fin.sum_univ_three]
  have ha (i : Fin 3) : a i = r ∨ a i = R := hradii _
  rcases ha 0 with h₀|h₀ <;> rcases ha 1 with h₁|h₁ <;> rcases ha 2 with h₂|h₂
  · rw [h₀,h₁,h₂]
    have h := hsame r hr le_rfl (fun i => by fin_cases i <;> assumption)
    linarith
  · rw [h₀,h₁,h₂]
    linarith [hone 2 h₂ h₀ h₁]
  · rw [h₀,h₁,h₂]
    linarith [hone 1 h₁ h₂ h₀]
  · rw [h₀,h₁,h₂]
    have hx := htwo 1 h₁ h₂ h₀
    change r^2 * weight + (charge r R R - charge r R r) * (θ 1 + θ 2) ≤ D at hx
    linarith only [hw',hx]
  · rw [h₀,h₁,h₂]
    linarith [hone 0 h₀ h₁ h₂]
  · rw [h₀,h₁,h₂]
    have hx := htwo 2 h₂ h₀ h₁
    change r^2 * weight + (charge r R R - charge r R r) * (θ 2 + θ 0) ≤ D at hx
    linarith only [hw',hx]
  · rw [h₀,h₁,h₂]
    have hx := htwo 0 h₀ h₁ h₂
    change r^2 * weight + (charge r R R - charge r R r) * (θ 0 + θ 1) ≤ D at hx
    linarith only [hw',hx]
  · rw [h₀,h₁,h₂]
    have h := hsame R hR' (by linarith) (fun i => by fin_cases i <;> assumption)
    have h₁' := congrArg (fun x => charge r R R * x) hsum
    rw [Fin.sum_univ_three] at h₁'
    linarith [large_charge_bound hr hR]

end
end GlobalOptimality.Collar

