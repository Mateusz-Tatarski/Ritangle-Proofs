import GlobalOptimality.Interior
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Weighted face charges

The local estimates in Sections 13.4–13.5 of the paper. The mixed-face
angle bound uses two original middle centres and one large centre. The
short-edge payment uses both adjacent faces of the large-centre edge.
-/

namespace GlobalOptimality.FaceCharges

open Real Filter
open scoped Topology
open scoped EuclideanGeometry

noncomputable section

/-- A middle vertex in a mixed triangle with two middle centres.
The two long sides need only be within 1.655 of each other. -/
theorem mixed_angle {a b c : ℂ} (hx : 9 ≤ dist a b)
    (hd : |dist a b - dist a c| ≤ 1.655)
    (hℓ : 2 ≤ dist c b) (hℓ' : dist c b ≤ 3.54) :
    π/6 ≤ ∠ a b c := by
  let x := dist a b
  let y := dist a c
  let ℓ := dist c b
  have hx₀ : 0 < x := by dsimp [x]; linarith
  have hℓ₀ : 0 < ℓ := by dsimp [ℓ]; linarith
  have hy : x - 1.655 ≤ y := by dsimp [x, y]; linarith [(abs_le.mp hd).2]
  have hsq := pow_le_pow_left₀ (by dsimp [x]; linarith : 0 ≤ x - 1.655) hy 2
  have hcos := EuclideanGeometry.law_cos a b c
  change y*y = x*x + ℓ*ℓ - 2*x*ℓ*cos (∠ a b c) at hcos
  have h₁ : 2*x*ℓ*cos (∠ a b c) ≤ 2*x*1.655 + ℓ^2 - 1.655^2 := by
    linarith only [hcos, hsq]
  have h₂ : 2*x*1.655 + ℓ^2 - 1.655^2 ≤ ℓ/2 * (2*x*1.655 + 4 - 1.655^2) := by
    have h₃ : 0 ≤ (ℓ - 2) * (2*x*1.655 - 1.655^2 - 2*ℓ) :=
      mul_nonneg (by dsimp [ℓ]; linarith) (by dsimp [ℓ,x]; linarith)
    linarith only [h₃]
  have h₄ : 2*x*1.655 + 4 - 1.655^2 ≤ 4*x*0.866 := by dsimp [x]; linarith
  have h₅ : cos (∠ a b c) ≤ 0.866 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*x*ℓ by positivity)
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ ℓ/2)]
  by_contra! h
  have h₆ : 0.866 < cos (π/6) := by
    rw [cos_pi_div_six]
    have : 1.732 < √(3:ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have h₇ := strictAntiOn_cos
    (show ∠ a b c ∈ Set.Icc 0 π from ⟨EuclideanGeometry.angle_nonneg _ _ _,
      EuclideanGeometry.angle_le_pi _ _ _⟩)
    (show π/6 ∈ Set.Icc 0 π from ⟨by positivity, by linarith [pi_pos]⟩) h
  linarith

/-- A single transfer on the real-real edge is covered by the deficits
from the maximum grant count. Angles are measured in radians. -/
theorem transfer_payment {n i j θ φ C : ℝ} (hi : i ≤ n) (hj : j ≤ n)
    (hθ : π/6 ≤ θ) (hφ : π/6 ≤ φ) (hC : |C| ≤ ((n-i)+(n-j))/6) :
    θ/π * (i-4) + φ/π * (j-4) + C ≤ (θ+φ)/π * (n-4) := by
  have hx : 1/6 ≤ θ/π := (le_div_iff₀ pi_pos).mpr (by linarith)
  have hy : 1/6 ≤ φ/π := (le_div_iff₀ pi_pos).mpr (by linarith)
  rw [add_div]
  linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hj), (abs_le.mp hC).2]

/-- Apply the cap used for a mixed face in scaled units. -/
theorem mixed_charge {n i j θ φ C o W μ q : ℝ} (hi : i ≤ n) (hj : j ≤ n)
    (hθ : π/6 ≤ θ) (hφ : π/6 ≤ φ) (hC : |C| ≤ ((n-i)+(n-j))/6)
    (ho : 0 ≤ o) (hμ : 0 < μ) (hq : 0 < q) (hW : n-4 ≤ μ*q*W) :
    (θ/π * (i-4) + φ/π * (j-4) + C - o) / (μ*q) ≤ W*(θ+φ)/π := by
  apply (div_le_iff₀ (by positivity)).mpr
  have ht : 0 ≤ (θ+φ)/π := div_nonneg (by linarith [pi_pos]) pi_pos.le
  rw [mul_div_assoc]
  linarith only [transfer_payment hi hj hθ hφ hC, ho, mul_le_mul_of_nonneg_left hW ht]

/-- The .18 cap on the edge credit makes the second derivative of the
surplus strictly negative on the short-edge branch. -/
theorem curvature_negative {h Y D α w : ℝ} (hY : 0 < Y) (h₀ : Y < h)
    (hD : 0 < D) (hα : α ≤ 0.18) (hw : 0 ≤ w) (hw' : w < 0.74) :
    -4*h/Y - 2*D*h/Y^3 + 4*α*w < 0 := by
  have hh : 0 < h := hY.trans h₀
  have hf : 4 < 4*h/Y := (lt_div_iff₀ hY).mpr (by linarith)
  have hp : 0 < 2*D*h/Y^3 := by positivity
  have hfp : -4*h/Y < -4 := by rw [neg_mul, neg_div]; linarith
  linarith only [hfp, hp, mul_le_mul_of_nonneg_right hα hw, hw']

/-- The short-edge justifying inequality before any support triangulation
is chosen. A possible separation from a third vertex increases with
its radius, so it suffices to use the smallest permitted radius b. -/
theorem short_edge_distance {A i b u g d : ℝ} (hi : 8 ≤ i) (hA : i ≤ A)
    (hb : 0 < b) (hb' : b ≤ 1) (hu : u ≤ b - 2*b^2/i)
    (hg : 0 ≤ g) (hg' : g < u) (hd : b ≤ d) :
    (d+b)^2 < (A+d)^2 - (A+g)^2 := by
  have hi₀ : 0 < i := by linarith
  have hA₀ : 0 < A := by linarith
  have hbg : 2*b^2 < (b-g)*i := by
    rw [← div_lt_iff₀ hi₀]
    linarith
  have hbg' : 0 < b-g := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hA hbg'.le
  have h₁ : 4*b^2 < (A+b)^2 - (A+g)^2 := by
    nlinarith only [hmul, hbg, mul_pos hbg' (show 0 < b+g by positivity)]
  nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ A-b by linarith)]

/-- The three-large-face comparison for the combined credit of three short edges. -/
theorem three_large_credit {A i c u w α : ℝ} (hi : 8 ≤ i) (hA : i ≤ A)
    (hu : 0 < u) (hw : 0 < w) (hα : 0 ≤ α)
    (ht : α ≤ ((√3 - π/2 - π*c/i)*i) / (3*w*(2*u+u^2/i))) :
    (A^2+2*c*A)*π/2 + 3*α*w*((A+u)^2-A^2) ≤ √3*A^2 := by
  have hi₀ : 0 < i := by linarith
  have hA₀ : 0 < A := by linarith
  have h := (le_div_iff₀ (by positivity : 0 < 3*w*(2*u+u^2/i))).mp ht
  have h₁ : π*c + 3*α*w*(2*u+u^2/i) ≤ (√3-π/2)*i := by
    linarith only [h, div_mul_cancel₀ (π*c) hi₀.ne']
  have h₂ : 0 ≤ √3-π/2 := by
    have hm : 1.732 < √(3:ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith [pi_lt_d4]
  have h₃ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg u) hi₀ hA)
    (show 0 ≤ 3*α*w by positivity)
  have h₄ : π*c + 3*α*w*(2*u+u^2/A) ≤ (√3-π/2)*A := by
    linarith only [h₁, h₃, mul_le_mul_of_nonneg_left hA h₂]
  linarith only [mul_le_mul_of_nonneg_right h₄ hA₀.le,
    congrArg (fun x => 3*α*w*x) (div_mul_cancel₀ (u^2) hA₀.ne')]

/-- A bound for the three-real charge in (13.7), with the transfer sum
and the overlap and trapped-disc deductions grouped into a single correction. -/
def charge (n : Fin 3 → ℝ) (hn : n 1 ≤ n 0) (hn' : n 2 ≤ n 1) (T O loss : ℝ) : Interior.Charge where
  n := n
  n₀₁ := hn
  n₁₂ := hn'
  g := 1
  hg := one_pos
  k := 4
  H := T - O - 2 * loss

theorem charge_eq (n : Fin 3 → ℝ) (hn : n 1 ≤ n 0) (hn' : n 2 ≤ n 1)
    (T O loss : ℝ) (F : Interior.Face) :
    (charge n hn hn' T O loss).value F =
    (∑ i, F.θ i / π * (n i - 4)) + T - O - 2*loss := by
  rw [Fin.sum_univ_three]
  unfold Interior.Charge.value charge
  dsimp only
  have h := F.θ_sum
  have hp := pi_pos
  field_simp
  linarith

/-- The first branch of the interior test proves (13.7) for every
middle-centre triangle whose upper count and correction satisfy the test. -/
theorem three_real_charge (n : Fin 3 → ℝ) (hn : n 1 ≤ n 0) (hn' : n 2 ≤ n 1)
    (T O loss : ℝ) (F : Interior.Face) {μ L : ℝ} (hμ : 0 < μ)
    (hL : 0 < L) (hside : L ≤ 4 * F.r ^ 2)
    (hs : (charge n hn hn' T O loss).s₁ < 0.931 * μ * L)
    (hs₀ : (charge n hn hn' T O loss).s₀ ≤ 0.8660254 * μ * L) :
    (∑ i, F.θ i / π * (n i - 4)) + T - O - 2*loss ≤ μ * F.D := by
  rw [← charge_eq n hn hn' T O loss F]
  exact (charge n hn hn' T O loss).angular_test F hμ hL hside hs hs₀

/-- A failing test with small upper charge confines the last centre to
the two equilateral-apex discs of the edge-projection algorithm. -/
theorem projection_of_failure (n : Fin 3 → ℝ) (hn : n 1 ≤ n 0) (hn' : n 2 ≤ n 1)
    (T O loss : ℝ) (F : Interior.Face) {μ L : ℝ} (hμ : 0 < μ)
    (hL : 0 < L) (hside : L ≤ 4 * F.r ^ 2)
    (hs : (charge n hn hn' T O loss).s₁ < 0.931 * μ * L)
    (hfail : μ * F.D < (∑ i, F.θ i / π * (n i - 4)) + T - O - 2*loss) :
    let a := F.T.points 0
    let b := F.T.points 1
    let c := F.T.points 2
    let radius := (L - 2 * √(L^2 - F.D^2)) / √(3*L)
    dist c (Interior.apex a b) ≤ radius ∨ dist c (Interior.apex b a) ≤ radius := by
  rw [← charge_eq n hn hn' T O loss F] at hfail
  have he := ((charge n hn hn' T O loss).excess_of_failure F hμ hL hside hs hfail).2.2
  have hb := div_le_div_of_nonneg_right he (by positivity : 0 ≤ √(3*L))
  exact (F.projection hL hside).imp (fun h => h.trans hb) (fun h => h.trans hb)

/-- A triple intersection of the inflated site grants is impossible.
The sum of the three squared separations is at most three times the
sum of squared norms about the site, by the centroid identity. -/
theorem no_triple_grant {a b c x : ℂ} {r : ℝ} (hr : 0 < r)
    (hab : 2*r ≤ dist a b) (hbc : 2*r ≤ dist b c) (hca : 2*r ≤ dist c a)
    (ha : dist a x ≤ 1.02*r) (hb : dist b x ≤ 1.02*r) (hc : dist c x ≤ 1.02*r) :
    False := by
  have h₁ := pow_le_pow_left₀ (show 0 ≤ 2*r by positivity) hab 2
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 2*r by positivity) hbc 2
  have h₃ := pow_le_pow_left₀ (show 0 ≤ 2*r by positivity) hca 2
  have h₄ := pow_le_pow_left₀ dist_nonneg ha 2
  have h₅ := pow_le_pow_left₀ dist_nonneg hb 2
  have h₆ := pow_le_pow_left₀ dist_nonneg hc 2
  have h : dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2 ≤
      3 * (dist a x ^ 2 + dist b x ^ 2 + dist c x ^ 2) := by
    simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    nlinarith only [sq_nonneg (a.re+b.re+c.re-3*x.re), sq_nonneg (a.im+b.im+c.im-3*x.im)]
  nlinarith only [h₁, h₂, h₃, h₄, h₅, h₆, h, sq_pos_of_pos hr]

/-- The numerical mesh inequality extends a grant to distance 1.02r
from every possible true centre in the same square. -/
theorem grant_radius {z c c' : ℂ} {q₁ q₂ r m : ℝ}
    (h₁ : 0 ≤ r) (h₂ : q₁ ≤ r^2)
    (hmesh : √q₂ + √2/m < 1.02 * √q₁)
    (hbox : dist c c' ≤ √2/m) (hsite : dist z c' ≤ √q₂) :
    dist c z < 1.02 * r := by
  have h' := Real.sqrt_le_sqrt h₂
  rw [Real.sqrt_sq h₁] at h'
  linarith [dist_triangle c c' z, dist_comm c' z]

/-- The interpolation argument in the short-edge estimate. The
distance bound holds throughout the closed segment joining the two
large centres. -/
theorem short_edge_segment {a b c : ℂ} {A i b₀ u g d t : ℝ}
    (hi : 8 ≤ i) (hA : i ≤ A) (hb : 0 < b₀) (hb' : b₀ ≤ 1)
    (hu : u ≤ b₀ - 2*b₀^2/i) (hg : 0 ≤ g) (hg' : g < u) (hd : b₀ ≤ d)
    (hab : dist a b = 2 * (A+g)) (ha : A+d ≤ dist c a) (hc : A+d ≤ dist c b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    d+b₀ < dist c (AffineMap.lineMap a b t) := by
  have hA₀ : 0 < A := by linarith
  have hd₀ := hb.trans_le hd
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ A+d) ha 2
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ A+d) hc 2
  have h₃ : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t - 1/2)]
  have h₄ : dist c (AffineMap.lineMap a b t)^2 =
      (1-t)*dist c a^2 + t*dist c b^2 - t*(1-t)*dist a b^2 := by
    rw [AffineMap.lineMap_apply_module]
    simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hab] at h₄
  have h₅ : (d+b₀)^2 < dist c (AffineMap.lineMap a b t)^2 := by
    linarith only [h₄, short_edge_distance hi hA hb hb' hu hg hg' hd,
      mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left h₂ ht,
      mul_le_mul_of_nonneg_right h₃ (sq_nonneg (2*(A+g)))]
  nlinarith [dist_nonneg (x := c) (y := AffineMap.lineMap a b t)]

/-- Doubled surplus for two large vertices with a third centre on the
perpendicular bisector, after charging a short edge. Here u is the
threshold half-distance including the large radius. -/
def surplus (B C Z α w u h : ℝ) : ℝ :=
  2*h*√(B^2-h^2) - 2*C*arctan (√(B^2-h^2)/h) - Z - 2*α*w*(u^2-h^2)

private theorem height_deriv {B h : ℝ} (hY : 0 < B^2 - h^2) :
    HasDerivAt (fun x => √(B^2-x^2)) (-h/√(B^2-h^2)) h := by
  convert (((hasDerivAt_id' h).pow 2).const_sub (B^2)).sqrt hY.ne' using 1
  simp only [Pi.pow_apply]
  ring

theorem surplus_deriv {B C Z α w u h : ℝ} (hh : 0 < h) (hY : 0 < B^2 - h^2) :
    HasDerivAt (surplus B C Z α w u)
      (4 * √(B^2-h^2) - 2*(B^2-C)/√(B^2-h^2) + 4*α*w*h) h := by
  have hy := height_deriv hY
  have hy₀ : 0 < √(B^2-h^2) := by positivity
  have hsq := Real.sq_sqrt hY.le
  have hangle : HasDerivAt (fun x => arctan (√(B^2-x^2)/x)) (-1/√(B^2-h^2)) h := by
    have hd := (hasDerivAt_arctan _).comp h (hy.fun_div (hasDerivAt_id' h) hh.ne')
    convert hd using 1 <;> try rfl
    field_simp
    ring
  have hd := (((((hasDerivAt_id' h).const_mul 2).mul hy).sub
    (hangle.const_mul (2*C))).sub_const Z).sub
    ((((hasDerivAt_id' h).pow 2).const_sub (u^2)).const_mul (2*α*w))
  convert hd using 1 <;> try rfl
  field_simp
  linear_combination 2 * hsq

theorem surplus_concave {B C Z α w u l t : ℝ} (hD : 0 < B^2-C)
    (hα : α ≤ 0.18) (hw : 0 ≤ w) (hw' : w < 0.74)
    (hl : 0 < l) (ht : t^2 < B^2) (hlarge : B^2 < 2*l^2) :
    ConcaveOn ℝ (Set.Icc l t) (surplus B C Z α w u) := by
  have cond (x : ℝ) (hx : x ∈ Set.Icc l t) : 0 < x ∧ 0 < B^2-x^2 :=
    ⟨hl.trans_le hx.1, sub_pos.mpr ((pow_le_pow_left₀ (hl.le.trans hx.1) hx.2 2).trans_lt ht)⟩
  apply (strictConcaveOn_of_deriv2_neg' (convex_Icc _ _) _ _).concaveOn
  · exact fun x hx => (surplus_deriv (cond x hx).1 (cond x hx).2).continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨hx₀, hy₀⟩ := cond x hx
    have hy : 0 < √(B^2-x^2) := by positivity
    have hys : √(B^2-x^2) < x := by
      rw [Real.sqrt_lt hy₀.le hx₀.le]
      nlinarith [pow_le_pow_left₀ hl.le hx.1 2]
    have he : deriv (surplus B C Z α w u) =ᶠ[nhds x]
        fun z => 4 * √(B^2-z^2) - 2*(B^2-C)/√(B^2-z^2) + 4*α*w*z := by
      have h1 := (continuousAt_id (x := x)).eventually (lt_mem_nhds hx₀)
      have h2 : ∀ᶠ z in nhds x, 0 < B^2-z^2 :=
        (show ContinuousAt (fun z => B^2-z^2) x by fun_prop).eventually (lt_mem_nhds hy₀)
      filter_upwards [h1, h2] with z hz hz'
      exact (surplus_deriv hz hz').deriv
    have yd := height_deriv hy₀
    have hd := ((yd.const_mul 4).sub ((hasDerivAt_const x (2*(B^2-C))).fun_div yd hy.ne')).add
      ((hasDerivAt_id' x).const_mul (4*α*w))
    change deriv (deriv (surplus B C Z α w u)) x < 0
    rw [he.deriv_eq]
    rw [show (fun z => 4 * √(B^2-z^2) - 2*(B^2-C)/√(B^2-z^2) + 4*α*w*z) =
      ((fun z => 4 * √(B^2-z^2)) - fun z => 2*(B^2-C)/√(B^2-z^2)) + fun z => 4*α*w*z from rfl, hd.deriv]
    convert curvature_negative hy hys hD hα hw hw' using 1
    field_simp
    ring

/-- The endpoint tests suffice for each intervening half-distance. -/
theorem surplus_nonneg {B C Z α w u l t x : ℝ} (hD : 0 < B^2-C)
    (hα : α ≤ 0.18) (hw : 0 ≤ w) (hw' : w < 0.74)
    (hl : 0 < l) (ht : t^2 < B^2) (hlarge : B^2 < 2*l^2)
    (h₁ : 0 ≤ surplus B C Z α w u l) (h₂ : 0 ≤ surplus B C Z α w u t)
    (hx : x ∈ Set.Icc l t) : 0 ≤ surplus B C Z α w u x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with he | he
  · rwa [le_antisymm hx.2 (he.ge.trans hx.1)]
  let k := (x-l)/(t-l)
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr he.le)
  have hk' : k ≤ 1 := (div_le_iff₀ (sub_pos.mpr he)).mpr (by linarith [hx.2])
  have he' : (1-k) * l + k*t = x := by
    dsimp [k]
    field_simp
    ring
  have hc := (surplus_concave (Z := Z) (u := u) hD hα hw hw' hl ht hlarge).2
    (show l ∈ Set.Icc l t from ⟨le_rfl, he.le⟩) (show t ∈ Set.Icc l t from ⟨he.le, le_rfl⟩)
    (sub_nonneg.mpr hk') hk (sub_add_cancel 1 k)
  simp only [smul_eq_mul, he'] at hc
  exact (add_nonneg (mul_nonneg (sub_nonneg.mpr hk') h₁) (mul_nonneg hk h₂)).trans hc

end
end GlobalOptimality.FaceCharges
