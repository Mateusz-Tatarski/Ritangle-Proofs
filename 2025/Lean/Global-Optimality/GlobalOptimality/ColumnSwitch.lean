import GlobalOptimality.InitialBoundary
import GlobalOptimality.StraightRows

/-! # A switch of owners on the first exterior columns

The comparison keeps both scale factors from radial projection.
The radius of the reference circle is in the interval [L,75].
-/

namespace GlobalOptimality.Columns
open Real Finset
noncomputable section

set_option maxHeartbeats 600000

private theorem scale {L R a b f u v : ℝ}
    (hL : 0 < L) (hR : L ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hvf : v ≤ f)
    (hf : f ≤ a) :
    (R + a + u) * (R + b + v) ≤ R ^ 2 *
      ((1 + a / R) * (1 + b / R) + (u + v) * (1 + (a+b) / L) / L) := by
  have hR' := hL.trans_le hR
  have h₁ := div_le_div_of_nonneg_left (add_nonneg ha hb) hL hR
  have h₂ := div_le_div_of_nonneg_left (show 0 ≤ 1 + (a+b) / L by positivity) hL hR
  have h₃ : R + a + b ≤ R ^ 2 * ((1 + (a+b) / L) / L) := by
    calc
      _ = R ^ 2 * ((1 + (a+b) / R) / R) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right (add_le_add_right h₁ 1) hR'.le).trans h₂) (sq_nonneg R)
  have hbase : (R + a) * (R + b) = R ^ 2 * ((1 + a / R) * (1 + b / R)) := by field_simp
  rw [mul_div_assoc]
  nlinarith only [hbase, mul_le_mul_of_nonneg_right h₃ (add_nonneg hu hv),
    mul_nonneg hu (show 0 ≤ a - v by linarith), mul_nonneg hb hv]


private theorem error {L R a b e E u : ℝ} {x c : ℂ}
    (hL : 0 < L) (hR : L ≤ R) (hr : R ≤ 75)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : e ≤ a) (heb : e ≤ b)
    (hs : a^2 ≤ 150*(a-e))
    (hE : (1+b/L)*(e*(2*a-e)) ≤ (1+e/75)*E^2)
    (hu : 0 ≤ u) (hx : R ≤ ‖x‖) (hxe : ‖x‖ ≤ R+e)
    (hc : ‖c‖ = R+a+u) (hcov : dist x c ≤ a) :
    (1+a/R)*(1+b/R)*dist (radialProjection R x) (radialProjection R c)^2 ≤
      E^2 - 2*(a-e)*u-u^2 := by
  have hp := hL.trans_le hR
  have he' : 0 ≤ e := by linarith
  let t := ‖x‖-R
  have ht : 0 ≤ t := sub_nonneg.mpr hx
  have ht' : t ≤ e := by dsimp [t]; linarith
  let D := dist (radialProjection R x) (radialProjection R c)
  let A := (1+a/R)*D^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hi := radial_projection_pair_identity R x c (by linarith) (by linarith)
  change (‖x‖ * ‖c‖) * D^2 = _ at hi
  have h₁ : (1+t/R)*A ≤ a^2-(a+u-t)^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    have hid : R^2*((1+t/R)*A) = ‖x‖*(R+a)*D^2 := by
      dsimp [t,A]
      field_simp
      ring
    rw [hid]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show R+a ≤ ‖c‖ by linarith) (norm_nonneg x)) (sq_nonneg D)
    rw [show a+u-t = -(‖x‖-‖c‖) by dsimp [t]; linarith, neg_sq]
    linarith only [hh,hi,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hcov 2)
      (sq_nonneg R)]
  have h₂ : (1+t/75)*A ≤ a^2-(a+u-t)^2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hA) h₁
    exact add_le_add_right (div_le_div_of_nonneg_left ht hp hr) _
  have h₃ : A ≤ a^2 := by linarith [mul_nonneg ht hA,sq_nonneg (a+u-t)]
  have h₄ : (1+e/75)*A ≤ e*(2*a-e) - (2*(a-e)*u+u^2) := by
    linarith only [h₂,mul_le_mul_of_nonneg_right (h₃.trans hs) (sub_nonneg.mpr ht'),
      mul_nonneg hu (sub_nonneg.mpr ht'),sq_nonneg (e-t)]
  have h₅ : 1+b/R ≤ 1+b/L :=
    add_le_add_right (div_le_div_of_nonneg_left hb hL hR) _
  have h₆ : 1+e/75 ≤ 1+b/R := add_le_add_right
    ((div_le_div_of_nonneg_left he' hp hr).trans (div_le_div_of_nonneg_right heb hp.le)) _
  have hw : 0 ≤ 2*(a-e)*u+u^2 := by
    have : 0 ≤ a-e := sub_nonneg.mpr he
    positivity
  apply le_of_mul_le_mul_left _ (show 0 < 1+e/75 by positivity)
  change (1+e/75)*((1+a/R)*(1+b/R)*D^2) ≤ _
  have hm := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1+b/R by positivity)
  dsimp [A] at hm
  linarith only [hm, hE, mul_le_mul_of_nonneg_right h₆ hw,
    mul_le_mul_of_nonneg_right h₅ (show 0 ≤ e*(2*a-e) from
      mul_nonneg he' (by linarith))]

/-- W bounds the projected step after multiplication by the scale factors. -/
structure Test (L a b e f w E F W : ℝ) : Prop where
  positive : 0 < L
  radii : 0 ≤ a ∧ 0 ≤ b
  bounds : e ≤ a ∧ f ≤ b ∧ e + 0.4 ≤ b ∧ f + 0.4 ≤ a
  slope : a^2 ≤ 150*(a-e) ∧ b^2 ≤ 150*(b-f)
  signs : 0 ≤ E ∧ 0 ≤ F ∧ 0 ≤ W
  dev₁ : (1+b/L)*(e*(2*a-e)) ≤ (1+e/75)*E^2
  dev₂ : (1+a/L)*(f*(2*b-f)) ≤ (1+f/75)*F^2
  pitch : (1+a/L)*(1+b/L)*w^2 ≤ W^2
  change : (4*a*b)*(1+(a+b)/L) ≤ 0.8*L
  check : (W+E+F)^2 < 4*a*b

private theorem pay {L a b e f w E F W u v X Y : ℝ}
    (T : Test L a b e f w E F W)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h₁ : X^2 ≤ E^2 - 2*(a-e)*u-u^2)
    (h₂ : Y^2 ≤ F^2 - 2*(b-f)*v-v^2) :
    (W+X+Y)^2 + (u+v)*0.8 + (a+u-b-v)^2 < (a+b)^2 := by
  obtain ⟨he,hf,he',hf'⟩ := T.bounds
  obtain ⟨hE,hF,hW⟩ := T.signs
  have hx : X ≤ E := by nlinarith [mul_nonneg (sub_nonneg.mpr he) hu]
  have hy : Y ≤ F := by nlinarith [mul_nonneg (sub_nonneg.mpr hf) hv]
  linarith only [h₁,h₂,T.check,mul_nonneg hu hv,mul_le_mul hx hy hY hE,
    mul_le_mul_of_nonneg_left (add_le_add hx hy) hW,
    mul_le_mul_of_nonneg_right he' hu, mul_le_mul_of_nonneg_right hf' hv]

theorem Test.excludes {L R a b e f w E F W : ℝ} {x y c d : ℂ}
    (T : Test L a b e f w E F W) (hR : L ≤ R) (hr : R ≤ 75)
    (hx : R ≤ ‖x‖) (hy : R ≤ ‖y‖) (hxe : ‖x‖ ≤ R+e) (hyf : ‖y‖ ≤ R+f)
    (hxy : dist (radialProjection R x) (radialProjection R y) ≤ w)
    (hc : R+a ≤ ‖c‖) (hd : R+b ≤ ‖d‖)
    (hxc : dist x c ≤ a) (hyd : dist y d ≤ b)
    (hsep : a+b ≤ dist c d) : False := by
  have hL := T.positive
  have hp := hL.trans_le hR
  obtain ⟨ha,hb⟩ := T.radii
  obtain ⟨he,hf,he',hf'⟩ := T.bounds
  obtain ⟨hE,hF,hW⟩ := T.signs
  let u := ‖c‖-(R+a)
  let v := ‖d‖-(R+b)
  have hu : 0 ≤ u := sub_nonneg.mpr hc
  have hv : 0 ≤ v := sub_nonneg.mpr hd
  have hcu : ‖c‖ = R+a+u := by dsimp [u]; ring
  have hdv : ‖d‖ = R+b+v := by dsimp [v]; ring
  have hvf : v ≤ f := by
    have h := norm_le_insert' d y
    rw [← dist_eq_norm,dist_comm] at h
    linarith
  let B := (1+a/R)*(1+b/R)
  let S := √B
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (by linarith [div_nonneg ha hp.le]) (by linarith [div_nonneg hb hp.le])
  have hS : 0 ≤ S := sqrt_nonneg _
  have hS₂ : S^2 = B := sq_sqrt (by linarith)
  let X := S * dist (radialProjection R x) (radialProjection R c)
  let Y := S * dist (radialProjection R y) (radialProjection R d)
  let D := dist (radialProjection R c) (radialProjection R d)
  have hX : 0 ≤ X := mul_nonneg hS dist_nonneg
  have hY : 0 ≤ Y := mul_nonneg hS dist_nonneg
  have hD : 0 ≤ D := dist_nonneg
  have h₁ : X^2 ≤ E^2-2*(a-e)*u-u^2 := by
    dsimp [X]
    rw [mul_pow,hS₂]
    exact error hL hR hr ha hb he (by linarith) T.slope.1 T.dev₁ hu hx hxe hcu hxc
  have h₂ : Y^2 ≤ F^2-2*(b-f)*v-v^2 := by
    dsimp [Y]
    rw [mul_pow,hS₂,show B = (1+b/R)*(1+a/R) from mul_comm _ _]
    exact error hL hR hr hb ha hf (by linarith) T.slope.2 T.dev₂ hv hy hyf hdv hyd
  have hw : S*w ≤ W := by
    apply le_of_sq_le_sq _ hW
    rw [mul_pow,hS₂]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg w)) T.pitch
    exact mul_le_mul (add_le_add_right (div_le_div_of_nonneg_left ha hL hR) _)
      (add_le_add_right (div_le_div_of_nonneg_left hb hL hR) _) (by positivity) (by positivity)
  have hD' : S*D ≤ W+X+Y := by
    have h : D ≤ w + dist (radialProjection R x) (radialProjection R c) +
        dist (radialProjection R y) (radialProjection R d) := by
      dsimp [D]
      linarith only [hxy, dist_comm (radialProjection R c) (radialProjection R x),
        dist_triangle (radialProjection R c) (radialProjection R x) (radialProjection R d),
        dist_triangle (radialProjection R x) (radialProjection R y) (radialProjection R d)]
    dsimp [X,Y]
    linarith only [hw,mul_le_mul_of_nonneg_left h hS]
  have hD₂ : B*D^2 ≤ (W+X+Y)^2 := by
    rw [← hS₂,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hS hD) hD' 2
  have hD₃ : D^2 ≤ 4*a*b := by
    have hX' : X ≤ E := by nlinarith only [h₁,hE,hX,mul_nonneg (sub_nonneg.mpr he) hu,sq_nonneg u]
    have hY' : Y ≤ F := by nlinarith only [h₂,hF,hY,mul_nonneg (sub_nonneg.mpr hf) hv,sq_nonneg v]
    linarith only [hD₂, mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg D),T.check,
      pow_le_pow_left₀ (by positivity : 0 ≤ W+X+Y)
        (show W+X+Y ≤ W+E+F by linarith only [hX',hY']) 2]
  have hscale := scale hL hR ha hb hu hv hvf (by linarith : f ≤ a)
  have hid := radial_projection_pair_identity R c d (by linarith) (by linarith)
  change (‖c‖ * ‖d‖) * D ^ 2 = _ at hid
  rw [← hcu, ← hdv] at hscale
  have hmul := mul_le_mul_of_nonneg_right hscale (sq_nonneg D)
  have hsq := pow_le_pow_left₀ (add_nonneg ha hb) hsep 2
  have hbad : dist c d ^ 2 ≤ (W+X+Y)^2 + (u+v)*0.8 + (a+u-b-v)^2 := by
    have h₃ : (1+(a+b)/L)/L*D^2 ≤ 0.8 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hL]
      linarith only [T.change,mul_le_mul_of_nonneg_left hD₃
        (show 0 ≤ 1+(a+b)/L by positivity)]
    have h₄ := mul_le_mul_of_nonneg_left h₃ (add_nonneg hu hv)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    rw [hcu, hdv] at hid hmul
    rw [mul_div_assoc] at hmul
    have h₅ := mul_le_mul_of_nonneg_left (add_le_add hD₂ h₄) (sq_nonneg R)
    dsimp [B] at h₅
    linarith only [hid,hmul,h₅]
  exact ((pay T hu hv hX hY h₁ h₂).trans_le hsq).not_ge hbad

/-- The switch test only needs lower bounds on the actual owner sizes. -/
theorem Test.same {L R a b e f w E F W p q : ℝ} {x y z t : ℂ}
    (T : Test L a b e f w E F W) (hR : L ≤ R) (hr : R ≤ 75)
    (hx : R ≤ ‖x‖) (hy : R ≤ ‖y‖) (hxe : ‖x‖ ≤ R+e) (hyf : ‖y‖ ≤ R+f)
    (hxy : dist (radialProjection R x) (radialProjection R y) ≤ w)
    (hz : R+p ≤ ‖z‖) (ht : R+q ≤ ‖t‖)
    (hxz : dist x z ≤ p) (hyt : dist y t ≤ q)
    (ha : a ≤ p) (hb : b ≤ q) (hsep : p+q ≤ dist z t) : False := by
  obtain ⟨c, hc, hcov⟩ := shrink_toward z x T.radii.1 ha
    (le_refl (0:ℝ)) (by simpa using hxz)
  obtain ⟨d, hd, hcov'⟩ := shrink_toward t y T.radii.2 hb
    (le_refl (0:ℝ)) (by simpa using hyt)
  refine T.excludes hR hr hx hy hxe hyf hxy ?_ ?_ (by simpa using hcov) (by simpa using hcov')
    (shrink_preserves_separation hsep hc hd)
  · have h := norm_le_insert' z c
    rw [← dist_eq_norm,dist_comm] at h
    linarith
  · have h := norm_le_insert' t d
    rw [← dist_eq_norm,dist_comm] at h
    linarith

end
end GlobalOptimality.Columns
