import GlobalOptimality.CollarBound

/-! # Polynomial comparison for one large corner

Here v is the reciprocal of the scaled large radius. The half-difference
of the long sides is t, and q is the transverse half-width. The polynomial
is affine in W and t, quadratic in v and concave in q.
-/

namespace GlobalOptimality.Mixed
noncomputable section
set_option maxHeartbeats 1000000

def G {K : Type} [Field K] (x m e z T W v t q : K) : K :=
  2*q*((1-v^2*q^2/3)*(2*x-2+2*t+W/2) +
    v*(x^2+2*x*t+2*e+3183/10000*z*W-2*q^2/3)) -
    T*W*(1+v*(x+t)-39/100*v^2*m^2)

def gap {K : Type} [Field K] (b x k t q v : K) : K :=
  x-b+t+v/2*(x^2+2*x*t-2*q^2+3*b^2)-k*q*(1+v*(x+t))

/-- A linear function is bounded below by its two endpoint values. -/
theorem affine {a x b y l u : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hl : 0 ≤ l) (hu : 0 ≤ u)
    (h : (b-a)*y = (b-x)*l+(x-a)*u) (he : x = a → y = l) : 0 ≤ y := by
  rcases (ha.trans hb).eq_or_lt with hc|hc
  · rwa [he (by linarith)]
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hc)
  rw [h]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hb) hl) (mul_nonneg (sub_nonneg.mpr ha) hu)

theorem quadratic {f : ℝ → ℝ} {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hl : 0 ≤ f a) (hu : 0 ≤ f b) (hm : f a+f b ≤ 4*f ((a+b)/2))
    (he : (b-a)^2*f x = (b-x)^2*f a+(x-a)^2*f b+
      (b-x)*(x-a)*(4*f ((a+b)/2)-f a-f b)) : 0 ≤ f x := by
  rcases (ha.trans hb).eq_or_lt with hc|hc
  · rwa [show x=a by linarith]
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (sub_pos.mpr hc))
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hl) (mul_nonneg (sq_nonneg _) hu))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha)) (by linarith))

structure Ranges (x m e z T W v : ℝ) : Prop where
  x₀ : 0.885 ≤ x
  x₁ : x ≤ 1
  m₀ : 0.885 ≤ m
  m₁ : m ≤ 1
  e₀ : 0.17 ≤ e
  e₁ : e ≤ 0.18
  z₀ : 0 ≤ z
  z₁ : z ≤ 1
  T₀ : 0 ≤ T
  T₁ : T ≤ 1
  W₀ : 3.46 ≤ W
  W₁ : W ≤ 3.81
  v₀ : 0 ≤ v
  v₁ : v ≤ 2/15

namespace Ranges

variable {x m e z T W v : ℝ}

theorem increase (h : Ranges x m e z T W v) {t u q : ℝ}
    (hl : 0.4 ≤ q) (hu : q ≤ 2) (ht : t ≤ u) :
    G x m e z T W v t q + (u-t) ≤ G x m e z T W v u q := by
  have hq : 0 < q := by linarith
  have hv := h.v₀
  have hw : 0 < W := by linarith [h.W₀]
  have hx : 0 < x := by linarith [h.x₀]
  have ht' : T*W*v ≤ 3.81*(2/15) := by
    apply mul_le_mul _ h.v₁ hv (by norm_num)
    linarith [h.W₁,mul_le_mul_of_nonneg_right h.T₁ hw.le]
  have hqv : v*q ≤ (2/15)*2 := mul_le_mul h.v₁ hu hq.le (by norm_num)
  have h₁ : 0.975 ≤ 1-v^2*q^2/3 := by
    nlinarith [pow_le_pow_left₀ (mul_nonneg hv hq.le) hqv 2]
  have h₂ : 1 ≤ 4*q*(1-v^2*q^2/3)+4*q*v*x-T*W*v := by
    linarith only [ht',mul_le_mul hl h₁ (by norm_num) hq.le,show 0 ≤ q*v*x by positivity]
  unfold G
  linarith only [mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr ht)]

theorem concave (h : Ranges x m e z T W v) {t q l : ℝ}
    (ht : 0 ≤ t) (hl : 0 ≤ l) (hq : l ≤ q) (hu : q ≤ 2)
    (ha : 0 ≤ G x m e z T W v t l) (hb : 0 ≤ G x m e z T W v t 2) :
    0 ≤ G x m e z T W v t q := by
  rcases (hq.trans hu).eq_or_lt with he|he
  · rwa [show q=l by linarith]
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr he)
  have hv := h.v₀
  have hp : 0 ≤ 2*x-2+2*t+W/2 := by linarith [h.x₀,h.W₀]
  have h₀ : 0 ≤ (2-q)*(q-l)*(2-l)*(q+2+l)*
      (2/3*v^2*(2*x-2+2*t+W/2)+4/3*v) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu)
      (sub_nonneg.mpr hq)) (sub_nonneg.mpr he.le)) (by linarith)) (by positivity)
  have h₁ := mul_nonneg (sub_nonneg.mpr hu) ha
  have h₂ := mul_nonneg (sub_nonneg.mpr hq) hb
  unfold G at h₁ h₂ ⊢
  linarith only [h₀,h₁,h₂]

theorem tangent (h : Ranges 1 1 e 1 1 W v) {t q : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1/20) (hq : 0 ≤ q) (hq' : 1 ≤ q^2+t^2)
    (hu : q ≤ 2) (ha : 0 ≤ G 1 1 e 1 1 W v 0 1) (hb : 0 ≤ G 1 1 e 1 1 W v 0 2) :
    0 ≤ G 1 1 e 1 1 W v t q := by
  have hl : 0.4 ≤ q := by nlinarith
  have h₀ := h.increase hl hu ht
  rcases le_total 1 q with h₁ | h₁
  · linarith only [ht,h₀,h.concave le_rfl (by norm_num) h₁ hu ha hb]
  have hc : 1-q ≤ t/20 := by nlinarith
  have hv := h.v₀
  have hW : 0 < W := by linarith [h.W₀]
  have hd : 2*(W/2+v*(1+2*e+3183/10000*W)) ≤ 5 := by
    have h' : 1+2*e+3183/10000*W ≤ 2.58 := by linarith [h.e₁,h.W₁]
    linarith only [h.W₁,mul_le_mul h.v₁ h' (by linarith [h.e₀,h.W₀]) (by norm_num)]
  have hm := mul_le_mul hd hc (sub_nonneg.mpr h₁) (by norm_num)
  have hn := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hq h₁ 3))
    (show 0 ≤ 2/3*v^2*(W/2)+4/3*v by positivity)
  unfold G at h₀ ha ⊢
  linarith only [ha,h₀,hm,hn,ht]

end Ranges
end
end GlobalOptimality.Mixed
