module

public import GlobalOptimality.GrownSeparation

@[expose] public section

namespace GlobalOptimality

private theorem dot_le_of_power {x y : ℂ} {a b w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hxy : a+b ≤ dist x y)
    (hx : ‖x‖^2 = a^2+w) (hy : ‖y‖^2 = b^2+w) :
    planeDot x y ≤ w-a*b := by
  have hs := pow_le_pow_left₀ (add_nonneg ha hb) hxy 2
  rw [dist_sq_dot,hx,hy] at hs
  nlinarith only [hs]

/-- Any common power of three pairwise separated discs is at least
abc/(a+b+c). No sign assumption on the common power is needed. -/
theorem triple_power_lower {x y z : ℂ} {a b c w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hxy : a+b ≤ dist x y) (hyz : b+c ≤ dist y z) (hzx : c+a ≤ dist z x)
    (hx : ‖x‖^2=a^2+w) (hy : ‖y‖^2=b^2+w) (hz : ‖z‖^2=c^2+w) :
    a*b*c/(a+b+c) ≤ w := by
  let u := b+c
  let v := c+a
  let t := a+b
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hab := mul_le_mul_of_nonneg_left (dot_le_of_power ha.le hb.le hxy hx hy)
    (show 0 ≤ 2*u*v by positivity)
  have hbc := mul_le_mul_of_nonneg_left (dot_le_of_power hb.le hc.le hyz hy hz)
    (show 0 ≤ 2*v*t by positivity)
  have hca := mul_le_mul_of_nonneg_left (dot_le_of_power hc.le ha.le hzx hz hx)
    (show 0 ≤ 2*t*u by positivity)
  have hpos : 0 ≤ u^2*(a^2+w)+v^2*(b^2+w)+t^2*(c^2+w)+
      2*u*v*planeDot x y+2*v*t*planeDot y z+2*t*u*planeDot z x := by
    have hx' := (planeDot_norm_sq x).trans hx
    have hy' := (planeDot_norm_sq y).trans hy
    have hz' := (planeDot_norm_sq z).trans hz
    have hn₁ := sq_nonneg (u*x.re+v*y.re+t*z.re)
    have hn₂ := sq_nonneg (u*x.im+v*y.im+t*z.im)
    unfold planeDot at hx' hy' hz' ⊢
    linear_combination (norm := skip) hn₁+hn₂+u^2*hx'+v^2*hy'+t^2*hz'
    ring_nf
    exact le_rfl
  have hupper : 0 ≤ u^2*(a^2+w)+v^2*(b^2+w)+t^2*(c^2+w)+
      2*u*v*(w-a*b)+2*v*t*(w-b*c)+2*t*u*(w-c*a) := by
    linarith only [hpos,hab,hbc,hca]
  have hid : u^2*(a^2+w)+v^2*(b^2+w)+t^2*(c^2+w)+
      2*u*v*(w-a*b)+2*v*t*(w-b*c)+2*t*u*(w-c*a) =
      4*(a+b+c)*(w*(a+b+c)-a*b*c) := by
    dsimp [u,v,t]
    ring
  rw [hid] at hupper
  have hsum : 0 < a+b+c := by positivity
  apply (div_le_iff₀ hsum).2
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hupper (by positivity))

/-- The three-radius vertex bound is monotone in the two other radii. -/
theorem triple_power_uniform_lower {a b c s w : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hb : s ≤ b) (hc : s ≤ c)
    (hw : a*b*c/(a+b+c) ≤ w) : a*s^2/(a+2*s) ≤ w := by
  have step (r p q : ℝ) (hr : 0 < r) (hp : 0 < p) (h : s ≤ q) :
      r*p*s/(r+p+s) ≤ r*p*q/(r+p+q) := by
    have hq := hs.trans_le h
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hm := mul_nonneg (show 0 ≤ r*p*(r+p) by positivity) (sub_nonneg.mpr h)
    nlinarith only [hm]
  have h₁ := step a s b ha hs hb
  have h₂ := step a b c ha (hs.trans_le hb) hc
  have h₁' : a*s^2/(a+2*s) ≤ a*b*s/(a+b+s) := by
    convert h₁ using 1 <;> ring
  exact h₁'.trans (h₂.trans hw)

end GlobalOptimality

end
