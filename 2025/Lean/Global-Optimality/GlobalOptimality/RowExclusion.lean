module

public import GlobalOptimality.RowHeights
public import GlobalOptimality.Shrink

@[expose] public section

namespace GlobalOptimality

theorem dist_sq_coordinates (x y : ℂ) :
    dist x y ^ 2 = (x.re-y.re)^2 + (x.im-y.im)^2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  change (x.re-y.re)*(x.re-y.re)+(x.im-y.im)*(x.im-y.im) = _
  ring

/-- Two endpoints covered by one disc constrain its distance to their midpoint. -/
theorem endpoint_midpoint_sq {p q c : ℂ} {T : ℝ}
    (hp : dist p c ≤ T) (hq : dist q c ≤ T) :
    dist (point ((p.re+q.re)/2) ((p.im+q.im)/2)) c ^ 2 +
      dist p q ^ 2 / 4 ≤ T^2 := by
  have hps := pow_le_pow_left₀ dist_nonneg hp 2
  have hqs := pow_le_pow_left₀ dist_nonneg hq 2
  simp only [dist_sq_coordinates] at hps hqs ⊢
  change (((p.re+q.re)/2)-c.re)^2+(((p.im+q.im)/2)-c.im)^2+
    ((p.re-q.re)^2+(p.im-q.im)^2)/4 ≤ T^2
  have hid : (((p.re+q.re)/2)-c.re)^2+(((p.im+q.im)/2)-c.im)^2+
      ((p.re-q.re)^2+(p.im-q.im)^2)/4 =
      (((p.re-c.re)^2+(p.im-c.im)^2)+((q.re-c.re)^2+(q.im-c.im)^2))/2 := by ring
  rw [hid]
  linarith

/-- Endpoint exclusion for a row run. The proposed owner is disjoint from
the central radius-r disc and has radius at most t. -/
theorem row_endpoints_different_owners {p q c : ℂ} {r T t m : ℝ}
    (hm : 0 ≤ m) (hT : T ≤ t)
    (hmid : dist (point ((p.re+q.re)/2) ((p.im+q.im)/2)) 0 ≤ r+m)
    (hsep : r+T ≤ dist c 0)
    (hcut : 2*t < dist p q ∨
      m < t ∧ m*(2*t-m) < dist p q ^ 2 / 4) :
    ¬ (dist p c ≤ T ∧ dist q c ≤ T) := by
  rintro ⟨hp,hq⟩
  rcases hcut with hfar | ⟨hmt,hcut⟩
  · linarith [dist_triangle p c q, dist_comm c q]
  · let mid := point ((p.re+q.re)/2) ((p.im+q.im)/2)
    have hmid' : dist mid 0 ≤ r+m := hmid
    have hdist : T-m ≤ dist mid c := by
      linarith [dist_triangle c mid 0, dist_comm c mid]
    have hsum := endpoint_midpoint_sq hp hq
    change dist mid c ^ 2 + dist p q ^ 2 / 4 ≤ T^2 at hsum
    by_cases hsmall : T ≤ m
    · have hT0 := dist_nonneg.trans hp
      nlinarith [pow_le_pow_left₀ hT0 hsmall 2, sq_nonneg (dist mid c),
        mul_nonneg hm (sub_nonneg.mpr hmt.le)]
    · have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ T-m) hdist 2
      nlinarith [mul_nonneg hm (sub_nonneg.mpr hT)]

/-- If both moved centres stay within their radius reductions, then original
interior-disjointness implies separation of the shrunken centres. -/
theorem shrink_preserves_separation {c d c' d' : ℂ} {r t a b : ℝ}
    (h : r+t ≤ dist c d) (hc : dist c' c ≤ r-a) (hd : dist d' d ≤ t-b) :
    a+b ≤ dist c' d' := by
  linarith [dist_triangle c c' d, dist_triangle c' d' d, dist_comm c c']

/-- A segment exclusion criterion used after moving the two sites'
owners toward their sites. -/
theorem shrunken_neighbours_impossible {c d x y : ℂ} {a b E F L : ℝ}
    (hsep : a+b ≤ dist c d) (hc : dist c x ≤ E)
    (hd : dist y d ≤ F) (hxy : dist x y ≤ L) (hcut : E+L+F < a+b) :
    False := by
  linarith [dist_triangle c x d, dist_triangle x y d]

end GlobalOptimality

end
