import GlobalOptimality.SectorPricing

/-! # Density comparisons for the intermediate radius bands -/

namespace GlobalOptimality.Pricing
open FinalDensity Finset
noncomputable section

/-- The slope and endpoint comparisons in Section 11. -/
structure Rate (R k g : ℝ) where
  v : ℝ
  μ : ℝ
  u : ℝ
  c : ℝ
  α : ℝ
  γ : ℝ
  high : ℝ
  p : ℝ
  q₀ : ℝ
  q₁ : ℝ
  v_pos : 0 < v
  μ_pos : 0 < μ
  u_nonneg : 0 ≤ u
  α_nonneg : 0 ≤ α
  upper : R ≤ high
  q₀_bound : 0.9069*(high/(high+g))^2 ≤ q₀
  q₁_bound : 0.9069*(high/(high+u*v))^2 ≤ q₁
  q₁_pos : 0 < q₁
  slope : 1 - μ + (γ/Real.pi-2*c*μ*v)/R - 4/(Real.pi*R^2) ≤ p
  zero : k/322.23+μ < 1
  first : k/322.23+μ+p*q₁ < 1
  last : k/322.23+μ+p*q₀-μ*α*(q₀/q₁-1) < 1

variable {A : Arrangement} {R k g : ℝ}

theorem Rate.excludes (r : Rate R k g) (hk : 4 ≤ k) (hR : 0 < R)
    (hscore : bound ≤ A.score)
    {E T : ℝ} (hE : 0 ≤ E)
    (h₀ : Real.pi*R^2*A.largeDensity R ≤ r.q₀)
    (h₁ : Real.pi*R^2*A.largeDensity R ≤ r.q₁*(1+E))
    (hcnt : 1 ≤ (Real.pi*R^2+r.γ*R)*A.largeDensity R +
       k*(1/A.score-A.largeDensity R)+T)
    (harea : T/r.μ + (1+2*r.c*r.v/R)*(Real.pi*R^2*A.largeDensity R)+r.α*E ≤ 1) :
    False := by
  let K := A.largeDensity R
  let Q := Real.pi*R^2*K
  have hK := A.largeDensity_nonneg R
  have hQ : 0 ≤ Q := mul_nonneg (by positivity) hK
  have hP : k/A.score ≤ k/322.23 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (bound_gt.le.trans hscore)
  have hT : T ≤ r.μ*(1-(1+2*r.c*r.v/R)*Q-r.α*E) := by
    rw [mul_comm,← div_le_iff₀ r.μ_pos]
    unfold Q K
    linarith
  have hcoef : (Real.pi*R^2+r.γ*R)*K + k*(1/A.score-K) ≤
      k/322.23+(1+r.γ/Real.pi/R-4/(Real.pi*R^2))*Q := by
    have he : (1+r.γ/Real.pi/R-4/(Real.pi*R^2))*Q = (Real.pi*R^2+r.γ*R-4)*K := by
      unfold Q
      field_simp [Real.pi_ne_zero]
    rw [he,mul_sub k,mul_one_div]
    linarith only [hP,mul_le_mul_of_nonneg_right hk hK]
  have hs := mul_le_mul_of_nonneg_right r.slope hQ
  have hb : 1 ≤ k/322.23+r.μ+r.p*Q-r.μ*r.α*E := by
    rw [sub_div,show 2*r.c*r.μ*r.v/R = r.μ*(2*r.c*r.v/R) by ring] at hs
    linarith only [hcnt,hcoef,hT,hs]
  have he := endpoint_bound hQ hE (mul_nonneg r.μ_pos.le r.α_nonneg) r.q₁_pos h₀ h₁
    (p := r.p)
  rcases max_choice 0 (max (r.p*r.q₁) (r.p*r.q₀-r.μ*r.α*(r.q₀/r.q₁-1))) with h | h
  · rw [h] at he
    linarith only [he,hb,r.zero]
  · rw [h] at he
    rcases max_choice (r.p*r.q₁) (r.p*r.q₀-r.μ*r.α*(r.q₀/r.q₁-1)) with h' | h'
    · rw [h'] at he
      linarith only [he,hb,r.first]
    · rw [h'] at he
      linarith only [he,hb,r.last]

/-- A local charge on periodic triangles, with the same deficit on
both sides of the area comparison. -/
structure Payments (A : Arrangement) (r : Rate R k g)
    (fan : ∀ i, VoronoiFan A R i) (F S : Type) [Fintype F] [Fintype S] where
  I : Incidences A F
  L : Allocation A F I S
  weight : Fin A.orbitCount → Period → ℝ
  bounded : ∀ i, ∃ M, ∀ g, |weight i g| ≤ M
  local_bound : ∀ f g, I.payment weight f g ≤ I.area f
  site : ∀ i g, if A.radius i = R then largeCost R r.v r.c ≤ weight i g - L.credit i g
    else ((A.assignedSites i g).card-k) / r.μ ≤ weight i g - L.credit i g
  edge : let D := R+r.u*r.v
         r.α*(∑ i ∈ A.largeOrbits R, (fan i).deficit D (D^2/R^2/√3)) ≤ ∑ j, I.edgeCost j

theorem Payments.exclude {r : Rate R k g} {fan : ∀ i, VoronoiFan A R i}
    {F S : Type} [Fintype F] [Fintype S] (L : Payments A r fan F S)
    (hs : bound ≤ A.score) (hr : 0 < R) (hk : 4 ≤ k) (hg : 0 ≤ g)
    (hpack : 2*Real.sqrt 3*(R+g)^2*A.largeDensity R ≤ 1)
    (hc : SiteCap R (Real.pi*R^2+r.γ*R))
    (hfan : ∀ i, ValidFan (fan i)) : False := by
  let D := R+r.u*r.v
  let w := D^2/R^2/√3
  let E := (∑ i ∈ A.largeOrbits R, (fan i).deficit D w)/A.cellArea
  have harea := A.cellArea_pos
  have hD : R ≤ D := le_add_of_nonneg_right (mul_nonneg r.u_nonneg r.v_pos.le)
  have hw : 0 ≤ w := by unfold w; positivity
  have hE : 0 ≤ E := by
    apply div_nonneg _ harea.le
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg hw (le_max_left _ _)
  have hEE : E*A.cellArea = ∑ i ∈ A.largeOrbits R, (fan i).deficit D w :=
    div_mul_cancel₀ _ harea.ne'
  have hV := voronoi_bound A hr hD (le_refl w) fan (voronoi_degree hr hfan)
  have hV' : 2*Real.sqrt 3*D^2*A.largeDensity R ≤ 1+E := by
    unfold Arrangement.largeDensity
    rw [← mul_div_assoc,div_le_iff₀ harea,add_mul,one_mul,hEE]
    exact hV
  have h₀ := packing_bound (A.largeDensity_nonneg R) hr r.upper hg hpack
  have h₁ := packing_bound (A.largeDensity_nonneg R) hr r.upper
    (mul_nonneg r.u_nonneg r.v_pos.le) hV'
  have havg := weighted_excess L.I L.L R r.v r.c r.μ E r.α k r.μ_pos L.weight
    L.bounded L.local_bound L.site (by rw [mul_assoc,hEE]; exact L.edge)
  apply r.excludes hk hr hs hE (h₀.trans (by rw [mul_one]; exact r.q₀_bound))
    (h₁.trans (mul_le_mul_of_nonneg_right r.q₁_bound (by linarith)))
    (A.site_count_of_average R _ _ k hc havg)
  exact (excessAllowance_eq A R r.v r.c r.μ E r.α r.μ_pos).le

end
end GlobalOptimality.Pricing
