module

public import GlobalOptimality.RadialProjection

@[expose] public section

namespace GlobalOptimality

/-- A complete geometric test for a row run once the selected sites and
an upper bound on the radius of each owner are available. The midpoint test
forces a change of owner; the radial error tests rule out every such change. -/
theorem row_run_impossible {r₀ r b t m : ℝ} (n : ℕ)
    (site : ℕ → ℂ) (owner : ℕ → ℂ × ℝ) (height : ℕ → ℝ)
    (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (hm : 0 ≤ m)
    (hsite : ∀ i ≤ n, ‖site i‖ = r + height i)
    (he : ∀ i ≤ n, 0 ≤ height i ∧ height i ≤ b)
    (hradii : ∀ i ≤ n, b ≤ (owner i).2 ∧ (owner i).2 ≤ t)
    (hcover : ∀ i ≤ n, dist (site i) (owner i).1 ≤ (owner i).2)
    (hcentral : ∀ i ≤ n, r + (owner i).2 ≤ ‖(owner i).1‖)
    (hsep : ∀ i < n, owner i ≠ owner (i+1) →
      (owner i).2 + (owner (i+1)).2 ≤ dist (owner i).1 (owner (i+1)).1)
    (hadj : ∀ i < n, dist (site i) (site (i+1)) ≤ 1)
    (hcut : ∀ i < n, 1+b/r₀ +
      Real.sqrt ((1+b/r₀)*height i*(2*b-height i)) +
      Real.sqrt ((1+b/r₀)*height (i+1)*(2*b-height (i+1))) < 2*b)
    (hmid : dist (point (((site 0).re+(site n).re)/2) (((site 0).im+(site n).im)/2)) 0 ≤ r+m)
    (hend : 2*t < dist (site 0) (site n) ∨
      m < t ∧ m*(2*t-m) < dist (site 0) (site n)^2/4) : False := by
  have hs (i : ℕ) (hi : i < n) : owner i = owner (i+1) := by
    have hi₁ : i+1 ≤ n := hi
    have hi₀ := hi.le
    by_contra hne
    exact row_adjacent_same_owner hr₀ hr (he i hi₀).1 (he (i+1) hi₁).1
      (he i hi₀).2 (he (i+1) hi₁).2 (hsite i hi₀) (hsite (i+1) hi₁)
      (hadj i hi) (hradii i hi₀).1 (hradii (i+1) hi₁).1 (hcover i hi₀) (hcover (i+1) hi₁)
      (hcentral i hi₀) (hcentral (i+1) hi₁) (hcut i hi) (hsep i hi hne)
  have hchain (i : ℕ) (hi : i ≤ n) : owner 0 = owner i := by
    induction i with
    | zero => rfl
    | succ j ih =>
      exact (ih (by omega)).trans (hs j (by omega))
  have hlast := hchain n le_rfl
  have hfirst := Nat.zero_le n
  have hc' : r + (owner 0).2 ≤ dist (owner 0).1 0 := by
    simpa using hcentral 0 hfirst
  exact row_endpoints_different_owners hm (hradii 0 hfirst).2 hmid hc' hend
    ⟨hcover 0 hfirst, hlast.symm ▸ hcover n le_rfl⟩

/-- A directed rational upper enclosure of a square root is sound by a
squared comparison. This lets the arithmetic checker avoid real square
root evaluation. -/
theorem sqrt_le_of_upper_square {x U : ℝ} (hU : 0 ≤ U) (h : x ≤ U^2) :
    Real.sqrt x ≤ U := by
  simpa [Real.sqrt_sq hU] using Real.sqrt_le_sqrt h

/-- The radicand in the row error test increases on the allowed interval
of site heights. It is enough to supply an upper height bound and a
rational upper enclosure for its error. -/
theorem row_error_le_of_height_bound {r₀ b e H U : ℝ}
    (hr₀ : 0 < r₀) (he : 0 ≤ e) (hH : e ≤ H) (hb : H ≤ b) (hU : 0 ≤ U)
    (hs : (1+b/r₀)*H*(2*b-H) ≤ U^2) :
    Real.sqrt ((1+b/r₀)*e*(2*b-e)) ≤ U := by
  have hb₀ : 0 ≤ b := by linarith
  have hdiff := mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ 2*b-H-e by linarith)
  have hle : e*(2*b-e) ≤ H*(2*b-H) := by nlinarith
  apply sqrt_le_of_upper_square hU
  have h := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1+b/r₀ by positivity)
  linarith [show (1+b/r₀)*(e*(2*b-e)) = (1+b/r₀)*e*(2*b-e) by ring,
    show (1+b/r₀)*(H*(2*b-H)) = (1+b/r₀)*H*(2*b-H) by ring]

end GlobalOptimality

end
