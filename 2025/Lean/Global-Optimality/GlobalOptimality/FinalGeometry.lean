import GlobalOptimality.FinalDensity
import GlobalOptimality.EqualPacking
import GlobalOptimality.Trapped
import GlobalOptimality.LargeGap

/-! # From an arrangement to the final comparison

The large class is specified by its actual radius. Its density, the
packing inequality at the enlarged radius, and the capacity bound for
the remaining classes are derived here. The estimates for translated
large discs, the short edges and the weighted area still require separate
proofs.
-/

namespace GlobalOptimality
open Finset Filter

noncomputable section

def Arrangement.largeOrbits (A : Arrangement) (R : ℝ) : Finset (Fin A.orbitCount) :=
  univ.filter (fun i => A.radius i = R)

def Arrangement.largeDensity (A : Arrangement) (R : ℝ) : ℝ :=
  (A.largeOrbits R).card / A.cellArea

theorem Arrangement.largeDensity_nonneg (A : Arrangement) (R : ℝ) :
    0 ≤ A.largeDensity R := div_nonneg (Nat.cast_nonneg _) A.cellArea_pos.le

theorem Arrangement.large_packing (A : Arrangement) {R g : ℝ}
    (hr : 0 < R) (hg : 0 ≤ g)
    (hsep : ∀ d e : DiscAddress A, d.size = R → e.size = R → d ≠ e →
      2*(R+g) ≤ dist d.position e.position) :
    2 * Real.sqrt 3 * (R+g)^2 * A.largeDensity R ≤ 1 := by
  have hp : 0 < R + g := add_pos_of_pos_of_nonneg hr hg
  have ha := A.radius_ratio_packing (A.largeOrbits R) (fun _ => R+g) hp
    (fun _ _ => le_rfl) (fun d e hd he hne => by
      rw [← two_mul]
      exact hsep d e (mem_filter.mp hd).2 (mem_filter.mp he).2 hne)
  have hs : Real.sqrt ((R+g)*(R+g)^2/(R+g+2*(R+g))) / (R+g) = (Real.sqrt 3)⁻¹ := by
    rw [show (R+g)*(R+g)^2/(R+g+2*(R+g)) = (R+g)^2/3 by field_simp; ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp.le]
    field_simp
  rw [hs, sectorRatio_equal, sum_const, nsmul_eq_mul] at ha
  unfold Arrangement.largeDensity
  rw [← mul_div_assoc, div_le_one A.cellArea_pos]
  convert ha using 1
  field_simp

/-- Assigning a budget to each orbit is enough for the count, even when
the grid and the periods have no common fundamental cell. -/
theorem Arrangement.site_budget (A : Arrangement) (R : ℝ) (N T : ℝ)
    (k : Fin A.orbitCount → ℕ)
    (hcap : ∀ i g, (A.assignedSites i g).card ≤ k i)
    (hlarge : ∀ i, A.radius i = R → (k i : ℝ) ≤ N)
    (hexcess : ∑ i ∈ univ \ A.largeOrbits R, ((k i : ℝ) - 4) ≤ T * A.cellArea) :
    1 ≤ N * A.largeDensity R + 4 * (1/A.score - A.largeDensity R) + T := by
  let J := A.largeOrbits R
  have hsum := A.cellArea_le_owner_capacity_sum k hcap
  have hJ : ∑ i ∈ J, (k i : ℝ) ≤ J.card * N := by
    simpa [nsmul_eq_mul] using
      (sum_le_sum (s := J) (g := fun _ => N) (fun i hi => hlarge i (mem_filter.mp hi).2))
  have hsub : J ⊆ univ := subset_univ _
  have hS : ∑ i ∈ univ \ J, (k i : ℝ) = (∑ i, (k i : ℝ)) - ∑ i ∈ J, (k i : ℝ) :=
    sum_sdiff_eq_sub hsub
  have hn := card_sdiff_of_subset hsub
  have hcount : ((univ \ J).card : ℝ) = A.orbitCount - (J.card : ℝ) := by
    rw [hn, Nat.cast_sub (card_le_card hsub), card_univ, Fintype.card_fin]
  change ∑ i ∈ univ \ J, ((k i : ℝ) - 4) ≤ T * A.cellArea at hexcess
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcount, hS] at hexcess
  change 1 ≤ N * (J.card / A.cellArea) + 4 * (1/A.score - J.card / A.cellArea) + T
  rw [one_div, ← A.discDensity_eq]
  unfold Arrangement.discDensity
  have hp := A.cellArea_pos
  rw [← mul_le_mul_iff_right₀ hp]
  field_simp
  linarith

/-- A version without deductions. Only the intermediate class is charged
for sites beyond the allowance of four. -/
theorem Arrangement.site_budget_by_class (A : Arrangement) (R : ℝ) (N T : ℝ)
    (k : Fin A.orbitCount → ℕ)
    (hcap : ∀ i g, (A.assignedSites i g).card ≤ k i)
    (hlarge : ∀ i, A.radius i = R → (k i : ℝ) ≤ N)
    (hsmall : ∀ i, A.radius i < 1 → k i ≤ 4)
    (hmid : ∑ i ∈ univ.filter (fun j => 1 ≤ A.radius j ∧ A.radius j ≠ R),
       ((k i : ℝ) - 4) ≤ T * A.cellArea) :
    1 ≤ N * A.largeDensity R + 4 * (1/A.score - A.largeDensity R) + T := by
  apply A.site_budget R N T k hcap hlarge
  let S := univ \ A.largeOrbits R
  have hfilter : S.filter (fun j => 1 ≤ A.radius j) =
      univ.filter (fun j => 1 ≤ A.radius j ∧ A.radius j ≠ R) := by
    ext i
    simp [S, Arrangement.largeOrbits, and_comm]
  rw [← hfilter] at hmid
  apply le_trans _ hmid
  apply sum_le_sum_of_subset_of_nonpos (filter_subset _ _)
  intro i _ hi
  exact sub_nonpos.mpr (by
    exact_mod_cast hsmall i (lt_of_not_ge fun h => hi (mem_filter.mpr ⟨by assumption, h⟩)))

/-- The excess averaged over increasingly large windows of translates.
The allowance is k per nonlarge disc, credited after choosing one
owner per site. The ε permits a boundary error of lower order. -/
def Arrangement.excessBound (A : Arrangement) (R T : ℝ) (k : ℝ := 4) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
    let J := Icc (-(B:ℤ)) ((n:ℤ)+B)
    (∑ i ∈ univ \ A.largeOrbits R, ∑ g ∈ J ×ˢ J,
      ((A.assignedSites i g).card - k)) ≤ (T+ε) * A.cellArea * ((n:ℝ)+2*B+1)^2

theorem Arrangement.site_count_of_average (A : Arrangement) (R N T : ℝ) (k : ℝ := 4)
    (hlarge : ∀ c, ((discSiteFinset c R).card : ℝ) ≤ N)
    (havg : A.excessBound R T k) :
    1 ≤ N * A.largeDensity R + k * (1/A.score - A.largeDensity R) + T := by
  classical
  let J := A.largeOrbits R
  have hsub : J ⊆ univ := subset_univ _
  have hcount : ((univ \ J).card : ℝ) = A.orbitCount - (J.card : ℝ) := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), card_univ, Fintype.card_fin]
  have haux (ε : ℝ) (hε : 0 < ε) :
      A.cellArea ≤ J.card * N + (A.orbitCount - (J.card : ℝ))*k + (T+ε) * A.cellArea := by
    apply A.cellArea_le_window_average A.assignedSites _ A.assigned_cover
    intro B
    filter_upwards [havg ε hε B] with n hn
    let S := Icc (-(B:ℤ)) ((n:ℤ)+B)
    let G := S ×ˢ S
    let count := fun i g => ((A.assignedSites i g).card : ℝ)
    have hc : (G.card : ℝ) = ((n:ℝ)+2*B+1)^2 := by
      have hs : S.card = n+2*B+1 := by rw [Int.card_Icc]; omega
      rw [card_product, hs, pow_two]
      push_cast
      ring
    have hbig : ∑ i ∈ J, ∑ g ∈ G, count i g ≤ J.card * (G.card * N) := by
      simp only [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro g _
      have hh : (A.assignedSites i g).card ≤ (discSiteFinset (A.orbitPosition i g) R).card := by
        rw [← (mem_filter.mp hi).2]
        exact card_filter_le _ _
      exact (Nat.cast_le.mpr hh).trans (hlarge _)
    change (∑ i ∈ univ \ J, ∑ g ∈ G, (count i g - k)) ≤ _ at hn
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, hcount] at hn
    change (∑ i, ∑ g ∈ G, count i g) ≤ _
    have hh : (∑ i ∈ univ \ J, ∑ g ∈ G, count i g) =
        (∑ i, ∑ g ∈ G, count i g) - (∑ i ∈ J, ∑ g ∈ G, count i g) := sum_sdiff_eq_sub hsub
    rw [hh, hc] at hn
    rw [hc] at hbig
    linarith
  have h : A.cellArea ≤ J.card * N + (A.orbitCount - (J.card : ℝ))*k + T * A.cellArea := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hp := A.cellArea_pos
    have hh := haux (ε/A.cellArea) (by positivity)
    rw [add_mul, div_mul_cancel₀ _ hp.ne'] at hh
    linarith
  change 1 ≤ N * (J.card / A.cellArea) + k * (1/A.score - J.card / A.cellArea) + T
  rw [one_div, ← A.discDensity_eq]
  unfold Arrangement.discDensity
  have hp := A.cellArea_pos
  rw [← mul_le_mul_iff_right₀ hp]
  field_simp
  linarith

namespace FinalDensity

/-- The outstanding local inputs for a row in the final rectangle.
The average excess counts assigned sites beyond four per nonlarge disc.
The two area estimates use the same nonnegative edge credit. -/
structure FaceInputs (A : Arrangement) (R q : ℝ) (b : Band) (r : Row) where
  N : ℝ
  T : ℝ
  E : ℝ
  v : ℝ
  cap : N ≤ 3.141592 * R^2 + (b.gamma : ℝ)/1000 * R
  large : ∀ c, ((discSiteFinset c R).card : ℝ) ≤ N
  excess : A.excessBound R T
  hE : 0 ≤ E
  hv : 0 ≤ v
  hvq : (r.low : ℝ) ≤ 262144 * v^2
  voronoi : 2 * Real.sqrt 3 * (R + (r.uLower : ℝ)*v)^2 * A.largeDensity R ≤ 1 + E
  weighted : T / (r.rate : ℝ) + (1 + 2 * (r.cLower : ℝ) * v / R) *
    (Real.pi * R^2 * A.largeDensity R) + (r.credit : ℝ) * E ≤ 1

theorem FaceInputs.raw {A : Arrangement} {R q : ℝ} {b : Band} {r : Row}
    (h : FaceInputs A R q b r) (hR : 0 < R) (hsmall : ∀ i, 0.707 ≤ A.radius i)
    (hb : b ∈ bands) (hband : b.Contains R) :
    RawEstimates r b.gamma b.gap R A.score (A.largeDensity R) h.E h.T h.v h.N where
  large_density := A.largeDensity_nonneg R
  edge_credit := h.hE
  comparison_radius := h.hv
  comparison_radius_sq := h.hvq
  sites := A.site_count_of_average R h.N h.T 4 h.large h.excess
  cap := h.cap
  equal_packing := A.large_packing hR (by positivity) (A.final_clearance hsmall b hb hband)
  voronoi := h.voronoi
  weighted_area := h.weighted

/-- Only the row selected by the kernel-checked cover is required. -/
theorem exclude_arrangement (A : Arrangement) {R q : ℝ}
    (hR : 200 ≤ R) (hR' : R < 345) (hq : 25/2 ≤ q) (hq' : q < 196)
    (hsmall : ∀ i, 0.707 ≤ A.radius i)
    (inputs : ∀ b ∈ bands, b.Contains R → ∀ r ∈ b.rows, r.Contains q →
      Nonempty (FaceInputs A R q b r)) : A.score < 322.23 := by
  obtain ⟨b, hb, hbound, hcheck⟩ := bands_cover hR hR'
  obtain ⟨r, hr, hrow, htest⟩ := b.select hcheck hq hq'
  obtain ⟨data⟩ := inputs b hb hbound r hr hrow
  have hp : 0 < R := by linarith
  exact Row.excludes htest ((data.raw hp hsmall hb hbound).normalize htest hp hbound.2.le)

end FinalDensity
end
end GlobalOptimality
