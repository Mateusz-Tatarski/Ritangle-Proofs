import GlobalOptimality.ClassCounts

/-! # Restricting translated-disc searches to supporting circles

A finite non-singleton set of sites covered by a disc is also covered
by a smallest disc. Its boundary contains either a diameter pair or
at least three distinct sites. This gives an alternative to centre meshes
for testing a bound monotone in the radius.
-/

namespace GlobalOptimality.CircleSupport

open Finset Filter Set
open scoped Topology

private theorem max_dist_continuous (s : Finset ℂ) (hs : s.Nonempty) :
    Continuous (fun c => s.sup' hs (fun p => dist p c)) := by
  have h : Continuous (s.sup' hs (fun p c => dist p c)) :=
    Continuous.finset_sup' hs (fun _ _ => continuous_const.dist continuous_id)
  convert h using 1
  exact funext (fun c => (Finset.sup'_apply _ _ c).symm)

private theorem minimized (s : Finset ℂ) (hs : s.Nonempty)
    {c : ℂ} {R : ℝ} (hc : ∀ p ∈ s, dist p c ≤ R) :
    ∃ y r, r ≤ R ∧ (∀ p ∈ s, dist p y ≤ r) ∧
      ∀ z, ¬ ∀ p ∈ s, dist p z < r := by
  let p := hs.choose
  have hp := hs.choose_spec
  let f := fun z => s.sup' hs (fun q => dist q z)
  have hcn : c ∈ Metric.closedBall p R := by
    rw [Metric.mem_closedBall, dist_comm]
    exact hc p hp
  obtain ⟨y, _, hy⟩ := (isCompact_closedBall p R).exists_isMinOn
    ⟨c, hcn⟩ (max_dist_continuous s hs).continuousOn
  have hR : f y ≤ R :=
    (hy hcn).trans (Finset.sup'_le hs (fun q => dist q c) hc)
  refine ⟨y, f y, hR, fun q hq => Finset.le_sup' (fun q => dist q y) hq, ?_⟩
  intro z hz
  have hz' : z ∈ Metric.closedBall p R := by
    rw [Metric.mem_closedBall, dist_comm]
    exact (hz p hp).le.trans hR
  exact (not_lt_of_ge (hy hz')) ((Finset.sup'_lt_iff hs).mpr hz)

private theorem segment_bound (p y z : ℂ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist p ((1-t) • y + t • z) ≤ (1-t) * dist p y + t * dist p z := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  rw [show p - ((1-t) • y + t • z) = (1-t) • (p-y) + t • (p-z) by
    simp only [smul_sub, sub_smul, one_smul]
    abel]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht'), Real.norm_of_nonneg ht]

private theorem blocking (s : Finset ℂ) {y z : ℂ} {r : ℝ}
    (h : ∀ p ∈ s, dist p y ≤ r) (hmin : ∀ c, ¬ ∀ p ∈ s, dist p c < r) :
    ∃ p ∈ s, dist p y = r ∧ r ≤ dist p z := by
  by_contra! hb
  let f : ℝ → ℂ := fun t => (1-t) • y + t • z
  have hgood : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ s, dist p (f t) < r := by
    apply (eventually_all_finset s).mpr
    intro p hp
    rcases (h p hp).eq_or_lt with he | hl
    · have hz := hb p hp he
      have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      have ht' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
      filter_upwards [ht, ht'] with t h₁ h₂
      apply (segment_bound p y z h₁.le h₂.le).trans_lt
      nlinarith [mul_pos h₁ (sub_pos.mpr hz)]
    · have hf : Continuous (fun t => dist p (f t)) := by
        unfold f
        fun_prop
      have h₀ : dist p (f 0) < r := by simpa [f] using hl
      exact nhdsWithin_le_nhds (hf.continuousAt.eventually (gt_mem_nhds h₀))
  obtain ⟨t, ht⟩ := hgood.exists
  exact hmin (f t) ht

/-- A minimal covering circle has a pair of antipodal sites or three
distinct boundary sites. -/
theorem support (s : Finset ℂ) (hs : 1 < s.card)
    {c : ℂ} {R : ℝ} (hc : ∀ p ∈ s, dist p c ≤ R) :
    ∃ y r, r ≤ R ∧ (∀ p ∈ s, dist p y ≤ r) ∧
      ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ dist p y = r ∧ dist q y = r ∧
        (dist p q = 2*r ∨ ∃ v ∈ s, v ≠ p ∧ v ≠ q ∧ dist v y = r) := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hs
  obtain ⟨y, r, hr, hy, hmin⟩ := minimized s ⟨a, ha⟩ hc
  have hr' : 0 < r := by
    have ht := dist_pos.mpr hab
    linarith [dist_triangle a y b, hy a ha, hy b hb, dist_comm b y]
  obtain ⟨p, hp, hp', _⟩ := blocking s hy hmin (z := y)
  obtain ⟨q, hq, hq', hpq⟩ := blocking s hy hmin (z := p)
  have hpq' : p ≠ q := by
    intro he
    rw [he, dist_self] at hpq
    linarith
  refine ⟨y, r, hr, hy, p, hp, q, hq, hpq', hp', hq', ?_⟩
  by_cases hdiam : dist p q = 2*r
  · exact .inl hdiam
  have hd : dist p q < 2*r := by
    have hb := dist_triangle p y q
    rw [dist_comm y q, hp', hq'] at hb
    exact lt_of_le_of_ne (by linarith) hdiam
  let z := point ((p.re+q.re)/2) ((p.im+q.im)/2)
  have hpz : dist p z < r := by
    have hsq : dist p z ^ 2 = dist p q ^ 2 / 4 := by
      rw [dist_sq_coordinates, dist_sq_coordinates]
      change (p.re - (p.re+q.re)/2)^2 + (p.im - (p.im+q.im)/2)^2 = _
      ring
    nlinarith [dist_nonneg (x := p) (y := q), dist_nonneg (x := p) (y := z)]
  have hqz : dist q z < r := by
    have hsq : dist q z ^ 2 = dist p q ^ 2 / 4 := by
      rw [dist_sq_coordinates, dist_sq_coordinates]
      change (q.re - (p.re+q.re)/2)^2 + (q.im - (p.im+q.im)/2)^2 = _
      ring
    nlinarith [dist_nonneg (x := p) (y := q), dist_nonneg (x := q) (y := z)]
  obtain ⟨v, hv, hv', hvz⟩ := blocking s hy hmin (z := z)
  exact .inr ⟨v, hv, fun e => (not_le_of_gt hpz) (e ▸ hvz),
    fun e => (not_le_of_gt hqz) (e ▸ hvz), hv'⟩


/-- Distinct integer grid points remain distinct in the plane. -/
theorem grid_injective : Function.Injective (fun p : ℤ × ℤ => grid p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · exact_mod_cast (show (p.1 : ℝ) = q.1 from congrArg Complex.re h)
  · exact_mod_cast (show (p.2 : ℝ) = q.2 from congrArg Complex.im h)

def Supported (y : ℂ) (r : ℝ) : Prop :=
  ∃ p ∈ discSiteFinset y r, ∃ q ∈ discSiteFinset y r, p ≠ q ∧
    dist (grid p.1 p.2) y = r ∧ dist (grid q.1 q.2) y = r ∧
    (dist (grid p.1 p.2) (grid q.1 q.2) = 2*r ∨
      ∃ v ∈ discSiteFinset y r, v ≠ p ∧ v ≠ q ∧ dist (grid v.1 v.2) y = r)

theorem supported_reduction {c : ℂ} {R : ℝ}
    (h : 1 < (discSiteFinset c R).card) :
    ∃ y r, r ≤ R ∧ Supported y r ∧ discSiteFinset c R ⊆ discSiteFinset y r := by
  let f : ℤ × ℤ → ℂ := fun p => grid p.1 p.2
  let s := (discSiteFinset c R).image f
  have hs : 1 < s.card := by
    unfold s
    rw [card_image_of_injective _ grid_injective]
    exact h
  have hc : ∀ p ∈ s, dist p c ≤ R := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    exact mem_discSiteFinset.mp ha
  obtain ⟨y, r, hr, hy, p, hp, q, hq, hne, hp', hq', hdiam⟩ := support s hs hc
  have sub : discSiteFinset c R ⊆ discSiteFinset y r :=
    fun z hz => mem_discSiteFinset.mpr (hy (f z) (mem_image_of_mem _ hz))
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
  refine ⟨y, r, hr, ⟨a, sub ha, b, sub hb, ?_, hp', hq', ?_⟩, sub⟩
  · exact ne_of_apply_ne f hne
  · rcases hdiam with hd | ⟨v, hv, hvp, hvq, hv'⟩
    · exact .inl hd
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
      exact .inr ⟨z, sub hz, ne_of_apply_ne f hvp, ne_of_apply_ne f hvq, hv'⟩

/-- For a monotone site cap it suffices to prove the bound on supporting
circles, together with a cap at the initial radius. -/
theorem cap_of_supported {A B : ℝ} {N : ℝ → ℝ}
    (h₀ : SiteCap A (N A)) (h₁ : 1 ≤ N A)
    (hm : MonotoneOn N (Icc A B))
    (h : ∀ r ∈ Icc A B, ∀ c, Supported c r → ((discSiteFinset c r).card : ℝ) ≤ N r)
    {R : ℝ} (hR : R ∈ Icc A B) : SiteCap R (N R) := by
  have hA : A ∈ Icc A B := ⟨le_rfl, hR.1.trans hR.2⟩
  intro c
  by_cases hs : 1 < (discSiteFinset c R).card
  · obtain ⟨y, r, hr, hy, hs'⟩ := supported_reduction hs
    apply (Nat.cast_le.mpr (Finset.card_le_card hs')).trans
    by_cases hlow : r < A
    · exact (h₀.mono hlow.le (hm hA hR hR.1)) y
    · have hband : r ∈ Icc A B := ⟨le_of_not_gt hlow, hr.trans hR.2⟩
      exact (h r hband y hy).trans (hm hband hR hr)
  · have hsmall : ((discSiteFinset c R).card : ℝ) ≤ 1 := by
      exact_mod_cast (le_of_not_gt hs)
    exact hsmall.trans (h₁.trans (hm hA hR hR.1))

end GlobalOptimality.CircleSupport
