import GlobalOptimality.ExteriorDensity
import GlobalOptimality.ArcBridge
import GlobalOptimality.ArcNear
import GlobalOptimality.CandidateRanges

/-! # The density consequences of the critical estimate

With the notation of Section 8, count U, Hn, Hf and E in the same
squares. Arc counts use a disjoint subset of the near misses. Every
exterior miss has to be covered by a small disc.
-/

namespace GlobalOptimality.Critical
open Filter Finset SquareDensity
open scoped Classical Topology
noncomputable section

variable {A : Arrangement} (C : Classes A)

structure SquareLimits where
  t : ℕ → ℝ
  grows : Tendsto t atTop atTop
  E : ℝ
  U : ℝ
  Hn : ℝ
  Hf : ℝ
  outer : Tendsto (fun n => exteriorRatio C (t n)) atTop (𝓝 E)
  middle : Tendsto (fun n => uRatio C (t n)) atTop (𝓝 U)
  near : Tendsto (fun n => nearRatio C (t n)) atTop (𝓝 Hn)
  far : Tendsto (fun n => farRatio C (t n)) atTop (𝓝 Hf)

theorem square_limits : Nonempty (SquareLimits C) := by
  obtain ⟨t,ht,U,Hf,hu,hf⟩ := common_limits C
  have hb : ∀ᶠ n : ℕ in atTop, exteriorRatio C (t n) ∈ Set.Icc (0:ℝ) 2 := by
    have h := sites_limit.comp ht
    filter_upwards [h.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with n hn
    have hs : exteriorSites C (t n) ⊆ sites (t n) := filter_subset _ _
    unfold exteriorRatio
    exact ⟨by positivity,(div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs))
      (by positivity)).trans hn.le⟩
  obtain ⟨E,_,φ,hφ,he⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  have hu' := hu.comp hφ.tendsto_atTop
  have hf' := hf.comp hφ.tendsto_atTop
  refine ⟨⟨t ∘ φ,ht.comp hφ.tendsto_atTop,E,U,E-U-Hf,Hf,he,hu',?_,hf'⟩⟩
  apply ((he.sub hu').sub hf').congr'
  filter_upwards with n
  simp only [Function.comp_apply,split_exterior]
  ring

theorem miss_count (hs : C.s < 1/Real.sqrt 2) (t : ℝ) :
    ((nearMisses C t).card:ℝ) + (farMisses C t).card ≤ (centres C.small (t+C.s)).card * (2:ℝ) := by
  have hd : Disjoint (nearMisses C t) (farMisses C t) := by
    apply disjoint_left.mpr
    intro z hz hf
    exact (mem_sdiff.mp hz).2 (mem_union_right _ hf)
  rw [← Nat.cast_add,← card_union_of_disjoint hd]
  apply covered_count (SiteCap.two hs)
  intro z hz
  have hz' : z ∈ exteriorSites C t ∧ ¬middleReaches C z := by
    rcases mem_union.mp hz with hn|hf
    · obtain ⟨h,he,hm,_⟩ := (in_near C).mp hn
      exact ⟨mem_filter.mpr ⟨h,he⟩,hm⟩
    exact ⟨far_outside C hf,(mem_filter.mp hf).2.1⟩
  obtain ⟨h,he⟩ := mem_filter.mp hz'.1
  have ha := A.siteOwner_covers z
  have hsize : (A.siteOwner z).size = C.s ∨ (A.siteOwner z).size = C.r ∨
      (A.siteOwner z).size = C.R := C.all _
  rcases hsize with heq|heq|heq
  · exact ⟨h,A.siteOwner z,heq,ha.trans_eq heq⟩
  · exact (hz'.2 ⟨A.siteOwner z,heq,ha.trans_eq heq⟩).elim
  exact ((he _ heq).not_ge (ha.trans_eq heq)).elim

theorem arc_count (b : MovingArc.Band) (hR : (b.A:ℝ) ≤ C.R)
    (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64) (t : ℝ) :
    (centres C.large (t+(-(C.R+0.97)))).card * (2*Real.pi*C.R*b.h) ≤
      (nearMisses C t).card := by
  let p := centres C.large (t+(-(C.R+0.97)))
  have hd : (p : Set (Label A)).PairwiseDisjoint C.nearMisses.sites :=
    fun _ ha _ hb hne => C.nearMisses.disjoint _ _ (in_centres.mp ha).1 (in_centres.mp hb).1 hne
  have hu : p.biUnion C.nearMisses.sites ⊆ nearMisses C t := by
    intro z hz
    obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
    have hp := (C.mem_nearMisses a z).mp hz
    have hd : dist (grid z.1 z.2) (address a).position ≤ C.R+0.97 := by
      rw [address,← A.orbitPosition_address]
      exact hp.1
    have h : ∀ d : DiscAddress A, C.s < d.size →
        d.size < dist (grid z.1 z.2) d.position := fun d => (hp.2 d).2
    have ht : z ∈ sites t := by
      apply in_sites.mpr
      have he := enlarge (in_centres.mp ha).2 hd
      rwa [neg_add_cancel_right] at he
    refine (in_near C).mpr ⟨ht,?_,?_,address a,(mem_filter.mp (in_centres.mp ha).1).2,hd⟩
    · intro d he
      exact (he.symm.trans_lt (h d ((C.hsr.trans C.hrR).trans_eq he.symm)))
    rintro ⟨d,he,hz⟩
    exact (h d (C.hsr.trans_eq he.symm)).not_ge (hz.trans_eq he.symm)
  rw [← nsmul_eq_mul,← sum_const]
  have hc := card_le_card hu
  rw [card_biUnion hd] at hc
  refine le_trans ?_ (Nat.cast_le.mpr hc)
  rw [Nat.cast_sum]
  exact sum_le_sum fun a ha =>
    C.near_arc_from_bins b hR hr hr' (MovingArc.PackedTicks.ordinary b) a (in_centres.mp ha).1

namespace SquareLimits
variable {C} (L : SquareLimits C)

theorem split : L.E = L.U + L.Hn + L.Hf := by
  apply tendsto_nhds_unique L.outer
  simp only [split_exterior]
  exact (L.middle.add L.near).add L.far

theorem far_nonneg : 0 ≤ L.Hf :=
  ge_of_tendsto' L.far (fun n => by unfold farRatio; positivity)

theorem miss_bound (hs : C.s < 1/Real.sqrt 2) : L.Hn + L.Hf ≤ 2*C.S := by
  have h := enlarge_limit (f := fun x => ((centres C.small x).card:ℝ)) (centre_limit C.s) C.s
  apply le_of_tendsto_of_tendsto' (L.near.add L.far) ((h.const_mul 2).comp L.grows)
  intro n
  have h' := div_le_div_of_nonneg_right (miss_count C hs (L.t n))
    (show 0 ≤ 4*(L.t n)^2 by positivity)
  rw [add_div,mul_comm _ (2:ℝ),mul_div_assoc] at h'
  exact h'

theorem near_bound (b : MovingArc.Band) (hR : (b.A:ℝ) ≤ C.R)
    (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64) : b.h*C.perimeter ≤ L.Hn := by
  have h := enlarge_limit (f := fun x => ((centres C.large x).card:ℝ))
    (centre_limit C.R) (-(C.R+0.97))
  rw [show b.h*C.perimeter = C.K*(2*Real.pi*C.R*b.h) by unfold Classes.perimeter; ring]
  apply le_of_tendsto_of_tendsto' ((h.mul_const (2*Real.pi*C.R*b.h)).comp L.grows) L.near
  intro n
  have h' := div_le_div_of_nonneg_right (arc_count C b hR hr hr' (L.t n))
    (show 0 ≤ 4*(L.t n)^2 by positivity)
  rw [mul_div_right_comm] at h'
  exact h'

/-- First inequality of (8.2), with the simultaneous limits for all
three classes of exterior sites and the density of true pairs. -/
theorem cost (hR : 75 ≤ C.R) (hs : C.s < 1/Real.sqrt 2)
    (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64) :
    30*C.K + L.E + 14*L.Hn + (1/2)*L.Hf - 4.5*pairDensity C ≤ 30*A.discDensity := by
  have hu := (proposition_8_1 C hR hr hr').2.1 L.t L.grows _ _ L.middle L.far
  linarith only [hu,L.split,L.miss_bound hs,C.total]

end SquareLimits

/-- Numerical margins in the two long bands of Section 8. Both
inequalities are available when the large radius is exactly 900. -/
theorem critical_margins (hR : 250 ≤ C.R) (hs : C.s < 1/Real.sqrt 2)
    (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64) :
    (C.R ≤ 900 → 1-C.Q+0.165*C.perimeter ≤ 30*A.discDensity) ∧
    (900 ≤ C.R → 1-C.Q+0.7177*C.perimeter ≤ 30*A.discDensity) := by
  obtain ⟨L⟩ := square_limits C
  have h75 : 75 ≤ C.R := by linarith
  have hi := C.incidence_cost hR ((proposition_8_1 C h75 hr hr').2.2)
  have he := lemma_6_1_density C h75 L.grows L.outer
  have hc := L.cost h75 hs hr hr'
  constructor
  · intro hu
    have hn := L.near_bound .r250 (by norm_num [MovingArc.Band.A];exact hR) hr hr'
    norm_num [MovingArc.Band.h,MovingArc.Band.targetMilli] at hn
    linarith only [hi,he.1 hu,hc,L.far_nonneg,hn,C.nonneg.2.2]
  intro hl
  have hn := L.near_bound .r900 (by norm_num [MovingArc.Band.A];exact hl) hr hr'
  norm_num [MovingArc.Band.h,MovingArc.Band.targetMilli] at hn
  linarith only [hi,he.2 hl,hc,L.far_nonneg,hn,C.nonneg.2.2]

/-- Exclusion of the full critical interval, using square limits. -/
theorem exclude_critical (hscore : bound ≤ A.score) (hR : 75 ≤ C.R)
    (hs : C.s < 1/Real.sqrt 2) (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64) : False := by
  by_cases h250 : C.R < 250
  · obtain ⟨b,hb,hu,hb'⟩ := MovingArc.short_cover hR h250
    obtain ⟨L⟩ := square_limits C
    exact C.critical_short hscore hs hr' (packedBoundedCounts.arc hR (by linarith)) hu
      (le_trans (L.near_bound b hb hr hr') (by linarith only [L.miss_bound hs,L.far_nonneg]))
      (arc_margin b hb')
  have hm := critical_margins C (le_of_not_gt h250) hs hr hr'
  have h : 1-C.Q+0.165*C.perimeter ≤ 30*A.discDensity := by
    rcases le_total C.R 900 with hu|hl
    · exact hm.1 hu
    linarith only [hm.2 hl,C.perimeter_nonneg]
  have hd := C.density_bound hscore
  rw [C.total] at hd
  have hp : C.perimeter = 0 := by linarith only [C.perimeter_nonneg,C.packing,h,hd]
  have he := C.perimeter_eq
  rw [hp,mul_zero] at he
  linarith only [hp,he,h,hd,delta_bounds.1]

end
end GlobalOptimality.Critical
