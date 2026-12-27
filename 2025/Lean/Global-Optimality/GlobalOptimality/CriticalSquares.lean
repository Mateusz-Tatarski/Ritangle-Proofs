import GlobalOptimality.CriticalSamples

/-! # The critical estimate for all exterior sites (Proposition 8.1)

Here "reached" is a geometric condition. A site on the boundary of
several middle discs is counted exactly once if it is exterior.
Only the two grid counts need a common subsequence. The pair and
disc counts have ordinary limits, even with arbitrary real periods.
-/

namespace GlobalOptimality.Critical
open Filter Finset SquareDensity
open scoped Classical Topology
noncomputable section

variable {A : Arrangement} (C : Classes A)

def middleReaches (z : Site) : Prop :=
  ∃ d : DiscAddress A, d.size = C.r ∧ dist (grid z.1 z.2) d.position ≤ C.r

def exterior (z : Site) : Prop :=
  ∀ d : DiscAddress A, d.size = C.R → C.R < dist (grid z.1 z.2) d.position

def reached (t : ℝ) : Finset Site :=
  (sites t).filter (fun z => exterior C z ∧ middleReaches C z)

def farMisses (t : ℝ) : Finset Site :=
  (sites t).filter (fun z => ¬middleReaches C z ∧
    ∀ d : DiscAddress A, d.size = C.R → C.R+0.97 < dist (grid z.1 z.2) d.position)

def rim (t : ℝ) : Finset Site := sites (t+10) \ sites t

private theorem reached_subset (hr' : C.r^2 ≤ 581/64) (t : ℝ) :
    reached C t ⊆ (centres C.middle (t+5)).biUnion coveredSites := by
  intro z hz
  obtain ⟨hz,_,d,hd,hzd⟩ := mem_filter.mp hz
  have he := enlarge (in_sites.mp hz) (y := d.position) (b := 5)
    (by rw [dist_comm]; nlinarith)
  apply mem_biUnion.mpr
  refine ⟨d.key, in_centres.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,?_⟩,?_⟩
  · rwa [key_address]
  rw [coveredSites,key_address,mem_discSiteFinset,hd]
  exact hzd

private theorem recipient_subset (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64) (t : ℝ) :
    let p := centres C.middle (t+5)
    let q := centres C.large (t+(11+C.R))
    (p.biUnion (recipients C p)).filter (far C q) ⊆ farMisses C t ∪ rim t := by
  intro p q z hz
  obtain ⟨hz,hfar⟩ := mem_filter.mp hz
  obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
  have hp : ∀ a ∈ p, (address a).size = C.r := fun _ h =>
    (mem_filter.mp (in_centres.mp h).1).2
  obtain ⟨hmiss,hclose⟩ := union_receiver hr hr' hp ha hz
  have hs : z ∈ sites (t+10) := by
    apply in_sites.mpr
    rw [show t+10 = t+5+5 by ring]
    exact enlarge (in_centres.mp ha).2 (by nlinarith)
  by_cases hzt : z ∈ sites t
  · have hdist (d : DiscAddress A) (hd : d.size = C.R) :
        C.R+0.97 < dist (grid z.1 z.2) d.position := by
      by_contra! hd'
      have hh : d.key ∈ q := by
        apply in_centres.mpr
        refine ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,?_⟩
        rw [key_address]
        exact enlarge (in_sites.mp hzt) (by rw [dist_comm]; linarith)
      have h := hfar _ hh
      rw [key_address] at h
      linarith
    have he : exterior C z := fun d hd => lt_trans (by linarith) (hdist d hd)
    apply mem_union_left
    refine mem_filter.mpr ⟨hzt,?_,hdist⟩
    intro hm
    exact hmiss (reached_subset C hr' t (mem_filter.mpr ⟨hzt,he,hm⟩))
  exact mem_union_right _ (mem_sdiff.mpr ⟨hs,hzt⟩)

theorem critical_square_count (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64) (t : ℝ) :
    2*(reached C t).card ≤ 60*(centres C.middle (t+5)).card +
      27*((farMisses C t).card + (rim t).card) + 9*pairCount C (t+(11+C.R)) := by
  let p := centres C.middle (t+5)
  let q := centres C.large (t+(11+C.R))
  have hp : ∀ a ∈ p, (address a).size = C.r := fun _ h =>
    (mem_filter.mp (in_centres.mp h).1).2
  have hq : ∀ a ∈ q, (address a).size = C.R := fun _ h =>
    (mem_filter.mp (in_centres.mp h).1).2
  have ha := card_le_card (reached_subset C hr' t)
  have hb := (card_le_card (recipient_subset C hr hr' t)).trans (card_union_le _ _)
  refine (Nat.mul_le_mul_left 2 ha).trans ((union_transport hr hr' hp hq).trans ?_)
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 27 hb) _) _

theorem rim_limit :
    Tendsto (fun t : ℝ => (rim t).card / (4*t^2)) atTop (𝓝 0) := by
  have h := (enlarge_limit (f := fun t => ((sites t).card:ℝ)) sites_limit 10).sub sites_limit
  rw [sub_self] at h
  apply h.congr'
  filter_upwards with t
  have hsub : sites t ⊆ sites (t+10) := by
    intro z hz
    apply in_sites.mpr
    exact enlarge (in_sites.mp hz) (by rw [dist_self]; norm_num)
  rw [rim,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),sub_div]

def uRatio (t : ℝ) := ((reached C t).card:ℝ) / (4*t^2)
def farRatio (t : ℝ) := ((farMisses C t).card:ℝ) / (4*t^2)

/-- The density bound is valid along any common limiting sequence of
expanding squares for U and the far misses. -/
theorem critical_limits (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {U Hf : ℝ}
    (hu : Tendsto (fun n => uRatio C (t n)) atTop (𝓝 U))
    (hf : Tendsto (fun n => farRatio C (t n)) atTop (𝓝 Hf)) :
    2*U ≤ 60*C.J + 27*Hf + 9*pairDensity C := by
  have hm : Tendsto (fun x : ℝ => (centres C.middle (x+5)).card / (4*x^2))
      atTop (𝓝 C.J) := enlarge_limit
        (f := fun x => ((centres C.middle x).card:ℝ)) (centre_limit C.r) 5
  have hp := enlarge_limit (f := fun x => (pairCount C x:ℝ)) (pair_limit C) (11+C.R)
  have h := (((hm.comp ht).const_mul 60).add
    ((hf.add (rim_limit.comp ht)).const_mul 27)).add ((hp.comp ht).const_mul 9)
  rw [add_zero] at h
  apply le_of_tendsto_of_tendsto' (hu.const_mul 2) h
  intro n
  have hb := (Nat.cast_le (α := ℝ)).mpr (critical_square_count C hr hr' (t n))
  push_cast at hb
  have hi := div_le_div_of_nonneg_right hb (show 0 ≤ 4*(t n)^2 by positivity)
  simp only [add_div, mul_div_assoc] at hi
  exact hi

/-- The simultaneous limits used in the proposition exist along a
subsequence of the integer squares. -/
theorem common_limits :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∃ U Hf : ℝ,
      Tendsto (fun n => uRatio C (t n)) atTop (𝓝 U) ∧
      Tendsto (fun n => farRatio C (t n)) atTop (𝓝 Hf) := by
  let f (n : ℕ) := (uRatio C n,farRatio C n)
  let I := Set.Icc (0:ℝ) 2
  have hb : ∀ᶠ n : ℕ in atTop, f n ∈ I ×ˢ I := by
    have h := sites_limit.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [h.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with n hn
    have hh (s : Finset Site) (hs : s ⊆ sites n) :
        (s.card:ℝ)/(4*(n:ℝ)^2) ∈ I := by
      refine ⟨by positivity,?_⟩
      exact (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card hs)) (by positivity)).trans hn.le
    exact ⟨hh _ (filter_subset _ _),hh _ (filter_subset _ _)⟩
  obtain ⟨x,_,φ,hφ,h⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hb.frequently
  exact ⟨fun n => (φ n:ℝ),tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop,x.1,x.2,
    (continuous_fst.tendsto x).comp h,(continuous_snd.tendsto x).comp h⟩

/-- Proposition 8.1. This includes the site cap and both inequalities in (8.1). -/
theorem proposition_8_1 (hR : 75 ≤ C.R) (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64) :
    (∀ c : ℂ, (discSiteFinset c C.r).card ≤ 32) ∧
    (∀ (t : ℕ → ℝ), Tendsto t atTop atTop → ∀ U Hf : ℝ,
      Tendsto (fun n => uRatio C (t n)) atTop (𝓝 U) →
      Tendsto (fun n => farRatio C (t n)) atTop (𝓝 Hf) →
      2*U ≤ 60*C.J + 27*Hf + 9*pairDensity C) ∧
    pairDensity C ≤ (1+5.24/C.R)/5.38*C.perimeter :=
  ⟨fun _ => MeshCount.card_le_32_critical hr',
    fun _ ht _ _ => critical_limits C hr hr' ht, pair_bound C hR hr hr'⟩


end
end GlobalOptimality.Critical
