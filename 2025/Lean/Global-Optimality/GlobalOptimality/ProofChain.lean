import GlobalOptimality.PreliminaryPacking
import GlobalOptimality.ArcNear

/-! # Assembly from the remaining local estimates -/

namespace GlobalOptimality
open FinalDensity

noncomputable section

/-- Initial disc count and area exclusions, after the small-radius tests. -/
def InitialExclusion : Prop :=
  ∀ (A : Arrangement), bound ≤ A.score → ∀ C : Classes A, InitialRegion C → False

/-- The critical shell input from the large-radius part of Section 8. -/
def ShellEstimates {A : Arrangement} (C : Classes A) (e h : ℝ) : Prop :=
  ∃ U Hf Hn I : ℝ, 0 ≤ Hf ∧ h*C.perimeter ≤ Hn ∧ Hn+Hf ≤ 2*C.S ∧
    1-C.Q-e*C.perimeter ≤ U+Hf+Hn ∧
    I ≤ ((1+5.24/C.R)/5.38)*C.perimeter ∧
    2*U ≤ 60*C.J+27*Hf+9*I

/-- The remaining two-site cases after the single-disc and row bounds. -/
structure TwoSiteEstimates : Prop where
  bins : ∀ b : MovingArc.Band, ∀ i < 256, MovingArc.checkBin b i = true
  shell : ∀ (A : Arrangement), bound ≤ A.score → ∀ C : Candidate A,
    C.classes.s < 1/Real.sqrt 2 → 17/2 ≤ C.classes.r^2 → C.classes.r^2 ≤ 581/64 →
    250 ≤ C.classes.R → ShellEstimates C.classes 0.1073 0.079
  faces : ∀ (A : Arrangement), bound ≤ A.score → ∀ C : Candidate A,
    C.classes.s < 1/Real.sqrt 2 → 581/64 < C.classes.r^2 →
    (C.classes.r^2 < 100 ∨ (C.classes.R < 900 ∧ 4*C.classes.r < C.classes.R)) → False

/-- The additional restrictions of Sections 10–12 after all horizontal
row tests. -/
structure FourSiteEstimates : Prop where
  collar : ∀ (A : Arrangement), bound ≤ A.score → ∀ C : Candidate A, C.StraightBounds →
    2*Real.sqrt 3*C.classes.r^2*C.classes.J + (1+C.classes.collarGain)*C.classes.Q ≤ 1
  sector : ∀ (A : Arrangement), bound ≤ A.score → ∀ C : Candidate A, C.StraightBounds →
    C.classes.R < 460 → 200 ≤ C.classes.R ∧ 25/2 ≤ C.classes.r^2 ∧
    (C.classes.R < 235 → C.classes.s < 1)
  chords : ∀ (A : Arrangement), bound ≤ A.score → ∀ C : Candidate A, C.StraightBounds →
    25/2 ≤ C.classes.r^2 → C.classes.r < 14 → C.classes.s < 1 →
    C.classes.R < 460 → C.classes.R < 345

theorem FourSiteEstimates.range (h : FourSiteEstimates) (disc : BoundedCounts)
    {A : Arrangement} (hs : bound ≤ A.score) (C : Candidate A) (hrow : C.StraightBounds) :
    200 ≤ C.classes.R ∧ C.classes.R < 345 ∧
    25/2 ≤ C.classes.r^2 ∧ C.classes.r^2 < 196 ∧ C.classes.s < 1 := by
  have ha := h.collar A hs C hrow
  have hR := C.upper_460 disc hs hrow ha
  obtain ⟨hR',hq,hsmall⟩ := h.sector A hs C hrow hR
  have hs' : C.classes.s < 1 := by
    by_cases h235 : C.classes.R < 235
    · exact hsmall h235
    have h118 := hrow.from190 (by linarith) hq
    exact C.below_235 disc hs hrow hR h118 ha (le_of_not_gt h235)
  have hr := C.middle_upper disc hs hrow hs' hR ha
  exact ⟨hR',h.chords A hs C hrow hq hr hs' hR,hq,by nlinarith [C.classes.hs'],hs'⟩

theorem TwoSiteEstimates.exclude (est : TwoSiteEstimates) (disc : BoundedCounts)
    {A : Arrangement} (hs : bound ≤ A.score) (C : Candidate A)
    (hsmall : C.classes.s < 1/Real.sqrt 2) (hr : 17/2 ≤ C.classes.r^2)
    (hr' : C.classes.r^2 < 100 ∨ (C.classes.R < 900 ∧ 4*C.classes.r < C.classes.R)) :
    False := by
  by_cases hcrit : C.classes.r^2 ≤ 581/64
  · by_cases hR : C.classes.R < 250
    · exact C.classes.exclude_short_critical disc hs C.radius_lower hR hsmall hcrit
        (fun b hb _ => C.classes.near_arc_from_bins b hb hr hcrit (est.bins b))
    have hR' := le_of_not_gt hR
    obtain ⟨U,Hf,Hn,I,hf,hn,hsmall',hE,hI,hgrant⟩ := est.shell A hs C hsmall hr hcrit hR'
    exact C.classes.critical_long hs hR' hI hE hf hn hsmall' hgrant (by norm_num)
  exact est.faces A hs C hsmall (lt_of_not_ge hcrit) hr'

/-- Only the row containing the actual radii is needed. The large-only
Voronoi fan is constructed by the theorem, and the two estimates below
are local to the supported triangles and their edge charges. -/
def LocalEstimates : Prop :=
  ∀ (A : Arrangement), bound ≤ A.score → ∀ C : Candidate A,
    1/Real.sqrt 2 ≤ C.classes.s → C.classes.s < 1 →
    200 ≤ C.classes.R → C.classes.R < 345 →
    25/2 ≤ C.classes.r^2 → C.classes.r^2 < 196 →
    ∀ b ∈ bands, b.Contains C.classes.R → ∀ r ∈ b.rows, r.Contains (C.classes.r^2) →
    ∀ fan : ∀ i, VoronoiFan A C.classes.R i, (∀ i, ValidFan (fan i)) →
    ∃ (F S : Type) (_ : Fintype F) (_ : Fintype S)
      (I : Incidences A F) (L : Allocation A F I S),
      let v := Real.sqrt (r.low/262144 : ℝ)
      let D := C.classes.R + r.uLower*v
      (∀ f g, I.payment (vertexWeight L C.classes.R v r) f g ≤ I.area f) ∧
      (r.credit : ℝ) * (∑ i ∈ A.largeOrbits C.classes.R,
        (fan i).deficit D (D^2/C.classes.R^2/√3)) ≤ ∑ j, I.edgeCost j

theorem LocalEstimates.exclude (h : LocalEstimates) (disc : BoundedCounts)
    {A : Arrangement} (hs : bound ≤ A.score) (C : Candidate A)
    (hs₀ : 1/Real.sqrt 2 ≤ C.classes.s) (hs₁ : C.classes.s < 1)
    (hR : 200 ≤ C.classes.R) (hR' : C.classes.R < 345)
    (hq : 25/2 ≤ C.classes.r^2) (hq' : C.classes.r^2 < 196) :
    False := by
  obtain ⟨b,hb,hband,hcheck⟩ := bands_cover hR hR'
  obtain ⟨r,hr,hrow,htest⟩ := b.select hcheck hq hq'
  obtain ⟨fan,hfan,_⟩ := voronoi_fan_with_degree A C.classes.hR
  obtain ⟨F,S,iF,iS,I,L,hlocal,hedge⟩ :=
    h A hs C hs₀ hs₁ hR hR' hq hq' b hb hband r hr hrow fan hfan
  have hscore := exclude_local (q := C.classes.r^2) L C.classes.hR hb hband htest
    (C.s_lower hs₀) (disc.final hR hR' hb hband) fan hfan hlocal hedge
  exact (hscore.trans bound_gt).not_ge hs

/-- Conditional assembly with the two unbounded exclusions, the row
tests, the Voronoi degree and the periodic averaging already proved. -/
theorem global_optimality_of_local_estimates
    (initial : InitialExclusion) (disc : BoundedCounts)
    (two : TwoSiteEstimates) (four : FourSiteEstimates)
    (faces : LocalEstimates) : GlobalClaim := by
  apply globalClaim_iff.mpr
  intro A
  by_contra! hs
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ A.radius
    ⟨⟨0, A.orbitCount_pos⟩, Finset.mem_univ _⟩
  have hmax := fun j => hi j (Finset.mem_univ _)
  obtain ⟨j, hj⟩ := A.exists_radius_gt_ten (by linarith [bound_gt])
  have hR := initial_reduction initial A hs i hmax (hj.trans_le (hmax j))
    (A.exists_radius_lt_38 (by linarith [bound_gt]))
  obtain ⟨C⟩ := A.candidate hs i hmax hR
  have hN := (TranslatedDiscBound.of_bounded disc.coarse) C.classes.R C.radius_lower
  by_cases hsmall : C.classes.s < 1/Real.sqrt 2
  · obtain ⟨hr,hr'⟩ := C.small_case hs hsmall hN
    exact two.exclude disc hs C hsmall hr hr'
  have hr := C.classes.middle_of_discrepancy hs C.radius_lower hN
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := four.range disc hs C (C.straight (le_of_not_gt hsmall) hr)
  exact faces.exclude disc hs C (le_of_not_gt hsmall) h₅ h₁ h₂ h₃ h₄

end
end GlobalOptimality
