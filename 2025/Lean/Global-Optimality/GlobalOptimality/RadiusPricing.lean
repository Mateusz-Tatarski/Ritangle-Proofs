import GlobalOptimality.Pricing
import GlobalOptimality.SectorOwners
import GlobalOptimality.ChordGeometry
import GlobalOptimality.Collar

/-! # From pricing tests to the last rectangle -/

namespace GlobalOptimality
open FinalDensity
noncomputable section

namespace Pricing

def Requested (R q k g : ℝ) : Prop :=
  75 ≤ R ∧ R < 460 ∧ 9.5 ≤ q ∧
    ((k = 4 ∧ g = 0.69 ∧ (q < 25/2 ∨ R ≤ 110)) ∨
     (k = 4 ∧ g = 0.697 ∧ 110 ≤ R ∧ 25/2 ≤ q ∧ q < 196 ∧
       (R ≤ 200 ∨ (345 ≤ R ∧ 11.5^2 ≤ q))) ∨
     (k = 5 ∧ g = 0.98 ∧ R ≤ 235) ∨
     (k = 6 ∧ g = 1.095 ∧ (R ≤ 190 ∨ (R ≤ 235 ∧ q < 25/2))) ∨
     (k = 7 ∧ g = 1.22 ∧ R ≤ 135) ∨
     (k = 9 ∧ g = 1.375 ∧ R ≤ 95))

/-- Local estimates selected by the numeric rate table. The site cap
is for one disc and is independent of the particular covering. -/
def Tables : Prop :=
  ∀ R r k g : ℝ, 0 < r → 8*r ≤ R → Requested R (r^2) k g →
    ∃ t : Rate R k g, SiteCap R (Real.pi*R^2+t.γ*R) ∧
      ∀ (A : Arrangement) (C : Candidate A), C.classes.R = R → C.classes.r = r →
      SiteCap C.classes.s k → 1/Real.sqrt 2 ≤ C.classes.s →
      ∀ fan : ∀ i, VoronoiFan A R i, (∀ i, ValidFan (fan i)) →
        ∃ (F S : Type) (_ : Fintype F) (_ : Fintype S), Nonempty (Payments A t fan F S)

end Pricing

namespace Candidate
variable {A : Arrangement} (C : Candidate A)

theorem sector_count (h : C.StraightBounds) : C.SectorCount := by
  intro hR hs hr
  have h := C.classes.owner_density (D := C.classes.R+2) (by linarith)
    (C.sector_owners hR hs hr h.middle h.minimum)
  linarith

theorem price_test (h : Pricing.Tables) (hs : bound ≤ A.score) (hrow : C.StraightBounds)
    (h8 : 8*C.classes.r ≤ C.classes.R) {k g : ℝ}
    (hk : 4 ≤ k) (hg : 0 ≤ g) (hcap : SiteCap C.classes.s k)
    (hpack : 2*Real.sqrt 3*(C.classes.R+g)^2*C.classes.K ≤ 1)
    (hr : Pricing.Requested C.classes.R (C.classes.r^2) k g) : False := by
  obtain ⟨r,hcap',he⟩ := h _ _ _ _ C.classes.hs' h8 hr
  obtain ⟨fan,hfan,_⟩ := voronoi_fan_with_degree A C.classes.hR
  obtain ⟨F,S,iF,iS,⟨L⟩⟩ := he A C rfl rfl hcap hrow.minimum fan hfan
  exact L.exclude hs C.classes.hR hk hg hpack hcap' hfan

theorem preliminary_price (disc : BoundedCounts) (h : Pricing.Tables) (hs : bound ≤ A.score)
    (hrow : C.StraightBounds)
    (h8 : 8*C.classes.r ≤ C.classes.R) (hR : C.classes.R < 460)
    (h235 : 235 ≤ C.classes.R → C.classes.s < 1.118 → C.classes.s < 1) :
    25/2 ≤ C.classes.r^2 ∧ C.classes.s < 1 ∧ 110 < C.classes.R := by
  have hr := C.sector_exclusion disc hs hrow hR (C.sector_count hrow)
  have hl := C.radius_lower
  have hpos := C.classes.hs
  by_cases h₁ : C.classes.s < 1
  · have hp := C.classes.gap_packing hl (b := 0.707) (g := 0.69)
      le_rfl (by norm_num) (C.s_lower hrow.minimum C.smallest) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨?_,h₁,?_⟩
    · by_contra! hq
      exact C.price_test h hs hrow h8 le_rfl (by norm_num) (SiteCap.small h₁) hp
        ⟨hl,hR,hr,Or.inl ⟨rfl,rfl,Or.inl hq⟩⟩
    · by_contra! hu
      exact C.price_test h hs hrow h8 le_rfl (by norm_num) (SiteCap.small h₁) hp
        ⟨hl,hR,hr,Or.inl ⟨rfl,rfl,Or.inr hu⟩⟩
  exfalso
  by_cases h₂ : C.classes.s < 1.118
  · have hk : SiteCap C.classes.s 5 := fun _ => by
      exact_mod_cast MeshCount.card_le_5 (by nlinarith)
    have hu : C.classes.R ≤ 235 := le_of_not_ge fun h' => h₁ (h235 h' h₂)
    exact C.price_test h hs hrow h8 (by norm_num) (by norm_num) hk
      (C.classes.gap_packing hl (b := 1) (g := 0.98) (by norm_num) (by norm_num)
        (le_of_not_gt h₁) (by norm_num) (by norm_num) (by norm_num))
      ⟨hl,hR,hr,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,hu⟩))⟩
  by_cases h₃ : C.classes.s < 1.25
  · have hk : SiteCap C.classes.s 6 := fun _ => by
      exact_mod_cast MeshCount.card_le_6 (by nlinarith)
    have hp := C.classes.gap_packing hl (b := 1.118) (g := 1.095) (by norm_num) (by norm_num)
      (le_of_not_gt h₂) (by norm_num) (by norm_num) (by norm_num)
    have hu : C.classes.R ≤ 235 := by
      by_contra! h'
      have hs' := hrow.from235 h'.le (by
        by_contra! hn
        have hq : 25/2 ≤ C.classes.r^2 := by nlinarith
        exact h₂ (hrow.from190 (by linarith) hq))
      exact h₁ hs'
    have hq : 25/2 ≤ C.classes.r^2 := by
      by_contra! hn
      exact C.price_test h hs hrow h8 (by norm_num) (by norm_num) hk hp
        ⟨hl,hR,hr,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,Or.inr ⟨hu,hn⟩⟩)))⟩
    have hu' : C.classes.R ≤ 190 := le_of_not_ge fun h' => h₂ (hrow.from190 h' hq)
    exact C.price_test h hs hrow h8 (by norm_num) (by norm_num) hk hp
      ⟨hl,hR,hr,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,Or.inl hu'⟩)))⟩
  have hu : C.classes.R ≤ 135 := le_of_not_ge fun h' => h₃ (hrow.from135 h')
  by_cases h₄ : C.classes.s < 1.408
  · have hk : SiteCap C.classes.s 7 := fun _ => by
      exact_mod_cast MeshCount.card_le_7 (by nlinarith)
    exact C.price_test h hs hrow h8 (by norm_num) (by norm_num) hk
      (C.classes.gap_packing hl (b := 1.25) (g := 1.22) (by norm_num) (by norm_num)
        (le_of_not_gt h₃) (by norm_num) (by norm_num) (by norm_num))
      ⟨hl,hR,hr,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,hu⟩))))⟩
  have hu' : C.classes.R ≤ 95 := le_of_not_ge fun h' => h₄ (hrow.from95 h')
  have hk : SiteCap C.classes.s 9 := fun _ => by
    exact_mod_cast MeshCount.card_le_9 (by nlinarith [hrow.start])
  exact C.price_test h hs hrow h8 (by norm_num) (by norm_num) hk
    (C.classes.gap_packing hl (b := 1.408) (g := 1.375) (by norm_num) (by norm_num)
      (le_of_not_gt h₄) (by norm_num) (by norm_num) (by norm_num))
    ⟨hl,hR,hr,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,hu'⟩))))⟩

theorem final_range (disc : BoundedCounts) (hnum : Collar.TwoLargeCheck)
    (h : Pricing.Tables) (hchord : FourIndices.FourChordChecks)
    (hs : bound ≤ A.score) (hrow : C.StraightBounds)
    (h8 : 8*C.classes.r ≤ C.classes.R) :
    200 ≤ C.classes.R ∧ C.classes.R < 345 ∧
      25/2 ≤ C.classes.r^2 ∧ C.classes.r^2 < 196 ∧ C.classes.s < 1 := by
  have ha := C.collar hnum h8
  have hR := C.upper_460 disc hs hrow ha
  obtain ⟨hq,hs',h110⟩ := C.preliminary_price disc h hs hrow h8 hR
    (fun h' h₁ => C.below_235 disc hs hrow hR h₁ ha h')
  have hr := C.middle_upper disc hs hrow hs' hR ha
  have hq' : C.classes.r^2 < 196 := by nlinarith [C.classes.hs']
  have hpack : 2*Real.sqrt 3*(C.classes.R+0.697)^2*C.classes.K ≤ 1 := by
    apply A.large_packing C.classes.hR (by norm_num)
    intro d e hd he hne
    have h₁ := A.strip_gap C.radius_lower le_rfl (by norm_num) (C.s_lower hrow.minimum) hd he hne
    change (C.classes.R+0.707)^2 ≤ _ at h₁
    nlinarith [dist_nonneg (x := d.position) (y := e.position)]
  have hp : 200 < C.classes.R := by
    by_contra! hn
    exact C.price_test h hs hrow h8 le_rfl (by norm_num) (SiteCap.small hs') hpack
      ⟨C.radius_lower,hR,by linarith,Or.inr (Or.inl ⟨rfl,rfl,h110.le,hq,hq',Or.inl hn⟩)⟩
  refine ⟨hp.le,?_,hq,hq',hs'⟩
  by_contra! hn
  have hr' : C.classes.r ≤ 11.5 := by
    by_contra! hbad
    exact C.price_test h hs hrow h8 le_rfl (by norm_num) (SiteCap.small hs') hpack
      ⟨C.radius_lower,hR,by linarith,
        Or.inr (Or.inl ⟨rfl,rfl,h110.le,hq,hq',Or.inr ⟨hn,by nlinarith [C.classes.hs']⟩⟩)⟩
  exact hn.not_gt (C.radius_lt_345_of_chordChecks hchord hR.le
    (by change 3.535 ≤ C.classes.r; nlinarith [C.classes.hs']) hr' hrow.minimum hs'.le)

end Candidate
end
end GlobalOptimality
