import GlobalOptimality.OwnerDensity
import GlobalOptimality.ProofChain
import GlobalOptimality.CollarRatio

/-! # The initial radius test

Separate the table of comparisons in Section 4 from the boundary
count. The table needs only three radii, one-disc site caps, and
inequalities in the single real variable X = 322 K.
-/

namespace GlobalOptimality
noncomputable section

namespace Initial

open Real Finset

/-- Florian's two-radius packing inequality. The two classes can use new
radii if every pair of distinct translated centres remains separated. -/
def FlorianPacking : Prop :=
  ∀ (A : Arrangement) (C : Classes A) (u v : ℝ), 0 < u → u ≤ v →
    (∀ d e : DiscAddress A, d.index ∈ C.middle ∪ C.large →
      e.index ∈ C.middle ∪ C.large → d ≠ e →
      (if d.index ∈ C.middle then u else v) + (if e.index ∈ C.middle then u else v) ≤
        dist d.position e.position) →
    π*u^2*C.J + π*v^2*C.K ≤ florian (u/v)

def h₀ : ℚ := 707107/1000000

/-- Each increased radius is bounded by the clearance radius computed
at a lower bound on the original radius. -/
structure Growth (s r R u v : ℝ) : Prop where
  valid : ∃ a b c : ℚ, (a:ℝ) ≤ r ∧ (b:ℝ) ≤ R ∧ (c:ℝ) ≤ s ∧
    forbiddenTriple h₀ a b c = true ∧ forbiddenTriple h₀ b b c = true ∧
    (a:ℝ)+h₀ < grownRadius a c h₀ ∧ (b:ℝ)+h₀ < grownRadius b c h₀ ∧
    u ≤ grownRadius a c h₀ ∧ v ≤ grownRadius b c h₀ ∧
    (u ≤ r ∨ forbiddenTriple h₀ a a c = true)

def AreaCut (k n N X a w c : ℝ) : Prop :=
  a*(322-k)-322*c*(n-k) ≤ (a*(N-k)-w*(n-k))*X

structure AreaTests (s r R k n N X : ℝ) : Prop where
  forced : ∀ a b : ℚ, (a:ℝ) ≤ R → (b:ℝ) ≤ s → forbiddenTriple h₀ a b b = true → X = 0
  regular : ∀ u v : ℝ, 0 < u → u ≤ v → u ≤ r → v ≤ R →
    AreaCut k n N X (π*u^2) (π*v^2) (florian (u/v))
  grown : ∀ u v : ℝ, 0 < u → u ≤ v → Growth s r R u v →
    AreaCut k n N X (π*u^2) (π*v^2) (florian (u/v))
  collar : ∀ u v : ℝ, 0 < u → 8*u ≤ v → u ≤ r → v ≤ R →
    AreaCut k n N X (2*√3*u^2)
      ((1+(if 12*u ≤ v then 0.22*u/v else 0.16*u/v))*(π*v^2)) 1

/-- The input to the scalar interval test. The larger effective radius
is optional, as is the boundary count. -/
structure Profile (s r R : ℝ) where
  k : ℝ
  n : ℝ
  N : ℝ
  p : ℝ
  D : ℝ
  small : SiteCap s k
  middle : SiteCap r n
  large : SiteCap R N
  order : k ≤ n
  range : D ≤ 1.154*R
  required : 0 ≤ p
  exclusion : ∀ X : ℝ, 0 ≤ X → X ≤ 1 →
    322-n ≤ (N-n-p*(n-k))*X →
    2*Real.sqrt 3*R^2*X ≤ 322 →
    (∀ a b : ℚ, (a:ℝ) ≤ R → (b:ℝ) ≤ s →
      forbiddenTriple (707107/1000000) a a b = true →
      R+707107/1000000 < grownRadius R b (707107/1000000) →
      2*Real.sqrt 3*(grownRadius R b (707107/1000000))^2*X ≤ 322) →
    AreaTests s r R k n N X → False

structure BoundaryRow where
  lowR : ℕ
  highR : ℕ
  lowS : ℕ
  highS : ℕ
  lowM : ℕ
  highM : ℕ
  height : ℕ
  p : ℕ

def boundaryRows : List BoundaryRow := [
  ⟨58,75,0,1000,2915,3356,1150,13⟩,
  ⟨67,75,1000,1251,3800,4030,980,19⟩,
  ⟨63,75,1250,1409,3800,4611,1220,30⟩,
  ⟨58,65,1408,1579,3800,5900,1380,25⟩,
  ⟨65,70,1408,1579,3800,5900,1380,37⟩,
  ⟨70,75,1408,1579,3800,5900,1380,43⟩,
  ⟨51,60,1578,1835,3800,7438,1540,29⟩,
  ⟨60,65,1578,1835,3800,5510,1540,33⟩,
  ⟨60,65,1578,1835,5400,7438,1540,38⟩,
  ⟨65,70,1578,1835,3800,7438,1540,44⟩,
  ⟨70,75,1578,1835,3800,5610,1540,43⟩,
  ⟨70,75,1578,1835,5500,7438,1540,51⟩,
  ⟨49,60,1834,2058,3800,5502,1780,25⟩,
  ⟨60,75,1834,2058,3800,5502,1780,40⟩,
  ⟨51,75,2057,2165,3800,4611,1900,26⟩,
  ⟨55,75,2164,2501,3800,4290,2000,20⟩]

def BoundaryRow.applies (w : BoundaryRow) (s r R : ℝ) : Prop :=
  w.lowR ≤ R ∧ R ≤ w.highR ∧ w.lowS ≤ 1000*s ∧ 1000*s ≤ w.highS ∧
  (w.lowS = 0 → s < 1) ∧ w.lowM ≤ 1000*r ∧ 1000*r ≤ w.highM

/-- The scalar interval test uses a row only when the original radii
lie in its specified range. -/
def Tables : Prop :=
  ∀ s r R : ℝ, 0 < s → s < r → r < R → 10 < R → R < 75 → s < 3.8 →
    (R ≤ 14 → 25/2 ≤ r^2) → (17 ≤ R → 1 ≤ r) →
    (27 ≤ R → 13778/4096 ≤ r^2) → (1.9 ≤ s → 581/64 < r^2) →
    ∃ t : Profile s r R, t.p = 0 ∨ ∃ w ∈ boundaryRows, w.applies s r R ∧
      t.p ≤ w.p ∧ R+s+(w.height:ℝ)/1000 ≤ t.D

def BoundaryCounts : Prop :=
  ∀ (A : Arrangement) (C : Classes A), ∀ w ∈ boundaryRows,
    w.applies C.s C.r C.R → ∀ d : DiscAddress A, d.size = C.R →
    2*(w.p:ℝ) ≤ (C.owners d (C.R+C.s+(w.height:ℝ)/1000)).card

structure Inputs : Prop where
  tables : Tables
  boundary : BoundaryCounts
  florian : FlorianPacking
  collar : Collar.TwoLargeCheck

private theorem growth_bound {a c : ℚ} {z : ℝ}
    (ha : 0 < (a:ℝ)) (hc : 0 < (c:ℝ)) (hz : (a:ℝ) ≤ z)
    (hg : (a:ℝ)+h₀ < grownRadius a c h₀) :
    z+h₀ < grownRadius z c h₀ ∧ grownRadius a c h₀ ≤ grownRadius z c h₀ := by
  have hh : 0 < (h₀:ℝ) := by norm_num [h₀]
  have h := pow_lt_pow_left₀ hg (by positivity) (by decide : 2 ≠ 0)
  unfold grownRadius at h ⊢
  rw [Real.sq_sqrt (by
    by_contra! hbad
    rw [Real.sqrt_eq_zero_of_nonpos hbad.le] at h
    nlinarith)] at h
  have hch : (h₀:ℝ) < c := by
    by_contra! hbad
    have h₁ := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hbad)
    nlinarith [mul_pos hh (add_pos hc hh)]
  refine ⟨?_,Real.sqrt_le_sqrt ?_⟩
  · apply Real.lt_sqrt_of_sq_lt
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hch.le)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hz) (add_nonneg ha.le hc.le)]

set_option maxHeartbeats 600000 in
private theorem grown_pair {A : Arrangement} (C : Classes A) {d e : DiscAddress A}
    (hne : d ≠ e) {a b c : ℚ} (ha : (a:ℝ) ≤ d.size) (hb : (b:ℝ) ≤ e.size)
    (hc : (c:ℝ) ≤ C.s) (ht : forbiddenTriple h₀ a b c = true)
    (hg : (a:ℝ)+h₀ < grownRadius a c h₀) (hg' : (b:ℝ)+h₀ < grownRadius b c h₀) :
    grownRadius a c h₀ + grownRadius b c h₀ ≤ dist d.position e.position := by
  obtain ⟨hh,ha',hb',hc',_⟩ := forbiddenTriple_sound ht
  have hp := hh.trans hc'
  have h₁ := growth_bound (hh.trans ha') hp ha hg
  have h₂ := growth_bound (hh.trans hb') hp hb hg'
  have hsep := A.enlarged_separation_of_forbidden_third hne fun f hfd hfe => by
    simpa only [h₀,Rat.cast_div,Rat.cast_ofNat] using
      A.no_triple_of_forbidden hne hfe.symm hfd ht ha hb (hc.trans (C.radius_min f))
  apply (add_le_add h₁.2 h₂.2).trans
  simp only [h₀,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂ ⊢
  exact A.grown_separation hp (fun f => hc.trans (C.radius_min f)) hsep h₁.1 h₂.1

private theorem growth_packing {A : Arrangement} (C : Classes A) {u v : ℝ}
    (g : Growth C.s C.r C.R u v) (d e : DiscAddress A)
    (hd : d.index ∈ C.middle ∪ C.large) (he : e.index ∈ C.middle ∪ C.large)
    (hne : d ≠ e) :
    (if d.index ∈ C.middle then u else v) + (if e.index ∈ C.middle then u else v) ≤
      dist d.position e.position := by
  obtain ⟨a,b,c,ha,hb,hc,ht,ht',hg,hg',hu,hv,h₁⟩ := g.valid
  have mid (f : DiscAddress A) (hf : f.index ∈ C.middle) : f.size = C.r :=
    (mem_filter.mp hf).2
  have big (f : DiscAddress A) (hf : f.index ∈ C.middle ∪ C.large)
      (hf' : f.index ∉ C.middle) : f.size = C.R := (mem_filter.mp ((mem_union.mp hf).resolve_left hf')).2
  by_cases hd' : d.index ∈ C.middle
  · rw [ite_eq_left hd']
    by_cases he' : e.index ∈ C.middle
    · rw [ite_eq_left he']
      rcases h₁ with h | h
      · exact (add_le_add (h.trans_eq (mid d hd').symm) (h.trans_eq (mid e he').symm)).trans
          (DiscAddress.separation hne)
      · exact (add_le_add hu hu).trans (grown_pair C hne (ha.trans_eq (mid d hd').symm)
          (ha.trans_eq (mid e he').symm) hc h hg hg)
    · rw [ite_eq_right he']
      exact (add_le_add hu hv).trans (grown_pair C hne (ha.trans_eq (mid d hd').symm)
        (hb.trans_eq (big e he he').symm) hc ht hg hg')
  · rw [ite_eq_right hd']
    by_cases he' : e.index ∈ C.middle
    · rw [ite_eq_left he',dist_comm,add_comm]
      exact (add_le_add hu hv).trans (grown_pair C hne.symm (ha.trans_eq (mid e he').symm)
        (hb.trans_eq (big d hd hd').symm) hc ht hg hg')
    · rw [ite_eq_right he']
      exact (add_le_add hv hv).trans (grown_pair C hne (hb.trans_eq (big d hd hd').symm)
        (hb.trans_eq (big e he he').symm) hc ht' hg' hg')


theorem Inputs.exclude (h : Inputs) : InitialExclusion := by
  intro A hs C hR
  obtain ⟨t,hp⟩ := h.tables C.s C.r C.R C.hs C.hsr C.hrR hR.lower hR.upper hR.small
    hR.below_fourteen hR.above_seventeen hR.above_twenty_seven hR.large_small
  have hsmall : t.p*C.K ≤ C.S := by
    rcases hp with hzero | ⟨w,hw,ha,hp,hD⟩
    · rw [hzero,zero_mul]
      exact C.nonneg.1
    have hh := C.owner_density (hD.trans t.range) (h.boundary A C w hw ha)
    have hK := C.nonneg.2.2
    have hmul := mul_le_mul_of_nonneg_right hp hK
    linarith
  have hd := C.density_le (by linarith [bound_gt])
  have hK := C.nonneg.2.2
  have hK' : 322*C.K ≤ 1 := by linarith [C.nonneg.1,C.nonneg.2.1]
  have hcap := C.scalar t.small t.middle t.large t.order (by linarith [bound_gt]) hsmall
  apply t.exclusion (322*C.K) (by positivity) hK' hcap
  · have hpack := C.packing
    rw [Classes.Q,le_div_iff₀ (by positivity)] at hpack
    apply le_of_mul_le_mul_left _ Real.pi_pos
    linarith only [hpack]
  · intro a b ha hb htr hg
    linarith only [C.effective_large ha hb htr hg]
  · constructor
    · intro a b ha hb ht
      have hempty : C.large = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        let d : DiscAddress A := ⟨i,0,0⟩
        have he : d.size = C.R := (mem_filter.mp hi).2
        exact (A.radius_lt_of_forbidden_pair d ht (fun f => hb.trans (C.radius_min f))).not_ge
          (ha.trans_eq he.symm)
      change 322 * (C.large.card/A.cellArea) = 0
      simp [hempty]
    · intro u v hu huv hur hvR
      have hp := h.florian A C u v hu huv (by
        intro d e hd he hne
        have hsize (f : DiscAddress A) (hf : f.index ∈ C.middle ∪ C.large) :
            (if f.index ∈ C.middle then u else v) ≤ f.size := by
          split_ifs with hm
          · exact hur.trans_eq (mem_filter.mp hm).2.symm
          · exact hvR.trans_eq (mem_filter.mp ((mem_union.mp hf).resolve_left hm)).2.symm
        exact (add_le_add (hsize d hd) (hsize e he)).trans (DiscAddress.separation hne))
      exact C.scalar_area t.small t.middle t.large t.order (by linarith [bound_gt]) (by positivity) hp
    · intro u v hu huv hg
      have hp := h.florian A C u v hu huv (growth_packing C hg)
      exact C.scalar_area t.small t.middle t.large t.order (by linarith [bound_gt]) (by positivity) hp
    · intro u v hu huv hur hvR
      have hp := A.collar_reduced h.collar C.middle C.large C.middle_large hu huv
        (fun _ hi => hur.trans_eq (mem_filter.mp hi).2.symm)
        (fun _ hi => hvR.trans_eq (mem_filter.mp hi).2.symm)
      rw [← mul_assoc (1+_)] at hp
      exact C.scalar_area t.small t.middle t.large t.order (by linarith [bound_gt]) (by positivity) hp

end Initial
end
end GlobalOptimality
