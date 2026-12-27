module

public import GlobalOptimality.PeriodCell
public import GlobalOptimality.GrownSeparation

@[expose] public section

open MeasureTheory Set
open scoped Pointwise ENNReal BigOperators

open Achievability

namespace GlobalOptimality

noncomputable section

/-- The centre of an orbit representative translated by a period. -/
def Arrangement.orbitPosition (A : Arrangement) (i : Fin A.orbitCount) (g : ℤ × ℤ) : ℂ :=
  A.periodTranslation g + A.centre i

theorem Arrangement.orbitPosition_eq (A : Arrangement) (i : Fin A.orbitCount) (g : ℤ × ℤ) :
    A.orbitPosition i g = A.centre i + (g.1:ℂ)*A.u + (g.2:ℂ)*A.v := by
  change A.periodPoint g.1 g.2+A.centre i = _
  rw [A.periodPoint_eq]
  push_cast
  abel

theorem Arrangement.orbitPosition_address (A : Arrangement) (i : Fin A.orbitCount)
    (g : ℤ × ℤ) : A.orbitPosition i g = (DiscAddress.mk i g.1 g.2).position := by
  rw [A.orbitPosition_eq]
  rfl

/-- Area bound for any subset of the disc orbits, including replacements
with clearance-grown radii. The cell can have arbitrary real periods.
Separation applies to distinct addresses, including distinct translates
of the same orbit. -/
theorem Arrangement.periodic_packing_area (A : Arrangement) (I : Finset (Fin A.orbitCount))
    (ρ : Fin A.orbitCount → ℝ) (hρ : ∀ i ∈ I, 0 ≤ ρ i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, ∀ g k : ℤ × ℤ, i ≠ j ∨ g ≠ k →
      ρ i+ρ j ≤ dist (A.orbitPosition i g) (A.orbitPosition j k)) :
    ∑ i ∈ I, Real.pi*(ρ i)^2 ≤ A.cellArea := by
  letI := A.translationAction
  letI : MeasurableConstVAdd (ℤ × ℤ) ℂ := ⟨fun g => by
    change Measurable (fun x : ℂ => A.periodTranslation g+x)
    fun_prop⟩
  letI : VAddInvariantMeasure (ℤ × ℤ) ℂ volume := ⟨fun g _ hs => by
    change volume ((fun x : ℂ => A.periodTranslation g+x) ⁻¹' _) = _
    exact (measurePreserving_add_left volume (A.periodTranslation g)).measure_preimage
      hs.nullMeasurableSet⟩
  let B := fun i => Metric.ball (A.centre i) (ρ i)
  let U := ⋃ i ∈ I, B i
  have hU : MeasurableSet U := by
    apply MeasurableSet.biUnion (Finset.countable_toSet _)
    intro i _
    exact Metric.isOpen_ball.measurableSet
  have hlocal (g : ℤ × ℤ) (x : ℂ) (hx : x ∈ g +ᵥ U) :
      ∃ i ∈ I, dist x (A.orbitPosition i g) < ρ i := by
    obtain ⟨y,hy,he⟩ := Set.mem_vadd_set.mp hx
    change A.periodTranslation g+y=x at he
    dsimp [U] at hy
    simp only [mem_iUnion] at hy
    obtain ⟨i,hi,hy⟩ := hy
    refine ⟨i,hi,?_⟩
    rw [← he]
    change dist (A.periodTranslation g+y) (A.periodTranslation g+A.centre i) < _
    rw [dist_add_left]
    exact hy
  have htrans : Pairwise (Function.onFun (AEDisjoint volume)
      (fun g : ℤ × ℤ => (g +ᵥ U) ∩ A.periodCell)) := by
    intro g k hgk
    apply Disjoint.aedisjoint
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨i,hi,hxi⟩ := hlocal g x hx.1
    obtain ⟨j,hj,hxj⟩ := hlocal k x hy.1
    have hs := hsep i hi j hj g k (Or.inr hgk)
    linarith [dist_triangle (A.orbitPosition i g) x (A.orbitPosition j k),
      dist_comm (A.orbitPosition i g) x]
  have hvol := A.periodCell_fundamental.measure_le_of_pairwise_disjoint hU.nullMeasurableSet htrans
  have hdis : (↑I : Set (Fin A.orbitCount)).PairwiseDisjoint B := by
    intro i hi j hj hij
    change Disjoint (B i) (B j)
    rw [Set.disjoint_left]
    intro x hx hy
    have hs := hsep i hi j hj (0,0) (0,0) (Or.inl hij)
    have hzero (k : Fin A.orbitCount) : A.orbitPosition k (0,0) = A.centre k := by
      simp [Arrangement.orbitPosition_eq]
    rw [hzero,hzero] at hs
    have hx' := Metric.mem_ball.mp hx
    have hy' := Metric.mem_ball.mp hy
    linarith [dist_triangle (A.centre i) x (A.centre j),dist_comm (A.centre i) x]
  have hvolU : volume U = ENNReal.ofReal (∑ i ∈ I, Real.pi*(ρ i)^2) := by
    rw [measure_biUnion_finset hdis (fun _ _ => Metric.isOpen_ball.measurableSet),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    exact Finset.sum_congr rfl fun i hi => metric_ball_area (A.centre i) (hρ i hi)
  rw [hvolU,A.periodCell_volume] at hvol
  exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hvol

/-- Summing the areas of the original discs over any group of orbits
gives an area fraction at most one. -/
theorem Arrangement.periodic_original_area (A : Arrangement)
    (I : Finset (Fin A.orbitCount)) :
    ∑ i ∈ I, Real.pi*(A.radius i)^2 ≤ A.cellArea := by
  apply A.periodic_packing_area I A.radius (fun i _ => (A.radius_pos i).le)
  intro i _ j _ g k h
  rw [A.orbitPosition_eq,A.orbitPosition_eq]
  apply A.separate
  rcases h with hij | hgk
  · exact Or.inl hij
  · exact Or.inr (by
      by_contra! hn
      exact hgk (Prod.ext hn.1 hn.2))

set_option maxHeartbeats 800000 in
/-- The pairwise clearance result yields a periodic packing-area bound
for the grown radii over any collection of orbits. -/
theorem Arrangement.periodic_grown_area (A : Arrangement)
    (I : Finset (Fin A.orbitCount)) {b : ℝ} (hb : 0 < b)
    (hsmall : ∀ d : DiscAddress A, b ≤ d.size)
    (hgrow : ∀ i ∈ I, A.radius i+(707107:ℝ)/1000000 <
      grownRadius (A.radius i) b (707107/1000000))
    (hsep : ∀ d e : DiscAddress A, d.index ∈ I → e.index ∈ I → d ≠ e →
      d.size+e.size+2*((707107:ℝ)/1000000) < dist d.position e.position) :
    ∑ i ∈ I, Real.pi*(grownRadius (A.radius i) b (707107/1000000))^2 ≤ A.cellArea := by
  apply A.periodic_packing_area I
    (fun i => grownRadius (A.radius i) b (707107/1000000))
    (fun _ _ => Real.sqrt_nonneg _)
  intro i hi j hj g k hij
  let d : DiscAddress A := ⟨i,g.1,g.2⟩
  let e : DiscAddress A := ⟨j,k.1,k.2⟩
  have hne : d ≠ e := by
    intro he
    have h₁ : i = j := congrArg DiscAddress.index he
    have h₂ : g = k := Prod.ext (congrArg DiscAddress.i he) (congrArg DiscAddress.j he)
    exact hij.elim (fun h => h h₁) (fun h => h h₂)
  rw [A.orbitPosition_address,A.orbitPosition_address]
  exact A.grown_separation hb hsmall (hsep d e hi hj hne) (hgrow i hi) (hgrow j hj)

end

end GlobalOptimality

end
