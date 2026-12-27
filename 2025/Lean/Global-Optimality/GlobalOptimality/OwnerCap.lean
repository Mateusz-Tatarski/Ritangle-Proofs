module

public import GlobalOptimality.EnlargedSeparation
public import GlobalOptimality.OuterRowWitness

@[expose] public section

namespace GlobalOptimality

/-- A rational forbidden-triple check excludes a nearby owner of radius
at least t. The central radius is at least R and every possible third
radius is at least b. -/
theorem Arrangement.nearby_owner_lt_of_forbidden (A : Arrangement) {central d : DiscAddress A}
    {R t b : ℚ} (htest : forbiddenTriple (707107/1000000) R t b = true)
    (hcentral : (R:ℝ) ≤ central.size) (hsmall : ∀ f : DiscAddress A, (b:ℝ) ≤ f.size)
    (hne : d ≠ central) (p : ℂ)
    (hp : ‖p-central.position‖ - central.size ≤ 2*((707107:ℝ)/1000000))
    (howner : dist p d.position ≤ d.size) :
    d.size < (t:ℝ) := by
  by_contra! htoo
  have hsep := A.enlarged_separation_of_forbidden_third
    (d := central) (e := d) (Ne.symm hne)
    (fun f hfc hfd => by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using
        A.no_triple_of_forbidden (Ne.symm hne) (Ne.symm hfd) hfc
          htest hcentral htoo (hsmall f))
  rw [← dist_eq_norm] at hp
  linarith [dist_triangle central.position p d.position,dist_comm central.position p]

/-- A checked exterior-row witness and a compatible forbidden triple
exclude the proposed central radius directly for an arrangement. -/
theorem OuterRowWitness.excludes_of_forbidden (w : OuterRowWitness)
    (hw : w.check = true)
    (htest : forbiddenTriple (707107/1000000) w.radiusFloor w.ownerCap w.minimumOwner = true)
    (hheight : (w.heightCap:ℝ) ≤ 2*((707107:ℝ)/1000000))
    (A : Arrangement) (central : DiscAddress A)
    (hr : (w.radiusFloor:ℝ) ≤ central.size)
    (hb : ∀ d : DiscAddress A, (w.minimumOwner:ℝ) ≤ d.size)
    (hg : ((⌊central.position.im + central.size⌋ + 1 : ℤ) : ℝ) -
      central.position.im - central.size ≤ (w.gapCap:ℝ)) : False := by
  apply w.check_sound hw A central hr hb hg
  intro z d hne _ hz hcover
  exact (A.nearby_owner_lt_of_forbidden htest hr hb hne z (hz.trans hheight) hcover).le

end GlobalOptimality

end
