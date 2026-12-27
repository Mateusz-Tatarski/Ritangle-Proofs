import GlobalOptimality.Interior
import GlobalOptimality.Trapped

/-! # Geometric statements from Sections 9 and 13

These forms gather the local conclusions for a single triangle.
They are independent of the global score comparison and numerical tables.
-/

namespace GlobalOptimality
open Real
noncomputable section

namespace Interior

/-- Lemma 9.1, including the last comparison with the constant bound
in (9.3). A strict failure forces the largest angle below 73 degrees. -/
theorem lemma_9_1 (C : Charge) (F : Face) {p L : ℝ} (hp : 0 < p) (hL : 0 < L)
    (hside : L ≤ 4 * F.r ^ 2) (hs : C.s₁ < 0.931 * p * L) :
    let a₀ := 0.8660254 * p * L
    let a₁ := 0.956 * p * L
    (C.s₀ ≤ a₀ → C.value F ≤ p * F.D) ∧
    (p * F.D < C.value F →
      ∃ i, (∀ j, F.θ j ≤ F.θ i) ∧ F.θ i < 73*π/180 ∧
        a₀ < C.s₀ ∧ (F.θ i - π/3) / (13*π/180) < (C.s₀ - a₀) / (a₁ - a₀ - C.s₁ + C.s₀) ∧
        p * F.D < a₀ + (C.s₀ - a₀) * (a₁ - a₀) / (a₁ - a₀ - C.s₁ + C.s₀) ∧
        a₀ + (C.s₀ - a₀) * (a₁ - a₀) / (a₁ - a₀ - C.s₁ + C.s₀) ≤ C.s₁) := by
  intro a₀ a₁
  refine ⟨C.angular_test F hp hL hside hs,fun hfail => ?_⟩
  obtain ⟨i,hi,ht,h₀,h₁,h₂,_⟩ := C.failure_bounds F hp hL hside hs hfail
  refine ⟨i,hi,ht,h₀,h₁,h₂,?_⟩
  have hmon : C.s₀ ≤ C.s₁ := by unfold Charge.s₀ Charge.s₁; linarith [C.d_nonneg]
  have htop : C.s₁ < a₁ := by unfold a₁; nlinarith [mul_pos hp hL]
  have hpos : 0 < a₁ - a₀ - C.s₁ + C.s₀ := by change a₀ < C.s₀ at h₀; linarith
  rw [← le_sub_iff_add_le',div_le_iff₀ hpos]
  linarith only [mul_nonneg (sub_nonneg.mpr htop.le) (sub_nonneg.mpr hmon)]

/-- Lemma 9.2 with the three squared side lengths written in cyclic order. -/
theorem lemma_9_2 {x y z L D : ℝ} (hL : 0 < L)
    (hx : L ≤ x) (hy : L ≤ y) (hz : L ≤ z)
    (ha : x < y + z) (hb : y < x + z) (hc : z < x + y)
    (hD : 0 ≤ D) (hsmall : D < 0.931 * L) (hheron : 4 * D^2 = heron x y z) :
    max x (max y z) < 1.28 * L ∧
      0 ≤ x+y+z-3*L ∧ x+y+z-3*L ≤ L - 2 * √(L^2-D^2) :=
  excess_bound hL hx hy hz ha hb hc hD hsmall hheron

/-- Lemma 9.3 in all three variables simultaneously. The result
`difference_lower` supplies the comparison at lower endpoints. -/
theorem lemma_9_3 {p g nx ny nz H L : ℝ} (hL : 0 < L) (hp : 0 < p) (hg : 0 < g)
    (h : 2*g*(max nx (max ny nz) - min nx (min ny nz)) ≤ p*L) :
    let I := Set.Icc L (3*L/2)
    (∀ y ∈ I, ∀ z ∈ I, StrictMonoOn (fun x => difference p g nx ny nz H x y z) I) ∧
    (∀ x ∈ I, ∀ z ∈ I, StrictMonoOn (fun y => difference p g nx ny nz H x y z) I) ∧
    (∀ x ∈ I, ∀ y ∈ I, StrictMonoOn (fun z => difference p g nx ny nz H x y z) I) := by
  intro I
  have rot (a b c x y z : ℝ) :
      difference p g a b c H x y z = difference p g b c a H y z x := by
    have ha (i j k : ℝ) : angle i j k = angle i k j := by
      unfold angle cosine
      rw [add_comm j k,mul_comm j k]
    unfold difference
    rw [show heron x y z = heron y z x by unfold heron; ring,ha y x z,ha z x y,ha x y z]
    ring
  have h₁ : 2*g*(max ny (max nz nx) - min ny (min nz nx)) ≤ p*L := by
    simpa only [max_assoc,max_comm,max_left_comm,min_assoc,min_comm,min_left_comm] using h
  have h₂ : 2*g*(max nz (max nx ny) - min nz (min nx ny)) ≤ p*L := by
    simpa only [max_assoc,max_comm,max_left_comm,min_assoc,min_comm,min_left_comm] using h
  refine ⟨fun _ hy _ hz => difference_strictMono hL hp hg hy hz h,?_,?_⟩
  · intro x hx z hz
    simp_rw [rot nx ny nz]
    exact difference_strictMono hL hp hg hz hx h₁
  intro x hx y hy
  simp_rw [rot nx ny nz,rot ny nz nx]
  exact difference_strictMono hL hp hg hx hy h₂

end Interior

/-- Lemma 13.1. In particular a short triangle of circumradius less
than r+s is disjoint from every fourth disc of the original family. -/
theorem ShortFace.lemma_13_1 {F : ShortFace} {A : Arrangement} (data : F.Realization A)
    (d : DiscAddress A) (hd : ∀ i, d ≠ data.v i) :
    ((Metric.closedBall d.position d.size ∩ F.interior).Nonempty →
      Metric.closedBall d.position d.size ⊆ F.interior ∧ d.size = F.s) ∧
    (F.circumradius < F.r+F.s → Disjoint (Metric.closedBall d.position d.size) F.interior) := by
  have hsep : ∀ i, F.r + d.size ≤ dist d.position (F.vertices i) := by
    intro i
    rw [← data.pos i,← data.radius i,add_comm]
    exact DiscAddress.separation (hd i)
  constructor
  · rintro ⟨x,hx,hF⟩
    exact ⟨F.trapped (data.least d) hsep hF hx,
      F.size_eq (data.least d) (data.sizes d) hsep hF hx⟩
  intro h
  apply Set.disjoint_left.mpr
  intro x hx hF
  exact h.not_ge ((add_le_add_right (data.least d) _).trans (F.radius_bound (data.least d) hsep hF hx))

end
end GlobalOptimality
