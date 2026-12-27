import GlobalOptimality.FaceAggregation

/-! # Counting the Voronoi sides

At each endpoint of a side, the sector on the inward side of its
supporting line has angle π/2 plus or minus the arctangent of its
slope. These sectors about a shared vertex have disjoint interiors.
The incidence sum yields the mean-degree bound.
-/

namespace GlobalOptimality.FinalDensity

open Finset MeasureTheory Real
open scoped ENNReal

noncomputable section

abbrev SideIndex {A : Arrangement} {R : ℝ} (fan : ∀ i, VoronoiFan A R i) :=
  Σ i : ↥(A.largeOrbits R), ↥(fan i).sides

abbrev EndpointIndex {A : Arrangement} {R : ℝ} (fan : ∀ i, VoronoiFan A R i) :=
  SideIndex fan × Bool

def endpointAngle (s : SectorSide) (upper : Bool) : ℝ :=
  if upper then π/2 - arctan s.right else π/2 + arctan s.left

theorem endpointAngle_nonneg (s : SectorSide) (upper : Bool) : 0 ≤ endpointAngle s upper := by
  cases upper <;> simp [endpointAngle]
  · linarith [neg_pi_div_two_lt_arctan s.left]
  · linarith [arctan_lt_pi_div_two s.right]

theorem endpointAngle_sum (s : SectorSide) : (∑ e, endpointAngle s e) = π - s.angle := by
  simp [endpointAngle, SectorSide.angle]
  ring

variable {A : Arrangement} {R : ℝ} {fan : ∀ i, VoronoiFan A R i}

def endpointWeight (fan : ∀ i, VoronoiFan A R i) (e : EndpointIndex fan) : ℝ :=
  endpointAngle ((fan e.1.1).side e.1.2) e.2

/-- Count endpoint incidences, allowing multiple corners in a single
orbit of a vertex. No restriction on cocircularities is needed. -/
theorem degree_of_corner_bound {V : Type*} [Fintype V] [DecidableEq V]
    (vertex : EndpointIndex fan → V)
    (hmin : ∀ v, 6 ≤ (univ.filter fun i => vertex i = v).card)
    (hangle : ∀ v, (∑ i ∈ univ.filter (fun i => vertex i = v), endpointWeight fan i) ≤ 2*π)
    (hturn : ∀ i ∈ A.largeOrbits R, (∑ e ∈ (fan i).sides, ((fan i).side e).angle) ≤ 2*π) :
    ∑ i ∈ A.largeOrbits R, (fan i).sides.card ≤ 6 * (A.largeOrbits R).card := by
  let count := ∑ i ∈ A.largeOrbits R, (fan i).sides.card
  let N := (A.largeOrbits R).card
  have hc : Fintype.card (EndpointIndex fan) = 2 * count := by
    unfold EndpointIndex SideIndex count
    rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_bool]
    simp only [Fintype.card_coe]
    rw [sum_coe_sort (A.largeOrbits R) (fun i => (fan i).sides.card), mul_comm]
  have hcount : 6 * Fintype.card V ≤ 2 * count := by
    have h := sum_le_sum (s := univ) (fun v _ => hmin v)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm] at h
    have he : (∑ v, (univ.filter fun i => vertex i = v).card) = Fintype.card (EndpointIndex fan) := by
      simp only [card_filter]
      rw [sum_comm]
      simp
    rwa [he, hc] at h
  have hsum : (∑ e, endpointWeight fan e) ≤ Fintype.card V * (2*π) := by
    have h := sum_le_sum (s := univ) (fun v _ => hangle v)
    simp only [sum_const, card_univ, nsmul_eq_mul] at h
    simp_rw [sum_filter] at h
    rw [sum_comm] at h
    simpa using h
  have hθ : (∑ i ∈ A.largeOrbits R, ∑ e ∈ (fan i).sides, ((fan i).side e).angle) ≤ 2*π*N := by
    have h := sum_le_sum (fun i hi => hturn i hi)
    rw [sum_const, nsmul_eq_mul, mul_comm] at h
    exact h
  have hweights : (∑ e, endpointWeight fan e) =
      (count : ℝ) * π - ∑ i ∈ A.largeOrbits R, ∑ e ∈ (fan i).sides, ((fan i).side e).angle := by
    rw [Fintype.sum_prod_type, Fintype.sum_sigma]
    simp only [endpointWeight, endpointAngle_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← sum_mul, ← Nat.cast_sum]
    unfold count
    simp only [card_univ, Fintype.card_coe]
    rw [sum_coe_sort (A.largeOrbits R) (fun i => (fan i).sides.card)]
    simp_rw [fun i => sum_coe_sort (fan i).sides (fun j => ((fan i).side j).angle)]
    rw [sum_coe_sort (A.largeOrbits R) (fun i => ∑ e ∈ (fan i).sides, ((fan i).side e).angle)]
  rw [hweights] at hsum
  have hcast : 6 * (Fintype.card V : ℝ) ≤ 2 * (count : ℝ) := by exact_mod_cast hcount
  have hbound : (count : ℝ) ≤ 6 * N := by
    apply le_of_mul_le_mul_right _ pi_pos
    linarith only [hθ, hsum, mul_le_mul_of_nonneg_right hcast pi_pos.le]
  exact_mod_cast hbound

open Set

/-- Two triangles which are disjoint up to a null set cannot have
overlapping sets of directions into their interiors. A common direction
would give a common point after taking a sufficiently short step. -/
def touchesRay (p z : ℂ) (T : Set ℂ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 < t → t < b → p + (t:ℂ)*(z-p) ∈ interior T

theorem touchesRay_disjoint {p z : ℂ} {T U : Set ℂ}
    (hT : touchesRay p z T) (hU : touchesRay p z U) (hd : AEDisjoint volume T U) : False := by
  obtain ⟨a, ha, ht⟩ := hT
  obtain ⟨b, hb, hu⟩ := hU
  let t := min a b / 2
  have h := lt_min ha hb
  have ht₀ : 0 < t := half_pos h
  have ht₁ : t < min a b := half_lt_self h
  have hp : (interior T ∩ interior U).Nonempty :=
    ⟨_, ht t ht₀ (lt_min_iff.mp ht₁).1, hu t ht₀ (lt_min_iff.mp ht₁).2⟩
  have h₀ := (isOpen_interior.inter isOpen_interior).measure_pos volume hp
  exact h₀.ne' (measure_mono_null (inter_subset_inter interior_subset interior_subset) hd)

/-- Directions towards a side in a centre's fan reach its open sector
for all sufficiently small positive distances. -/
theorem sector_touches {c e z : ℂ} {s : SectorSide} (hs : 0 < s.normal)
    (hz : z ∈ physicalUnitSector c e s.left s.right) :
    touchesRay c z (physicalSideTriangle c e s.normal s.left s.right) := by
  let w := normalFrame c e z
  change ‖w‖ ∈ Set.Ioc 0 1 ∧ Complex.arg w ∈ Set.Ioo (arctan s.left) (arctan s.right) at hz
  have hpos : 0 < w.re := by
    have h : |Complex.arg w| < π/2 :=
      abs_lt.mpr ⟨(neg_pi_div_two_lt_arctan _).trans hz.2.1,
        hz.2.2.trans (arctan_lt_pi_div_two _)⟩
    exact (Complex.abs_arg_lt_pi_div_two_iff.mp h).resolve_right (norm_pos_iff.mp hz.1.1)
  rw [arg_eq_arctan_slope hpos] at hz
  have hl := (lt_div_iff₀ hpos).mp (arctan_strictMono.lt_iff_lt.mp hz.2.1)
  have hr := (div_lt_iff₀ hpos).mp (arctan_strictMono.lt_iff_lt.mp hz.2.2)
  refine ⟨s.normal/w.re, div_pos hs hpos, ?_⟩
  intro t ht ht'
  let T := {x : ℂ | let a := normalFrame c e x
    0 < a.re ∧ a.re < s.normal ∧ a.re*s.left < a.im ∧ a.im < a.re*s.right}
  have hopen : IsOpen T := by
    have hr : Continuous (fun x => (normalFrame c e x).re) := by unfold normalFrame; fun_prop
    have hi : Continuous (fun x => (normalFrame c e x).im) := by unfold normalFrame; fun_prop
    exact (isOpen_lt (continuous_const (y := 0)) hr).inter ((isOpen_lt hr (continuous_const (y := s.normal))).inter
      ((isOpen_lt (hr.mul_const s.left) hi).inter (isOpen_lt hi (hr.mul_const s.right))))
  apply interior_maximal (show T ⊆ physicalSideTriangle c e s.normal s.left s.right from
    fun x hx => ⟨⟨hx.1,hx.2.1.le⟩,hx.2.2⟩) hopen
  change 0 < (normalFrame c e (c + (t:ℂ)*(z-c))).re ∧ _
  rw [normalFrame_radial]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  exact ⟨mul_pos ht hpos, (lt_div_iff₀ hpos).mp ht',
    by nlinarith only [mul_lt_mul_of_pos_left hl ht], by nlinarith only [mul_lt_mul_of_pos_left hr ht]⟩

/-- The area of a finite disjoint collection of unit sectors bounds
their combined angle. -/
theorem sector_area_bound {ι : Type*} (I : Finset ι) (c : ℂ)
    (S : ι → Set ℂ) (θ : ι → ℝ) (hmeas : ∀ i ∈ I, MeasurableSet (S i))
    (hdis : (I : Set ι).PairwiseDisjoint S)
    (hsub : ∀ i ∈ I, S i ⊆ Metric.closedBall c 1)
    (hθ : ∀ i ∈ I, 0 ≤ θ i)
    (hv : ∀ i ∈ I, volume (S i) = ENNReal.ofReal (θ i / 2)) :
    (∑ i ∈ I, θ i) ≤ 2*π := by
  have h : (∑ i ∈ I, volume (S i)) ≤ volume (Metric.closedBall c 1) := by
    rw [← measure_biUnion_finset hdis hmeas]
    exact measure_mono (iUnion₂_subset hsub)
  have hp : volume (Metric.closedBall c 1) = ENNReal.ofReal π := by
    rw [Achievability.metric_closedBall_area _ zero_le_one, one_pow, mul_one]
  rw [hp, sum_congr rfl hv, ← ENNReal.ofReal_sum_of_nonneg
    (fun i hi => div_nonneg (hθ i hi) (by norm_num)), ← sum_div] at h
  linarith [(ENNReal.ofReal_le_ofReal_iff pi_pos.le).mp h]

/-- Unlike the lower estimate from coverage, this upper estimate on the
total turn follows from the disjointness of the physical triangles. -/
theorem turn_upper {i : Fin A.orbitCount} (V : VoronoiFan A R i) (hR : 0 < R) :
    (∑ e ∈ V.sides, (V.side e).angle) ≤ 2*π := by
  let S := fun e => physicalUnitSector (A.centre i) e.position (V.side e).left (V.side e).right
  apply sector_area_bound V.sides (A.centre i) S
  · intro e _
    apply (unitAngularSector_measurable _ _).preimage
    unfold normalFrame
    fun_prop
  · intro e he f hf hef
    change Disjoint (S e) (S f)
    rw [Set.disjoint_left]
    intro z hz hz'
    exact touchesRay_disjoint (sector_touches (hR.trans_le (V.normal e he)) hz)
      (sector_touches (hR.trans_le (V.normal f hf)) hz') (V.disjoint he hf hef)
  · intro e he z hz
    rw [Metric.mem_closedBall, ← normalFrame_dist (V.neighbour e he), normalFrame_center, dist_zero_right]
    exact hz.1.2
  · exact fun e he => sub_nonneg.mpr (arctan_mono (V.ordered e he))
  · exact fun e he => physicalUnitSector_volume (V.neighbour e he) (V.ordered e he)

/-- At an endpoint, the incident wedge lies on the inward side of
the bisector. The frame points from the neighbour back to the centre. -/
def cornerFrame (c e p z : ℂ) : ℂ := normalRotation c e * (p-z)

def cornerSector (c e p : ℂ) (s : SectorSide) (upper : Bool) : Set ℂ :=
  cornerFrame c e p ⁻¹' (if upper then unitAngularSector (arctan s.right) (π/2)
    else unitAngularSector (-(π/2)) (arctan s.left))

theorem corner_sector_measurable (c e p : ℂ) (s : SectorSide) (upper : Bool) :
    MeasurableSet (cornerSector c e p s upper) := by
  have hf : Measurable (cornerFrame c e p) := by unfold cornerFrame; fun_prop
  cases upper <;> exact (unitAngularSector_measurable _ _).preimage hf

theorem corner_sector_subset {c e p : ℂ} (hne : c ≠ e) (s : SectorSide) (upper : Bool) :
    cornerSector c e p s upper ⊆ Metric.closedBall p 1 := by
  intro z hz
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  have he : ‖cornerFrame c e p z‖ ≤ 1 := by
    cases upper <;> exact hz.1.2
  rwa [cornerFrame, norm_mul, normalRotation_norm hne, one_mul] at he

theorem corner_sector_volume {c e p : ℂ} (hne : c ≠ e) (s : SectorSide) (upper : Bool) :
    volume (cornerSector c e p s upper) = ENNReal.ofReal (endpointAngle s upper / 2) := by
  have h : MeasurePreserving (cornerFrame c e p) volume volume := by
    have h₁ : MeasurePreserving (fun z : ℂ => p-z) volume volume := volume.measurePreserving_sub_left p
    have h₂ : MeasurePreserving (fun z : ℂ => normalRotation c e * z) volume volume := by
      simpa [normalFrame, Function.comp_def] using (normalFrame_measurePreserving hne).comp
        (measurePreserving_add_left volume c)
    exact h₂.comp h₁
  cases upper
  · rw [cornerSector, ite_eq_right (by decide), h.measure_preimage
      (unitAngularSector_measurable _ _).nullMeasurableSet, unitAngularSector_volume
      (by linarith [pi_pos]) (by linarith [arctan_lt_pi_div_two s.left, pi_pos])
      (neg_pi_div_two_lt_arctan _).le]
    simp only [endpointAngle, Bool.false_eq_true, ite_false]
    ring_nf
  · rw [cornerSector, ite_eq_left (by decide), h.measure_preimage
      (unitAngularSector_measurable _ _).nullMeasurableSet, unitAngularSector_volume
      (by linarith [neg_pi_div_two_lt_arctan s.right, pi_pos]) (by linarith [pi_pos])
      (arctan_lt_pi_div_two _).le]
    rfl

/-- A small step from an endpoint in a direction in its corner sector
lands strictly inside the corresponding triangle. -/
theorem corner_touches {c e p z : ℂ} {s : SectorSide} {upper : Bool}
    (h : 0 < s.normal) (hside : s.left < s.right)
    (hp : normalFrame c e p = point s.normal (s.normal * (if upper then s.right else s.left)))
    (hz : z ∈ cornerSector c e p s upper) :
    touchesRay p z (physicalSideTriangle c e s.normal s.left s.right) := by
  let w := cornerFrame c e p z
  let a := if upper then s.right else s.left
  have hpos : 0 < w.re := by
    cases upper
    · change ‖w‖ ∈ Set.Ioc 0 1 ∧ Complex.arg w ∈ Set.Ioo (-(π/2)) (arctan s.left) at hz
      have hpos : 0 < w.re := by
        have ha : |Complex.arg w| < π/2 := abs_lt.mpr ⟨hz.2.1, hz.2.2.trans (arctan_lt_pi_div_two _)⟩
        exact (Complex.abs_arg_lt_pi_div_two_iff.mp ha).resolve_right (norm_pos_iff.mp hz.1.1)
      exact hpos
    · change ‖w‖ ∈ Set.Ioc 0 1 ∧ Complex.arg w ∈ Set.Ioo (arctan s.right) (π/2) at hz
      have hpos : 0 < w.re := by
        have ha : |Complex.arg w| < π/2 :=
          abs_lt.mpr ⟨(neg_pi_div_two_lt_arctan _).trans hz.2.1, hz.2.2⟩
        exact (Complex.abs_arg_lt_pi_div_two_iff.mp ha).resolve_right (norm_pos_iff.mp hz.1.1)
      exact hpos
  have hcoord (t : ℝ) : normalFrame c e (p + (t:ℂ)*(z-p)) =
      point s.normal (s.normal*a) - (t:ℂ)*w := by
    dsimp [a]
    rw [← hp]
    unfold w cornerFrame normalFrame
    ring
  let T := {x : ℂ | let v := normalFrame c e x
    0 < v.re ∧ v.re < s.normal ∧ v.re*s.left < v.im ∧ v.im < v.re*s.right}
  have hopen : IsOpen T := by
    have hr : Continuous (fun x => (normalFrame c e x).re) := by unfold normalFrame; fun_prop
    have hi : Continuous (fun x => (normalFrame c e x).im) := by unfold normalFrame; fun_prop
    exact (isOpen_lt (continuous_const (y := 0)) hr).inter ((isOpen_lt hr (continuous_const (y := s.normal))).inter
      ((isOpen_lt (hr.mul_const s.left) hi).inter (isOpen_lt hi (hr.mul_const s.right))))
  have hsub : T ⊆ physicalSideTriangle c e s.normal s.left s.right :=
    fun _ hx => ⟨⟨hx.1,hx.2.1.le⟩,hx.2.2⟩
  let path := fun t : ℝ => point s.normal (s.normal*a) - (t:ℂ)*w
  let δ := s.normal * (s.right - s.left)
  let D := |w.im| + |w.re*s.right| + |w.re*s.left| + 1
  have hD : 0 < D := by unfold D; positivity
  have hδ : 0 < δ := mul_pos h (sub_pos.mpr hside)
  let b := δ / D
  have hb : 0 < b := div_pos hδ hD
  refine ⟨min b (s.normal/w.re), lt_min hb (div_pos h hpos), ?_⟩
  intro t ht ht'
  have ht₁ : t*D < δ := (lt_div_iff₀ hD).mp (lt_min_iff.mp ht').1
  unfold D δ at ht₁
  have ht₀ : 0 < (path t).re := by
    simp [path, point, Complex.mul_re]
    exact (lt_div_iff₀ hpos).mp (lt_min_iff.mp ht').2
  apply interior_maximal hsub hopen
  change 0 < (normalFrame c e (p + (t:ℂ)*(z-p))).re ∧ _
  rw [hcoord]
  refine ⟨ht₀, ?_, ?_⟩
  · simp [point, Complex.mul_re]
    exact mul_pos ht hpos
  · change (path t).re * s.left < (path t).im ∧ (path t).im < (path t).re * s.right
    cases upper
    · have ha : w.im < s.left*w.re := by
        change ‖w‖ ∈ Set.Ioc 0 1 ∧ Complex.arg w ∈ Set.Ioo (-(π/2)) (arctan s.left) at hz
        rw [arg_eq_arctan_slope hpos] at hz
        exact (div_lt_iff₀ hpos).mp (arctan_strictMono.lt_iff_lt.mp hz.2.2)
      have hx : (path t).re * s.left < (path t).im := by
        simp [path, point, a, Complex.mul_re, Complex.mul_im]
        linarith [mul_lt_mul_of_pos_left ha ht]
      refine ⟨hx, ?_⟩
      simp [path, point, a, Complex.mul_re, Complex.mul_im]
      linarith only [ht₁, mul_le_mul_of_nonneg_left (neg_le_abs w.im) ht.le,
        mul_le_mul_of_nonneg_left (le_abs_self (w.re*s.right)) ht.le,
        mul_nonneg ht.le (abs_nonneg (w.re*s.left)), ht]
    · have ha : s.right * w.re < w.im := by
        change ‖w‖ ∈ Set.Ioc 0 1 ∧ Complex.arg w ∈ Set.Ioo (arctan s.right) (π/2) at hz
        rw [arg_eq_arctan_slope hpos] at hz
        exact (lt_div_iff₀ hpos).mp (arctan_strictMono.lt_iff_lt.mp hz.2.1)
      have hx : (path t).im < (path t).re * s.right := by
        simp [path, point, a, Complex.mul_re, Complex.mul_im]
        linarith [mul_lt_mul_of_pos_left ha ht]
      refine ⟨?_, hx⟩
      simp [path, point, a, Complex.mul_re, Complex.mul_im]
      linarith only [ht₁, mul_le_mul_of_nonneg_left (le_abs_self w.im) ht.le,
        mul_le_mul_of_nonneg_left (neg_le_abs (w.re*s.left)) ht.le,
        mul_nonneg ht.le (abs_nonneg (w.re*s.right)), ht]

/-- Disjointness of the triangles at a common vertex gives the local
angle estimate, even if the cells have different numbers of sides. -/
theorem corner_angle_sum {ι : Type*} (I : Finset ι) (p : ℂ)
    (c e : ι → ℂ) (s : ι → SectorSide) (upper : ι → Bool)
    (hne : ∀ i ∈ I, c i ≠ e i)
    (hpos : ∀ i ∈ I, 0 < (s i).normal)
    (hside : ∀ i ∈ I, (s i).left < (s i).right)
    (hp : ∀ i ∈ I, normalFrame (c i) (e i) p =
      point (s i).normal ((s i).normal * (if upper i then (s i).right else (s i).left)))
    (hdis : (I : Set ι).Pairwise (Function.onFun (AEDisjoint volume)
      (fun i => physicalSideTriangle (c i) (e i) (s i).normal (s i).left (s i).right))) :
    (∑ i ∈ I, endpointAngle (s i) (upper i)) ≤ 2*π := by
  let S := fun i => cornerSector (c i) (e i) p (s i) (upper i)
  apply sector_area_bound I p S
  · exact fun i _ => corner_sector_measurable _ _ _ _ _
  · intro i hi j hj hij
    change Disjoint (S i) (S j)
    rw [Set.disjoint_left]
    intro z hz hz'
    exact touchesRay_disjoint (corner_touches (hpos i hi) (hside i hi) (hp i hi) hz)
      (corner_touches (hpos j hj) (hside j hj) (hp j hj) hz') (hdis hi hj hij)
  · exact fun i hi => corner_sector_subset (hne i hi) _ _
  · exact fun _ _ => endpointAngle_nonneg _ _
  · exact fun i hi => corner_sector_volume (hne i hi) _ _

/-- A triple of distinct incident cells, each with two incident
sides, gives six distinct endpoint incidences. -/
theorem six_incident {ι κ : Type*} (I : Finset ι) (cell : ι → κ)
    (h : ∃ k : Fin 3 → κ, Function.Injective k ∧ ∀ j, ∃ a ∈ I, ∃ b ∈ I,
       a ≠ b ∧ cell a = k j ∧ cell b = k j) :
    6 ≤ I.card := by
  classical
  obtain ⟨k, hk, h⟩ := h
  choose a ha b hb hab h₁ h₂ using h
  let f := fun j : Fin 3 × Bool => if j.2 then a j.1 else b j.1
  have hcell (j : Fin 3 × Bool) : cell (f j) = k j.1 := by
    rcases j with ⟨j,t⟩
    cases t <;> simp [f, h₁, h₂]
  have hinj : Function.Injective f := by
    rintro ⟨i,p⟩ ⟨j,q⟩ he
    have hij := hk ((hcell (i,p)).symm.trans ((congrArg cell he).trans (hcell (j,q))))
    change i = j at hij
    subst j
    cases p <;> cases q <;> simp [f, hab, Ne.symm (hab i)] at he ⊢
  have hsub : Finset.univ.image f ⊆ I := by
    intro x hx
    obtain ⟨⟨j,t⟩, _, rfl⟩ := mem_image.mp hx
    cases t <;> simp [f, ha, hb]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool] at hcard
  exact hcard

/-- Closed cones include all directions at the edges of the fan.
Their union contains the full plane by homogeneity and a.e. coverage. -/
def cone (c e : ℂ) (s : SectorSide) : Set ℂ := {z | let w := normalFrame c e z
  0 ≤ w.re ∧ w.re*s.left ≤ w.im ∧ w.im ≤ w.re*s.right}

theorem cone_closed (c e : ℂ) (s : SectorSide) : IsClosed (cone c e s) := by
  have hr : Continuous (fun x => (normalFrame c e x).re) := by unfold normalFrame; fun_prop
  have hi : Continuous (fun x => (normalFrame c e x).im) := by unfold normalFrame; fun_prop
  exact (isClosed_le (continuous_const (y := 0)) hr).inter
    ((isClosed_le (hr.mul_const s.left) hi).inter (isClosed_le hi (hr.mul_const s.right)))

theorem cone_of_sector {c e z : ℂ} {s : SectorSide}
    (hz : z ∈ physicalUnitSector c e s.left s.right) : z ∈ cone c e s := by
  let w := normalFrame c e z
  change ‖w‖ ∈ Set.Ioc 0 1 ∧ Complex.arg w ∈ Set.Ioo (arctan s.left) (arctan s.right) at hz
  have hpos : 0 < w.re := by
    have h : |Complex.arg w| < π/2 :=
      abs_lt.mpr ⟨(neg_pi_div_two_lt_arctan _).trans hz.2.1,
        hz.2.2.trans (arctan_lt_pi_div_two _)⟩
    exact (Complex.abs_arg_lt_pi_div_two_iff.mp h).resolve_right (norm_pos_iff.mp hz.1.1)
  rw [arg_eq_arctan_slope hpos] at hz
  have hl := (lt_div_iff₀ hpos).mp (arctan_strictMono.lt_iff_lt.mp hz.2.1)
  have hr := (div_lt_iff₀ hpos).mp (arctan_strictMono.lt_iff_lt.mp hz.2.2)
  exact ⟨hpos.le, (mul_comm _ _).trans_le hl.le, hr.le.trans_eq (mul_comm _ _)⟩

theorem cone_cover {i : Fin A.orbitCount} (V : VoronoiFan A R i)
    (hi : i ∈ A.largeOrbits R) (z : ℂ) :
    ∃ e ∈ V.sides, z ∈ cone (A.centre i) e.position (V.side e) := by
  let c := A.centre i
  let T := fun e => cone c e.position (V.side e)
  have hclosed : IsClosed (⋃ e ∈ V.sides, T e) :=
    isClosed_biUnion_finset fun e _ => cone_closed _ _ _
  have hcover : Metric.ball c 1 ⊆ ⋃ e ∈ V.sides, T e := by
    intro y hy
    by_contra h
    have ho := (Metric.isOpen_ball (x := c) (ε := 1)).inter hclosed.isOpen_compl
    have hp := ho.measure_pos volume ⟨y,hy,h⟩
    apply hp.ne'
    apply measure_mono_null _ (ae_iff.mp (V.cover hi))
    intro x hx hu
    specialize hu hx.1
    obtain ⟨e,he,he'⟩ := mem_iUnion₂.mp hu
    exact hx.2 (mem_iUnion₂.mpr ⟨e,he,cone_of_sector he'⟩)
  let t := 1/(dist z c + 1)
  have ht : 0 < t := by unfold t; positivity
  have hy : c + (t:ℂ)*(z-c) ∈ Metric.ball c 1 := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm]
    unfold t
    rw [one_div, inv_mul_lt_iff₀ (by positivity : 0 < dist z c + 1)]
    linarith
  obtain ⟨e,he,h⟩ := mem_iUnion₂.mp (hcover hy)
  refine ⟨e,he,?_⟩
  change 0 ≤ (normalFrame c e.position (c + (t:ℂ)*(z-c))).re ∧ _ at h
  rw [normalFrame_radial] at h
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h
  refine ⟨(mul_nonneg_iff_of_pos_left ht).mp h.1, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ ht).mp
    rw [← mul_assoc]
    exact h.2.1
  · apply (mul_le_mul_iff_right₀ ht).mp
    rw [← mul_assoc]
    exact h.2.2

/-- A closed fan cone cannot be the only one containing a point on
its boundary, since a supporting line has points arbitrarily close
on both sides. -/
theorem cone_second {i : Fin A.orbitCount} (V : VoronoiFan A R i)
    (hi : i ∈ A.largeOrbits R) {z : ℂ} {e : DiscAddress A}
    (h : z ∉ interior (cone (A.centre i) e.position (V.side e))) :
    ∃ f ∈ V.sides, f ≠ e ∧ z ∈ cone (A.centre i) f.position (V.side f) := by
  classical
  by_contra hn
  let T := fun f => cone (A.centre i) f.position (V.side f)
  let J := V.sides.erase e
  have hclosed : IsClosed (⋃ f ∈ J, T f) :=
    isClosed_biUnion_finset fun f _ => cone_closed _ _ _
  have hz : z ∈ (⋃ f ∈ J, T f)ᶜ := by
    intro hu
    obtain ⟨f,hf,hf'⟩ := mem_iUnion₂.mp hu
    exact hn ⟨f,(mem_erase.mp hf).2,(mem_erase.mp hf).1,hf'⟩
  apply h
  apply interior_maximal _ hclosed.isOpen_compl hz
  intro x hx
  obtain ⟨f,hf,hf'⟩ := cone_cover V hi x
  by_cases hfe : f = e
  · exact hfe ▸ hf'
  · exact (hx (mem_iUnion₂.mpr ⟨f,mem_erase.mpr ⟨hfe,hf⟩,hf'⟩)).elim

def IsVertex (C : Set ℂ) (z : ℂ) : Prop :=
  z ∈ C ∧ ∀ x y : ℂ, x ∈ C → y ∈ C → x+y = z+z → x=y

theorem cone_re_pos {c e z : ℂ} {s : SectorSide} (hne : c ≠ e) (hz : z ≠ c)
    (h : z ∈ cone c e s) : 0 < (normalFrame c e z).re := by
  apply lt_of_le_of_ne h.1
  intro h₀
  have ha := h.2.1
  have hb := h.2.2
  rw [← h₀, zero_mul] at ha hb
  apply hz
  apply normalFrame_injective hne
  rw [normalFrame_center]
  exact Complex.ext h₀.symm (le_antisymm hb ha)

theorem cone_boundary {c e z : ℂ} {s : SectorSide}
    (h : z ∈ cone c e s) (h' : z ∉ interior (cone c e s)) :
    (normalFrame c e z).im = (normalFrame c e z).re*s.left ∨
    (normalFrame c e z).im = (normalFrame c e z).re*s.right := by
  let w := normalFrame c e z
  by_contra hn
  push Not at hn
  have hl := lt_of_le_of_ne h.2.1 (Ne.symm hn.1)
  have hu := lt_of_le_of_ne h.2.2 hn.2
  have hp : 0 < w.re := by
    apply lt_of_le_of_ne h.1
    intro h₀
    change 0 = (normalFrame c e z).re at h₀
    rw [← h₀, zero_mul] at hl hu
    exact (hl.trans hu).false
  have hr : Continuous (fun x => (normalFrame c e x).re) := by unfold normalFrame; fun_prop
  have hi : Continuous (fun x => (normalFrame c e x).im) := by unfold normalFrame; fun_prop
  apply h'
  apply interior_maximal _ ((isOpen_lt (continuous_const (y := 0)) hr).inter
    ((isOpen_lt (hr.mul_const s.left) hi).inter (isOpen_lt hi (hr.mul_const s.right))))
  · exact ⟨hp, hl, hu⟩
  · exact fun _ hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

/-- Closure of a positive-area triangle supplies its entire base,
including the two endpoints. -/
theorem base_in_closed {c e : ℂ} {s : SectorSide} {C : Set ℂ}
    (hne : c ≠ e) (hs : 0 < s.normal) (hside : s.left < s.right)
    (hC : IsClosed C)
    (hT : physicalSideTriangle c e s.normal s.left s.right ⊆ C)
    {z : ℂ} (hz : (normalFrame c e z).re = s.normal)
    (hl : s.normal*s.left ≤ (normalFrame c e z).im)
    (hu : (normalFrame c e z).im ≤ s.normal*s.right) : z ∈ C := by
  have hrot : normalRotation c e ≠ 0 := by
    intro h
    simpa [h] using normalRotation_norm hne
  let k : ℝ := s.normal*(s.left+s.right)/2 - (normalFrame c e z).im
  let v : ℂ := (normalRotation c e)⁻¹ * point 0 k
  have hv : normalRotation c e * v = point 0 k := by
    dsimp [v]
    rw [ ← mul_assoc, mul_inv_cancel₀ hrot, one_mul]
  let f : ℝ → ℂ := fun t : ℝ => z + (t:ℂ)*v
  have hc : Continuous f := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hf : ∀ t : ℝ, t ∈ Set.Ioo (0:ℝ) 1 → f t ∈ C := by
    intro t ht
    apply hT
    have hframe : normalFrame c e (f t) = normalFrame c e z + (t:ℂ)*point 0 k := by
      rw [← hv]
      unfold normalFrame f
      ring
    change (normalFrame c e (f t)).re ∈ Set.Ioc 0 s.normal ∧ _
    rw [hframe]
    simp [point, Complex.mul_re, Complex.mul_im,hz]
    have h₀ := mul_lt_mul_of_pos_left hside hs
    have h₁ := sub_pos.mpr ht.2
    dsimp [k]
    refine ⟨hs, ?_, ?_⟩
    · linarith only [mul_pos ht.1 (sub_pos.mpr h₀),mul_nonneg h₁.le (sub_nonneg.mpr hl)]
    · linarith only [mul_pos ht.1 (sub_pos.mpr h₀),mul_nonneg h₁.le (sub_nonneg.mpr hu)]
  have h : closure (Set.Ioo (0:ℝ) 1) ⊆ f ⁻¹' C := closure_minimal (fun t ht => hf t ht) (hC.preimage hc)
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at h
  simpa [f] using h (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)

/-- A point of the cell having an extremal midpoint representation
does not lie in the interior of a fan cone. Its coordinates agree
with one of the two endpoints of each cone containing it. -/
theorem vertex_on_cone {i : Fin A.orbitCount} (V : VoronoiFan A R i)
    (hR : 0 < R) (hi : i ∈ A.largeOrbits R) {e : DiscAddress A} (he : e ∈ V.sides)
    (he' : e.index ∈ A.largeOrbits R)
    (hside : (V.side e).left < (V.side e).right)
    (hn : (V.side e).normal = dist (A.centre i) e.position / 2)
    {z : ℂ} (hz : IsVertex (A.powerCell (A.largeOrbits R) A.radius ⟨i,0,0⟩) z)
    (h : z ∈ cone (A.centre i) e.position (V.side e)) :
    z ∉ interior (cone (A.centre i) e.position (V.side e)) ∧
      ∃ b : Bool, normalFrame (A.centre i) e.position z = point (V.side e).normal
        ((V.side e).normal * (if b then (V.side e).right else (V.side e).left)) := by
  let c := A.centre i
  let d : DiscAddress A := ⟨i,0,0⟩
  let s := V.side e
  let C := A.powerCell (A.largeOrbits R) A.radius d
  have hd : d.position = c := by simp [d, DiscAddress.position, c]
  have hdi : d.index ∈ A.largeOrbits R := hi
  have hs : 0 < s.normal := hR.trans_le (V.normal e he)
  have hne := V.neighbour e he
  have hC : IsClosed C := A.powerCell_closed _ _ _
  have hc : c ∈ C := by
    rw [← hd]
    apply A.ball_subset_powerCell _ _ d (fun j hj => hR.le.trans (mem_filter.mp hj).2.ge)
      (fun f _ hf => DiscAddress.separation hf)
    exact Metric.mem_closedBall.mpr (by simpa using hR.le.trans (mem_filter.mp hdi).2.ge)
  have hrot : normalRotation c e.position ≠ 0 := by
    intro h₀
    have hh := normalRotation_norm hne
    change ‖normalRotation c e.position‖ = 1 at hh
    simp [h₀] at hh
  let w := normalFrame c e.position z
  have hz' : z ≠ c := by
    intro hzc
    have hball := A.ball_subset_powerCell (A.largeOrbits R) A.radius d
      (fun j hj => hR.le.trans (mem_filter.mp hj).2.ge) (fun f _ hf => DiscAddress.separation hf)
    have h₀ : 0 < A.radius d.index := hR.trans_le (mem_filter.mp hdi).2.ge
    let t := A.radius d.index
    have h₁ : c + (t:ℂ) ∈ C := hball (by
      rw [Metric.mem_closedBall,hd, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos h₀])
    have h₂ : c - (t:ℂ) ∈ C := hball (by
      rw [Metric.mem_closedBall,hd,dist_eq_norm,show c - (t:ℂ) - c = -(t:ℂ) by ring,
        norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h₀])
    have hh := hz.2 _ _ h₁ h₂ (by rw [hzc]; ring)
    have heq := congrArg Complex.re hh
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at heq
    exact h₀.ne' (by dsimp [t] at heq; linarith)
  have hp : 0 < w.re := cone_re_pos hne hz' h
  have hle : w.re ≤ s.normal := by
    have hcmp := (power_le_iff_normal (hd ▸ hne : d.position ≠ e.position) _ _ z).mp (hz.1 e he')
    rw [hd, show A.radius d.index = R from (mem_filter.mp hdi).2,
      show A.radius e.index = R from (mem_filter.mp he').2] at hcmp
    change (normalFrame c e.position z).re ≤ (V.side e).normal
    rw [hn]
    have hdist : 0 < dist c e.position := dist_pos.mpr hne
    unfold powerSideDistance at hcmp
    field_simp at hcmp
    apply le_of_mul_le_mul_right _ hdist
    change (normalFrame c e.position z).re * dist c e.position ≤ dist c e.position/2 * dist c e.position
    linarith
  have heq : w.re = s.normal := by
    by_contra hne'
    let t := s.normal / w.re
    have ht : 1 < t := (one_lt_div hp).mpr (lt_of_le_of_ne hle hne')
    let y := c + (t:ℂ)*(z-c)
    have hy : y ∈ C := by
      apply base_in_closed hne hs hside hC (V.inside e he)
      · unfold y
        rw [normalFrame_radial]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact div_mul_cancel₀ _ hp.ne'
      · unfold y
        rw [normalFrame_radial]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        change s.normal * s.left ≤ t * w.im
        rw [← show t * w.re = s.normal from div_mul_cancel₀ _ hp.ne', mul_assoc]
        exact mul_le_mul_of_nonneg_left h.2.1 (by linarith)
      · unfold y
        rw [normalFrame_radial]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        change t * w.im ≤ s.normal * s.right
        rw [← show t * w.re = s.normal from div_mul_cancel₀ _ hp.ne', mul_assoc]
        exact mul_le_mul_of_nonneg_left h.2.2 (by linarith)
    let a := min 1 (t-1)
    have ha : 0 < a := lt_min zero_lt_one (by linarith)
    let x := c + ((1-a:ℝ):ℂ)*(z-c)
    let u := c + ((1+a:ℝ):ℂ)*(z-c)
    have hconv := A.powerCell_convex (A.largeOrbits R) A.radius d
    have hx : x ∈ C := by
      have h₁ : 0 ≤ 1-a := sub_nonneg.mpr (min_le_left _ _)
      convert hconv hc hz.1 ha.le h₁ (by ring) using 1
      change _ = (a:ℂ)*c + ((1-a:ℝ):ℂ)*z
      unfold x
      push_cast
      ring
    have hu : u ∈ C := by
      have h₁ : 0 ≤ a/(t-1) := div_nonneg ha.le (by linarith)
      have h₂ : 0 ≤ 1-a/(t-1) := sub_nonneg.mpr
        ((div_le_one (by linarith : 0 < t-1)).mpr (min_le_right _ _))
      convert hconv hz.1 hy h₂ h₁ (by ring) using 1
      change _ = ((1-a/(t-1):ℝ):ℂ)*z + ((a/(t-1):ℝ):ℂ)*y
      unfold u y
      push_cast
      have ht' : (t:ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.mpr ht).ne'
      field_simp
      ring
    have hxu := hz.2 _ _ hx hu (by unfold x u; push_cast; ring)
    have hmul : (a:ℂ)*(z-c) = 0 := by
      unfold x u at hxu
      push_cast at hxu
      linear_combination -hxu/2
    exact (mul_ne_zero (by exact_mod_cast ha.ne') (sub_ne_zero.mpr hz')) hmul
  have hin : z ∉ interior (cone c e.position s) := by
    intro hz₀
    have hmid : ∀ᶠ t : ℝ in nhds (0:ℝ), z + (t:ℂ)*(normalRotation c e.position)⁻¹*Complex.I ∈ cone c e.position s := by
      have hc' : Continuous (fun t : ℝ => z + (t:ℂ)*(normalRotation c e.position)⁻¹*Complex.I) :=
        continuous_const.add ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)
      apply hc'.continuousAt (x := 0)
      simpa using mem_interior_iff_mem_nhds.mp hz₀
    obtain ⟨b,hb,hball⟩ := Metric.mem_nhds_iff.mp hmid
    let t := b/2
    have ht : 0 < t := half_pos hb
    let f := fun x : ℝ => z + (x:ℂ)*(normalRotation c e.position)⁻¹*Complex.I
    have hF (x : ℝ) : normalFrame c e.position (f x) = w + (x:ℂ)*Complex.I := by
      unfold f w normalFrame
      linear_combination ((x:ℂ)*Complex.I) * (mul_inv_cancel₀ hrot)
    have hy (x : ℝ) (hx : x ∈ Metric.ball (0:ℝ) b) : f x ∈ C := by
      have hx' : f x ∈ cone c e.position s := hball hx
      have hr : (normalFrame c e.position (f x)).re = s.normal := by
        rw [hF]
        simpa [Complex.mul_re] using heq
      apply base_in_closed hne hs hside hC (V.inside e he) hr
      · rw [← hr]
        exact hx'.2.1
      · rw [← hr]
        exact hx'.2.2
    have h₁ := hy t (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]; exact half_lt_self hb)
    have h₂ := hy (-t) (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_pos ht]; exact half_lt_self hb)
    have hh := congrArg Complex.im (congrArg (normalFrame c e.position)
      (hz.2 _ _ h₁ h₂ (by unfold f; push_cast; ring)))
    rw [hF, hF] at hh
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero] at hh
    linarith
  refine ⟨hin, ?_⟩
  rcases cone_boundary h hin with hl | hu
  · exact ⟨false, Complex.ext heq (hl.trans (congrArg (· * s.left) heq))⟩
  · exact ⟨true, Complex.ext heq (hu.trans (congrArg (· * s.right) heq))⟩

/-- The data of a positive side in the Voronoi fan. -/
def ValidFan (V : VoronoiFan A R i) : Prop :=
  ∀ e ∈ V.sides, e.index ∈ A.largeOrbits R ∧
    (DiscAddress.mk i 0 0 : DiscAddress A) ≠ e ∧
    (V.side e).left < (V.side e).right ∧
    (V.side e).normal = dist (A.centre i) e.position / 2

theorem cone_at_end {c e z : ℂ} {s : SectorSide} (hne : c ≠ e)
    (hs : 0 < s.normal) (hside : s.left < s.right) {b : Bool}
    (hz : normalFrame c e z = point s.normal (s.normal * (if b then s.right else s.left))) :
    z ∈ cone c e s ∧ z ∉ interior (cone c e s) := by
  have hrot : normalRotation c e ≠ 0 := by
    intro h
    simpa [h] using normalRotation_norm hne
  constructor
  · change 0 ≤ (normalFrame c e z).re ∧ _
    rw [hz]
    cases b
    · exact ⟨hs.le, le_rfl, (mul_lt_mul_of_pos_left hside hs).le⟩
    · exact ⟨hs.le, (mul_lt_mul_of_pos_left hside hs).le, le_rfl⟩
  · intro h
    let f := fun t : ℝ => z + (t:ℂ)*(normalRotation c e)⁻¹*Complex.I
    have hc : Continuous f :=
      continuous_const.add ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)
    have h₀ : f 0 ∈ interior (cone c e s) := by simpa [f] using h
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_interior.preimage hc).mem_nhds (show (0:ℝ) ∈ f ⁻¹' interior (cone c e s) from h₀))
    have hF (t : ℝ) : normalFrame c e (f t) = normalFrame c e z + (t:ℂ)*Complex.I := by
      unfold normalFrame f
      linear_combination ((t:ℂ)*Complex.I) * (mul_inv_cancel₀ hrot)
    have ha (t : ℝ) (ht : |t| < δ) : s.normal*s.left ≤
        s.normal*(if b then s.right else s.left) + t ∧
        s.normal*(if b then s.right else s.left) + t ≤ s.normal*s.right := by
      have hx : f t ∈ cone c e s :=
        interior_subset (hball (by simpa [Metric.mem_ball,Real.dist_eq] using ht))
      change 0 ≤ (normalFrame c e (f t)).re ∧ _ at hx
      rw [hF,hz] at hx
      simpa [point, Complex.mul_re, Complex.mul_im] using hx.2
    cases b
    · have hx := (ha (-(δ/2)) (by rw [abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)).1
      simp at hx
      linarith
    · have hx := (ha (δ/2) (by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)).2
      simp at hx
      linarith

theorem active_on_side {i : Fin A.orbitCount} (V : VoronoiFan A R i) (hV : ValidFan V)
    {e : DiscAddress A} (he : e ∈ V.sides) (z : ℂ) :
    discPower (A.centre i) R z = discPower e.position R z ↔
      (normalFrame (A.centre i) e.position z).re = (V.side e).normal := by
  rw [power_eq_iff_normal (V.neighbour e he), (hV e he).2.2.2]
  have hdist := dist_pos.mpr (V.neighbour e he)
  unfold powerSideDistance
  rw [show (dist (A.centre i) e.position ^ 2 + R^2 - R^2)/(2*dist (A.centre i) e.position)
    = dist (A.centre i) e.position / 2 by field_simp; ring]

theorem second_tie {i : Fin A.orbitCount} (V : VoronoiFan A R i) (hV : ValidFan V)
    (hR : 0 < R) (hi : i ∈ A.largeOrbits R)
    {e f : DiscAddress A} (he : e ∈ V.sides) (hf : f ∈ V.sides)
    {z : ℂ} (hz : z ∈ A.powerCell (A.largeOrbits R) A.radius ⟨i,0,0⟩)
    (h : (normalFrame (A.centre i) e.position z).re = (V.side e).normal)
    (hfz : z ∈ cone (A.centre i) f.position (V.side f)) :
    (normalFrame (A.centre i) f.position z).re = (V.side f).normal := by
  let c := A.centre i
  let d : DiscAddress A := ⟨i,0,0⟩
  have hd : d.position = c := by simp [d,DiscAddress.position,c]
  have hs : 0 < (V.side f).normal := hR.trans_le (V.normal f hf)
  have hpos : 0 < (normalFrame c f.position z).re := by
    apply cone_re_pos (V.neighbour f hf) _ hfz
    intro heq
    rw [heq,normalFrame_center] at h
    exact (hR.trans_le (V.normal e he)).ne h
  let t := (V.side f).normal / (normalFrame c f.position z).re
  have ht : 0 < t := div_pos hs hpos
  let x := c + (t:ℂ)*(z-c)
  have hx : x ∈ A.powerCell (A.largeOrbits R) A.radius d := by
    apply base_in_closed (V.neighbour f hf) hs (hV f hf).2.2.1
      (A.powerCell_closed _ _ _) (V.inside f hf)
    · unfold x
      rw [normalFrame_radial]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact div_mul_cancel₀ _ hpos.ne'
    · unfold x
      rw [normalFrame_radial]
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      rw [← show t * (normalFrame c f.position z).re = (V.side f).normal from div_mul_cancel₀ _ hpos.ne',mul_assoc]
      exact mul_le_mul_of_nonneg_left hfz.2.1 ht.le
    · unfold x
      rw [normalFrame_radial]
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      rw [← show t * (normalFrame c f.position z).re = (V.side f).normal from div_mul_cancel₀ _ hpos.ne',mul_assoc]
      exact mul_le_mul_of_nonneg_left hfz.2.2 ht.le
  have hbound (y : ℂ) (hy : y ∈ A.powerCell (A.largeOrbits R) A.radius d)
      (a : DiscAddress A) (ha : a ∈ V.sides) :
      (normalFrame c a.position y).re ≤ (V.side a).normal := by
    have hcmp := (power_le_iff_normal (hd ▸ V.neighbour a ha : d.position ≠ a.position) _ _ y).mp
      (hy a (hV a ha).1)
    rw [hd,show A.radius d.index = R from (mem_filter.mp hi).2,
      show A.radius a.index = R from (mem_filter.mp (hV a ha).1).2] at hcmp
    rw [(hV a ha).2.2.2]
    have hdist : 0 < dist c a.position := dist_pos.mpr (V.neighbour a ha)
    unfold powerSideDistance at hcmp
    field_simp at hcmp
    apply le_of_mul_le_mul_right _ hdist
    change (normalFrame c a.position y).re * dist c a.position ≤ dist c a.position/2 * dist c a.position
    linarith
  have h₁ := hbound x hx e he
  unfold x at h₁
  rw [normalFrame_radial] at h₁
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h₁
  change (normalFrame c e.position z).re = (V.side e).normal at h
  rw [h] at h₁
  have ht₁ : t ≤ 1 := (mul_le_mul_iff_left₀ (hR.trans_le (V.normal e he))).mp (by simpa using h₁)
  exact le_antisymm (hbound z hz f hf) ((div_le_one hpos).mp ht₁)

theorem end_is_vertex {i : Fin A.orbitCount} (V : VoronoiFan A R i) (hV : ValidFan V)
    (hR : 0 < R) (hi : i ∈ A.largeOrbits R) {e : DiscAddress A} (he : e ∈ V.sides)
    {z : ℂ} {b : Bool} (hz : normalFrame (A.centre i) e.position z = point (V.side e).normal
      ((V.side e).normal * (if b then (V.side e).right else (V.side e).left))) :
    IsVertex (A.powerCell (A.largeOrbits R) A.radius ⟨i,0,0⟩) z := by
  let d : DiscAddress A := ⟨i,0,0⟩
  let c := A.centre i
  let C := A.powerCell (A.largeOrbits R) A.radius d
  have hd : d.position = c := by simp [d,DiscAddress.position,c]
  have hs := hR.trans_le (V.normal e he)
  have hside := (hV e he).2.2.1
  have heq : (normalFrame c e.position z).re = (V.side e).normal := congrArg Complex.re hz
  have hcone := cone_at_end (V.neighbour e he) hs hside hz
  have hz' : z ∈ C := by
    apply base_in_closed (V.neighbour e he) hs hside (A.powerCell_closed _ _ _) (V.inside e he) heq
    · rw [← heq]
      exact hcone.1.2.1
    · rw [← heq]
      exact hcone.1.2.2
  obtain ⟨f,hf,hfe,hfz⟩ := cone_second V hi hcone.2
  have hfz' := second_tie V hV hR hi he hf hz' heq hfz
  have hD : A.radius d.index = R := (mem_filter.mp hi).2
  have hrad (a : DiscAddress A) (ha : a ∈ V.sides) : A.radius a.index = R :=
    (mem_filter.mp (hV a ha).1).2
  have hbound (x : ℂ) (hx : x ∈ C) (a : DiscAddress A) (ha : a ∈ V.sides) :
      discPower c R x ≤ discPower a.position R x := by
    simpa only [hd,hD,hrad a ha] using hx a (hV a ha).1
  refine ⟨hz', ?_⟩
  intro x y hx hy hmid
  have hb (a : DiscAddress A) (ha : a ∈ V.sides)
      (hze : (normalFrame c a.position z).re = (V.side a).normal) :
      (normalFrame c a.position x).re = (V.side a).normal ∧
      (normalFrame c a.position y).re = (V.side a).normal := by
    have hx' := (power_le_iff_normal (V.neighbour a ha) _ _ _).mp (hbound x hx a ha)
    have hy' := (power_le_iff_normal (V.neighbour a ha) _ _ _).mp (hbound y hy a ha)
    have hz' := (power_eq_iff_normal (V.neighbour a ha) _ _ _).mp
      ((active_on_side V hV ha z).mpr hze)
    have hh := congrArg Complex.re (normalFrame_midpoint (c := c) (e := a.position) hmid)
    simp only [Complex.add_re] at hh
    constructor <;> linarith
  have hexy := hb e he heq
  have hxr := (power_eq_iff_normal (V.neighbour e he) _ _ _).mp
    ((active_on_side V hV he x).mpr hexy.1)
  have hyr := (power_eq_iff_normal (V.neighbour e he) _ _ _).mp
    ((active_on_side V hV he y).mpr hexy.2)
  have hzr := (power_eq_iff_normal (V.neighbour e he) _ _ _).mp
    ((active_on_side V hV he z).mpr heq)
  have hsep (a : DiscAddress A) (ha : a ∈ V.sides) : R+R ≤ dist c a.position := by
    have hh := DiscAddress.separation (hV a ha).2.1
    change A.radius d.index + A.radius a.index ≤ dist d.position a.position at hh
    rwa [hD,hrad a ha,hd] at hh
  have hsep' : R+R ≤ dist e.position f.position := by
    simpa only [DiscAddress.size,hrad e he,hrad f hf] using DiscAddress.separation (Ne.symm hfe)
  have hti := (active_on_side V hV hf z).mpr hfz'
  have him := congrArg Complex.im (normalFrame_midpoint (c := c) (e := e.position) hmid)
  simp only [Complex.add_im] at him
  rcases lt_trichotomy (normalFrame c e.position x).im (normalFrame c e.position y).im with hl|hl|hl
  · exact (open_power_face_unique hR hR hR (hsep e he) (hsep f hf) hsep'
      (hbound x hx f hf) (hbound y hy f hf) hxr hyr hzr (by linarith) (by linarith) hti).elim
  · exact normalFrame_injective (V.neighbour e he) (Complex.ext (hxr.trans hyr.symm) hl)
  · exact (open_power_face_unique hR hR hR (hsep e he) (hsep f hf) hsep'
      (hbound y hy f hf) (hbound x hx f hf) hyr hxr hzr (by linarith) (by linarith) hti).elim

/-- Representatives of the endpoint orbits, with their actual
positions recovered from the normal frame. -/
def endpointPoint (fan : ∀ i, VoronoiFan A R i) (a : EndpointIndex fan) : ℂ :=
  let c := A.centre a.1.1
  let e := a.1.2.val.position
  let s := (fan a.1.1).side a.1.2
  c + (normalRotation c e)⁻¹ * point s.normal
    (s.normal * (if a.2 then s.right else s.left))

theorem endpointPoint_frame (a : EndpointIndex fan) :
    let s := (fan a.1.1).side a.1.2
    normalFrame (A.centre a.1.1) a.1.2.val.position (endpointPoint fan a) =
      point s.normal (s.normal * (if a.2 then s.right else s.left)) := by
  have hne := (fan a.1.1).neighbour a.1.2 a.1.2.property
  have hrot : normalRotation (A.centre a.1.1) a.1.2.val.position ≠ 0 := by
    intro h
    simpa [h] using normalRotation_norm hne
  dsimp [endpointPoint, normalFrame]
  rw [add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hrot, one_mul]

def vertexOrbit (A : Arrangement) : Setoid ℂ where
  r x y := ∃ g : Period, A.periodTranslation g + x = y
  iseqv := by
    refine ⟨fun x => ⟨0, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨g, rfl⟩
      exact ⟨-g, by simp⟩
    · rintro x y z ⟨g, rfl⟩ ⟨j, rfl⟩
      exact ⟨j+g, by rw [map_add,add_assoc]⟩

def endpointOrbit (fan : ∀ i, VoronoiFan A R i) (a : EndpointIndex fan) : Quotient (vertexOrbit A) :=
  Quotient.mk _ (endpointPoint fan a)

def vertexIndex (fan : ∀ i, VoronoiFan A R i) (a : EndpointIndex fan) :
    Set.range (endpointOrbit fan) := ⟨endpointOrbit fan a, a, rfl⟩

def vertexPoint (v : Set.range (endpointOrbit fan)) : ℂ := v.val.out

theorem endpoint_translate (a : EndpointIndex fan) :
    ∃ g : Period, A.periodTranslation g + endpointPoint fan a = vertexPoint (vertexIndex fan a) :=
  Quotient.exact (Quotient.out_eq (endpointOrbit fan a)).symm

def endpointShift (a : EndpointIndex fan) : Period := (endpoint_translate a).choose

theorem endpointShift_spec (a : EndpointIndex fan) :
    A.periodTranslation (endpointShift a) + endpointPoint fan a = vertexPoint (vertexIndex fan a) :=
  (endpoint_translate a).choose_spec

def endpointCell (a : EndpointIndex fan) : DiscAddress A :=
  ⟨a.1.1, (endpointShift a).1, (endpointShift a).2⟩

theorem endpointCell_position (a : EndpointIndex fan) :
    (endpointCell a).position = A.periodTranslation (endpointShift a) + A.centre a.1.1 := by
  have h := DiscAddress.translate_position (A := A) ⟨a.1.1,0,0⟩ (endpointShift a)
  simpa [DiscAddress.translate, DiscAddress.position,endpointCell] using h

theorem endpointCell_eq {a b : EndpointIndex fan}
    (h : endpointCell a = endpointCell b) : a.1.1 = b.1.1 ∧ endpointShift a = endpointShift b :=
  ⟨Subtype.ext (congrArg DiscAddress.index h),
    Prod.ext (congrArg DiscAddress.i h) (congrArg DiscAddress.j h)⟩

theorem endpointCell_ne {a b : EndpointIndex fan}
    (h : vertexIndex fan a = vertexIndex fan b) (hc : endpointCell a = endpointCell b)
    (he : a.1.2.val = b.1.2.val) (hR : 0 < R) (hV : ∀ i, ValidFan (fan i)) : a = b := by
  obtain ⟨hi,hg⟩ := endpointCell_eq hc
  have hp : endpointPoint fan a = endpointPoint fan b := by
    apply add_left_cancel (a := A.periodTranslation (endpointShift a))
    rw [endpointShift_spec,h,hg,endpointShift_spec]
  obtain ⟨⟨i,e⟩,a⟩ := a
  obtain ⟨⟨j,f⟩,b⟩ := b
  change i = j at hi
  subst j
  change e.val = f.val at he
  have hef := Subtype.ext he
  subst f
  have hh := endpointPoint_frame (fan := fan) (⟨i,e⟩,a)
  have hh' := endpointPoint_frame (fan := fan) (⟨i,e⟩,b)
  rw [hp,hh'] at hh
  have hq := congrArg Complex.im hh
  have hs := hR.trans_le ((fan i).normal e e.property)
  have hside := (hV i e e.property).2.2.1
  cases a <;> cases b <;> try rfl
  · exact ((mul_lt_mul_of_pos_left hside hs).ne hq.symm).elim
  · exact ((mul_lt_mul_of_pos_left hside hs).ne hq).elim

theorem endpointShift_inj : Function.Injective A.periodTranslation := by
  intro g j h
  change A.periodPoint g.1 g.2 = A.periodPoint j.1 j.2 at h
  have h₁ := congrArg A.firstCoord h
  have h₂ := congrArg A.secondCoord h
  rw [A.firstCoord_periodPoint,A.firstCoord_periodPoint] at h₁
  rw [A.secondCoord_periodPoint,A.secondCoord_periodPoint] at h₂
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

theorem vertex_translate (d : DiscAddress A) (g : Period) (z : ℂ) :
    IsVertex (A.powerCell (A.largeOrbits R) A.radius d) z ↔
      IsVertex (A.powerCell (A.largeOrbits R) A.radius (d.translate g))
        (A.periodTranslation g + z) := by
  have ht := A.powerCell_translate_iff (A.largeOrbits R) A.radius d g
  constructor
  · intro h
    refine ⟨(ht z).mp h.1, ?_⟩
    intro x y hx hy hxy
    have h₁ := (ht (x-A.periodTranslation g)).mpr (by simpa using hx)
    have h₂ := (ht (y-A.periodTranslation g)).mpr (by simpa using hy)
    have hh := h.2 _ _ h₁ h₂ (by linear_combination hxy)
    exact sub_left_inj.mp hh
  · intro h
    refine ⟨(ht z).mpr h.1, ?_⟩
    intro x y hx hy hxy
    have hh := h.2 _ _ ((ht x).mp hx) ((ht y).mp hy) (by linear_combination hxy)
    exact add_left_cancel hh

theorem incident_pair (hR : 0 < R) (hV : ∀ i, ValidFan (fan i))
    (v : Set.range (endpointOrbit fan)) (d : DiscAddress A) (hd : d.index ∈ A.largeOrbits R)
    (hz : IsVertex (A.powerCell (A.largeOrbits R) A.radius d) (vertexPoint v)) :
    ∃ a b : EndpointIndex fan, a ≠ b ∧ vertexIndex fan a = v ∧ vertexIndex fan b = v ∧
      endpointCell a = d ∧ endpointCell b = d := by
  let i : ↥(A.largeOrbits R) := ⟨d.index,hd⟩
  let g : Period := (d.i,d.j)
  let z := vertexPoint v - A.periodTranslation g
  let d₀ : DiscAddress A := ⟨i,0,0⟩
  have hd₀ : d₀.translate g = d := by simp [DiscAddress.translate,d₀,i,g]
  have hz₀ : IsVertex (A.powerCell (A.largeOrbits R) A.radius d₀) z := by
    apply (vertex_translate d₀ g z).mpr
    rw [hd₀,show A.periodTranslation g + z = vertexPoint v by unfold z; abel]
    exact hz
  have h (e : DiscAddress A) (he : e ∈ (fan i).sides)
      (he' : z ∈ cone (A.centre i) e.position ((fan i).side e)) :
      z ∉ interior (cone (A.centre i) e.position ((fan i).side e)) ∧
      ∃ a : EndpointIndex fan, a.1.2.val = e ∧ vertexIndex fan a = v ∧ endpointCell a = d := by
    have hside := hV i e he
    obtain ⟨hn,b,hb⟩ := vertex_on_cone (fan i) hR hd he hside.1 hside.2.2.1 hside.2.2.2 hz₀ he'
    let a : EndpointIndex fan := (⟨i,⟨e,he⟩⟩,b)
    have hp : endpointPoint fan a = z := normalFrame_injective ((fan i).neighbour e he)
      ((endpointPoint_frame a).trans hb.symm)
    have hva : vertexIndex fan a = v := by
      apply Subtype.ext
      change Quotient.mk (vertexOrbit A) (endpointPoint fan a) = v.val
      rw [hp,← Quotient.out_eq v.val]
      apply Quotient.sound
      exact ⟨g,by unfold z vertexPoint; abel⟩
    have hg : endpointShift a = g := by
      apply endpointShift_inj
      apply add_right_cancel (b := endpointPoint fan a)
      rw [endpointShift_spec,hva,hp]
      unfold z
      abel
    exact ⟨hn,a,rfl,hva,by simp [endpointCell,hg,a,i,g]⟩
  obtain ⟨e,he,hez⟩ := cone_cover (fan i) hd z
  obtain ⟨hn,a,ha,hva,hda⟩ := h e he hez
  obtain ⟨f,hf,hfe,hfz⟩ := cone_second (fan i) hd hn
  obtain ⟨_,b,hb,hvb,hdb⟩ := h f hf hfz
  refine ⟨a,b,?_,hva,hvb,hda,hdb⟩
  intro heq
  exact hfe (hb.symm.trans ((congrArg (fun k => k.1.2.val) heq.symm).trans ha))

theorem vertex_transport {d e : DiscAddress A}
    (hd : d.index ∈ A.largeOrbits R) (_he : e.index ∈ A.largeOrbits R)
    {z : ℂ} (hz : IsVertex (A.powerCell (A.largeOrbits R) A.radius d) z)
    (h : discPower d.position (A.radius d.index) z = discPower e.position (A.radius e.index) z) :
    IsVertex (A.powerCell (A.largeOrbits R) A.radius e) z := by
  refine ⟨fun f hf => h.symm.trans_le (hz.1 f hf), ?_⟩
  intro x y hx hy hmid
  have hxe := hx d hd
  have hye := hy d hd
  have hxy : discPower e.position (A.radius e.index) x - discPower d.position (A.radius d.index) x +
    (discPower e.position (A.radius e.index) y - discPower d.position (A.radius d.index) y) = 0 := by
    have hh : discPower e.position (A.radius e.index) z - discPower d.position (A.radius d.index) z = 0 :=
      sub_eq_zero.mpr h.symm
    rw [discPower_sub,discPower_sub]
    rw [discPower_sub] at hh
    have hlin := congrArg (powerLinear e.position d.position) hmid
    rw [map_add,map_add] at hlin
    linarith
  apply hz.2 x y _ _ hmid
  · exact fun f hf => (show discPower d.position (A.radius d.index) x ≤
      discPower e.position (A.radius e.index) x by linarith).trans (hx f hf)
  · exact fun f hf => (show discPower d.position (A.radius d.index) y ≤
      discPower e.position (A.radius e.index) y by linarith).trans (hy f hf)

open Classical in
theorem min_incidence (hR : 0 < R) (hV : ∀ i, ValidFan (fan i))
    (v : Set.range (endpointOrbit fan)) :
    6 ≤ (Finset.univ.filter fun a => vertexIndex fan a = v).card := by
  obtain ⟨a,ha⟩ := v.property
  have hva : vertexIndex fan a = v := Subtype.ext ha
  let d := endpointCell a
  have hd : d.index ∈ A.largeOrbits R := a.1.1.property
  have hz : IsVertex (A.powerCell (A.largeOrbits R) A.radius d) (vertexPoint v) := by
    rw [← hva, ← endpointShift_spec]
    have h := end_is_vertex (fan a.1.1) (hV _) hR hd a.1.2.property
      (z := endpointPoint fan a) (b := a.2) (endpointPoint_frame a)
    have h₀ := (vertex_translate (A := A) (R := R) ⟨a.1.1,0,0⟩ (endpointShift a) (endpointPoint fan a)).mp h
    simpa [DiscAddress.translate,endpointCell,d] using h₀
  obtain ⟨e,f,he,hf,hde,hef,hfd,heq,hfq⟩ :=
    A.vertex_has_active_triple _ _ hd hz.1 hz.2
  apply six_incident _ endpointCell
  refine ⟨![d,e,f], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hde,hef,hfd,Ne.symm hde,Ne.symm hef,Ne.symm hfd]
  · intro j
    let k := ![d,e,f] j
    have hk : k.index ∈ A.largeOrbits R ∧
        IsVertex (A.powerCell (A.largeOrbits R) A.radius k) (vertexPoint v) := by
      fin_cases j
      · exact ⟨hd,hz⟩
      · exact ⟨he,vertex_transport hd he hz heq⟩
      · exact ⟨hf,vertex_transport hd hf hz hfq⟩
    obtain ⟨x,y,hxy,hx,hy,hx',hy'⟩ := incident_pair hR hV v k hk.1 hk.2
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,y,mem_filter.mpr ⟨mem_univ _,hy⟩,hxy,hx',hy'⟩

theorem normalFrame_shift (u c e x : ℂ) :
    normalFrame (u+c) (u+e) (u+x) = normalFrame c e x := by
  have h : normalRotation (u+c) (u+e) = normalRotation c e := by
    unfold normalRotation
    simp only [Complex.add_re,Complex.add_im,add_sub_add_left_eq_sub,dist_add_left]
  rw [normalFrame,h,add_sub_add_left_eq_sub]
  rfl

theorem triangle_shift (u c e : ℂ) (s : SectorSide) :
    physicalSideTriangle (u+c) (u+e) s.normal s.left s.right =
      (fun z => -u+z) ⁻¹' physicalSideTriangle c e s.normal s.left s.right := by
  ext z
  change normalFrame (u+c) (u+e) z ∈ sideTriangle s.normal s.left s.right ↔
    normalFrame c e (-u+z) ∈ sideTriangle s.normal s.left s.right
  rw [← normalFrame_shift u c e (-u+z), add_neg_cancel_left]

def endpointTriangle (a : EndpointIndex fan) : Set ℂ :=
  let u := A.periodTranslation (endpointShift a)
  let s := (fan a.1.1).side a.1.2
  physicalSideTriangle (u + A.centre a.1.1) (u + a.1.2.val.position) s.normal s.left s.right

theorem endpointTriangle_inside (a : EndpointIndex fan) :
    endpointTriangle a ⊆ A.powerCell (A.largeOrbits R) A.radius (endpointCell a) := by
  intro z hz
  let g := endpointShift a
  let d : DiscAddress A := ⟨a.1.1,0,0⟩
  have hd : d.translate g = endpointCell a := by simp [DiscAddress.translate,d,g,endpointCell]
  rw [← hd, ← show A.periodTranslation g + (-A.periodTranslation g + z) = z by abel]
  apply (A.powerCell_translate_iff _ _ d g _).mp
  unfold endpointTriangle at hz
  rw [triangle_shift] at hz
  exact (fan _).inside _ a.1.2.property hz

theorem endpointTriangle_disjoint (hR : 0 < R) (hV : ∀ i, ValidFan (fan i))
    {a b : EndpointIndex fan} (h : vertexIndex fan a = vertexIndex fan b) (hab : a ≠ b) :
    AEDisjoint volume (endpointTriangle a) (endpointTriangle b) := by
  by_cases hc : endpointCell a = endpointCell b
  · have he : a.1.2.val ≠ b.1.2.val := fun he => hab (endpointCell_ne h hc he hR hV)
    obtain ⟨hi,hg⟩ := endpointCell_eq hc
    obtain ⟨⟨i,e⟩,a⟩ := a
    obtain ⟨⟨j,f⟩,b⟩ := b
    change i = j at hi
    subst j
    change e.val ≠ f.val at he
    unfold endpointTriangle
    rw [triangle_shift, triangle_shift, hg]
    let g := -A.periodTranslation (endpointShift (fan := fan) (⟨i,f⟩,b))
    have hdis := (fan i).disjoint e.property f.property he
    change volume (_ ∩ _) = 0
    rw [← Set.preimage_inter, (measurePreserving_add_left volume g).measure_preimage]
    · exact hdis
    · apply MeasurableSet.nullMeasurableSet
      exact ((sideTriangle_measurable _ _ _).preimage (by unfold normalFrame; fun_prop)).inter
        ((sideTriangle_measurable _ _ _).preimage (by unfold normalFrame; fun_prop))
  · exact measure_mono_null (inter_subset_inter (endpointTriangle_inside a) (endpointTriangle_inside b))
      (A.powerCell_aedisjoint _ _ a.1.1.property b.1.1.property hc)

open Classical in
theorem endpoint_angles (hR : 0 < R) (hV : ∀ i, ValidFan (fan i))
    (v : Set.range (endpointOrbit fan)) :
    (∑ a ∈ Finset.univ.filter (fun a => vertexIndex fan a = v), endpointWeight fan a) ≤ 2*π := by
  let u := fun a : EndpointIndex fan => A.periodTranslation (endpointShift a)
  let I := Finset.univ.filter (fun a => vertexIndex fan a = v)
  let c := fun a : EndpointIndex fan => u a + A.centre a.1.1
  let e := fun a : EndpointIndex fan => u a + a.1.2.val.position
  let s := fun a : EndpointIndex fan => (fan a.1.1).side a.1.2
  apply corner_angle_sum I (vertexPoint v) c e s Prod.snd
  · exact fun a _ => fun heq => ((fan _).neighbour _ a.1.2.property) (add_left_cancel heq)
  · exact fun a _ => hR.trans_le ((fan _).normal _ a.1.2.property)
  · exact fun a _ => (hV _ _ a.1.2.property).2.2.1
  · intro a ha
    rw [← (mem_filter.mp ha).2, ← endpointShift_spec]
    unfold c e u
    rw [normalFrame_shift]
    exact endpointPoint_frame a
  · intro a ha b hb hab
    exact endpointTriangle_disjoint hR hV ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab

/-- The mean side count of the periodic Voronoi cells is at most six.
The proof counts incidences of the endpoint orbits of the actual cells,
including all multiplicities from coincident vertices modulo periods. -/
theorem voronoi_degree (hR : 0 < R) (hV : ∀ i, ValidFan (fan i)) :
    ∑ i ∈ A.largeOrbits R, (fan i).sides.card ≤ 6 * (A.largeOrbits R).card := by
  classical
  let _ : Fintype (Set.range (endpointOrbit fan)) := Fintype.ofFinite _
  exact degree_of_corner_bound (vertexIndex fan) (min_incidence hR hV) (endpoint_angles hR hV)
    (fun i _ => turn_upper (fan i) hR)

/-- The periodic Voronoi construction provides its own degree bound. -/
theorem voronoi_fan_with_degree (A : Arrangement) {R : ℝ} (hR : 0 < R) :
    ∃ fan : ∀ i, VoronoiFan A R i, (∀ i, ValidFan (fan i)) ∧
      ∑ i ∈ A.largeOrbits R, (fan i).sides.card ≤ 6 * (A.largeOrbits R).card := by
  choose fan hfan using voronoi_fan A hR
  exact ⟨fan,hfan,voronoi_degree hR hfan⟩

/-- The tangent estimate for the large-centre subpacking, with the
short-side deficits in the constructed fan. -/
theorem voronoi_bound_exists (A : Arrangement) {R D w : ℝ}
    (hR : 0 < R) (hD : R ≤ D) (hw : D^2/R^2/√3 ≤ w) :
    ∃ fan : ∀ i, VoronoiFan A R i, (∀ i, ValidFan (fan i)) ∧
      2 * √3 * D^2 * (A.largeOrbits R).card ≤ A.cellArea +
        ∑ i ∈ A.largeOrbits R, (fan i).deficit D w := by
  obtain ⟨fan,hfan,hdegree⟩ := voronoi_fan_with_degree A hR
  exact ⟨fan,hfan,voronoi_bound A hR hD hw fan hdegree⟩

end
end GlobalOptimality.FinalDensity

