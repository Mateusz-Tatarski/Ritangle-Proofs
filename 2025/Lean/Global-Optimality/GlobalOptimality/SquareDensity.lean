import GlobalOptimality.DiscFamilies
import GlobalOptimality.Saturation
import GlobalOptimality.SupportFan
import GlobalOptimality.DensityInequalities

/-! # Number density in Euclidean squares

For each orbit, the translates of a half-open period cell tile the
plane. The cell attached to a centre is within bounded distance of it.
Comparison with slightly smaller and larger squares proves the density
limit from Section 3, without any common period for the discs and grid.
-/

namespace GlobalOptimality
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace SquareDensity

def square (t : ℝ) : Set ℂ := {z | |z.re| ≤ t ∧ |z.im| ≤ t}

theorem volume_square {t : ℝ} (ht : 0 ≤ t) :
    volume (square t) = ENNReal.ofReal (4*t^2) := by
  have he : square t = Complex.measurableEquivRealProd ⁻¹'
      (Icc (-t) t ×ˢ Icc (-t) t) := by
    ext z
    change |z.re| ≤ t ∧ |z.im| ≤ t ↔ z.re ∈ Icc (-t) t ∧ z.im ∈ Icc (-t) t
    simp only [abs_le,mem_Icc]
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change (volume.prod volume) (_ ×ˢ _) = _
  rw [Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

theorem enlarge {t b : ℝ} {x y : ℂ} (hx : x ∈ square t) (hy : dist y x ≤ b) :
    y ∈ square (t+b) := by
  rw [dist_eq_norm] at hy
  have hr := (Complex.abs_re_le_norm (y-x)).trans hy
  have hi := (Complex.abs_im_le_norm (y-x)).trans hy
  rw [Complex.sub_re,abs_le] at hr
  rw [Complex.sub_im,abs_le] at hi
  obtain ⟨hx,hy⟩ := hx
  rw [abs_le] at hx hy
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

variable (A : Arrangement)

private def tile (g : ℤ × ℤ) : Set ℂ :=
  (fun z => A.periodTranslation (-g) + z) ⁻¹' A.periodCell

private theorem tile_volume (g : ℤ × ℤ) :
    volume (tile A g) = ENNReal.ofReal A.cellArea :=
  ((measurePreserving_add_left volume (A.periodTranslation (-g))).measure_preimage
    A.periodCell_measurable.nullMeasurableSet).trans A.periodCell_volume

private theorem tile_union (s : Finset (ℤ × ℤ)) :
    volume (⋃ g ∈ s, tile A g) = ENNReal.ofReal (s.card*A.cellArea) := by
  have hd : (s : Set (ℤ × ℤ)).PairwiseDisjoint (tile A) := by
    intro g _ h _ hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hne (neg_injective ((SupportedPacking.cell_rep (A := A) x).unique hx hy))
  have hm (g : ℤ × ℤ) : MeasurableSet (tile A g) :=
    A.periodCell_measurable.preimage (measurable_const.add measurable_id)
  rw [measure_biUnion_finset hd (fun g _ => hm g), ENNReal.ofReal_mul (by positivity)]
  simp [tile_volume]

def buffer (i : Fin A.orbitCount) : ℝ := ‖A.u‖ + ‖A.v‖ + ‖A.centre i‖

private theorem tile_near {g : ℤ × ℤ} {z : ℂ} (hz : z ∈ tile A g) (i : Fin A.orbitCount) :
    dist z (A.orbitPosition i g) ≤ buffer A i := by
  have hc := A.cell_bounded hz
  rw [Metric.mem_closedBall,dist_zero_right] at hc
  rw [dist_eq_norm,Arrangement.orbitPosition,
    show z-(A.periodTranslation g+A.centre i) =
      (A.periodTranslation (-g)+z) - A.centre i by rw [map_neg]; abel]
  exact (norm_sub_le _ _).trans (add_le_add_left hc _)

private theorem finite_window (i : Fin A.orbitCount) (t : ℝ) :
    {g : ℤ × ℤ | A.orbitPosition i g ∈ square t}.Finite := by
  let f := fun g : ℤ × ℤ => DiscAddress.mk i g.1 g.2
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    exact Prod.ext (DiscAddress.mk.inj h).2.1 (DiscAddress.mk.inj h).2.2
  apply ((A.finite_positions_in_closedBall 0 (2*t)).preimage hf.injOn).subset
  intro g hg
  change (f g).position ∈ Metric.closedBall 0 (2*t)
  rw [Metric.mem_closedBall,dist_zero_right]
  change ‖(DiscAddress.mk i g.1 g.2).position‖ ≤ 2*t
  rw [← A.orbitPosition_address]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [hg.1,hg.2])

def window (i : Fin A.orbitCount) (t : ℝ) : Finset (ℤ × ℤ) :=
  (finite_window A i t).toFinset

theorem in_window (i : Fin A.orbitCount) (t : ℝ) (g : ℤ × ℤ) :
    g ∈ window A i t ↔ A.orbitPosition i g ∈ square t :=
  (finite_window A i t).mem_toFinset

/-- The error is confined to a strip of uniformly bounded width. -/
theorem count_bounds (i : Fin A.orbitCount) {t : ℝ} (ht : buffer A i ≤ t) :
    4*(t-buffer A i)^2 ≤ (window A i t).card*A.cellArea ∧
    (window A i t).card*A.cellArea ≤ 4*(t+buffer A i)^2 := by
  let U := ⋃ g ∈ window A i t, tile A g
  have h₁ : square (t-buffer A i) ⊆ U := by
    intro x hx
    obtain ⟨g,hg⟩ := A.cell_point x
    have h : x ∈ tile A (-g) := by
      change A.periodTranslation (- -g) + x ∈ A.periodCell
      rwa [neg_neg]
    have hh := tile_near A h i
    rw [dist_comm] at hh
    have hw : -g ∈ window A i t := by
      rw [in_window]
      simpa only [sub_add_cancel] using enlarge hx hh
    exact mem_iUnion₂.mpr ⟨-g,hw,h⟩
  have h₂ : U ⊆ square (t+buffer A i) := by
    intro x hx
    obtain ⟨g,hg,hx⟩ := mem_iUnion₂.mp hx
    exact enlarge ((in_window A i t g).mp hg) (tile_near A hx i)
  have hb : 0 ≤ buffer A i := by unfold buffer; positivity
  have hA := A.cellArea_pos
  have h := measure_mono (μ := volume) h₁
  have h' := measure_mono (μ := volume) h₂
  unfold U at h h'
  rw [volume_square (by linarith), tile_union] at h
  rw [volume_square (by linarith), tile_union] at h'
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h,
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'⟩

private theorem ratio_limit (c : ℝ) :
    Tendsto (fun t : ℝ => (1 + c/t)^2/A.cellArea) atTop (𝓝 (1/A.cellArea)) := by
  have h : Tendsto (fun t : ℝ => c/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using (((tendsto_const_nhds (x := (1:ℝ))).add h).pow 2).div_const A.cellArea

/-- Each single orbit has asymptotic number density 1/A. -/
theorem orbit_limit (i : Fin A.orbitCount) :
    Tendsto (fun t : ℝ => (window A i t).card / (4*t^2)) atTop (𝓝 (1/A.cellArea)) := by
  have ha := A.cellArea_pos
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ratio_limit A (-buffer A i)) (ratio_limit A (buffer A i))
  · filter_upwards [eventually_ge_atTop (buffer A i),eventually_gt_atTop (0:ℝ)] with t ht ht'
    have h := (count_bounds A i ht).1

    field_simp
    linarith only [h]
  filter_upwards [eventually_ge_atTop (buffer A i),eventually_gt_atTop (0:ℝ)] with t ht ht'
  have h := (count_bounds A i ht).2

  field_simp
  linarith only [h]

private def entry (a : Σ _i : Fin A.orbitCount, ℤ × ℤ) : ℂ × ℝ :=
  (A.orbitPosition a.1 a.2, A.radius a.1)

private theorem entry_injective : Function.Injective (entry A) := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ h
  have he : A.orbitPosition i (a,b) = A.orbitPosition j (c,d) := congrArg Prod.fst h
  rw [A.orbitPosition_eq,A.orbitPosition_eq] at he
  by_contra hne
  have hd := A.separate i j a b c d (by
    by_contra! h'
    exact hne (by rw [h'.1,h'.2.1,h'.2.2]))
  rw [he,dist_self] at hd
  exact (add_pos (A.radius_pos i) (A.radius_pos j)).not_ge hd

/-- Count the actual discs once via the translates of the representatives. -/
theorem count_eq (t : ℝ) :
    {d ∈ A.discSet | d.1 ∈ square t}.ncard = ∑ i, (window A i t).card := by
  classical
  let s := Finset.univ.sigma (fun i => window A i t)
  have he : {d ∈ A.discSet | d.1 ∈ square t} =
      (s.image (entry A) : Set (ℂ × ℝ)) := by
    ext d
    rw [Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨⟨i,a,b,rfl⟩,hd⟩
      refine ⟨⟨i,a,b⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · rw [in_window,A.orbitPosition_eq]
        exact hd
      change (A.orbitPosition i (a,b), A.radius i) = _
      rw [A.orbitPosition_eq]
      rfl
    rintro ⟨⟨i,a,b⟩,hg,rfl⟩
    refine ⟨⟨i,a,b,?_⟩,(in_window A i t (a,b)).mp (Finset.mem_sigma.mp hg).2⟩
    change _ = (A.orbitPosition i (a,b), A.radius i)
    rw [A.orbitPosition_eq]
    rfl
  rw [he,Set.ncard_coe_finset, Finset.card_image_of_injective _ (entry_injective A)]
  exact Finset.card_sigma _ _

theorem limit :
    Tendsto (fun t : ℝ => {d ∈ A.discSet | d.1 ∈ square t}.ncard / (4*t^2))
      atTop (𝓝 A.discDensity) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin A.orbitCount))
    (fun i _ => orbit_limit A i)
  simpa only [count_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one_div, Arrangement.discDensity] using h

end SquareDensity

namespace AdmissibleFamily

/-- The number of discs whose centres are in the closed square [-t,t]². -/
def squareCount (F : AdmissibleFamily) (t : ℝ) : ℕ :=
  {d ∈ F.discs | d.1 ∈ SquareDensity.square t}.ncard

theorem density_limit (F : AdmissibleFamily) :
    Tendsto (fun t : ℝ => F.squareCount t / (4*t^2)) atTop (𝓝 F.density) := by
  have h : F.arrangement.discSet = F.discs := F.discs_recovered
  unfold squareCount
  rw [← h]
  exact SquareDensity.limit F.arrangement

/-- Any other admissible choice of full-rank periods gives the same density. -/
theorem density_eq_of_discs_eq {F G : AdmissibleFamily} (h : F.discs = G.discs) :
    F.density = G.density := by
  have h' : F.squareCount = G.squareCount := by
    funext t
    rw [squareCount,squareCount,h]
  apply tendsto_nhds_unique F.density_limit
  rw [h']
  exact G.density_limit

theorem score_eq_of_discs_eq {F G : AdmissibleFamily} (h : F.discs = G.discs) :
    F.score = G.score := by rw [score, score, density_eq_of_discs_eq h]

end AdmissibleFamily

end
end GlobalOptimality
