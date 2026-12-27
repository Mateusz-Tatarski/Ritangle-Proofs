import GlobalOptimality.FinalGeometry

/-! # Periodic aggregation of face charges

The input is a finite set of face representatives, together with their
incidences, edge pairing, and local area estimates. Grid-dependent
weights may vary between translates. The argument uses the same
expanded windows in period coordinates as the site-assignment bound.
-/

namespace GlobalOptimality.FinalDensity

open Filter Finset
open scoped Topology

noncomputable section

abbrev Period := ℤ × ℤ

/-- The window of translates used in the site-counting argument. -/
def window (B n : ℕ) : Finset Period :=
  let J := Icc (-(B:ℤ)) ((n:ℤ)+B)
  J ×ˢ J

theorem card_window (B n : ℕ) : (window B n).card = (n+2*B+1)^2 := by
  simp only [window, card_product, pow_two]
  have hJ : (Icc (-(B:ℤ)) ((n:ℤ)+B)).card = n+2*B+1 := by rw [Int.card_Icc]; omega
  rw [hJ]

theorem card_window_real (B n : ℕ) : ((window B n).card : ℝ) = ((n:ℝ)+2*B+1)^2 := by
  rw [card_window]
  push_cast
  rfl

/-- Normalized window mean, with no assumed periodicity of the function. -/
def mean (B n : ℕ) (f : Period → ℝ) : ℝ :=
  (∑ g ∈ window B n, f g) / (window B n).card

theorem mean_const (B n : ℕ) (c : ℝ) : mean B n (fun _ => c) = c := by
  have hn : 0 < ((window B n).card : ℝ) := by rw [card_window_real]; positivity
  unfold mean
  rw [sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hn.ne']

theorem mean_sum {ι : Type*} (B n : ℕ) (s : Finset ι) (f : ι → Period → ℝ) :
    mean B n (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, mean B n (f i) := by
  unfold mean
  rw [sum_comm, sum_div]

theorem mean_add (B n : ℕ) (f g : Period → ℝ) :
    mean B n (fun x => f x + g x) = mean B n f + mean B n g := by
  unfold mean
  rw [sum_add_distrib, add_div]

theorem mean_sub (B n : ℕ) (f g : Period → ℝ) :
    mean B n (fun x => f x - g x) = mean B n f - mean B n g := by
  unfold mean
  rw [sum_sub_distrib, sub_div]

theorem mean_mul (B n : ℕ) (c : ℝ) (f : Period → ℝ) :
    mean B n (fun x => c * f x) = c * mean B n f := by
  unfold mean
  rw [← mul_sum, mul_div_assoc]

theorem mean_mono (B n : ℕ) {f g : Period → ℝ} (h : ∀ x, f x ≤ g x) :
    mean B n f ≤ mean B n g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

private theorem shifted_subset (B n : ℕ) (d : Period) :
    (window B n).image (fun g => g+d) ⊆ window (B + (d.1.natAbs + d.2.natAbs)) n := by
  intro k hk
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hk
  simp only [window, mem_product, mem_Icc, Prod.fst_add, Prod.snd_add] at hg ⊢
  omega

private theorem omit_bound {W V : Finset Period} (h : W ⊆ V) {M : ℝ} {f : Period → ℝ}
    (hf : ∀ g, |f g| ≤ M) :
    |(∑ g ∈ V, f g) - ∑ g ∈ W, f g| ≤ ((V.card : ℝ) - W.card) * M := by
  rw [← sum_sdiff_eq_sub h, ← Nat.cast_sub (card_le_card h), ← card_sdiff_of_subset h]
  calc
    _ ≤ ∑ g ∈ V \ W, |f g| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ V \ W, M := sum_le_sum fun g _ => hf g
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Errors from any fixed translation vanish after division by window area. -/
theorem mean_shift (B : ℕ) (d : Period) {f : Period → ℝ} (hf : ∃ M, ∀ g, |f g| ≤ M) :
    Tendsto (fun n => mean B n (fun g => f (g+d)) - mean B n f) atTop (𝓝 0) := by
  obtain ⟨M, hf⟩ := hf
  let K := d.1.natAbs + d.2.natAbs
  let t := fun n : ℕ => ((n:ℝ)+2*B+1)
  have hlim : Tendsto (fun n => ((1 + 2*(K:ℝ) / t n)^2 - 1) * (2*M)) atTop (𝓝 0) := by
    have ht : Tendsto t atTop atTop := tendsto_atTop_mono (fun n => by
      dsimp [t]
      linarith [Nat.cast_nonneg (α := ℝ) B]) tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using (((tendsto_const_nhds (x := (1:ℝ))).add
      (ht.inv_tendsto_atTop.const_mul (2*(K:ℝ)))).pow 2 |>.sub_const 1).mul_const (2*M)
  apply squeeze_zero_norm' _ hlim
  filter_upwards with n
  let W := window B n
  let V := window (B+K) n
  let W' := W.image (fun g => g+d)
  have hinj : Function.Injective (fun g : Period => g+d) := fun _ _ h => add_right_cancel h
  have hc : W'.card = W.card := card_image_of_injective _ hinj
  have h₁ : W ⊆ V := by
    intro g hg
    simp only [W, V, window, mem_product, mem_Icc] at hg ⊢
    omega
  have h₂ : W' ⊆ V := shifted_subset B n d
  have h₃ := omit_bound h₁ hf
  have h₄ := omit_bound h₂ hf
  rw [hc] at h₄
  have hsum : ∑ g ∈ W, f (g+d) = ∑ g ∈ W', f g := (sum_image hinj.injOn).symm
  have hb : |(∑ g ∈ W', f g) - ∑ g ∈ W, f g| ≤ ((V.card:ℝ)-W.card) * (2*M) := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h₃).1, (abs_le.mp h₃).2,
      (abs_le.mp h₄).1, (abs_le.mp h₄).2]
  have hpos : 0 < (W.card : ℝ) := by dsimp [W]; rw [card_window_real]; positivity
  rw [Real.norm_eq_abs, mean, mean, ← sub_div, abs_div, abs_of_pos hpos, hsum]
  apply (div_le_iff₀ hpos).mpr
  apply hb.trans
  dsimp [V, W, t]
  rw [card_window_real, card_window_real]
  push_cast
  apply le_of_eq
  field_simp
  ring

/-- Simultaneous translation of the entries of a finite family. -/
theorem mean_shift_sum {ι : Type*} [Fintype ι] (B : ℕ) (d : ι → Period)
    (f : ι → Period → ℝ) (hf : ∀ i, ∃ M, ∀ g, |f i g| ≤ M) :
    Tendsto (fun n => (∑ i, mean B n (fun g => f i (g+d i))) - ∑ i, mean B n (f i))
      atTop (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.univ : Finset ι)
    (fun i _ => mean_shift B (d i) (hf i))
  simpa only [sum_sub_distrib, sum_const_zero] using h

/-- Opposite face orientations cancel after averaging, even if the two
incident faces use different representatives modulo the periods. -/
theorem mean_cancellation {ι : Type*} [Fintype ι] (B : ℕ) (pair : ι ≃ ι)
    (offset : ι → Period) (f : ι → Period → ℝ)
    (hf : ∀ i, ∃ M, ∀ g, |f i g| ≤ M)
    (hpair : ∀ i g, f i g = -f (pair i) (g+offset i)) :
    Tendsto (fun n => ∑ i, mean B n (f i)) atTop (𝓝 0) := by
  have h := mean_shift_sum B offset (fun i => f (pair i)) (fun i => hf (pair i))
  have he (n : ℕ) :
      (∑ i, mean B n (fun g => f (pair i) (g+offset i))) -
      (∑ i, mean B n (f (pair i))) = -2 * (∑ i, mean B n (f i)) := by
    rw [pair.sum_comp (fun i => mean B n (f i))]
    have e (i : ι) : mean B n (fun g => f (pair i) (g+offset i)) = -mean B n (f i) := by
      unfold mean
      simp_rw [show ∀ g, f (pair i) (g+offset i) = -f i g from
        fun g => (neg_eq_iff_eq_neg.mpr (hpair i g)).symm, sum_neg_distrib, neg_div]
    simp_rw [e, sum_neg_distrib]
    ring
  simp_rw [he] at h
  simpa using h.const_mul (-(1/2):ℝ)

/-- Account for all occurrences of a given vertex in the periodic list of
corners. Additional vertices that are fillers have zero weight. -/
theorem total_vertex_charge {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (vertex : ι → Option V) (angle : ι → ℝ) (hangle : ∀ i,
      (∑ j, if vertex j = some i then angle j else 0) = 2 * Real.pi)
    (weight : V → ℝ) :
    (∑ j, angle j * ((vertex j).elim 0 weight)) = 2 * Real.pi * ∑ i, weight i := by
  classical
  have h (j : ι) : angle j * ((vertex j).elim 0 weight) =
      ∑ i : V, (if vertex j = some i then angle j else 0) * weight i := by
    cases hV : vertex j with
    | none => simp
    | some i => simp
  simp_rw [h]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul, hangle]

/-- The angle fractions distribute the charge of each disc over its
incident faces. The result holds for arbitrary bounded site counts. -/
theorem mean_vertex_charge {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (B : ℕ) (vertex : ι → Option V) (angle : ι → ℝ)
    (hangle : ∀ i, (∑ j, if vertex j = some i then angle j else 0) = 2 * Real.pi)
    (offset : ι → Period) (weight : V → Period → ℝ)
    (hweight : ∀ i, ∃ M, ∀ g, |weight i g| ≤ M) :
    Tendsto (fun n => (∑ j, mean B n (fun g => angle j / (2 * Real.pi) *
      ((vertex j).elim 0 (fun i => weight i (g + offset j))))) -
      ∑ i, mean B n (weight i)) atTop (𝓝 0) := by
  let f := fun j g => angle j / (2 * Real.pi) * ((vertex j).elim 0 (fun i => weight i g))
  have hb (j : ι) : ∃ M, ∀ g, |f j g| ≤ M := by
    cases hv : vertex j with
    | none => exact ⟨0, by simp [f, hv]⟩
    | some i =>
      obtain ⟨M, hM⟩ := hweight i
      refine ⟨|angle j / (2*Real.pi)| * M, ?_⟩
      intro g
      simp only [f, hv, Option.elim_some, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM g) (abs_nonneg _)
  have h := mean_shift_sum B offset f hb
  have he (n : ℕ) : (∑ j, mean B n (f j)) = ∑ i, mean B n (weight i) := by
    rw [← mean_sum, ← mean_sum]
    apply congrArg (mean B n)
    funext g
    dsimp [f]
    simp_rw [div_mul_eq_mul_div]
    rw [← sum_div, total_vertex_charge vertex angle hangle,
      mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi ≠ 0)]
  simp_rw [he] at h
  exact h

open MeasureTheory
open scoped ENNReal Pointwise

/-- Representatives of a periodic family of pieces. Only disjointness
is required for the upper estimate on their combined area. -/
structure Pieces (A : Arrangement) (F : Type*) where
  region : F → Set ℂ
  measurable : ∀ i, MeasurableSet (region i)
  disjoint : ∀ (i j : F) (g k : Period), i ≠ j ∨ g ≠ k →
    AEDisjoint volume ((fun x => A.periodTranslation g + x) '' region i)
      ((fun x => A.periodTranslation k + x) '' region j)

set_option linter.style.haveILetI false in
theorem Pieces.area_sum {A : Arrangement} {F : Type*} [Fintype F] (P : Pieces A F)
    (area : F → ℝ) (harea : ∀ i, 0 ≤ area i)
    (hvol : ∀ i, ENNReal.ofReal (area i) ≤ volume (P.region i)) :
    ∑ i, area i ≤ A.cellArea := by
  letI := A.translationAction
  letI : MeasurableConstVAdd Period ℂ := ⟨fun g => by
    change Measurable (fun x : ℂ => A.periodTranslation g+x)
    fun_prop⟩
  letI : VAddInvariantMeasure Period ℂ volume := ⟨fun g _ hs => by
    change volume ((fun x : ℂ => A.periodTranslation g+x) ⁻¹' _) = _
    exact (measurePreserving_add_left volume (A.periodTranslation g)).measure_preimage
      hs.nullMeasurableSet⟩
  let U := ⋃ i, P.region i
  have hdis : Pairwise (Function.onFun (AEDisjoint volume) P.region) := by
    intro i j hij
    simpa using P.disjoint i j 0 0 (Or.inl hij)
  have hvolU : volume U = ∑ i, volume (P.region i) := by
    rw [measure_iUnion₀ hdis (fun i => (P.measurable i).nullMeasurableSet), tsum_fintype]
  let V := fun g : Period => (g +ᵥ U) ∩ A.periodCell
  have hV (g : Period) : g +ᵥ U = ⋃ i, (fun x => A.periodTranslation g + x) '' P.region i := by
    change (fun x => A.periodTranslation g+x) '' (⋃ i, P.region i) = _
    rw [Set.image_iUnion]
  have hmeasV (g : Period) : MeasurableSet (V g) := by
    change MeasurableSet ((g +ᵥ U) ∩ A.periodCell)
    rw [hV]
    exact (MeasurableSet.iUnion (fun i =>
      (MeasurableEquiv.addLeft (A.periodTranslation g)).measurableSet_image.mpr
        (P.measurable i))).inter A.periodCell_measurable
  have hdisV : Pairwise (Function.onFun (AEDisjoint volume) V) := by
    intro g k hgk
    change AEDisjoint volume ((g +ᵥ U) ∩ A.periodCell) ((k +ᵥ U) ∩ A.periodCell)
    apply AEDisjoint.mono _ Set.inter_subset_left Set.inter_subset_left
    rw [hV,hV]
    simp only [AEDisjoint.iUnion_left_iff,AEDisjoint.iUnion_right_iff]
    exact fun i j => P.disjoint j i g k (Or.inr hgk)
  have htsum := A.periodCell_fundamental.measure_eq_tsum U
  change volume U = ∑' g : Period, volume (V g) at htsum
  rw [← measure_iUnion₀ hdisV (fun g => (hmeasV g).nullMeasurableSet), hvolU] at htsum
  apply (ENNReal.ofReal_le_ofReal_iff A.cellArea_pos.le).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => harea i), ← A.periodCell_volume]
  apply (sum_le_sum fun i _ => hvol i).trans
  rw [htsum]
  exact measure_mono (Set.iUnion_subset fun g => Set.inter_subset_right)

/-- An incidence table describes the three corners and the three oriented
edges of each representative. A filler has no original vertex index.
Transfers and corrections may depend on the translate. Each edge
payment is in physical area units, already divided by two. -/
structure Incidences (A : Arrangement) (F : Type*) [Fintype F] where
  pieces : Pieces A F
  area : F → ℝ
  area_nonneg : ∀ f, 0 ≤ area f
  area_le : ∀ f, ENNReal.ofReal (area f) ≤ volume (pieces.region f)
  vertex : F × Fin 3 → Option (Fin A.orbitCount)
  shift : F × Fin 3 → Period
  angle : F × Fin 3 → ℝ
  turn : ∀ i, (∑ j, if vertex j = some i then angle j else 0) = 2 * Real.pi
  pairing : F × Fin 3 ≃ F × Fin 3
  edgeShift : F × Fin 3 → Period
  transfer : F × Fin 3 → Period → ℝ
  transfer_bound : ∀ j, ∃ M, ∀ g, |transfer j g| ≤ M
  cancel : ∀ j g, transfer j g = -transfer (pairing j) (g + edgeShift j)
  edgeCost : F × Fin 3 → ℝ
  loss : F → Period → ℝ

namespace Incidences

variable {A : Arrangement} {F : Type*} [Fintype F]

/-- The corner charge places a fraction of the original vertex budget
in each face. Filler corners cost zero. -/
def corner (I : Incidences A F) (w : Fin A.orbitCount → Period → ℝ)
    (j : F × Fin 3) (g : Period) : ℝ :=
  I.angle j / (2 * Real.pi) * ((I.vertex j).elim 0 (fun i => w i (g + I.shift j)))

def payment (I : Incidences A F) (w : Fin A.orbitCount → Period → ℝ)
    (f : F) (g : Period) : ℝ :=
  (∑ i, I.corner w (f,i) g) + (∑ i, I.transfer (f,i) g) +
    (∑ i, I.edgeCost (f,i)) - I.loss f g

/-- Sum the local charges on one fixed translate. -/
theorem total (I : Incidences A F) (w : Fin A.orbitCount → Period → ℝ)
    (g : Period) (hlocal : ∀ f, I.payment w f g ≤ I.area f) :
    (∑ j, I.corner w j g) + (∑ j, I.transfer j g) + (∑ j, I.edgeCost j) -
      (∑ f, I.loss f g) ≤ A.cellArea := by
  have h := (sum_le_sum (s := univ) fun f _ => hlocal f).trans
    (I.pieces.area_sum I.area I.area_nonneg I.area_le)
  simp only [payment, sum_sub_distrib, sum_add_distrib] at h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact h

/-- The aggregate inequality, with only the vertex counts and loss
terms still depending on the size of the period window. -/
theorem aggregate (I : Incidences A F) (w : Fin A.orbitCount → Period → ℝ)
    (hw : ∀ i, ∃ M, ∀ g, |w i g| ≤ M)
    (hlocal : ∀ f g, I.payment w f g ≤ I.area f)
    (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∑ i, mean B n (w i)) + (∑ j, I.edgeCost j) -
      (∑ f, mean B n (I.loss f)) ≤ A.cellArea + ε := by
  have h₁ := mean_vertex_charge B I.vertex I.angle I.turn I.shift w hw
  have h₂ := mean_cancellation B I.pairing I.edgeShift I.transfer I.transfer_bound I.cancel
  have he := h₁.add h₂
  rw [zero_add] at he
  filter_upwards [he.eventually (lt_mem_nhds (neg_lt_zero.mpr hε))] with n hn
  have h := mean_mono B n (fun g => I.total w g (fun f => hlocal f g))
  rw [mean_const, mean_sub, mean_add, mean_add, mean_const, mean_sum, mean_sum, mean_sum] at h
  change -ε < ((∑ j, mean B n (I.corner w j)) - ∑ i, mean B n (w i)) +
    (∑ j, mean B n (I.transfer j)) at hn
  linarith only [h, hn]

end Incidences

open scoped Classical

/-- A finite list of allocations of the local deductions to nearby sites.
The slots are indexed by their source face, not by their destination
vertex. The last inequality only compares the assigned sites of one
disc with the charges and deductions accounted for at that disc. -/
structure Allocation (A : Arrangement) (F : Type*) [Fintype F]
    (I : Incidences A F) (S : Type*) [Fintype S] where
  face : S → F
  index : S → Fin A.orbitCount
  offset : S → Period
  cost : S → Period → ℝ
  cost_bound : ∀ j, ∃ M, ∀ g, |cost j g| ≤ M
  pays : ∀ f g, I.loss f g ≤ ∑ j, if face j = f then cost j g else 0

/-- The part of the charge credited to one destination vertex. -/
def Allocation.credit {A : Arrangement} {F S : Type*} [Fintype F] [Fintype S]
    {I : Incidences A F} (L : Allocation A F I S) (i : Fin A.orbitCount) (g : Period) : ℝ :=
  ∑ j, if L.index j = i then L.cost j (g - L.offset j) else 0

theorem Allocation.loss_bound {A : Arrangement} {F S : Type*} [Fintype F] [Fintype S]
    {I : Incidences A F} (L : Allocation A F I S)
    (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∑ f, mean B n (I.loss f)) ≤
        (∑ i, mean B n (L.credit i)) + ε := by
  have h := mean_shift_sum B (fun j => -L.offset j) L.cost L.cost_bound
  filter_upwards [h.eventually (lt_mem_nhds (neg_lt_zero.mpr hε))] with n hn
  have h₁ : (∑ f, mean B n (I.loss f)) ≤ ∑ j, mean B n (L.cost j) := by
    rw [← mean_sum, ← mean_sum]
    apply mean_mono
    intro g
    apply (sum_le_sum fun f _ => L.pays f g).trans
    rw [sum_comm]
    simp
  have h₂ : (∑ i, mean B n (L.credit i)) =
      ∑ j, mean B n (fun g => L.cost j (g + -L.offset j)) := by
    rw [← mean_sum, ← mean_sum]
    apply congrArg (mean B n)
    funext g
    unfold credit
    rw [sum_comm]
    simp [sub_eq_add_neg]
  rw [h₂]
  linarith only [h₁, hn]

/-- The contribution of each orbit of large centres, in physical area. -/
def largeCost (R v c : ℝ) : ℝ := (1 + 2*c*v/R) * (Real.pi * R^2)

/-- The excess count for a nonlarge orbit, with large orbits omitted. -/
def excessSites (A : Arrangement) (R k : ℝ) (i : Fin A.orbitCount) (g : Period) : ℝ :=
  if A.radius i = R then 0 else (A.assignedSites i g).card - k

/-- The exact sum over translates used in the site-budget argument. -/
theorem excess_mean (A : Arrangement) (R k : ℝ) (B n : ℕ) :
    (∑ i, mean B n (excessSites A R k i)) =
    (∑ i ∈ univ \ A.largeOrbits R, ∑ g ∈ window B n,
      ((A.assignedSites i g).card - k)) / ((n:ℝ)+2*B+1)^2 := by
  unfold mean
  rw [← sum_div, card_window_real]
  congr 1
  rw [show univ \ A.largeOrbits R = univ.filter (fun i => A.radius i ≠ R) by
    ext i; simp [Arrangement.largeOrbits]]
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : A.radius i = R <;> simp [excessSites, h]

/-- The site budget on a single translate. Each assignment is bounded by
the vertex budget minus the nearby loss allocations. -/
theorem local_budget (A : Arrangement) (R v c μ k : ℝ)
    (w cost : Fin A.orbitCount → Period → ℝ)
    (h : ∀ i g, if A.radius i = R then largeCost R v c ≤ w i g - cost i g
                else ((A.assignedSites i g).card - k) / μ ≤ w i g - cost i g)
    (g : Period) :
    (∑ i, excessSites A R k i g) / μ + (A.largeOrbits R).card * largeCost R v c ≤
      (∑ i, w i g) - ∑ i, cost i g := by
  rw [sum_div, ← sum_sub_distrib]
  have hsum : (A.largeOrbits R).card * largeCost R v c =
      ∑ i, if A.radius i = R then largeCost R v c else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [hsum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases he : A.radius i = R
  · simpa [excessSites, he] using h i g
  · simpa [excessSites, he] using h i g

/-- Combining the local site budget with the weighted face aggregate
gives the upper estimate on the mean excess. -/
theorem weighted_bound {A : Arrangement} {F S : Type*} [Fintype F] [Fintype S]
    (I : Incidences A F) (L : Allocation A F I S)
    (R v c μ k : ℝ)
    (w : Fin A.orbitCount → Period → ℝ) (hw : ∀ i, ∃ M, ∀ g, |w i g| ≤ M)
    (hlocal : ∀ f g, I.payment w f g ≤ I.area f)
    (hsite : ∀ i g, if A.radius i = R then largeCost R v c ≤ w i g - L.credit i g
                else ((A.assignedSites i g).card - k) / μ ≤ w i g - L.credit i g)
    (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∑ i, mean B n (excessSites A R k i)) / μ +
      (A.largeOrbits R).card * largeCost R v c + (∑ j, I.edgeCost j) ≤ A.cellArea + ε := by
  have hhalf : 0 < ε/2 := by positivity
  filter_upwards [I.aggregate w hw hlocal B hhalf, L.loss_bound B hhalf] with n h₁ h₂
  have h := mean_mono B n (local_budget A R v c μ k w L.credit hsite)
  rw [mean_add, mean_const, mean_sub, mean_sum, mean_sum] at h
  have hratio : mean B n (fun g => (∑ i, excessSites A R k i g) / μ) =
      (∑ i, mean B n (excessSites A R k i)) / μ := by
    rw [← mean_sum]
    unfold mean
    rw [← sum_div, div_right_comm]
  rw [hratio] at h
  linarith only [h, h₁, h₂]

/-- Exact upper bound chosen for the assigned nonlarge excess. -/
def excessAllowance (A : Arrangement) (R v c μ E α : ℝ) : ℝ :=
  μ * (1 - (1+2*c*v/R)*(Real.pi * R^2 * A.largeDensity R) - α*E)

theorem excessAllowance_eq (A : Arrangement) (R v c μ E α : ℝ) (hμ : 0 < μ) :
    excessAllowance A R v c μ E α / μ + (1 + 2*c*v/R) *
      (Real.pi * R^2 * A.largeDensity R) + α*E = 1 := by
  rw [excessAllowance, mul_div_cancel_left₀ _ hμ.ne']
  ring

/-- A direct upper bound on the excess of the assigned sites in the
large-window sense used in FinalGeometry. -/
theorem weighted_excess {A : Arrangement} {F S : Type*} [Fintype F] [Fintype S]
    (I : Incidences A F) (L : Allocation A F I S)
    (R v c μ E α k : ℝ) (hμ : 0 < μ)
    (w : Fin A.orbitCount → Period → ℝ) (hw : ∀ i, ∃ M, ∀ g, |w i g| ≤ M)
    (hlocal : ∀ f g, I.payment w f g ≤ I.area f)
    (hsite : ∀ i g, if A.radius i = R then largeCost R v c ≤ w i g - L.credit i g
                else ((A.assignedSites i g).card - k) / μ ≤ w i g - L.credit i g)
    (hedge : α*E*A.cellArea ≤ ∑ j, I.edgeCost j) :
    A.excessBound R (excessAllowance A R v c μ E α) k := by
  intro ε hε B
  have harea := A.cellArea_pos
  have hf : 0 < ε * A.cellArea / μ := by positivity
  filter_upwards [weighted_bound I L R v c μ k w hw hlocal hsite B hf] with n hn
  have h₁ : (A.largeOrbits R).card * largeCost R v c =
      ((1+2*c*v/R) * (Real.pi * R^2 * A.largeDensity R)) * A.cellArea := by
    unfold largeCost Arrangement.largeDensity
    field_simp
  have h₂ := excessAllowance_eq A R v c μ E α hμ
  have h₃ : (∑ i, mean B n (excessSites A R k i)) / μ ≤
      (excessAllowance A R v c μ E α / μ) * A.cellArea + ε * A.cellArea / μ := by
    linarith only [h₁, hn, hedge, congrArg (fun t => t*A.cellArea) h₂]
  have h₄ : (∑ i, mean B n (excessSites A R k i)) ≤
      (excessAllowance A R v c μ E α + ε) * A.cellArea := by
    rw [← div_le_div_iff_of_pos_right hμ]
    calc
      _ ≤ _ := h₃
      _ = _ := by ring
  rw [excess_mean] at h₄
  exact (div_le_iff₀ (by positivity)).mp h₄

open Real

/-- The tangent at the sixty-degree sector, expressed in terms
of a squared radius p and full angular span θ. -/
def tangent (p θ : ℝ) : ℝ := p * (1 / √3 + 2/3 * (θ - π/3))

/-- The extremal slope for a side at squared distance u. -/
def slopeAt (p u : ℝ) : ℝ := √(4*p/(3*u) - 1)
def overpayment (p u : ℝ) : ℝ := 4*p/3 * arctan (slopeAt p u) - u * slopeAt p u

private theorem slope_sq {p u : ℝ} (hu : 0 < u) (hp : u ≤ p) :
    slopeAt p u ^ 2 = 4*p/(3*u) - 1 := by
  unfold slopeAt
  apply Real.sq_sqrt
  rw [sub_nonneg, le_div_iff₀ (by positivity)]
  linarith

private theorem slope_pos {p u : ℝ} (hu : 0 < u) (hp : u ≤ p) : 0 < slopeAt p u := by
  unfold slopeAt
  apply Real.sqrt_pos.mpr
  rw [sub_pos, lt_div_iff₀ (by positivity)]
  linarith

private theorem slope_deriv {p u : ℝ} (hu : 0 < u) (hp : u ≤ p) :
    HasDerivAt (slopeAt p) (-2*p/(3*u^2*slopeAt p u)) u := by
  have hs := slope_pos hu hp
  have h := (((hasDerivAt_const u (4*p)).fun_div ((hasDerivAt_id' u).const_mul 3)
    (by positivity)).sub_const 1).sqrt (by
      rw [sub_ne_zero, ne_eq, div_eq_iff (by positivity)]
      intro hn
      linarith)
  convert h using 1 <;> try rfl
  change _ = _ / (2 * slopeAt p u)
  field_simp
  ring

private theorem overpayment_deriv {p u : ℝ} (hu : 0 < u) (hp : u ≤ p) :
    HasDerivAt (overpayment p) (-slopeAt p u) u := by
  have hd := slope_deriv hu hp
  have hs := slope_pos hu hp
  have h := (((Real.hasDerivAt_arctan _).comp u hd).const_mul (4*p/3)).sub
    ((hasDerivAt_id' u).mul hd)
  convert h using 1 <;> try rfl
  have hq : 1 + slopeAt p u ^ 2 = 4*p / (3*u) := by rw [slope_sq hu hp]; ring
  rw [hq]
  have hp₀ := hu.trans_le hp
  field_simp
  ring

/-- A bound on the extremal slope by a linear function of the deficit. -/
private theorem slope_bound {p u l : ℝ} (hl : 0 < l) (hu : l ≤ u) (hp : u ≤ p) :
    slopeAt p u ≤ (1 + 2*(p-u)/l)/√3 := by
  have hu₀ := hl.trans_le hu
  have ht : 0 ≤ (p-u)/l := div_nonneg (sub_nonneg.mpr hp) hl.le
  have hs : 0 ≤ 1 + 2*(p-u)/l := by rw [mul_div_assoc]; linarith
  have he : 3 * slopeAt p u ^ 2 = 1 + 4*(p-u)/u := by
    rw [slope_sq hu₀ hp]
    field_simp
    ring
  rw [le_div_iff₀ (by positivity)]
  have h : (slopeAt p u * √3)^2 ≤ (1 + 2*(p-u)/l)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    rw [mul_div_assoc 4] at he
    rw [mul_div_assoc 2]
    nlinarith only [he, div_le_div_of_nonneg_left (sub_nonneg.mpr hp) hl hu, sq_nonneg ((p-u)/l)]
  nlinarith

/-- The maximum possible short-side overpayment, with the integral
estimate implemented using a monotone antiderivative. -/
theorem overpayment_bound {p u l : ℝ} (hl : 0 < l) (hu : l ≤ u) (hp : u ≤ p) :
    overpayment p u - overpayment p p ≤ (1 + (p-u)/l)/√3 * (p-u) := by
  let f := fun x => overpayment p x - (1 + (p-x)/l)/√3 * (p-x)
  let f' := fun x => -slopeAt p x + (1+2*(p-x)/l)/√3
  have hd (x : ℝ) (hx : x ∈ Set.Icc u p) : HasDerivAt f (f' x) x := by
    have h := overpayment_deriv (hl.trans_le (hu.trans hx.1)) hx.2
    have h' := (hasDerivAt_id' x).const_sub p
    convert h.sub ((((h'.div_const l).const_add 1).div_const (√3)).mul h') using 1
    dsimp [f']
    ring
  have hmono : MonotoneOn f (Set.Icc u p) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hd x hx').deriv]
      dsimp [f']
      linarith only [slope_bound hl (hu.trans hx'.1) hx'.2]
  have h := hmono ⟨le_rfl, hp⟩ ⟨hp, le_rfl⟩ hp
  dsimp [f] at h
  linarith

private theorem slope_monotone {p u : ℝ} (hu : 0 < u) (hp : u ≤ p) :
    let f := fun t => (2*p/3)*arctan t - u*t/2
    MonotoneOn f (Set.Icc 0 (slopeAt p u)) ∧ AntitoneOn f (Set.Ici (slopeAt p u)) := by
  let f := fun t => (2*p/3)*arctan t - u*t/2
  let z := slopeAt p u
  have hd (t : ℝ) : HasDerivAt f ((2*p/3)*(1/(1+t^2)) - u/2) t := by
    convert ((Real.hasDerivAt_arctan t).const_mul (2*p/3)).sub
      (((hasDerivAt_id' t).const_mul u).div_const 2) using 1
    ring
  have h₁ : 0 < z := slope_pos hu hp
  have h₂ : u * (1 + z^2) = 4*p/3 := by
    dsimp [z]
    rw [slope_sq hu hp]
    field_simp
    ring
  have hm : MonotoneOn f (Set.Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨hlo, hhi⟩ := interior_subset ht
      rw [(hd t).deriv, sub_nonneg, ← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
      linarith only [h₂, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo hhi 2) hu.le]
  have ha : AntitoneOn f (Set.Ici z) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      have hhi : z ≤ t := interior_subset ht
      rw [(hd t).deriv, sub_nonpos, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
      linarith only [h₂, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le hhi 2) hu.le]
  exact ⟨hm, ha⟩

private theorem max_slope_payment {p u : ℝ} (hu : 0 < u) (hp : u ≤ p) (x : ℝ) (hx : 0 ≤ x) :
    (2*p/3) * arctan x - u*x/2 ≤ overpayment p u / 2 := by
  let f := fun t => (2*p/3)*arctan t - u*t/2
  let z := slopeAt p u
  have h₁ : 0 < z := slope_pos hu hp
  obtain ⟨hm, ha⟩ := slope_monotone hu hp
  have h₃ : f x ≤ f z := by
    rcases le_total x z with h | h
    · exact hm ⟨hx,h⟩ ⟨h₁.le,le_rfl⟩ h
    · exact ha (show z ∈ Set.Ici z from le_refl z) h h
  dsimp [f, z] at h₃
  unfold overpayment
  linarith

/-- For a side with a nonnegative left slope the difference is at most
the one-sided extremum. -/
private theorem positive_slope_payment {p u a b : ℝ} (hu : 0 < u) (hp : u ≤ p)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (2*p/3) * (arctan b - arctan a) - u*(b-a)/2 ≤ overpayment p u / 2 := by
  let z := slopeAt p u
  have h₁ : 0 < z := slope_pos hu hp
  obtain ⟨hm, hn⟩ := slope_monotone hu hp
  have hzero : 0 ≤ overpayment p u / 2 := by
    simpa using max_slope_payment hu hp 0 le_rfl
  by_cases h : a ≤ z
  · have hf : 0 ≤ (2*p/3) * arctan a - u*a/2 := by
        simpa using hm ⟨le_rfl,h₁.le⟩ ⟨ha,h⟩ ha
    linarith only [hf, max_slope_payment hu hp b (ha.trans hab)]
  · have hf := hn (le_of_not_ge h) ((le_of_not_ge h).trans hab) hab
    linarith only [hf, hzero]

private theorem payment_bound {p u a b : ℝ} (hu : 0 < u) (hp : u ≤ p) (hab : a ≤ b) :
    (2*p/3) * (arctan b - arctan a) - u*(b-a)/2 ≤ overpayment p u := by
  have hzero : 0 ≤ overpayment p u / 2 := by simpa using max_slope_payment hu hp 0 le_rfl
  by_cases ha : 0 ≤ a
  · linarith only [hzero, positive_slope_payment hu hp ha hab]
  by_cases hb : b ≤ 0
  · have h := positive_slope_payment hu hp (neg_nonneg.mpr hb) (neg_le_neg hab)
    rw [arctan_neg, arctan_neg] at h
    linarith only [h, hzero]
  · have h := max_slope_payment hu hp (-a) (neg_nonneg.mpr (le_of_not_ge ha))
    rw [arctan_neg] at h
    linarith only [h, max_slope_payment hu hp b (le_of_not_ge hb)]

private theorem payment_at_tangent {p : ℝ} (hp : 0 < p) :
    overpayment p p = 2*p*π/9 - p/√3 := by
  have h : slopeAt p p = (√3)⁻¹ := by
    rw [slopeAt, show 4*p/(3*p) - 1 = (3:ℝ)⁻¹ by field_simp; ring, Real.sqrt_inv]
  rw [overpayment, h, Real.arctan_inv_sqrt_three]
  ring

/-- Each side pays the tangent charge up to the prescribed shortfall.
The lower limit l is the squared minimum half-distance. -/
theorem sector_tangent {p l w : ℝ} (s : SectorSide) (hl : 0 < l) (hp : l ≤ p)
    (h : l ≤ s.normal^2) (hs : s.left ≤ s.right) (hw : p/l/√3 ≤ w) :
    tangent p s.angle ≤ s.area + w * max 0 (p - s.normal^2) := by
  let u := min p (s.normal^2)
  have hu : l ≤ u := le_min hp h
  have hu₀ := hl.trans_le hu
  have h₁ := payment_bound hu₀ (min_le_left _ _) hs
  have h₂ := overpayment_bound hl hu (min_le_left _ _)
  have hw' : (1 + (p-u)/l)/√3 ≤ w := by
    apply le_trans _ hw
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg 3)
    rw [← le_sub_iff_add_le', ← div_self hl.ne', ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hl.le
  have h₃ := mul_le_mul_of_nonneg_right hw' (sub_nonneg.mpr (show u ≤ p from min_le_left _ _))
  have h₄ := mul_le_mul_of_nonneg_right (show u ≤ s.normal^2 from min_le_right _ _)
    (sub_nonneg.mpr hs)
  have h₅ : p - u = max 0 (p - s.normal^2) := by
    unfold u
    rcases le_total p (s.normal^2) with he | he
    · rw [min_eq_left he, max_eq_left (sub_nonpos.mpr he), sub_self]
    · rw [min_eq_right he, max_eq_right (sub_nonneg.mpr he)]
  rw [payment_at_tangent (hl.trans_le hp)] at h₂
  unfold tangent SectorSide.area SectorSide.angle
  linarith only [h₁, h₂, h₃, h₄, congrArg (fun x => w*x) h₅,
    show p * (1/√3) = p/√3 by ring]

/-- A geometric description of the large-centre Voronoi fan. Each side
contributes one physical triangle to its centre's cell. Degenerate sides
may be omitted if the remaining sectors still cover the unit ball a.e. -/
structure VoronoiFan (A : Arrangement) (R : ℝ) (i : Fin A.orbitCount) where
  sides : Finset (DiscAddress A)
  side : DiscAddress A → SectorSide
  neighbour : ∀ e ∈ sides, (A.centre i) ≠ e.position
  normal : ∀ e ∈ sides, R ≤ (side e).normal
  ordered : ∀ e ∈ sides, (side e).left ≤ (side e).right
  inside : ∀ e ∈ sides, physicalSideTriangle (A.centre i) e.position
    (side e).normal (side e).left (side e).right ⊆
      A.powerCell (A.largeOrbits R) A.radius ⟨i,0,0⟩
  disjoint : (sides : Set (DiscAddress A)).Pairwise (Function.onFun (AEDisjoint volume)
    (fun e => physicalSideTriangle (A.centre i) e.position
      (side e).normal (side e).left (side e).right))
  cover : i ∈ A.largeOrbits R → Metric.ball (A.centre i) 1 ≤ᵐ[volume]
    ⋃ e ∈ sides, physicalUnitSector (A.centre i) e.position (side e).left (side e).right

namespace VoronoiFan
open Achievability
variable {A : Arrangement} {R : ℝ} {i : Fin A.orbitCount}

def deficit (D w : ℝ) (V : VoronoiFan A R i) : ℝ :=
  ∑ e ∈ V.sides, w * max 0 (D^2-(V.side e).normal^2)

theorem angle_sum (V : VoronoiFan A R i) (hi : i ∈ A.largeOrbits R) : 2*Real.pi ≤ ∑ e ∈ V.sides, (V.side e).angle := by
  let S := fun e => physicalUnitSector (A.centre i) e.position (V.side e).left (V.side e).right
  have h : volume (Metric.ball (A.centre i) 1) ≤ ∑ e ∈ V.sides, volume (S e) :=
    (measure_mono_ae (V.cover hi)).trans (measure_biUnion_finset_le _ _)
  rw [metric_ball_area _ zero_le_one, one_pow, mul_one] at h
  have hn : ∀ e ∈ V.sides, 0 ≤ (V.side e).angle/2 :=
    fun e he => div_nonneg (sub_nonneg.mpr (Real.arctan_mono (V.ordered e he))) (by norm_num)
  have he : (∑ e ∈ V.sides, volume (S e)) =
      ENNReal.ofReal (∑ e ∈ V.sides, (V.side e).angle/2) := by
    rw [ENNReal.ofReal_sum_of_nonneg hn]
    exact sum_congr rfl fun e he => physicalUnitSector_volume (V.neighbour e he) (V.ordered e he)
  rw [he] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff (sum_nonneg hn)).mp h
  rw [← sum_div] at h'
  linarith

theorem area_bound (V : VoronoiFan A R i) (hR : 0 < R) :
    ENNReal.ofReal (∑ e ∈ V.sides, (V.side e).area) ≤
      volume (A.powerCell (A.largeOrbits R) A.radius ⟨i,0,0⟩) := by
  let T := fun e => physicalSideTriangle (A.centre i) e.position
    (V.side e).normal (V.side e).left (V.side e).right
  have hT (e : DiscAddress A) (_ : e ∈ V.sides) : NullMeasurableSet (T e) volume :=
    ((sideTriangle_measurable _ _ _).preimage
      (by unfold normalFrame; fun_prop : Measurable (normalFrame (A.centre i) e.position))).nullMeasurableSet
  have hn : ∀ e ∈ V.sides, 0 ≤ (V.side e).area := fun e he =>
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (V.ordered e he))) (by norm_num)
  rw [ENNReal.ofReal_sum_of_nonneg hn]
  calc
    _ = ∑ e ∈ V.sides, volume (T e) := sum_congr rfl fun e he =>
      (physicalSideTriangle_volume (V.neighbour e he) (hR.le.trans (V.normal e he))
        (V.ordered e he)).symm
    _ = volume (⋃ e ∈ V.sides, T e) := (measure_biUnion_finset₀ V.disjoint hT).symm
    _ ≤ _ := measure_mono (Set.iUnion₂_subset V.inside)

theorem tangent_sum (V : VoronoiFan A R i) (hi : i ∈ A.largeOrbits R) {D w : ℝ} (hR : 0 < R)
    (hD : R ≤ D) (hw : D^2/R^2/√3 ≤ w) :
    D^2 * (4*π/3 + V.sides.card * (1/√3 - 2*π/9)) ≤
      (∑ e ∈ V.sides, (V.side e).area) + V.deficit D w := by
  have h := sum_le_sum (s := V.sides) (fun e he =>
    sector_tangent (V.side e) (sq_pos_of_pos hR) (pow_le_pow_left₀ hR.le hD 2)
      (pow_le_pow_left₀ hR.le (V.normal e he) 2) (V.ordered e he) hw)
  rw [sum_add_distrib] at h
  have hangle := V.angle_sum hi
  unfold tangent at h
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  unfold deficit
  rw [← mul_sum]
  linarith only [h, mul_le_mul_of_nonneg_left hangle (sq_nonneg D)]

end VoronoiFan

/-- Aggregation of the large-centre Voronoi estimates. The sum of
short-side deficits counts each short edge in both directions. -/
theorem voronoi_bound (A : Arrangement) {R D w : ℝ} (hR : 0 < R) (hD : R ≤ D)
    (hw : D^2/R^2/√3 ≤ w) (fan : ∀ i, VoronoiFan A R i)
    (hdeg : ∑ i ∈ A.largeOrbits R, (fan i).sides.card ≤ 6 * (A.largeOrbits R).card) :
    2 * √3 * D^2 * (A.largeOrbits R).card ≤ A.cellArea +
      ∑ i ∈ A.largeOrbits R, (fan i).deficit D w := by
  let J := A.largeOrbits R
  have harea : ∑ i ∈ J, ∑ e ∈ (fan i).sides, ((fan i).side e).area ≤ A.cellArea := by
    by_cases hJ : J.Nonempty
    · apply A.powerCell_lower_bounds_sum J hJ A.radius _ _ (fun i _ => (fan i).area_bound hR)
      intro i _
      exact sum_nonneg fun e he => div_nonneg
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((fan i).ordered e he))) (by norm_num)
    · rw [not_nonempty_iff_eq_empty.mp hJ, sum_empty]
      exact A.cellArea_pos.le
  have hsum := sum_le_sum (s := J) (fun i hi => (fan i).tangent_sum hi hR hD hw)
  rw [sum_add_distrib] at hsum
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul] at hsum
  have hdeg' : ∑ i ∈ J, ((fan i).sides.card : ℝ) ≤ 6 * (J.card : ℝ) := by
    exact_mod_cast hdeg
  have hneg : 1/√3 - 2*π/9 ≤ 0 := by
    have hr : 1.732 < √(3:ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [sub_nonpos, div_le_iff₀ (by positivity)]
    nlinarith [pi_gt_three]
  have h₁ := mul_le_mul_of_nonpos_right hdeg' hneg
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg D)
  have h₃ : 6 * (1/√3) = 2 * √3 := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  change 2 * √3 * D^2 * J.card ≤ A.cellArea + ∑ i ∈ J, (fan i).deficit D w
  linarith only [hsum, harea, h₂, congrArg (fun x => D^2*(J.card:ℝ)*x) h₃]

/-- The same edge sum must occur in the weighted and Voronoi bounds.
The Voronoi list counts directed sides, so no further factor of two is
needed in the edge credit. -/
theorem from_local_estimates {A : Arrangement} {F S : Type*} [Fintype F] [Fintype S]
    (I : Incidences A F) (L : Allocation A F I S)
    {R q : ℝ} {b : Band} {r : Row} (hR : 0 < R) (hμ : 0 < (r.rate : ℝ))
    (v N w : ℝ) (hv : 0 ≤ v) (hvq : (r.low : ℝ) ≤ 262144 * v^2)
    (hcap : N ≤ 3.141592 * R^2 + (b.gamma : ℝ)/1000 * R)
    (hlarge : ∀ c, ((discSiteFinset c R).card : ℝ) ≤ N)
    (fan : ∀ i, VoronoiFan A R i)
    (hdeg : ∑ i ∈ A.largeOrbits R, (fan i).sides.card ≤ 6 * (A.largeOrbits R).card)
    (hw : (R + (r.uLower : ℝ)*v)^2/R^2/√3 ≤ w)
    (weight : Fin A.orbitCount → Period → ℝ) (hweight : ∀ i, ∃ M, ∀ g, |weight i g| ≤ M)
    (hlocal : ∀ f g, I.payment weight f g ≤ I.area f)
    (hsite : ∀ i g, if A.radius i = R then largeCost R v r.cLower ≤ weight i g - L.credit i g
                else ((A.assignedSites i g).card - (4:ℝ)) / (r.rate : ℝ) ≤ weight i g - L.credit i g)
    (hedge : (r.credit : ℝ) * (∑ i ∈ A.largeOrbits R, (fan i).deficit (R + r.uLower*v) w) ≤
      ∑ j, I.edgeCost j) :
    Nonempty (FaceInputs A R q b r) := by
  let D := R + (r.uLower : ℝ)*v
  let E := (∑ i ∈ A.largeOrbits R, (fan i).deficit D w) / A.cellArea
  have harea := A.cellArea_pos
  have hD : R ≤ D := by unfold D Row.uLower; exact le_add_of_nonneg_right (by positivity)
  have hw₀ : 0 ≤ w := le_trans (by positivity) hw
  have hE : 0 ≤ E := by
    apply div_nonneg _ harea.le
    apply sum_nonneg
    intro i _
    exact sum_nonneg fun _ _ => mul_nonneg hw₀ (le_max_left _ _)
  have hV := voronoi_bound A hR hD hw fan hdeg
  have hEE : E * A.cellArea = ∑ i ∈ A.largeOrbits R, (fan i).deficit D w :=
    div_mul_cancel₀ _ harea.ne'
  refine ⟨⟨N, excessAllowance A R v r.cLower r.rate E r.credit, E, v,
    hcap, hlarge, ?_, hE, hv, hvq, ?_, (excessAllowance_eq A R v r.cLower _ _ _ hμ).le⟩⟩
  · apply weighted_excess I L R v r.cLower r.rate E r.credit 4 hμ weight hweight hlocal hsite
    rw [mul_assoc, hEE]
    exact hedge
  · change 2 * √3 * D^2 * ((A.largeOrbits R).card / A.cellArea) ≤ 1 + E
    rw [← mul_div_assoc, div_le_iff₀ harea, add_mul, one_mul, hEE]
    exact hV


/-- A periodic triangulation of the large centres has two triangle
orbits per centre orbit. This follows directly from the face angle
sums and the full turns around vertices. -/
theorem triangle_count {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    (v : F × Fin 3 → V) (θ : F × Fin 3 → ℝ)
    (ht : ∀ f, (∑ j, θ (f,j)) = π)
    (hv : ∀ i, (∑ j, if v j = i then θ j else 0) = 2*π) :
    Fintype.card F = 2 * Fintype.card V := by
  have h : (∑ j, θ j) = (Fintype.card F : ℝ)*π := by
    rw [Fintype.sum_prod_type]
    simp [ht]
  have h' : (∑ j, θ j) = (Fintype.card V : ℝ) * (2*π) := by
    have hs : (∑ i, ∑ j, if v j = i then θ j else 0) = ∑ j, θ j := by
      rw [sum_comm]
      simp
    rw [← hs]
    simp [hv]
  have h₁ : (Fintype.card F : ℝ) = 2 * (Fintype.card V : ℝ) := by
    apply mul_right_cancel₀ pi_pos.ne'
    linarith
  exact_mod_cast h₁

/-- The mean degree is at most six when the directed Voronoi sides
inject into the oriented sides of the large-centre triangulation. -/
theorem side_count {A : Arrangement} {R : ℝ} (fan : ∀ i, VoronoiFan A R i)
    {F : Type*} [Fintype F] (v : F × Fin 3 → ↥(A.largeOrbits R)) (θ : F × Fin 3 → ℝ)
    (ht : ∀ f, (∑ j, θ (f,j)) = π)
    (hv : ∀ i, (∑ j, if v j = i then θ j else 0) = 2*π)
    (side : (Σ i : ↥(A.largeOrbits R), ↥(fan i).sides) → F × Fin 3)
    (hinj : Function.Injective side) :
    ∑ i ∈ A.largeOrbits R, (fan i).sides.card ≤ 6 * (A.largeOrbits R).card := by
  have h := Fintype.card_le_of_injective side hinj
  rw [Fintype.card_sigma, Fintype.card_prod, triangle_count v θ ht hv, Fintype.card_fin,
    Fintype.card_coe] at h
  simp only [Fintype.card_coe] at h
  rw [← sum_attach]
  change (∑ i : ↥(A.largeOrbits R), (fan i).sides.card) ≤ _
  omega

/-- The directed short-edge payment can be aggregated via any injection
into the oriented supported edges. Zero-cost sides can be omitted by
using a smaller source type. -/
theorem edge_payment {V U : Type*} [Fintype V] [Fintype U] (side : V → U)
    (hinj : Function.Injective side) (deficit : V → ℝ) (cost : U → ℝ)
    (α : ℝ) (hn : ∀ j, 0 ≤ cost j)
    (h : ∀ i, α * deficit i ≤ cost (side i)) :
    α * (∑ i, deficit i) ≤ ∑ j, cost j := by
  classical
  rw [mul_sum]
  apply (sum_le_sum (fun i _ => h i)).trans
  rw [← sum_image hinj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hn j)


open Set

/-- Every orbit of large discs has a finite Voronoi fan with only
positive-length sides, whose normals are half the centre separations.
The sectors at isolated ties have zero measure. -/
theorem voronoi_fan (A : Arrangement) {R : ℝ} (hR : 0 < R) (i : Fin A.orbitCount) :
    ∃ fan : VoronoiFan A R i, ∀ e ∈ fan.sides, e.index ∈ A.largeOrbits R ∧
      (DiscAddress.mk i 0 0 : DiscAddress A) ≠ e ∧
      (fan.side e).left < (fan.side e).right ∧
      (fan.side e).normal = dist (A.centre i) e.position / 2 := by
  by_cases hi : i ∈ A.largeOrbits R
  · let d : DiscAddress A := ⟨i,0,0⟩
    let I := A.largeOrbits R
    let ρ := A.radius
    let s := R
    have hd : d.index ∈ I := hi
    have hi' : A.radius i = R := (mem_filter.mp hi).2
    have hs : 0 < s := hR
    have hr : ∀ j ∈ I, s ≤ ρ j := fun j hj => (mem_filter.mp hj).2.ge
    have hsep : ∀ d e : DiscAddress A, d.index ∈ I → e.index ∈ I → d ≠ e →
        ρ d.index + ρ e.index ≤ dist d.position e.position :=
      fun _ _ _ _ he => DiscAddress.separation he
    classical
    let C := A.powerCell I ρ d
    let r := ρ d.index
    let a := Real.sqrt (r*s^2/(r+2*s))/r
    have hr₀ : 0 < r := hs.trans_le (hr _ hd)
    let J := (A.power_face_addresses_finite I ρ hd).toFinset
    have hJ (e : DiscAddress A) : e ∈ J ↔ e.index ∈ I ∧ d ≠ e ∧
        ∃ x ∈ C, discPower d.position r x = discPower e.position (ρ e.index) x :=
      Set.Finite.mem_toFinset _
    let F := fun e : DiscAddress A => normalFrame d.position e.position
    let D := fun e : DiscAddress A => powerSideDistance d.position e.position r (ρ e.index)
    let N := fun e : DiscAddress A => e.position
    have hex (e : DiscAddress A) (he : e ∈ J) :=
      A.power_face_sector I ρ hs hr hsep hd ((hJ e).1 he).1 ((hJ e).1 he).2.1 ((hJ e).1 he).2.2
    let side (e : DiscAddress A) : SectorSide :=
      if he : e ∈ J then (hex e he).choose else ⟨0,0,0⟩
    have hside (e : DiscAddress A) (he : e ∈ J) :
        r ≤ (side e).normal ∧ (side e).left ≤ (side e).right ∧
        r^2*(1+a^2) ≤ (side e).normal^2*(1+(side e).left^2) ∧
        r^2*(1+a^2) ≤ (side e).normal^2*(1+(side e).right^2) ∧
        physicalSideTriangle d.position (N e) (side e).normal (side e).left (side e).right ⊆ C ∧
        (side e).normal = D e ∧
        (∃ p q : ℂ, p ∈ C ∧ q ∈ C ∧
          F e p = point (side e).normal ((side e).normal*(side e).left) ∧
          F e q = point (side e).normal ((side e).normal*(side e).right)) ∧
        ∀ x ∈ C, discPower d.position r x = discPower e.position (ρ e.index) x →
          (side e).left ≤ (F e x).im/(side e).normal ∧
          (F e x).im/(side e).normal ≤ (side e).right := by
      simpa only [side,dite_eq_left he] using (hex e he).choose_spec
    have hend (e : DiscAddress A) (he : e ∈ J) := (hside e he).2.2.2.2.2.2.1
    let p (e : DiscAddress A) := if he : e ∈ J then (hend e he).choose else 0
    let q (e : DiscAddress A) := if he : e ∈ J then (hend e he).choose_spec.choose else 0
    have hpq (e : DiscAddress A) (he : e ∈ J) :
        p e ∈ C ∧ q e ∈ C ∧ F e (p e) = point (side e).normal ((side e).normal*(side e).left) ∧
          F e (q e) = point (side e).normal ((side e).normal*(side e).right) := by
      simpa only [p,q,dite_eq_left he] using (hend e he).choose_spec.choose_spec
    have hne (e : DiscAddress A) (he : e ∈ J) : d.position ≠ N e :=
      DiscAddress.position_ne ((hJ e).1 he).2.1
    have hpos (e : DiscAddress A) (he : e ∈ J) : 0 < (side e).normal :=
      hr₀.trans_le (hside e he).1
    have hball : Metric.closedBall d.position r ⊆ C :=
      A.ball_subset_powerCell I ρ d (fun i hi => hs.le.trans (hr i hi))
        (fun e he hde => hsep d e hd he hde)
    have hcover := A.power_fan_covers_ae I ρ hd hr₀ hball J N p q side hne hpos
      (fun e he => (hpq e he).2.2) (by
        intro x hx hxi
        obtain ⟨e,he,hde,htie⟩ := A.power_boundary_has_face I ρ hd hx hxi
        have hj := (hJ e).2 ⟨he,hde,x,hx,htie⟩
        refine ⟨e,hj,?_,(hside e hj).2.2.2.2.2.2.2 x hx htie⟩
        rw [(hside e hj).2.2.2.2.2.1]
        exact (power_eq_iff_normal (hne e hj) _ _ _).1 htie)
    let J' := J.filter (fun e => (side e).left < (side e).right)
    have hclosed : Metric.ball d.position 1 ≤ᵐ[volume]
        ⋃ e ∈ J', physicalUnitSector d.position (N e) (side e).left (side e).right := by
      let S := fun e => physicalUnitSector d.position (N e) (side e).left (side e).right
      let bad := ⋃ e ∈ J \ J', S e
      have hbad : volume bad = 0 := by
        apply le_antisymm _ bot_le
        apply (measure_biUnion_finset_le (J \ J') S).trans
        apply le_of_eq
        apply sum_eq_zero
        intro e he
        have hm := mem_sdiff.mp he
        have hne' : ¬ (side e).left < (side e).right := fun h => hm.2 (mem_filter.mpr ⟨hm.1, h⟩)
        have he' := le_antisymm (hside e hm.1).2.1 (le_of_not_gt hne')
        unfold S
        rw [physicalUnitSector_volume (hne e hm.1) (hside e hm.1).2.1, he', sub_self, zero_div,
          ENNReal.ofReal_zero]
      have hgood : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ bad := by rw [ae_iff]; simpa using hbad
      filter_upwards [hcover, hgood] with x hx hx' hxball
      have hc := hx hxball
      simp only [Set.mem_iUnion] at hc ⊢
      obtain ⟨e,he,he'⟩ := hc
      by_cases he'' : e ∈ J'
      · exact ⟨e,he'',he'⟩
      · exact (hx' (by
          simp only [bad,Set.mem_iUnion]
          exact ⟨e,mem_sdiff.mpr ⟨he,he''⟩,he'⟩)).elim
    have hd' : d.position = A.centre i := by simp [d, DiscAddress.position]
    have hJ' (e : DiscAddress A) (he : e ∈ J') := (mem_filter.mp he).1
    let fan : VoronoiFan A R i := {
      sides := J'
      side := side
      neighbour := fun e he => hd' ▸ hne e (hJ' e he)
      normal := fun e he => hi' ▸ (hside e (hJ' e he)).1
      ordered := fun e he => (hside e (hJ' e he)).2.1
      inside := fun e he => hd' ▸ (hside e (hJ' e he)).2.2.2.2.1
      cover := fun _ => hd' ▸ hclosed
      disjoint := by
        intro e he' f hf' hef
        have he := hJ' e he'
        have hf := hJ' f hf'
        rw [← hd']

        have hb (j : DiscAddress A) (hj : j ∈ J) (x : ℂ) (hx : x ∈ C) :
            (F j x).re ≤ (side j).normal := by
          rw [(hside j hj).2.2.2.2.2.1]
          exact (power_le_iff_normal (hne j hj) _ _ _).1 (hx j ((hJ j).1 hj).1)
        have hbase (j : DiscAddress A) (hj : j ∈ J) (x : ℂ) (hx : (F j x).re=(side j).normal)
            (hl : (side j).normal*(side j).left < (F j x).im)
            (hu : (F j x).im < (side j).normal*(side j).right) : x ∈ C := by
          apply (hside j hj).2.2.2.2.1
          change ((F j x).re ∈ Ioc 0 (side j).normal) ∧
            (F j x).re*(side j).left < (F j x).im ∧ (F j x).im < (F j x).re*(side j).right
          rw [hx]
          exact ⟨⟨hpos j hj,le_rfl⟩,hl,hu⟩
        apply Disjoint.aedisjoint
        apply sideTriangles_disjoint_of_open_bases (hpos e he) (hpos f hf) (hb e he) (hb f hf)
          (hbase e he) (hbase f hf)
        intro x _ hre hl hu hrf
        have heD := (hside e he).2.2.2.2.2.1
        have hfD := (hside f hf).2.2.2.2.2.1
        obtain ⟨hp,hq,hpl,hqu⟩ := hpq e he
        have hei := ((hJ e).1 he).1
        have hfi := ((hJ f).1 hf).1
        have hde := ((hJ e).1 he).2.1
        have hdf := ((hJ f).1 hf).2.1
        have hpl' : (F e (p e)).im = (side e).normal*(side e).left := congrArg Complex.im hpl
        have hqu' : (F e (q e)).im = (side e).normal*(side e).right := congrArg Complex.im hqu
        exact open_power_face_unique hr₀ (hs.trans_le (hr _ hei)) (hs.trans_le (hr _ hfi))
          (hsep d e hd hei hde) (hsep d f hd hfi hdf) (hsep e f hei hfi hef)
          (hp f hfi) (hq f hfi)
          ((congrArg Complex.re hpl).trans heD) ((congrArg Complex.re hqu).trans heD)
          (hre.trans heD) (hpl'.trans_lt hl) (hu.trans_eq hqu'.symm)
          ((power_eq_iff_normal (hne f hf) _ _ _).2 (hrf.trans hfD))

        }
    refine ⟨fan, ?_⟩
    intro e he
    have hm := (mem_filter.mp he)
    have hmem := (hJ e).1 hm.1
    refine ⟨hmem.1, hmem.2.1, hm.2, ?_⟩
    change (side e).normal = dist (A.centre i) e.position / 2
    rw [(hside e hm.1).2.2.2.2.2.1]
    unfold D powerSideDistance
    rw [show ρ e.index = R from (mem_filter.mp hmem.1).2, show r = R from hi', hd']
    have hh : dist (A.centre i) e.position ≠ 0 := dist_ne_zero.mpr (hd' ▸ hne e hm.1)
    field_simp
    ring
  · exact ⟨{
      sides := ∅
      side := fun _ => ⟨0,0,0⟩
      neighbour := by simp
      normal := by simp
      ordered := by simp
      inside := by simp
      disjoint := by simp
      cover := fun h => (hi h).elim
    }, by simp⟩

end
end GlobalOptimality.FinalDensity

