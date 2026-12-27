module

public import Ritangle2020.Graph
public import Ritangle2020.WideConstruction

@[expose] public section

/-! A projection estimate on arbitrary closed cuts. -/
namespace Ritangle2020
open MeasureTheory Set Wide
open scoped ENNReal
noncomputable section

private lemma interior_coords (a : ℝ) : interior (rectangle a) = strip 0 1 (fun _ => 0) (fun _ => a) := by
  apply Subset.antisymm
  · intro p hp
    have h0 : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 _ 1
    have hm : ∀ i : Fin 2, ∀ r : ℝ, (∀ q ∈ rectangle a, q i ∈ Icc 0 r) → p i ∈ Ioo 0 r := by
      intro i r hi
      have hc : Continuous (fun z : ℝ => p + point (if i = 0 then z else 0) (if i = 1 then z else 0)) :=
        continuous_const.add (point_continuous (by split_ifs <;> fun_prop) (by split_ifs <;> fun_prop))
      have hn := hc.continuousAt (x := 0)
      have he : p + point (if i = 0 then 0 else 0) (if i = 1 then 0 else 0) = p := by
        ext j; fin_cases j <;> simp
      have hh := hn (show interior (rectangle a) ∈ nhds (p + point (if i = 0 then 0 else 0)
        (if i = 1 then 0 else 0)) by rw [he]; exact isOpen_interior.mem_nhds hp)
      obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hh
      have hq (z : ℝ) (hz : |z| < ε) : p i + z ∈ Icc 0 r := by
        have hq' := hi _ (interior_subset (hε' (show z ∈ Metric.ball 0 ε by simpa [Metric.mem_ball] using hz)))
        fin_cases i <;> simpa using hq'
      have hL := hq (-ε/2) (by rw [abs_of_neg (by linarith)]; linarith)
      have hR := hq (ε/2) (by rw [abs_of_pos (by linarith)]; linarith)
      exact ⟨by linarith [hL.1], by linarith [hR.2]⟩
    exact ⟨hm 1 1 (fun _ h => h.2.2),hm 0 a (fun _ h => ⟨h.1,h.2.1⟩)⟩
  · exact interior_maximal (fun _ h => ⟨h.2.1.le,h.2.2.le,h.1.1.le,h.1.2.le⟩)
      (strip_open continuous_const continuous_const)

namespace Dissection
variable {a : ℝ} (D : Dissection a)

def shadow (i : Fin 2) : Set ℝ := (fun p : Plane => p i) '' (D.cuts ∩ interior (rectangle a))

theorem shadow_le (i : Fin 2) : volume (D.shadow i) ≤ ENNReal.ofReal D.length := by
  have hf : μH[1] (D.cuts ∩ interior (rectangle a)) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt D.finiteLength).ne
  have h : LipschitzWith 1 (fun p : Plane => p i) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa using PiLp.dist_apply_le p q i
  unfold length
  rw [ENNReal.ofReal_toReal hf]
  simpa [shadow,hausdorffMeasure_real] using h.hausdorffMeasure_image_le (d := 1) zero_le_one
    (D.cuts ∩ interior (rectangle a))

theorem same_piece {p q : Plane} (hp : p ∈ interior (rectangle a) \ D.cuts)
    (hq : q ∈ interior (rectangle a) \ D.cuts) (i : Fin 2) (he : p i = q i)
    (h : p i ∉ D.shadow i) :
    q ∈ connectedComponentIn (interior (rectangle a) \ D.cuts) p := by
  let g := fun t : ℝ => (1-t) • p + t • q
  have hg : Continuous g := by unfold g; fun_prop
  have hsub : g '' Icc 0 1 ⊆ interior (rectangle a) \ D.cuts := by
    rintro _ ⟨t,ht,rfl⟩
    have hp' := hp.1
    have hq' := hq.1
    rw [interior_coords] at hp' hq'
    have hmem : g t ∈ interior (rectangle a) := by
      rw [interior_coords]
      change p 1 ∈ Ioo 0 1 ∧ p 0 ∈ Ioo 0 a at hp'
      change q 1 ∈ Ioo 0 1 ∧ q 0 ∈ Ioo 0 a at hq'
      change (1-t)*p 1+t*q 1 ∈ Ioo 0 1 ∧ (1-t)*p 0+t*q 0 ∈ Ioo 0 a
      have h₁ := (convex_Ioo (0:ℝ) 1) hp'.1 hq'.1 (by linarith [ht.2]) ht.1 (sub_add_cancel 1 t)
      have h₂ := (convex_Ioo (0:ℝ) a) hp'.2 hq'.2 (by linarith [ht.2]) ht.1 (sub_add_cancel 1 t)
      exact ⟨h₁,h₂⟩
    refine ⟨hmem,fun ht' => h ⟨g t,⟨ht',hmem⟩,?_⟩⟩
    change (1-t)*p i+t*q i = p i
    rw [he]
    ring
  exact (isPreconnected_Icc.image g hg.continuousOn).subset_connectedComponentIn
    ⟨0,by simp,by simp [g]⟩ hsub ⟨1,by simp,by simp [g]⟩


private theorem exists_miss (i : Fin 2) (b : ℝ) (hb : D.length < b) :
    ∃ x ∈ Ioo 0 b, x ∉ D.shadow i := by
  by_contra! h
  have hs := (measure_mono (show Ioo 0 b ⊆ D.shadow i from h)).trans (D.shadow_le i)
  rw [Real.volume_Ioo, sub_zero] at hs
  have hL : 0 ≤ D.length := ENNReal.toReal_nonneg
  exact hb.not_ge ((ENNReal.ofReal_le_ofReal_iff hL).mp hs)

private theorem other_area (j : Fin 4) :
    volume (⋃ i : {i : Fin 4 // i ≠ j}, D.pieces i) = ENNReal.ofReal (3*a/4) := by
  have hd : Pairwise (fun i k : {i : Fin 4 // i ≠ j} => Disjoint (D.pieces i) (D.pieces k)) :=
    fun _ _ h => D.disjoint (fun e => h (Subtype.ext e))
  rw [measure_iUnion hd (fun i => (D.isOpen i).measurableSet)]
  simp only [D.equalArea, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have ht : Fintype.card {i : Fin 4 // i ≠ j} = 3 := by fin_cases j <;> decide
  rw [ht]
  have ha := D.width
  norm_num
  rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private theorem area_bound (A : Set Plane) (hA : MeasurableSet A)
    (h : ∀ p ∈ A, p 0 ∈ D.shadow 0 ∧ p 1 ∈ D.shadow 1) :
    volume A ≤ ENNReal.ofReal (D.length^2) := by
  have he : MeasurePreserving (fun z : ℝ × ℝ => point z.1 z.2) volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  rw [← he.measure_preimage hA.nullMeasurableSet]
  have hsub : (fun z : ℝ × ℝ => point z.1 z.2) ⁻¹' A ⊆ D.shadow 0 ×ˢ D.shadow 1 :=
    fun _ hp => h _ hp
  apply (measure_mono hsub).trans
  rw [Measure.volume_eq_prod, Measure.prod_prod, sq, ENNReal.ofReal_mul (by exact ENNReal.toReal_nonneg)]
  exact mul_le_mul' (D.shadow_le 0) (D.shadow_le 1)

/-- In the absence of a full projection of the cuts there are two uncut,
intersecting lines. The other three regions lie in the product of the two
projections of the cuts. -/
theorem projection_alternative : 1 ≤ D.length ∨ 3*a/4 ≤ D.length^2 := by
  by_cases hL : 1 ≤ D.length
  · exact Or.inl hL
  have h := lt_of_not_ge hL
  obtain ⟨x,hx,hx'⟩ := D.exists_miss 0 a (h.trans_le D.width)
  obtain ⟨y,hy,hy'⟩ := D.exists_miss 1 1 h
  let p := point x y
  have hp : p ∈ interior (rectangle a) \ D.cuts := by
    have h₀ : p ∈ interior (rectangle a) := by rw [interior_coords]; exact ⟨hy,hx⟩
    exact ⟨h₀,fun hz => hx' ⟨p,⟨hz,h₀⟩,rfl⟩⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (D.cover.symm ▸ hp : p ∈ ⋃ i, D.pieces i)
  have all (i : Fin 4) (hi : i ≠ j) (q : Plane) (hq : q ∈ D.pieces i) :
      q 0 ∈ D.shadow 0 ∧ q 1 ∈ D.shadow 1 := by
    have hq' : q ∈ interior (rectangle a) \ D.cuts := D.cover ▸ mem_iUnion.mpr ⟨i,hq⟩
    have hq'' := hq'.1
    rw [interior_coords] at hq''
    have hm : q ∉ connectedComponentIn (interior (rectangle a) \ D.cuts) p := by
      rw [D.piece_component j hj]
      exact fun hz => Set.disjoint_left.mp (D.disjoint hi) hq hz
    constructor
    · by_contra h0
      let w := point (q 0) y
      have hw : w ∈ interior (rectangle a) := by rw [interior_coords]; exact ⟨hy,hq''.2⟩
      have hw' : w ∈ interior (rectangle a) \ D.cuts := ⟨hw,fun hz => hy' ⟨w,⟨hz,hw⟩,rfl⟩⟩
      have hwp := D.same_piece hp hw' 1 rfl hy'
      apply hm
      rw [connectedComponentIn_eq hwp]
      exact D.same_piece hw' hq' 0 rfl h0
    · by_contra h1
      let w := point x (q 1)
      have hw : w ∈ interior (rectangle a) := by rw [interior_coords]; exact ⟨hq''.1,hx⟩
      have hw' : w ∈ interior (rectangle a) \ D.cuts := ⟨hw,fun hz => hx' ⟨w,⟨hz,hw⟩,rfl⟩⟩
      have hwp := D.same_piece hp hw' 0 rfl hx'
      apply hm
      rw [connectedComponentIn_eq hwp]
      exact D.same_piece hw' hq' 1 rfl h1
  have harea := D.area_bound _ (isOpen_iUnion (fun i : {i : Fin 4 // i ≠ j} => D.isOpen i)).measurableSet
    (fun q hq => by obtain ⟨i,hi⟩ := mem_iUnion.mp hq; exact all i i.property q hi)
  rw [D.other_area j] at harea
  exact Or.inr ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp harea)

theorem length_lower : min 1 (Real.sqrt (3*a/4)) ≤ D.length := by
  rcases D.projection_alternative with h|h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans ((Real.sqrt_le_left ENNReal.toReal_nonneg).mpr h)

end Dissection
end
end Ritangle2020
