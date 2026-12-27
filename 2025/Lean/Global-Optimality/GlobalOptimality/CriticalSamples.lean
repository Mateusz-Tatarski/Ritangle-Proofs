import GlobalOptimality.SquareDensity
import GlobalOptimality.CriticalSending
import GlobalOptimality.PowerCellPeriod
import GlobalOptimality.MiddleCount

/-! # Counts for the critical estimates in Euclidean squares

The disc centres need not have integral periods. Count each large/middle
pair by the position of its large centre. The number of middle neighbours
is constant on the orbit of the large disc.
-/

namespace GlobalOptimality.Critical
open Filter Finset
open SquareDensity
open scoped Classical Topology
noncomputable section

variable {A : Arrangement} (C : Classes A)

def sites (t : ℝ) : Finset Site := window unitArrangement ⟨0,by decide⟩ t

theorem in_sites {t : ℝ} {z : Site} :
    z ∈ sites t ↔ grid z.1 z.2 ∈ square t := by
  rw [sites, in_window, Arrangement.orbitPosition_eq]
  have h : unitArrangement.centre ⟨0,by decide⟩ + (z.1:ℂ)*unitArrangement.u +
      (z.2:ℂ)*unitArrangement.v = grid z.1 z.2 := by
    apply Complex.ext <;> simp [unitArrangement,point,grid,Complex.mul_re,Complex.mul_im]
  rw [h]

theorem sites_limit :
    Tendsto (fun t : ℝ => (sites t).card / (4*t^2)) atTop (𝓝 1) := by
  have h := orbit_limit unitArrangement ⟨0,by decide⟩
  have hA : unitArrangement.cellArea = 1 := by norm_num [Arrangement.cellArea,unitArrangement,point]
  rw [hA,div_one] at h
  exact h

/-- Enlarging the square by a fixed amount leaves the leading term of
any quadratic count unchanged. -/
theorem enlarge_limit {f : ℝ → ℝ} {a : ℝ}
    (h : Tendsto (fun t : ℝ => f t / (4*t^2)) atTop (𝓝 a)) (c : ℝ) :
    Tendsto (fun t : ℝ => f (t+c) / (4*t^2)) atTop (𝓝 a) := by
  have ht : Tendsto (fun t : ℝ => t+c) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b-c)).mono fun t h => by linarith
  have hc : Tendsto (fun t : ℝ => c/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have he : Tendsto (fun t : ℝ => (1+c/t)^2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add hc).pow 2
  have h' := (h.comp ht).mul he
  rw [mul_one] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (-c)] with t h₀ h₁
  have h₂ : 0 < t+c := by linarith
  change f (t+c)/(4*(t+c)^2)*(1+c/t)^2 = _
  field_simp

def centres (I : Finset (Fin A.orbitCount)) (t : ℝ) : Finset (Label A) :=
  I.biUnion (fun i => (window A i t).image (fun g => (i,g)))

theorem in_centres {t : ℝ} {I : Finset (Fin A.orbitCount)} {a : Label A} :
    a ∈ centres I t ↔ a.1 ∈ I ∧ (address a).position ∈ square t := by
  rcases a with ⟨i,g⟩
  simp [centres,Finset.mem_biUnion,in_window,Arrangement.orbitPosition_address,address]

theorem weighted_limit (I : Finset (Fin A.orbitCount)) (w : Fin A.orbitCount → ℝ) :
    Tendsto (fun t : ℝ => (∑ a ∈ centres I t, w a.1) / (4*t^2))
      atTop (𝓝 ((∑ i ∈ I, w i)/A.cellArea)) := by
  have he (t : ℝ) : (∑ a ∈ centres I t, w a.1) / (4*t^2) =
      ∑ i ∈ I, ((window A i t).card / (4*t^2)) * w i := by
    have hdis : (I : Set (Fin A.orbitCount)).PairwiseDisjoint
        (fun i => (window A i t).image (fun g => (i,g))) := by
      intro i _ j _ hne
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨g,_,rfl⟩ := mem_image.mp ha
      obtain ⟨g',_,he⟩ := mem_image.mp hb
      exact hne (congrArg Prod.fst he.symm)
    rw [centres, sum_biUnion hdis,sum_div]
    apply sum_congr rfl
    intro i _
    rw [sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
    simp only [sum_const,nsmul_eq_mul]
    ring
  simp_rw [he]
  have h := tendsto_finsetSum I (fun i _ => (orbit_limit A i).mul_const (w i))
  simpa only [sum_div,one_div,inv_mul_eq_div] using h

theorem centre_limit (r : ℝ) :
    Tendsto (fun t : ℝ => (centres (A.largeOrbits r) t).card / (4*t^2))
      atTop (𝓝 (A.largeDensity r)) := by
  simpa [Arrangement.largeDensity] using weighted_limit (A.largeOrbits r) (fun _ => 1)

private theorem translate_count (d : DiscAddress A) (g : ℤ × ℤ) :
    (C.collarMiddle (d.translate g)).card = (C.collarMiddle d).card := by
  have hm (e : DiscAddress A) :
      e.translate g ∈ C.collarMiddle (d.translate g) ↔ e ∈ C.collarMiddle d := by
    rw [C.collar_middle_mem,C.collar_middle_mem,DiscAddress.translate_position,
      DiscAddress.translate_position,dist_add_left]
    rfl
  have hi : Function.Injective (fun e : DiscAddress A => e.translate g) := by
    intro e f h
    have h' := congrArg (fun x : DiscAddress A => x.translate (-g)) h
    cases e
    cases f
    simpa [DiscAddress.translate] using h'
  have h : C.collarMiddle (d.translate g) =
      (C.collarMiddle d).image (fun e => e.translate g) := by
    ext e
    constructor
    · intro he
      exact mem_image.mpr ⟨e.translate (-g),(hm _).mp (by simpa),e.translate_cancel g⟩
    intro he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact (hm f).mpr hf
  rw [h,card_image_of_injective _ hi]

def neighbours (i : Fin A.orbitCount) : ℝ := (C.collarMiddle ⟨i,0,0⟩).card

def pairDensity : ℝ := (∑ i ∈ C.large, neighbours C i) / A.cellArea

def pairCount (t : ℝ) : ℕ :=
  ∑ a ∈ centres C.large t, (C.collarMiddle (address a)).card

theorem pair_limit :
    Tendsto (fun t : ℝ => (pairCount C t : ℝ)/(4*t^2)) atTop (𝓝 (pairDensity C)) := by
  have he (a : Label A) : (↑(C.collarMiddle (address a)).card : ℝ) = neighbours C a.1 := by
    have h := translate_count C ⟨a.1,0,0⟩ a.2
    simp only [DiscAddress.translate,zero_add] at h
    unfold neighbours
    exact congrArg Nat.cast h
  simp only [pairCount,Nat.cast_sum,he]
  exact weighted_limit C.large (neighbours C)

theorem pair_bound (hR : 75 ≤ C.R) (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64) :
    pairDensity C ≤ (1+5.24/C.R)/5.38*C.perimeter := by
  let c := 2*Real.pi*(C.R+5.24)/5.38
  have hb : ∑ i ∈ C.large, neighbours C i ≤ C.large.card*c := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => C.collar_middle_count hR hr hr' ⟨i,0,0⟩ (mem_filter.mp hi).2
  apply (div_le_div_of_nonneg_right hb A.cellArea_pos.le).trans_eq
  have hp := C.hR
  have ha := A.cellArea_pos
  unfold c Classes.perimeter Classes.K Arrangement.largeDensity Classes.large
  field_simp

end
end GlobalOptimality.Critical
