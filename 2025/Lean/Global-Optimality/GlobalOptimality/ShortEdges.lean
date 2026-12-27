import GlobalOptimality.FinalPacking
import GlobalOptimality.SupportedIncidences

/-! # Directed short edges of the support triangulation

The midpoint of a sufficiently short pair of large discs is closer
to those discs than to any other disc in the selected packing. Thus
the two-disc tie is an edge of the supported fan. The two orientations
are counted separately when carrying the Voronoi deficits to the faces.
-/

namespace GlobalOptimality.FinalDensity
open SupportedPacking Finset
noncomputable section

variable {A : Arrangement} {ι : Type} [Fintype ι] (P : SupportedPacking A ι)

theorem midpoint_dist_sq (x y z : ℂ) :
    dist z ((x+y)/2) ^ 2 = (dist z x ^ 2 + dist z y ^ 2)/2 - (dist x y/2)^2 := by
  simp only [dist_eq_norm,div_pow,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.add_re,Complex.add_im]
  ring

omit [Fintype ι] in
/-- If the half-distance is below D, the midpoint is a strict
two-disc tie. The threshold allows unequal radii for the other discs. -/
theorem short_midpoint {R D : ℝ} (hR : P.b ≤ R) (hD : R ≤ D)
    (hlim : D^2 ≤ R^2 + 2*R*P.b - 3*P.b^2)
    {a d : Address ι}
    (ha : P.size a = R) (hd : P.size d = R)
    (h : dist (P.position a) (P.position d) / 2 < D) :
    let m := (P.position a + P.position d) / 2
    a ∈ P.active m ∧ d ∈ P.active m ∧ ¬ P.vertex m := by
  let x := P.position a
  let y := P.position d
  let m := (x+y)/2
  have hpos : 0 < R := P.b_pos.trans_le hR
  have ham : dist m x = dist x y/2 := by
    apply (sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg (by norm_num : (0:ℝ) ≤ 2))).mp
    rw [dist_comm,midpoint_dist_sq,dist_self]
    ring
  have hdm : dist m y = dist x y/2 := by
    apply (sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg (by norm_num : (0:ℝ) ≤ 2))).mp
    rw [dist_comm,midpoint_dist_sq,dist_self,dist_comm y x]
    ring
  have hgap : dist x y / 2 - R < P.b := by
    have h₁ : D ≤ P.b + R := by nlinarith [P.b_pos]
    exact sub_lt_iff_lt_add.mpr (h.trans_le h₁)
  have hstrict (e : Address ι) (hae : a ≠ e) (hde : d ≠ e) :
      P.clearance a m < P.clearance e m := by
    have h₁ := P.separate hae
    have h₂ := P.separate hde
    rw [ha] at h₁
    rw [hd] at h₂
    have hs : 0 < P.size e := P.size_pos e
    have h₃ : P.b + P.size e < dist m (P.position e) := by
      have hsq := midpoint_dist_sq x y (P.position e)
      rw [dist_comm (P.position e) x,dist_comm (P.position e) y,dist_comm (P.position e) m] at hsq
      have h₄ := pow_le_pow_left₀ (by positivity : 0 ≤ R + P.size e) h₁ 2
      have h₅ := pow_le_pow_left₀ (by positivity : 0 ≤ R + P.size e) h₂ 2
      have h₆ := pow_lt_pow_left₀ h (div_nonneg dist_nonneg (by norm_num : (0:ℝ) ≤ 2)) (by decide : 2 ≠ 0)
      have hb : P.b ≤ P.size e := P.radius_ge _
      apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
      unfold x y m at hsq
      nlinarith only [hsq,h₄,h₅,h₆,hlim,mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hb)]
    unfold clearance
    rw [ha,ham]
    linarith
  have htie : P.clearance a m = P.clearance d m := by
    unfold clearance
    rw [ha,hd,ham,hdm]
  have hact : a ∈ P.active m := by
    intro e
    by_cases he : a = e
    · exact le_of_eq (by rw [he])
    by_cases he' : d = e
    · exact le_of_eq (by rw [← he'];exact htie)
    exact (hstrict e he he').le
  refine ⟨hact,(P.active_eq hact).mpr htie,?_⟩
  rintro ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩
  have honly (e : Address ι) (he : e ∈ P.active m) : e = a ∨ e = d := by
    by_contra! hn
    exact (hstrict e (Ne.symm hn.1) (Ne.symm hn.2)).ne ((P.active_eq hact).mp he)
  have h₁ := honly i hi
  have h₂ := honly j hj
  have h₃ := honly k hk
  grind

theorem edge_of_tie {a d : Address ι} (had : a ≠ d) {m : ℂ}
    (ha : a ∈ P.active m) (hd : d ∈ P.active m) (hn : ¬ P.vertex m) :
    ∃ j : P.Incidence, ∃ g : SupportedPacking.Period,
      j.first = SupportedPacking.shift g a ∧ j.second = SupportedPacking.shift g d := by
  obtain ⟨z,hz⟩ := P.ray_edge had ha hd hn
  obtain ⟨g,hg,_⟩ := cell_rep (A := A) z
  have hside := P.directed_shift hz g
  obtain ⟨w,hw⟩ := P.boundary_corner (P.pivot_active (P.directed_vertex hside)) hside
  obtain ⟨f,k,_,hf,hf',_⟩ := P.corner_to_face hg hw
  exact ⟨(f,k),g,hf,hf'⟩

/-- The charge accumulated at an oriented pair of large discs. -/
def shortCharge (R D w α : ℝ) (j : P.Incidence) : ℝ :=
  if P.size j.first = R ∧ P.size j.second = R then
    α*w*max 0 (D^2-(dist (P.position j.first) (P.position j.second)/2)^2)
  else 0

omit [Fintype ι] in
theorem shortCharge_nonneg {R D w α : ℝ} (hw : 0 ≤ w) (hα : 0 ≤ α) (j : P.Incidence) :
    0 ≤ shortCharge P R D w α j := by
  unfold shortCharge
  split
  · exact mul_nonneg (mul_nonneg hα hw) (le_max_left ..)
  · exact le_rfl

variable {R D w α : ℝ} {fan : ∀ i, VoronoiFan A R i}

/-- Match each positive deficit to an actual oriented supported edge.
Both endpoints are translated by the same period, even across the cell
boundary. -/
theorem match_short_side (hR : P.b ≤ R) (hD : R ≤ D)
    (hlim : D^2 ≤ R^2 + 2*R*P.b - 3*P.b^2)
    (hfan : ∀ i, ValidFan (fan i))
    (hlarge : ∀ i ∈ A.largeOrbits R, ∃ k, P.centre k = A.centre i ∧ P.radius k = R)
    (s : SideIndex fan) (hs : ((fan s.1).side s.2).normal < D) :
    ∃ j : P.Incidence,
      P.position j.first = A.periodTranslation j.first.2 + A.centre s.1 ∧
      P.position j.second = A.periodTranslation j.first.2 + s.2.val.position ∧
      shortCharge P R D w α j = α*(w*max 0 (D^2-((fan s.1).side s.2).normal^2)) := by
  have he := hfan s.1 s.2 s.2.property
  obtain ⟨k,hk,hk'⟩ := hlarge s.1 s.1.property
  obtain ⟨l,hl,hl'⟩ := hlarge s.2.val.index he.1
  let a : Address ι := (k,0)
  let d : Address ι := (l,(s.2.val.i,s.2.val.j))
  have ha : P.position a = A.centre s.1 := by simp [position,a,hk]
  have hd : P.position d = s.2.val.position := by
    rw [position, show d.1 = l from rfl, hl]
    exact A.orbitPosition_address s.2.val.index (s.2.val.i,s.2.val.j)
  have had : a ≠ d := by
    intro h
    exact (fan s.1).neighbour s.2 s.2.property (ha.symm.trans (h ▸ hd))
  have hn : ((fan s.1).side s.2).normal = dist (P.position a) (P.position d) / 2 := by
    rw [ha,hd]
    exact he.2.2.2
  obtain ⟨ha',hd',hv⟩ := short_midpoint (a := a) (d := d) P hR hD hlim hk' hl' (hn ▸ hs)
  obtain ⟨j,g,hj,hj'⟩ := edge_of_tie P had ha' hd' hv
  have hg : j.first.2 = g := by simp [hj, SupportedPacking.shift, a]
  refine ⟨j,?_,?_,?_⟩
  · rw [hg,hj,P.position_shift,ha]
  · rw [hg,hj',P.position_shift,hd]
  · have hsize : P.size (SupportedPacking.shift g a) = R ∧
        P.size (SupportedPacking.shift g d) = R := ⟨hk',hl'⟩
    simp only [shortCharge,hj,hj',hsize,and_self,↓reduceIte,P.position_shift,dist_add_left,hn,mul_assoc]

/-- The two endpoint positions uniquely determine the side, including
its period index. -/
theorem side_eq_of_positions {s t : SideIndex fan}
    (hi : A.centre s.1 = A.centre t.1) (he : s.2.val.position = t.2.val.position) :
    s = t := by
  rcases s with ⟨i,e⟩
  rcases t with ⟨i',e'⟩
  have h : i = i' := by
    apply Subtype.ext
    by_contra hne
    have hn : (DiscAddress.mk i 0 0 : DiscAddress A) ≠ ⟨i',0,0⟩ :=
      fun h' => hne (congrArg DiscAddress.index h')
    exact DiscAddress.position_ne hn (by simpa [DiscAddress.position] using hi)
  subst i'
  exact congrArg (Sigma.mk i) (Subtype.ext (by_contra fun hne => DiscAddress.position_ne hne he))

/-- The short-price sum on the supported packing covers the sum of the
Voronoi deficits. Long sides have zero deficit. -/
theorem short_edge_coverage (hR : P.b ≤ R) (hD : R ≤ D)
    (hlim : D^2 ≤ R^2 + 2*R*P.b - 3*P.b^2) (hw : 0 ≤ w) (hα : 0 ≤ α)
    (hfan : ∀ i, ValidFan (fan i))
    (hlarge : ∀ i ∈ A.largeOrbits R, ∃ k, P.centre k = A.centre i ∧ P.radius k = R) :
    α * (∑ i ∈ A.largeOrbits R, (fan i).deficit D w) ≤ ∑ j, shortCharge P R D w α j := by
  classical
  let S := univ.filter fun s : SideIndex fan => ((fan s.1).side s.2).normal < D
  let f : SideIndex fan → ℝ := fun s => w*max 0 (D^2-((fan s.1).side s.2).normal^2)
  have hm (s : ↥S) := match_short_side (w := w) (α := α) P hR hD hlim hfan hlarge s.val
    (mem_filter.mp s.property).2
  choose j hj using hm
  have hinj : Function.Injective j := by
    intro s t h
    have hs := hj s
    rw [h] at hs
    exact Subtype.ext (side_eq_of_positions
      (add_left_cancel (hs.1.symm.trans (hj t).1))
      (add_left_cancel (hs.2.1.symm.trans (hj t).2.1)))
  have heq : (∑ i ∈ A.largeOrbits R, (fan i).deficit D w) = ∑ s : ↥S, f s := by
    unfold S
    rw [sum_coe_sort, sum_filter]
    have hsum : (∑ i ∈ A.largeOrbits R, (fan i).deficit D w) = ∑ s, f s := by
      rw [Fintype.sum_sigma, ← sum_coe_sort]
      apply sum_congr rfl
      intro i _
      rw [VoronoiFan.deficit, ← sum_coe_sort]
    rw [hsum]
    apply sum_congr rfl
    intro s _
    split
    · rfl
    · next h =>
      have h₁ := pow_le_pow_left₀ (P.b_pos.le.trans (hR.trans hD)) (le_of_not_gt h) 2
      simp [f,max_eq_left (sub_nonpos.mpr h₁)]
  rw [heq]
  apply edge_payment j hinj _ _ α (shortCharge_nonneg P hw hα)
  exact fun s => (hj s).2.2.ge

/-- The 99 weighted rows in each band have reduced saturation radius
.885 in units of the reference length. The ordinary rows use radius 1. -/
def Row.saturationFactor (r : Row) (L : ℕ) : ℚ :=
  if r.u < (if L = 200 then 860000 else 880000) then 0.885 else 1

/-- Section 13 uses the actual radius for weighted rows and the lower
endpoint of the squared-radius interval for ordinary rows. -/
def Row.scale (row : Row) (L : ℕ) (r : ℝ) : ℝ :=
  if row.saturationFactor L = 1 then Real.sqrt (row.low/262144 : ℝ) else r

def Row.saturationRadius (row : Row) (L : ℕ) (r : ℝ) : ℝ :=
  (row.saturationFactor L : ℝ) * row.scale L r

def Row.shortCheck (r : Row) (L : ℕ) : Bool :=
  let b := r.saturationFactor L
  let q := if b = 1 then r.low else r.high
  decide (r.uLower ≤ b ∧ 4*b^4*(q/262144 : ℚ) ≤ ((b-r.uLower)*L)^2)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem short200 : band200.rows.all (fun r => r.shortCheck 200) = true := by decide +kernel
private theorem short300 : band300.rows.all (fun r => r.shortCheck 300) = true := by decide +kernel
private theorem short330 : band330.rows.all (fun r => r.shortCheck 330) = true := by decide +kernel
private theorem short340 : band340.rows.all (fun r => r.shortCheck 340) = true := by decide +kernel

theorem Row.checked_short {band : Band} (hb : band ∈ bands) {r : Row} (hr : r ∈ band.rows) :
    r.shortCheck band.lower = true := by
  have h : band.rows.all (fun r => r.shortCheck band.lower) = true := by
    simp [bands] at hb
    rcases hb with h | h | h | h <;> subst band
    · exact short200
    · exact short300
    · exact short330
    · exact short340
  exact List.all_eq_true.mp h _ hr

/-- The row threshold is valid throughout a weighted interval, and at
the lower endpoint of an ordinary interval. -/
theorem Row.short_limit {band : Band} (hb : band ∈ bands) (hband : band.Contains R)
    {r : Row} (hr : r ∈ band.rows) {v : ℝ} (hv : 0 ≤ v)
    (hv' : v^2 ≤ (if r.saturationFactor band.lower = 1 then r.low else r.high : ℕ) / (262144:ℝ)) :
    let b := (r.saturationFactor band.lower : ℝ)*v
    let D := R + (r.uLower:ℝ)*v
    D^2 ≤ R^2 + 2*R*b - 3*b^2 := by
  have ht := Row.checked_short hb hr
  simp only [Row.shortCheck,decide_eq_true_eq] at ht
  let f := (r.saturationFactor band.lower : ℝ)
  have hu : 0 ≤ (r.uLower:ℝ) := by unfold Row.uLower; positivity
  have hu' : (r.uLower:ℝ) ≤ f := by unfold f; exact_mod_cast ht.1
  have hf := hu.trans hu'
  have hq : 4*f^4*((if r.saturationFactor band.lower = 1 then r.low else r.high : ℕ) / (262144:ℝ)) ≤
      ((f-(r.uLower:ℝ))*band.lower)^2 := by
    have h := Rat.cast_le (K := ℝ) |>.mpr ht.2
    push_cast at h
    by_cases he : r.saturationFactor band.lower = 1 <;> simpa [he,f] using h
  have h : 2*f^2*v ≤ (f-(r.uLower:ℝ))*R := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hband.1 (sub_nonneg.mpr hu'))
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    nlinarith only [hq,mul_le_mul_of_nonneg_left hv' (show 0 ≤ 4*f^4 by positivity)]
  have hn : (r.uLower:ℝ)*v ≤ f*v := mul_le_mul_of_nonneg_right hu' hv
  change (R+(r.uLower:ℝ)*v)^2 ≤ R^2 + 2*R*(f*v) - 3*(f*v)^2
  nlinarith only [mul_le_mul_of_nonneg_right h hv, pow_le_pow_left₀ (mul_nonneg hu hv) hn 2]

/-- The cost on each incidence uses the exact parameters of the selected row. -/
def rowCharge (row : Row) (R : ℝ) (j : P.Incidence) : ℝ :=
  let v := Real.sqrt (row.low/262144 : ℝ)
  let D := R + row.uLower*v
  shortCharge P R D (D^2/R^2/√3) row.credit j

theorem reduced_short_edges {C : Candidate A} {X : Finset ℂ}
    (Q : SupportedPacking A (C.relevant ⊕ X)) (hb' : Q.b ≤ C.classes.r)
    (hc : ∀ i : C.relevant, Q.centre (.inl i) = A.centre i ∧
      Q.radius (.inl i) = if A.radius i = C.classes.R then C.classes.R else Q.b)
    {band : Band} (hb : band ∈ bands) (hband : band.Contains C.classes.R)
    {row : Row} (hr : row ∈ band.rows) (hrow : row.Contains (C.classes.r^2))
    (hscale : Q.b = row.saturationRadius band.lower C.classes.r)
    {V : ∀ i, VoronoiFan A C.classes.R i} (hfan : ∀ i, ValidFan (V i)) :
    let v := Real.sqrt (row.low/262144 : ℝ)
    let D := C.classes.R + row.uLower*v
    (row.credit : ℝ) * (∑ i ∈ A.largeOrbits C.classes.R,
      (V i).deficit D (D^2/C.classes.R^2/√3)) ≤ ∑ j, rowCharge Q row C.classes.R j := by
  let v := row.scale band.lower C.classes.r
  have hv : 0 ≤ v := by
    unfold v Row.scale
    split
    · exact Real.sqrt_nonneg _
    · exact C.classes.hs'.le
  have hlow : Real.sqrt (row.low/262144 : ℝ) ≤ v := by
    unfold v Row.scale
    split
    · exact le_rfl
    · rw [Real.sqrt_le_iff]
      exact ⟨C.classes.hs'.le,(div_le_iff₀' (by norm_num : (0:ℝ)<262144)).mpr hrow.1⟩
  have hv' : v^2 ≤ (if row.saturationFactor band.lower = 1 then row.low else row.high : ℕ) / (262144:ℝ) := by
    unfold v Row.scale
    by_cases h : row.saturationFactor band.lower = 1
    · simp only [h,↓reduceIte,Real.sq_sqrt (by positivity : (0:ℝ) ≤ row.low/262144)]
      exact le_rfl
    · simp only [h,↓reduceIte]
      exact (le_div_iff₀' (by norm_num : (0:ℝ)<262144)).mpr hrow.2.le
  apply short_edge_coverage Q (hb'.trans C.classes.hrR.le) _ _ (by positivity) _ hfan
  · intro i hi
    let k : C.relevant := ⟨i,mem_union_right _ hi⟩
    refine ⟨.inl k,(hc k).1,?_⟩
    rw [(hc k).2]
    simp [(mem_filter.mp hi).2, k]
  · unfold Row.uLower
    exact le_add_of_nonneg_right (by positivity)
  · rw [hscale]
    apply le_trans _ (Row.short_limit hb hband hr hv hv')
    have hu : 0 ≤ (row.uLower:ℝ) := by unfold Row.uLower; positivity
    exact pow_le_pow_left₀ (add_nonneg C.classes.hR.le (mul_nonneg hu (Real.sqrt_nonneg _)))
      (add_le_add_right (mul_le_mul_of_nonneg_left hlow hu) _) 2
  · unfold Row.credit
    positivity

theorem Row.saturationFactor_bounds (row : Row) (L : ℕ) :
    0 < (row.saturationFactor L : ℝ) ∧ (row.saturationFactor L : ℝ) ≤ 1 := by
  unfold Row.saturationFactor
  split_ifs <;> norm_num

theorem Row.saturation_radius_bounds {band : Band} {row : Row}
    (hcheck : row.check band.upper band.gamma band.gap = true)
    {r : ℝ} (hr : 0 < r) (hrow : row.Contains (r^2)) :
    let t := row.saturationRadius band.lower r
    0 < t ∧ t ≤ r := by
  have hf := row.saturationFactor_bounds band.lower
  simp only [Row.check,decide_eq_true_eq] at hcheck
  have hv : 0 < (row.low/262144 : ℝ) := by
    have h : 0 < (row.low/262144 : ℚ) :=
      (pow_pos hcheck.2.1 2).trans_le hcheck.2.2.1
    have h' := Rat.cast_lt (K := ℝ) |>.mpr h
    push_cast at h'
    exact h'
  have hs : Real.sqrt (row.low/262144 : ℝ) ≤ r := by
    rw [Real.sqrt_le_iff]
    exact ⟨hr.le,(div_le_iff₀' (by norm_num : (0:ℝ)<262144)).mpr hrow.1⟩
  unfold Row.saturationRadius Row.scale
  split
  · exact ⟨mul_pos hf.1 (Real.sqrt_pos.mpr hv),
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) hf.2).trans hs⟩
  · exact ⟨mul_pos hf.1 hr, mul_le_of_le_one_left hr.le hf.2⟩

end
end GlobalOptimality.FinalDensity

