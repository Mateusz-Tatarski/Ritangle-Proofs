import GlobalOptimality.SupportGeometry

/-! # The physical angles in a support triangulation

At any centre the angle sectors of the incident triangles cover the
unit disc up to null sets. The exact sum of their angles implies that
the open sectors do not overlap.
-/

namespace GlobalOptimality.SupportedPacking
open Set Real EuclideanGeometry MeasureTheory
open scoped ENNReal
noncomputable section

variable {A : Arrangement} {ι : Type} (P : SupportedPacking A ι) [Fintype ι]

def edgeVec (j : P.Incidence) : ℂ := P.position j.second - P.position j.first
def nextVec (j : P.Incidence) : ℂ := P.position j.third - P.position j.first

omit [Fintype ι] in
theorem edge_ne_zero (j : P.Incidence) : P.edgeVec j ≠ 0 :=
  sub_ne_zero.mpr (P.position_ne (P.corner_active j.corner).2.2.2.1.symm)

omit [Fintype ι] in
theorem next_ne_zero (j : P.Incidence) : P.nextVec j ≠ 0 :=
  sub_ne_zero.mpr (P.position_ne (P.corner_active j.corner).2.2.2.2.1.symm)

omit [Fintype ι] in
theorem corner_angle_arg (j : P.Incidence) :
    P.cornerAngle j = Complex.arg (P.nextVec j / P.edgeVec j) :=
  arg_angle (P.edge_ne_zero j) (P.next_ne_zero j) (P.corner_positive j.corner)

omit [Fintype ι] in
theorem corner_angle_range (j : P.Incidence) : P.cornerAngle j ∈ Ioo 0 π := by
  rw [P.corner_angle_arg]
  have h : 0 < (P.nextVec j / P.edgeVec j).im := by
    rw [Complex.div_im,← sub_div]
    apply div_pos _ (Complex.normSq_pos.mpr (P.edge_ne_zero j))
    have h₁ : 0 < det (P.edgeVec j) (P.nextVec j) := P.corner_positive j.corner
    unfold det at h₁
    linarith
  exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) (fun he =>
    h.ne (Complex.arg_eq_zero_iff.mp he.symm).2.symm),
    lt_of_le_of_ne (Complex.arg_le_pi _) (fun he => h.ne (Complex.arg_eq_pi_iff.mp he).2.symm)⟩

/-- One step around a centre takes the preceding edge of the current
triangle and passes through it to the neighbouring triangle. -/
def nextCorner : P.Incidence ≃ P.Incidence :=
  ((Equiv.refl P.Face).prodCongr (Equiv.addRight 2)).trans P.pairing

theorem next_corner_edge (j : P.Incidence) :
    (P.nextCorner j).first.1 = j.first.1 ∧ P.edgeVec (P.nextCorner j) = P.nextVec j := by
  let k : P.Incidence := (j.1,j.2+2)
  have h : k.first = j.third := rfl
  have h' : k.second = j.first := by
    change j.1.corner (j.2+2+1) = j.1.corner j.2
    rw [add_assoc, show (2:Fin 3)+1 = 0 by rfl,add_zero]
  have ha := P.pairing_first k
  have hb := P.pairing_second k
  rw [h'] at ha
  rw [h] at hb
  change (P.pairing k).first.1 = j.first.1 ∧
    P.position (P.pairing k).second - P.position (P.pairing k).first =
      P.position j.third - P.position j.first
  have hq := congrArg (fun a : Address ι => a.1) ha
  refine ⟨hq,?_⟩
  rw [← ha,← hb,P.position_shift,P.position_shift,add_sub_add_left_eq_sub]

def cornerSet (i : ι) : Finset P.Incidence := by
  classical
  exact Finset.univ.filter fun j => j.first.1 = i

theorem corner_mem (j : P.Incidence) (i : ι) : j ∈ P.cornerSet i ↔ j.first.1 = i := by
  classical
  simp [cornerSet]

theorem corner_sum (i : ι) : (∑ j ∈ P.cornerSet i, P.cornerAngle j) = 2*π := by
  classical
  rw [cornerSet,Finset.sum_filter]
  exact P.turn_sum i

theorem corner_nonempty (i : ι) : (P.cornerSet i).Nonempty := by
  by_contra hn
  have h := P.corner_sum i
  rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at h
  linarith [pi_pos]

theorem corner_next {j : P.Incidence} {i : ι} (hj : j ∈ P.cornerSet i) :
    P.nextCorner j ∈ P.cornerSet i :=
  (P.corner_mem _ _).mpr ((P.next_corner_edge j).1.trans ((P.corner_mem _ _).mp hj))

theorem corner_prev {j : P.Incidence} {i : ι} (hj : j ∈ P.cornerSet i) :
    (P.nextCorner).symm j ∈ P.cornerSet i := by
  have h := (P.next_corner_edge ((P.nextCorner).symm j)).1
  rw [Equiv.apply_symm_apply] at h
  exact (P.corner_mem _ _).mpr (h.symm.trans ((P.corner_mem _ _).mp hj))

theorem edge_arg_step (j : P.Incidence) {x : ℂ} (hx : x ≠ 0)
    (h : Complex.arg (P.edgeVec j / x) + P.cornerAngle j ≤ π) :
    Complex.arg (P.edgeVec (P.nextCorner j) / x) = Complex.arg (P.edgeVec j / x) + P.cornerAngle j := by
  have hb := (P.corner_angle_range j).1
  have hq := Complex.neg_pi_lt_arg (P.edgeVec j / x)
  rw [P.corner_angle_arg] at h hb ⊢
  have hm := Complex.arg_mul (div_ne_zero (P.edge_ne_zero j) hx)
    (div_ne_zero (P.next_ne_zero j) (P.edge_ne_zero j)) ⟨by linarith,h⟩
  rw [show (P.edgeVec j / x) * (P.nextVec j / P.edgeVec j) = P.nextVec j / x by
    field_simp [P.edge_ne_zero j]] at hm
  rw [(P.next_corner_edge j).2]
  exact hm

theorem edge_arg_cross (j : P.Incidence) {x : ℂ} (_hx : x ≠ 0)
    (h : π < Complex.arg (P.edgeVec j / x) + P.cornerAngle j) :
    Complex.arg (P.edgeVec (P.nextCorner j) / x) = Complex.arg (P.edgeVec j / x) + P.cornerAngle j - 2*π := by
  rw [P.corner_angle_arg] at h ⊢
  have hm := Complex.arg_mul_of_pi_lt h
  rw [show (P.edgeVec j / x) * (P.nextVec j / P.edgeVec j) = P.nextVec j / x by
    field_simp [P.edge_ne_zero j]] at hm
  rw [(P.next_corner_edge j).2]
  exact hm

theorem corner_cover (i : ι) {x : ℂ} (hx : x ≠ 0)
    (h : ∀ j ∈ P.cornerSet i, Complex.arg (P.edgeVec j / x) ≠ 0) :
    ∃ j ∈ P.cornerSet i, Complex.arg (x / P.edgeVec j) ∈ Ioo 0 (P.cornerAngle j) := by
  classical
  let S := P.cornerSet i
  let b := fun j => Complex.arg (P.edgeVec j / x)
  have hneg : ∃ j ∈ S, b j < 0 := by
    by_contra! hn
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S b (P.corner_nonempty i)
    have hk := P.corner_next hj
    have hmax' := hmax _ hk
    have hp := (P.corner_angle_range j)
    rcases le_or_gt (b j + P.cornerAngle j) π with h₁|h₁
    · have h₂ := P.edge_arg_step j hx h₁
      unfold b at hmax'
      linarith [hp.1]
    · have h₂ := P.edge_arg_cross j hx h₁
      have h₃ := hn _ hk
      unfold b at h₃
      linarith [hp.2,Complex.arg_le_pi (P.edgeVec j / x)]
  let J := S.filter (fun j => b j < 0)
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image J b
    (by obtain ⟨j,hj,hj'⟩ := hneg; exact ⟨j,Finset.mem_filter.mpr ⟨hj,hj'⟩⟩)
  obtain ⟨hj,hb⟩ := Finset.mem_filter.mp hj
  have hk := P.corner_next hj
  have ha := P.edge_arg_step j hx (by unfold b at hb; linarith [(P.corner_angle_range j).2])
  have hp : 0 < b (P.nextCorner j) := by
    apply lt_of_le_of_ne _ (Ne.symm (h _ hk))
    by_contra! hn
    have h₁ := hmax _ (Finset.mem_filter.mpr ⟨hk,hn⟩)
    unfold b at h₁
    linarith [(P.corner_angle_range j).1]
  have he : Complex.arg (x / P.edgeVec j) = -b j := by
    have h₁ : Complex.arg (x/P.edgeVec j) = -(P.edgeVec j / x).arg := by
      rw [← Complex.arg_coe_angle_toReal_eq_arg,Complex.arg_div_coe_angle hx (P.edge_ne_zero j),
        ← neg_sub,← Complex.arg_div_coe_angle (P.edge_ne_zero j) hx,← Real.Angle.coe_neg]
      exact Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ⟨by
        unfold b at hb; linarith [pi_pos],by linarith [Complex.neg_pi_lt_arg (P.edgeVec j / x)]⟩
    exact h₁
  refine ⟨j,hj,?_⟩
  rw [he]
  unfold b at hp hb ⊢
  exact ⟨by linarith,by linarith⟩

def cornerSector (j : P.Incidence) : Set ℂ :=
  {x | ‖x‖ ∈ Ioc 0 1 ∧ Complex.arg (x / P.edgeVec j) ∈ Ioo 0 (P.cornerAngle j)}

omit [Fintype ι] in
theorem sector_measurable (j : P.Incidence) : MeasurableSet (P.cornerSector j) :=
  (measurableSet_Ioc.preimage continuous_norm.measurable).inter
    (measurableSet_Ioo.preimage (Complex.measurable_arg.comp (measurable_id.div_const _)))

omit [Fintype ι] in
theorem sector_volume (j : P.Incidence) :
    volume (P.cornerSector j) = ENNReal.ofReal (P.cornerAngle j/2) := by
  let v := P.edgeVec j
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (P.edge_ne_zero j)
  let u := v / (‖v‖:ℂ)
  have hu : ‖u‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv,div_self hv.ne']
  have h : P.cornerSector j = (fun z => z/u) ⁻¹' unitAngularSector 0 (P.cornerAngle j) := by
    ext x
    change (‖x‖ ∈ Ioc 0 1 ∧ Complex.arg (x/v) ∈ Ioo 0 (P.cornerAngle j)) ↔
      (‖x/u‖ ∈ Ioc 0 1 ∧ Complex.arg (x/u) ∈ Ioo 0 (P.cornerAngle j))
    rw [norm_div,hu,div_one]
    have he : x/u = (‖v‖:ℂ)*(x/v) := by unfold u; field_simp
    rw [he,Complex.arg_ofReal_mul hv]
  rw [h,(sector_measure hu).measure_preimage (unitAngularSector_measurable _ _).nullMeasurableSet,
    unitAngularSector_volume (neg_nonpos.mpr pi_pos.le) (P.corner_angle_range j).2.le
      (P.corner_angle_range j).1.le,sub_zero]

theorem corner_cover_ae (i : ι) :
    Metric.closedBall (0:ℂ) 1 ≤ᵐ[volume] ⋃ j ∈ P.cornerSet i, P.cornerSector j := by
  let S := P.cornerSet i
  let T := fun j => {x : ℂ | Complex.arg (P.edgeVec j / x) = 0}
  have hT : volume (⋃ j ∈ S, T j) = 0 := by
    apply le_antisymm ((measure_biUnion_finset_le S T).trans (le_of_eq ?_)) bot_le
    apply Finset.sum_eq_zero
    intro j _
    apply measure_mono_null _ (through_line_null 0 (P.edgeVec j))
    intro x hx
    by_cases hz : x = 0
    · exact ⟨0, by simp [hz]⟩
    have he : Complex.arg (P.edgeVec j / x) = 0 := hx
    have h₁ := Complex.norm_mul_exp_arg_mul_I (P.edgeVec j / x)
    rw [he,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at h₁
    have hr : ‖P.edgeVec j / x‖ ≠ 0 := norm_ne_zero_iff.mpr (div_ne_zero (P.edge_ne_zero j) hz)
    refine ⟨‖P.edgeVec j / x‖⁻¹,?_⟩
    rw [Complex.ofReal_inv, h₁,zero_add,sub_zero]
    field_simp [P.edge_ne_zero j]
  have hnull : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ ⋃ j ∈ S, T j := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hT
  have hzero : ∀ᵐ x ∂(volume : Measure ℂ), x ≠ 0 := by rw [ae_iff];simp
  filter_upwards [hnull,hzero] with x hx hx' hx''
  obtain ⟨j,hj,hj'⟩ := P.corner_cover i hx' (fun j hj he => hx (mem_iUnion₂.mpr ⟨j,hj,he⟩))
  exact mem_iUnion₂.mpr ⟨j,hj,⟨norm_pos_iff.mpr hx',by simpa [Metric.mem_closedBall] using hx''⟩,hj'⟩

theorem sector_sum (i : ι) :
    volume (⋃ j ∈ P.cornerSet i, P.cornerSector j) = ∑ j ∈ P.cornerSet i, volume (P.cornerSector j) := by
  have hsub : (⋃ j ∈ P.cornerSet i, P.cornerSector j) ⊆ Metric.closedBall (0:ℂ) 1 := by
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp hx
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact hj.1.2)
  have h := le_antisymm (measure_mono hsub) (measure_mono_ae (P.corner_cover_ae i))
  rw [h,Achievability.metric_closedBall_area _ zero_le_one,one_pow,mul_one,
    Finset.sum_congr rfl (fun j _ => P.sector_volume j),← ENNReal.ofReal_sum_of_nonneg
      (fun j _ => div_nonneg (P.corner_angle_range j).1.le (by norm_num)), ← Finset.sum_div,
    P.corner_sum, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

/-- Two different triangles at the same physical centre have no
common interior direction. -/
theorem sector_disjoint {j k : P.Incidence} (h : j.first.1 = k.first.1) (hne : j ≠ k) :
    Disjoint (P.cornerSector j) (P.cornerSector k) := by
  classical
  let I := P.cornerSet j.first.1
  let S := P.cornerSector
  have hj : j ∈ I := (P.corner_mem _ _).mpr rfl
  have hk : k ∈ I := (P.corner_mem _ _).mpr h.symm
  let R := (I.erase j).erase k
  have he : (⋃ i ∈ I, S i) = (S j ∪ S k) ∪ ⋃ i ∈ R, S i := by
    have h₁ : k ∈ I.erase j := Finset.mem_erase.mpr ⟨hne.symm,hk⟩
    rw [← Finset.insert_erase hj,← Finset.insert_erase h₁]
    simp only [Finset.set_biUnion_insert]
    exact (Set.union_assoc _ _ _).symm
  have hsum : (∑ i ∈ I, volume (S i)) = volume (S j) + volume (S k) + ∑ i ∈ R, volume (S i) := by
    rw [← Finset.add_sum_erase I _ hj,
      ← Finset.add_sum_erase (I.erase j) _ (Finset.mem_erase.mpr ⟨hne.symm,hk⟩)]
    exact (add_assoc _ _ _).symm
  have hv : volume (⋃ i ∈ I, S i) + volume (S j ∩ S k) ≤ volume (⋃ i ∈ I, S i) := by
    calc
      _ ≤ volume (S j ∪ S k) + ∑ i ∈ R, volume (S i) + volume (S j ∩ S k) :=
        add_le_add_left (he.symm ▸ ((measure_union_le _ _).trans
          (add_le_add_right (measure_biUnion_finset_le R S) _))) _
      _ = volume (S j) + volume (S k) + ∑ i ∈ R, volume (S i) := by
        rw [add_right_comm,measure_union_add_inter _ (P.sector_measurable _)]
      _ = _ := hsum.symm.trans (P.sector_sum _).symm
  have hfinite : volume (⋃ i ∈ I, S i) ≠ ⊤ := by
    rw [show volume (⋃ i ∈ I, S i) = ∑ i ∈ I, volume (S i) from P.sector_sum _]
    exact ENNReal.sum_ne_top.mpr fun i _ => by rw [P.sector_volume]; exact ENNReal.ofReal_ne_top
  have hnull : volume (S j ∩ S k) = 0 := by
    exact le_antisymm ((ENNReal.add_le_add_iff_left hfinite).mp (by simpa using hv)) bot_le
  rw [Set.disjoint_left]
  intro z hz hz'
  let Q := fun i : P.Incidence =>
    {w : ℂ | ‖w‖ ∈ Ioo 0 1 ∧ Complex.arg (w / P.edgeVec i) ∈ Ioo 0 (P.cornerAngle i)}
  have hQ (i : P.Incidence) : IsOpen (Q i) := by
    have hc : Continuous (fun w : ℂ => w / P.edgeVec i) := continuous_id.div_const _
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    have ha := hw.2
    have hp : w / P.edgeVec i ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_arg]
      exact ⟨ne_of_lt (ha.2.trans (P.corner_angle_range i).2),
        div_ne_zero (norm_pos_iff.mp hw.1.1) (P.edge_ne_zero i)⟩
    have harg : ContinuousAt (fun y => Complex.arg (y / P.edgeVec i)) w :=
      (Complex.continuousAt_arg hp).comp (f := fun y => y / P.edgeVec i) (hc.continuousAt (x := w))
    exact Filter.inter_mem ((isOpen_Ioo.preimage continuous_norm).mem_nhds hw.1)
      (harg (isOpen_Ioo.mem_nhds ha))
  have hsub (i : P.Incidence) : Q i ⊆ S i := fun _ hx => ⟨⟨hx.1.1,hx.1.2.le⟩,hx.2⟩
  have hmem (i : P.Incidence) (hi : z ∈ S i) : (1/2:ℂ)*z ∈ Q i := by
    refine ⟨?_,?_⟩
    · rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      exact ⟨by have h := hi.1.1; positivity,by linarith [hi.1.2]⟩
    · rw [mul_div_assoc, show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
        Complex.arg_ofReal_mul (by norm_num : (0:ℝ) < 1/2)]
      exact hi.2
  have hpos := ((hQ j).inter (hQ k)).measure_pos volume ⟨_,hmem j hz,hmem k hz'⟩
  exact hpos.ne' (measure_mono_null (inter_subset_inter (hsub j) (hsub k)) hnull)

end
end GlobalOptimality.SupportedPacking

