module

public import Ritangle2020.PathIntegral
public import Ritangle2020.Cycles

@[expose] public section

/-! The counterclockwise parametrisation of the rectangle walls, starting
at the lower left corner. An interval may wrap past the starting point. -/
namespace Ritangle2020
open Set Excursions MeasureTheory
noncomputable section

def frame (a t : ℝ) : Plane := if t ≤ 4 then wall a t else wall a (t-4)

theorem wall_closed (a : ℝ) : wall a 0 = wall a 4 := by
  obtain ⟨hx,hy⟩ := (wall_values a 0).1 le_rfl zero_le_one
  obtain ⟨hx',hy'⟩ := (wall_values a 4).2.2.2 (by norm_num) le_rfl
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hx.trans (by rw [mul_zero,← hx']; rfl)
  · exact hy.trans (hy'.trans (sub_self _)).symm

theorem frame_first (a : ℝ) {s : ℝ} (hs : s ≤ 4) : frame a s = wall a s := ite_eq_left hs

theorem frame_second (a : ℝ) {s : ℝ} (hs : 4 ≤ s) : frame a s = wall a (s-4) := by
  rcases hs.eq_or_lt with rfl|h
  · rw [frame_first _ le_rfl,sub_self,wall_closed]
  · exact ite_eq_right h.not_ge

theorem frame_period (a : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 4) :
    frame a (s+4) = frame a s := by
  rw [frame_second _ (by linarith [hs.1]),frame_first _ hs.2,add_sub_cancel_right]

theorem frame_lip {a : ℝ} (ha : 1 ≤ a) :
    LipschitzWith ⟨a+1,by linarith⟩ (frame a) := by
  have h := wall_lip ha
  apply LipschitzWith.of_dist_le_mul
  intro s t
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm,dist_comm s t]
    exact this t s (le_of_not_ge hst)
  rcases le_total t 4 with ht|ht
  · rw [frame_first _ (hst.trans ht),frame_first _ ht]
    exact h.dist_le_mul s t
  rcases le_total 4 s with hs|hs
  · rw [frame_second _ hs,frame_second _ ht]
    simpa [Real.dist_eq] using h.dist_le_mul (s-4) (t-4)
  rw [frame_first _ hs,frame_second _ ht]
  have h₁ := h.dist_le_mul s 4
  have h₂ := h.dist_le_mul 0 (t-4)
  rw [Real.dist_eq,abs_of_nonpos (by linarith : s-4 ≤ 0)] at h₁
  rw [Real.dist_eq,abs_of_nonpos (by linarith : 0-(t-4) ≤ 0),wall_closed] at h₂
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hst)]
  linarith [dist_triangle (wall a s) (wall a 4) (wall a (t-4))]

theorem frame_inj {a : ℝ} (ha : 1 ≤ a) {s t : ℝ} (hs : 0 ≤ s)
    (ht : t < s + 4) (ht' : t ≤ 8) (hst : s ≤ t)
    (he : frame a s = frame a t) : s = t := by
  rcases hst.eq_or_lt with e|hst
  · exact e
  by_cases h : t < 4
  · rw [frame_first _ (hst.le.trans h.le),frame_first _ h.le] at he
    exact wall_inj ha ⟨hs,hst.trans h⟩ ⟨hs.trans hst.le,h⟩ he
  have h' := le_of_not_gt h
  by_cases h₁ : 4 ≤ s
  · rw [frame_second _ h₁,frame_second _ h'] at he
    rcases ht'.eq_or_lt with e|e
    · have hs' : s > 4 := by linarith
      rw [e,show (8:ℝ)-4 = 4 by norm_num,← wall_closed] at he
      have eq := wall_inj ha ⟨by linarith,by linarith⟩ ⟨le_rfl,by norm_num⟩ he
      linarith
    · have eq := wall_inj ha ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ he
      linarith
  rw [frame_first _ (le_of_not_ge h₁),frame_second _ h'] at he
  have eq := wall_inj ha ⟨hs,lt_of_not_ge h₁⟩ ⟨by linarith,by linarith⟩ he
  linarith

theorem frame_mem {a : ℝ} (ha : 1 ≤ a) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 8) :
    frame a s ∈ frontier (rectangle a) := by
  rw [← wall_image ha]
  rcases le_total s 4 with h|h
  · exact ⟨s,⟨hs.1,h⟩,(frame_first a h).symm⟩
  · exact ⟨s-4,⟨by linarith,by linarith [hs.2]⟩,(frame_second a h).symm⟩

theorem frame_param {a : ℝ} (ha : 1 ≤ a) {p : Plane} (hp : p ∈ frontier (rectangle a)) :
    ∃! t : ℝ, t ∈ Ico 0 4 ∧ frame a t = p := by
  obtain ⟨t,ht,e⟩ := (wall_image ha).symm ▸ hp
  have h : ∃ u : ℝ, u ∈ Ico 0 4 ∧ frame a u = p := by
    rcases ht.2.eq_or_lt with h|h
    · exact ⟨0,⟨le_rfl,by norm_num⟩,by rw [frame_first _ (by norm_num),wall_closed,← h,e]⟩
    · exact ⟨t,⟨ht.1,h⟩,by rw [frame_first _ h.le,e]⟩
  obtain ⟨u,hu,he⟩ := h
  refine ⟨u,⟨hu,he⟩,fun v hv => ?_⟩
  rw [← he,frame_first _ hu.2.le,frame_first _ hv.1.2.le] at hv
  exact wall_inj ha hv.1 hu hv.2

/-- An increasing traversal of an interval of the wall parameter. -/
def wallPath {a : ℝ} (ha : 1 ≤ a) (s t : ℝ) : Curve where
  f := fun r => frame a (s+(t-s)*r)
  K := (⟨a+1,by linarith⟩ : NNReal) * (⟨|t-s|,abs_nonneg _⟩ : NNReal)
  lip := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r q u v
    refine ((frame_lip ha).dist_le_mul _ _).trans ?_
    change (a+1)*_ ≤ (a+1)*|t-s| * dist r u
    rw [mul_assoc]
    rw [Real.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul]

variable {a s t : ℝ} (ha : 1 ≤ a)

@[simp] theorem wallPath_start : (wallPath ha s t).start = frame a s := by
  simp [wallPath,Curve.start]

@[simp] theorem wallPath_finish : (wallPath ha s t).finish = frame a t := by
  simp [wallPath,Curve.finish]

theorem wallPath_trace (hst : s < t) :
    (wallPath ha s t).trace = frame a '' Icc s t := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨s+(t-s)*u,⟨by nlinarith [hu.1],by nlinarith [hu.2]⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    refine ⟨(u-s)/(t-s),⟨div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hst.le),
      (div_le_one (sub_pos.mpr hst)).mpr (sub_le_sub_right hu.2 s)⟩,?_⟩
    simp [wallPath,mul_div_cancel₀ _ (sub_pos.mpr hst).ne']

theorem wallPath_core (hst : s < t) :
    (wallPath ha s t).core = frame a '' Ioo s t := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨s+(t-s)*u,⟨by nlinarith [hu.1],by nlinarith [hu.2]⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    refine ⟨(u-s)/(t-s),⟨div_pos (sub_pos.mpr hu.1) (sub_pos.mpr hst),
      (div_lt_one (sub_pos.mpr hst)).mpr (sub_lt_sub_right hu.2 s)⟩,?_⟩
    simp [wallPath,mul_div_cancel₀ _ (sub_pos.mpr hst).ne']

theorem wallPath_simple (hs : 0 ≤ s) (hst : s < t) (ht : t < s + 4) (ht' : t ≤ 8) :
    InjOn (wallPath ha s t).f (Icc 0 1) := by
  intro u hu v hv e
  wlog huv : u ≤ v generalizing u v
  · exact (this hv hu e.symm (le_of_not_ge huv)).symm
  have h := frame_inj ha (show 0 ≤ s+(t-s)*u by nlinarith [hu.1])
    (show s+(t-s)*v < s+(t-s)*u+4 by nlinarith [hu.1,hv.2])
    (show s+(t-s)*v ≤ 8 by nlinarith [hv.2])
    (show s+(t-s)*u ≤ s+(t-s)*v by nlinarith) e
  exact mul_left_cancel₀ (sub_pos.mpr hst).ne' (add_left_cancel h)

theorem wallPath_subset (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 8) :
    (wallPath ha s t).trace ⊆ frontier (rectangle a) := by
  rw [wallPath_trace ha hst]
  rintro _ ⟨u,hu,rfl⟩
  exact frame_mem ha ⟨hs.trans hu.1,hu.2.trans ht⟩

theorem wallPath_pair (hs : s ∈ Ico (0:ℝ) 4) (hst : s < t) (ht : t < s+4) :
    (wallPath ha s t).trace ∪ (wallPath ha t (s+4)).trace = frontier (rectangle a) ∧
    Disjoint (wallPath ha s t).core (wallPath ha t (s+4)).trace := by
  have hs' : s+4 ≤ 8 := by linarith [hs.2]
  constructor
  · apply Subset.antisymm (union_subset (wallPath_subset ha hs.1 hst (ht.le.trans hs'))
      (wallPath_subset ha (hs.1.trans hst.le) ht hs'))
    rw [wallPath_trace ha hst,wallPath_trace ha ht,← image_union,Icc_union_Icc_eq_Icc hst.le ht.le]
    intro p hp
    obtain ⟨u,⟨hu,he⟩,_⟩ := frame_param ha hp
    by_cases h : s ≤ u
    · exact ⟨u,⟨h,by linarith [hu.2,hs.1]⟩,he⟩
    · exact ⟨u+4,⟨by linarith [hu.1,hs.2],by linarith⟩,
        (frame_period a (Ico_subset_Icc_self hu)).trans he⟩
  · rw [wallPath_core ha hst,wallPath_trace ha ht,disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    exact (hu.2.trans_le hv.1).ne (frame_inj ha (hs.1.trans hu.1.le)
      (by linarith [hu.1,hv.2]) (hv.2.trans hs') (hu.2.le.trans hv.1) he.symm)

/-- Primitive for y dx along the wall. Only horizontal motion on
the top wall contributes. -/
def wallPrimitive (a r : ℝ) :=
  -a * (max 0 (min 1 (r-2)) + max 0 (min 1 (r-6)))

theorem wallPrimitive_lip (a : ℝ) : LipschitzWith (2 * ‖a‖₊) (wallPrimitive a) := by
  have f (b : ℝ) : LipschitzWith 1 (fun x : ℝ => max 0 (min 1 (x-b))) := by
    have h : LipschitzWith 1 (fun x : ℝ => x-b) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp [Real.dist_eq]
    exact (h.const_min 1).const_max 0
  have h := (f 2).add (f 6)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h' := h.dist_le_mul x y
  simp only [NNReal.coe_add,NNReal.coe_one,Real.dist_eq] at h'
  simp only [wallPrimitive,Real.dist_eq,← mul_sub,abs_mul,abs_neg,NNReal.coe_mul,
    NNReal.coe_ofNat,coe_nnNorm,Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_left h' (abs_nonneg a)]

theorem wallPrimitive_period (a : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 4) :
    wallPrimitive a (u+4) = wallPrimitive a u - a := by
  unfold wallPrimitive
  rw [min_eq_left (by linarith [hu.1] : 1 ≤ u+4-2),max_eq_right zero_le_one,
    min_eq_right (by linarith [hu.2] : u-6 ≤ 1),max_eq_left (by linarith [hu.2] : u-6 ≤ 0),
    show u+4-6=u-2 by ring]
  ring

theorem wallPrimitive_eq (a r : ℝ) :
    (0 ≤ r → r ≤ 2 → wallPrimitive a r = 0) ∧
    (2 ≤ r → r ≤ 3 → wallPrimitive a r = -a*(r-2)) ∧
    (3 ≤ r → r ≤ 6 → wallPrimitive a r = -a) ∧
    (6 ≤ r → r ≤ 7 → wallPrimitive a r = -a*(r-2-3)) ∧
    (7 ≤ r → r ≤ 8 → wallPrimitive a r = -2*a) := by
  unfold wallPrimitive
  refine ⟨fun h h' => ?_,fun h h' => ?_,fun h h' => ?_,fun h h' => ?_,fun h h' => ?_⟩
  · rw [min_eq_right (by linarith : r-2 ≤ 1),min_eq_right (by linarith : r-6 ≤ 1),
      max_eq_left (by linarith : r-2 ≤ 0),max_eq_left (by linarith : r-6 ≤ 0)]
    ring
  · rw [min_eq_right (by linarith : r-2 ≤ 1),min_eq_right (by linarith : r-6 ≤ 1),
      max_eq_right (by linarith : 0 ≤ r-2),max_eq_left (by linarith : r-6 ≤ 0)]
    ring
  · rw [min_eq_left (by linarith : 1 ≤ r-2),min_eq_right (by linarith : r-6 ≤ 1),
      max_eq_right zero_le_one,max_eq_left (by linarith : r-6 ≤ 0)]
    ring
  · rw [min_eq_left (by linarith : 1 ≤ r-2),min_eq_right (by linarith : r-6 ≤ 1),
      max_eq_right zero_le_one,max_eq_right (by linarith : 0 ≤ r-6)]
    ring
  · rw [min_eq_left (by linarith : 1 ≤ r-2),min_eq_left (by linarith : 1 ≤ r-6),
      max_eq_right zero_le_one]
    ring

theorem wall_primitive_deriv (a : ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 4)
    (h₁ : u ≠ 1) (h₂ : u ≠ 2) (h₃ : u ≠ 3) :
    deriv (wallPrimitive a) u = wall a u 1 * deriv (fun r => wall a r 0) u := by
  rcases lt_or_gt_of_ne h₁ with h|h
  · have e₁ : wallPrimitive a =ᶠ[nhds u] (fun _ => (0:ℝ)) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds (show u ∈ Ioo (0:ℝ) 1 from ⟨hu.1,h⟩))
        fun r hr => (wallPrimitive_eq a r).1 hr.1.le (by linarith [hr.2])
    rw [e₁.deriv_eq,deriv_const,((wall_values a u).1 hu.1.le h.le).2,zero_mul]
  rcases lt_or_gt_of_ne h₂ with h'|h'
  · have e₁ : wallPrimitive a =ᶠ[nhds u] (fun _ => (0:ℝ)) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds (show u ∈ Ioo (1:ℝ) 2 from ⟨h,h'⟩))
        fun r hr => (wallPrimitive_eq a r).1 (by linarith [hr.1]) hr.2.le
    have e₂ : (fun r => wall a r 0) =ᶠ[nhds u] (fun _ => a) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds (show u ∈ Ioo (1:ℝ) 2 from ⟨h,h'⟩))
        fun r hr => ((wall_values a r).2.1 hr.1.le hr.2.le).1
    rw [e₁.deriv_eq,e₂.deriv_eq,deriv_const,deriv_const,mul_zero]
  rcases lt_or_gt_of_ne h₃ with h''|h''
  · have e₁ : wallPrimitive a =ᶠ[nhds u] (fun r => -a*(r-2)) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds (show u ∈ Ioo (2:ℝ) 3 from ⟨h',h''⟩))
        fun r hr => (wallPrimitive_eq a r).2.1 hr.1.le hr.2.le
    have e₂ : (fun r => wall a r 0) =ᶠ[nhds u] (fun r => a*(3-r)) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds (show u ∈ Ioo (2:ℝ) 3 from ⟨h',h''⟩))
        fun r hr => ((wall_values a r).2.2.1 hr.1.le hr.2.le).1
    rw [e₁.deriv_eq,e₂.deriv_eq,((wall_values a u).2.2.1 h'.le h''.le).2]
    rw [((hasDerivAt_id' u).sub_const 2 |>.const_mul (-a)).deriv,
      ((hasDerivAt_id' u).const_sub 3 |>.const_mul a).deriv]
    ring
  · have e₁ : wallPrimitive a =ᶠ[nhds u] (fun _ => -a) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds (show u ∈ Ioo (3:ℝ) 4 from ⟨h'',hu.2⟩))
        fun r hr => (wallPrimitive_eq a r).2.2.1 hr.1.le (by linarith [hr.2])
    have e₂ : (fun r => wall a r 0) =ᶠ[nhds u] (fun _ => (0:ℝ)) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds (show u ∈ Ioo (3:ℝ) 4 from ⟨h'',hu.2⟩))
        fun r hr => ((wall_values a r).2.2.2 hr.1.le hr.2.le).1
    rw [e₁.deriv_eq,e₂.deriv_eq,deriv_const,deriv_const,mul_zero]

theorem frame_primitive_deriv (a : ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 8)
    (hn : u ∉ ({1,2,3,4,5,6,7} : Set ℝ)) :
    deriv (wallPrimitive a) u = frame a u 1 * deriv (fun r => frame a r 0) u := by
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at hn
  rcases lt_or_gt_of_ne hn.2.2.2.1 with h|h
  · have he : (fun r => frame a r 0) =ᶠ[nhds u] (fun r => wall a r 0) :=
      (gt_mem_nhds h).mono (fun r hr => congrArg (fun x => x 0) (frame_first a hr.le))
    rw [he.deriv_eq,frame_first a h.le]
    exact wall_primitive_deriv a ⟨hu.1,h⟩ hn.1 hn.2.1 hn.2.2.1
  · have he : (fun r => frame a r 0) =ᶠ[nhds u] (fun r => wall a (r-4) 0) :=
      (lt_mem_nhds h).mono (fun r hr => congrArg (fun x => x 0) (frame_second a hr.le))
    have hψ : wallPrimitive a =ᶠ[nhds u] (fun r => wallPrimitive a (r-4) - a) := by
      filter_upwards [lt_mem_nhds h,gt_mem_nhds hu.2] with r hr hr'
      have h := wallPrimitive_period a (show r-4 ∈ Icc (0:ℝ) 4 from ⟨by linarith,by linarith⟩)
      rwa [sub_add_cancel] at h
    rw [he.deriv_eq,hψ.deriv_eq,frame_second a h.le,
      deriv_sub_const,deriv_comp_sub_const,deriv_comp_sub_const (fun r => wall a r 0) 4]
    apply wall_primitive_deriv a ⟨by linarith,by linarith [hu.2]⟩
    · exact fun e => hn.2.2.2.2.1 (by linarith)
    · exact fun e => hn.2.2.2.2.2.1 (by linarith)
    · exact fun e => hn.2.2.2.2.2.2 (by linarith)

theorem wallPath_moment (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 8) :
    (wallPath ha s t).moment = wallPrimitive a t - wallPrimitive a s := by
  let g := fun u : ℝ => s+(t-s)*u
  have hg : LipschitzWith ⟨t-s,sub_nonneg.mpr hst.le⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    change _ ≤ (t-s) * dist u v
    simp [g,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (sub_pos.mpr hst)]
  have hprim := (wallPrimitive_lip a).comp hg
  have hac := (hprim.lipschitzOnWith (s := uIcc 0 1)).absolutelyContinuousOnInterval
  have hdiff (f : ℝ → ℝ) (u : ℝ) : deriv (fun r => f (g r)) u = (t-s)*deriv f (g u) := by
    unfold g
    rw [deriv_comp_mul_left (t-s) (fun v => f (s+v)),deriv_comp_const_add]
    rfl
  have hfin : (g ⁻¹' ({1,2,3,4,5,6,7} : Set ℝ)).Finite := by
    have hi : Function.Injective g := fun x y h =>
      mul_left_cancel₀ (sub_pos.mpr hst).ne' (add_left_cancel h)
    exact (((((((finite_singleton _).insert _).insert _).insert _).insert _).insert _).insert _).preimage
      hi.injOn
  unfold Curve.moment armMoment
  calc
    _ = ∫ u in (0:ℝ)..1, deriv (wallPrimitive a ∘ g) u := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hfin.countable.ae_notMem volume,(countable_singleton (1:ℝ)).ae_notMem volume] with u hu hu' huv
      rw [uIoc_of_le zero_le_one] at huv
      have h : g u ∈ Ioo (0:ℝ) 8 := by
        dsimp [g]
        exact ⟨by nlinarith [huv.1],by nlinarith [lt_of_le_of_ne huv.2 (show u ≠ 1 from hu')]⟩
      change frame a (g u) 1 * deriv (fun r => frame a (g r) 0) u =
        deriv (fun r => wallPrimitive a (g r)) u
      rw [hdiff (fun x => frame a x 0),hdiff (wallPrimitive a),
        frame_primitive_deriv a h hu]
      ring
    _ = _ := by rw [hac.integral_deriv_eq_sub]; simp [g]

end
end Ritangle2020
