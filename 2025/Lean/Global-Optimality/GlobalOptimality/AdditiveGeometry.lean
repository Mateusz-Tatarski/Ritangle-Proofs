import GlobalOptimality.SupportedPacking

/-! # Additively weighted cells of a saturated disc packing

The radial comparison with another disc is positively homogeneous in the
displacement from the centre. The cell is the intersection of finitely
many sublevel sets of these functions. The active inequalities describe
empty support circles and determine the vertices of the diagram.
-/

namespace GlobalOptimality.SupportedPacking
open Set Metric
noncomputable section

variable {A : Arrangement} {ι : Type} (P : SupportedPacking A ι)

def clearance (a : Address ι) (z : ℂ) : ℝ := dist z (P.position a) - P.size a

def cell (a : Address ι) : Set ℂ :=
  {z | ∀ d, P.clearance a z ≤ P.clearance d z}

def active (z : ℂ) : Set (Address ι) := {a | z ∈ P.cell a}

theorem clearance_continuous (a : Address ι) : Continuous (P.clearance a) :=
  (continuous_id.dist continuous_const).sub continuous_const

theorem position_ne {a d : Address ι} (h : a ≠ d) : P.position a ≠ P.position d := by
  exact dist_pos.mp ((add_pos (P.size_pos a) (P.size_pos d)).trans_le (P.separate h))

theorem cell_closed (a : Address ι) : IsClosed (P.cell a) := by
  have h : P.cell a = ⋂ e, {z | P.clearance a z ≤ P.clearance e z} := by ext; simp [cell]
  rw [h]
  exact isClosed_iInter fun e => isClosed_le (P.clearance_continuous _) (P.clearance_continuous _)

theorem cell_clearance {a : Address ι} {z : ℂ} (hz : z ∈ P.cell a) :
    P.clearance a z < P.b := by
  apply P.support_radius
  intro d
  exact le_sub_iff_add_le.mp (hz d)

theorem cell_compact (a : Address ι) : IsCompact (P.cell a) := by
  apply (isCompact_closedBall (P.position a) (P.size a + P.b)).of_isClosed_subset (P.cell_closed a)
  intro z hz
  rw [mem_closedBall]
  have h := P.cell_clearance hz
  unfold clearance at h
  linarith

theorem ball_subset_cell (a : Address ι) :
    closedBall (P.position a) (P.size a) ⊆ P.cell a := by
  intro z hz d
  by_cases h : a = d
  · exact le_of_eq (by rw [h])
  have hs := P.separate h
  have ht := dist_triangle (P.position a) z (P.position d)
  rw [dist_comm (P.position a) z] at ht
  rw [mem_closedBall] at hz
  unfold clearance
  linarith

theorem strict_inside {a d : Address ι} (hne : a ≠ d) {z : ℂ}
    (hz : dist z (P.position a) < P.size a) : P.clearance a z < P.clearance d z := by
  have hs := P.separate hne
  have ht := dist_triangle (P.position a) z (P.position d)
  rw [dist_comm (P.position a) z] at ht
  unfold clearance
  linarith

theorem active_eq {a d : Address ι} {z : ℂ} (hz : z ∈ P.cell a) :
    d ∈ P.active z ↔ P.clearance a z = P.clearance d z := by
  constructor
  · intro hd
    exact le_antisymm (hz d) (hd a)
  · intro hd e
    rw [← hd]
    exact hz e

theorem support_of_tie {a d : Address ι} (hne : a ≠ d) {z : ℂ}
    (hz : z ∈ P.cell a) (hd : d ∈ P.active z) :
    0 ≤ P.clearance a z ∧ P.clearance a z < P.b ∧
    (∀ e, P.clearance a z + P.size e ≤ dist z (P.position e)) ∧
    (∀ e ∈ P.active z, dist z (P.position e) = P.size e + P.clearance a z) := by
  refine ⟨?_, P.cell_clearance hz, fun e => le_sub_iff_add_le.mp (hz e), ?_⟩
  · by_contra! h
    exact (P.strict_inside hne (sub_neg.mp h)).ne ((P.active_eq hz).mp hd)
  · intro e he
    rw [(P.active_eq hz).mp he]
    unfold clearance
    ring

/-- The squared radial comparison is equivalent to the unsquared one
because separation forces a strictly positive right side at equality. -/
def radial (a d : Address ι) (u : ℂ) : ℝ :=
  2 * (planeDot u (P.position d - P.position a) + (P.size d - P.size a) * ‖u‖)

def limit (a d : Address ι) : ℝ :=
  dist (P.position a) (P.position d) ^ 2 - (P.size d - P.size a) ^ 2

theorem limit_pos {a d : Address ι} (h : a ≠ d) : 0 < P.limit a d := by
  have hs := P.separate h
  have h₁ := P.size_pos a
  have h₂ := P.size_pos d
  unfold limit
  nlinarith only [hs,h₁,h₂,mul_pos h₁ h₂]

theorem radial_identity (a d : Address ι) (z : ℂ) :
    P.limit a d - P.radial a d (z - P.position a) =
      dist z (P.position d)^2 - (dist z (P.position a) + P.size d - P.size a)^2 := by
  have h := dist_sq_dot (z - P.position a) (P.position d - P.position a)
  rw [dist_eq_norm,sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,
    dist_comm (P.position d)] at h
  unfold limit radial
  rw [← dist_eq_norm]
  linarith

theorem radial_le (a d : Address ι) (z : ℂ) :
    P.clearance a z ≤ P.clearance d z ↔
      P.radial a d (z - P.position a) ≤ P.limit a d := by
  have h := P.radial_identity a d z
  have h₀ := dist_nonneg (x := z) (y := P.position d)
  unfold clearance
  constructor
  · intro h₁
    have h₂ : -(dist z (P.position d)) ≤ dist z (P.position a) + P.size d - P.size a := by
      by_cases hne : a = d
      · rw [hne]
        linarith
      have hs := P.separate hne
      have ht := dist_triangle (P.position a) z (P.position d)
      rw [dist_comm (P.position a) z] at ht
      linarith [P.size_pos d]
    nlinarith only [h,h₀,h₁,h₂]
  · intro h₁
    nlinarith only [h,h₀,h₁]

theorem radial_scale (a d : Address ι) (u : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    P.radial a d ((t:ℂ)*u) = t * P.radial a d u := by
  unfold radial
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  simp only [planeDot,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem radial_continuous (a d : Address ι) : Continuous (P.radial a d) := by
  unfold radial planeDot
  fun_prop

theorem radial_cell {a : Address ι} {z : ℂ} (hz : z ∈ P.cell a)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    P.position a + (t:ℂ)*(z-P.position a) ∈ P.cell a := by
  intro d
  apply (P.radial_le _ _ _).mpr
  rw [add_sub_cancel_left,P.radial_scale _ _ _ ht]
  have h := (P.radial_le _ _ _).mp (hz d)
  have h₁ : 0 ≤ P.limit a d := by
    by_cases hne : a = d
    · simp [hne,limit]
    · exact (P.limit_pos hne).le
  exact (mul_le_mul_of_nonneg_left h ht).trans (mul_le_of_le_one_left h₁ ht')

theorem finite_near (x : ℂ) (r : ℝ) :
    {a : Address ι | dist x (P.position a) ≤ r}.Finite := by
  classical
  obtain ⟨T,_,hT,hcov⟩ := (isCompact_closedBall x r).finite_cover_balls P.b_pos
  let S := {a : Address ι | dist x (P.position a) ≤ r}
  have h (a : S) : ∃ y : T, dist (P.position a) y < P.b := by
    have ha := hcov (mem_closedBall.mpr ((dist_comm _ _).trans_le a.property))
    simp only [mem_iUnion,mem_ball] at ha
    obtain ⟨y,hy,hy'⟩ := ha
    exact ⟨⟨y,hy⟩,hy'⟩
  let f := fun a : S => (h a).choose
  have hf : Function.Injective f := by
    intro a d he
    apply Subtype.ext
    by_contra hne
    have hsep := P.separate hne
    have ha := (h a).choose_spec
    have hd := (h d).choose_spec
    change dist (P.position a) (f a) < P.b at ha
    rw [he] at ha
    have ht := dist_triangle (P.position a) (f d) (P.position d)
    change dist (P.position d) (f d) < P.b at hd
    rw [dist_comm (f d : ℂ) (P.position d)] at ht
    change P.radius a.val.1 + P.radius d.val.1 ≤ _ at hsep
    linarith [P.radius_ge a.val.1, P.radius_ge d.val.1]
  let _ := hT.fintype
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

variable [Fintype ι]

theorem radius_bounded : ∃ R : ℝ, 0 ≤ R ∧ ∀ a, P.size a ≤ R := by
  let R := ∑ i, P.radius i
  have hr (i : ι) : 0 ≤ P.radius i := P.b_pos.le.trans (P.radius_ge i)
  exact ⟨R,Finset.sum_nonneg (fun i _ => hr i),
    fun a => Finset.single_le_sum (fun i _ => hr i) (Finset.mem_univ a.1)⟩

theorem finite_cell (a : Address ι) :
    ∃ F : Finset (Address ι), a ∉ F ∧
      P.cell a = {z | ∀ d ∈ F, P.clearance a z ≤ P.clearance d z} := by
  classical
  obtain ⟨R,hR,hmax⟩ := P.radius_bounded
  let L := P.size a + P.b
  let D := L + R + P.b
  let S := {d : Address ι | dist (P.position a) (P.position d) ≤ D}
  have hS : S.Finite := P.finite_near _ _
  let F := hS.toFinset.erase a
  have hF (d : Address ι) : d ∈ F ↔ d ≠ a ∧ dist (P.position a) (P.position d) ≤ D := by
    simp [F,hS.mem_toFinset,S]
  refine ⟨F,Finset.notMem_erase _ _,?_⟩
  ext z
  constructor
  · exact fun hz d _ => hz d
  · intro hz
    have hL : dist z (P.position a) < L := by
      by_contra! h
      have h₀ : 0 < L := add_pos (P.size_pos a) P.b_pos
      let t := L / dist z (P.position a)
      have ht : 0 < t := div_pos h₀ (h₀.trans_le h)
      have ht' : t ≤ 1 := (div_le_one (h₀.trans_le h)).mpr h
      let x := P.position a + (t:ℂ)*(z-P.position a)
      have hx : dist x (P.position a) = L := by
        rw [dist_eq_norm,show x - P.position a = _ from add_sub_cancel_left _ _,
          norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,← dist_eq_norm]
        exact div_mul_cancel₀ _ (h₀.trans_le h).ne'
      obtain ⟨i,g,hig⟩ := P.saturated x
      let d : Address ι := (i,g)
      have hd : dist x (P.position d) < P.b + P.size d := hig
      have hne : d ≠ a := by
        intro he
        rw [he,hx] at hd
        exact (by unfold L at hd; linarith : False)
      have hdist := dist_triangle (P.position a) x (P.position d)
      rw [dist_comm (P.position a) x,hx] at hdist
      have hm := (hF d).mpr ⟨hne,by unfold D; linarith [hmax d]⟩
      have hrad := (P.radial_le _ _ _).mp (hz d hm)
      have hcmp : P.clearance a x ≤ P.clearance d x := by
        apply (P.radial_le _ _ _).mpr
        unfold x
        rw [add_sub_cancel_left,P.radial_scale _ _ _ ht.le]
        exact (mul_le_mul_of_nonneg_left hrad ht.le).trans
          (mul_le_of_le_one_left (P.limit_pos hne.symm).le ht')
      unfold clearance at hcmp
      rw [hx] at hcmp
      unfold L at hcmp
      linarith
    intro d
    by_cases he : d = a
    · exact le_of_eq (by rw [he])
    by_cases hm : d ∈ F
    · exact hz d hm
    have hdist := dist_triangle (P.position a) z (P.position d)
    rw [dist_comm (P.position a) z] at hdist
    have hfar := lt_of_not_ge (fun h => hm ((hF d).mpr ⟨he,h⟩))
    unfold clearance
    unfold D at hfar
    unfold L at hfar hL
    linarith [hmax d]

theorem finite_active (z : ℂ) : (P.active z).Finite := by
  obtain ⟨R,_,hmax⟩ := P.radius_bounded
  apply (P.finite_near z (P.b + R)).subset
  intro a ha
  have h := P.cell_clearance ha
  unfold clearance at h
  exact (by linarith [hmax a] : dist z (P.position a) ≤ P.b + R)

theorem cell_cover (z : ℂ) : ∃ a, z ∈ P.cell a := by
  classical
  obtain ⟨R,_,hmax⟩ := P.radius_bounded
  let S := {a : Address ι | dist z (P.position a) ≤ P.b + R}
  have hS := P.finite_near z (P.b+R)
  obtain ⟨j,g,hjg⟩ := P.saturated z
  have hj : (j,g) ∈ hS.toFinset := hS.mem_toFinset.mpr
    (hjg.le.trans (add_le_add_right (hmax (j,g)) _))
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image hS.toFinset (fun d => P.clearance d z) ⟨_,hj⟩
  refine ⟨a,fun d => ?_⟩
  by_cases hd : d ∈ hS.toFinset
  · exact hmin d hd
  have hfar : P.b + R < dist z (P.position d) :=
    lt_of_not_ge (fun h => hd (hS.mem_toFinset.mpr h))
  apply (hmin (j,g) hj).trans
  unfold clearance
  change dist z (P.position (j,g)) < P.b + P.size (j,g) at hjg
  linarith [hmax d]

omit [Fintype ι] in
theorem radial_eq {a d : Address ι} (hne : a ≠ d) (z : ℂ) :
    P.clearance a z = P.clearance d z ↔
      P.radial a d (z - P.position a) = P.limit a d := by
  have h := P.radial_identity a d z
  have h₀ := dist_nonneg (x := z) (y := P.position d)
  have hs := P.separate hne
  have ht := dist_triangle (P.position a) z (P.position d)
  rw [dist_comm (P.position a) z] at ht
  unfold clearance
  constructor
  · intro he
    linarith only [h, congrArg (· ^ 2)
      (show dist z (P.position a) + P.size d - P.size a = dist z (P.position d) by linarith)]
  · intro he
    have hpos : 0 < dist z (P.position d) + (dist z (P.position a) + P.size d - P.size a) := by
      linarith [P.size_pos d]
    have hmul : (dist z (P.position d) + (dist z (P.position a) + P.size d - P.size a)) *
        (dist z (P.position d) - (dist z (P.position a) + P.size d - P.size a)) = 0 := by
      linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hpos.ne']

theorem interior_cell {a : Address ι} {z : ℂ} :
    z ∈ interior (P.cell a) ↔ ∀ d, a ≠ d → P.clearance a z < P.clearance d z := by
  constructor
  · intro hz d hne
    have h := interior_subset hz d
    apply lt_of_le_of_ne h
    intro he
    have hrad := (P.radial_eq hne z).mp he
    let f := fun t : ℝ => P.position a + (t:ℂ)*(z-P.position a)
    have hf : Continuous f :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h₁ : f 1 ∈ interior (P.cell a) := by simpa [f] using hz
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_interior.preimage hf).mem_nhds (show (1:ℝ) ∈ f ⁻¹' interior (P.cell a) from h₁))
    let t := 1 + δ/2
    have ht : 1 < t := by unfold t; linarith
    have ht' : t ∈ Metric.ball (1:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht)]
      unfold t
      linarith
    have hcmp : f t ∈ P.cell a := interior_subset (hball ht')
    have hle := (P.radial_le _ _ _).mp (hcmp d)
    unfold f at hle
    rw [add_sub_cancel_left,P.radial_scale _ _ _ (by linarith : 0 ≤ t),hrad] at hle
    exact (lt_mul_of_one_lt_left (P.limit_pos hne) ht).not_ge hle
  · intro h
    obtain ⟨F,ha,hF⟩ := P.finite_cell a
    let T := ⋂ d ∈ F, {x | P.clearance a x < P.clearance d x}
    have ho : IsOpen T := isOpen_biInter_finset fun _ _ =>
      isOpen_lt (P.clearance_continuous _) (P.clearance_continuous _)
    have hz : z ∈ T := mem_iInter₂.mpr fun d hd => h d (fun he => ha (he ▸ hd))
    apply interior_maximal _ ho hz
    rw [hF]
    exact fun x hx d hd => ((mem_iInter₂.mp hx) d hd).le

theorem boundary_tie {a : Address ι} {z : ℂ} (hz : z ∈ P.cell a)
    (hb : z ∉ interior (P.cell a)) :
    ∃ d, a ≠ d ∧ d ∈ P.active z := by
  by_contra hn
  apply hb
  apply P.interior_cell.mpr
  intro d hd
  exact lt_of_le_of_ne (hz d) (fun he => hn ⟨d,hd,(P.active_eq hz).mpr he⟩)

theorem radial_interior {a : Address ι} {z : ℂ} (hz : z ∈ P.cell a)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    P.position a + (t:ℂ)*(z-P.position a) ∈ interior (P.cell a) := by
  apply P.interior_cell.mpr
  intro d hd
  have h := P.radial_cell hz ht ht'.le d
  apply lt_of_le_of_ne h
  intro he
  have hrad := (P.radial_eq hd _).mp he
  rw [add_sub_cancel_left,P.radial_scale _ _ _ ht] at hrad
  have hle := (P.radial_le _ _ _).mp (hz d)
  exact (mul_lt_of_lt_one_left (P.limit_pos hd) ht').not_ge
    (hrad.symm.trans_le (mul_le_mul_of_nonneg_left hle ht))

theorem ray_boundary (a : Address ι) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃! r : ℝ, 0 < r ∧ P.position a + (r:ℂ)*u ∈ P.cell a ∧
      P.position a + (r:ℂ)*u ∉ interior (P.cell a) := by
  let f := fun t : ℝ => P.position a + (t:ℂ)*u
  let S := Set.Ici (0:ℝ) ∩ f ⁻¹' P.cell a
  have hf : Continuous f := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hclosed : IsClosed S := isClosed_Ici.inter ((P.cell_closed a).preimage hf)
  have hs : P.size a ∈ S := by
    refine ⟨(P.size_pos a).le, P.ball_subset_cell a ?_⟩
    rw [mem_closedBall,dist_eq_norm]
    unfold f
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (P.size_pos a),hu,mul_one]
  have hb : BddAbove S := by
    refine ⟨P.size a + P.b, fun t ht => ?_⟩
    have h : P.clearance a (f t) < P.b := P.cell_clearance ht.2
    unfold clearance f at h
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1, hu, mul_one] at h
    linarith
  have hm := hclosed.csSup_mem ⟨_,hs⟩ hb
  have hr := (P.size_pos a).trans_le (le_csSup hb hs)
  have h₀ : f (sSup S) ∈ P.cell a := hm.2
  have hn : f (sSup S) ∉ interior (P.cell a) := by
    intro h
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_interior.preimage hf).mem_nhds (show sSup S ∈ f ⁻¹' interior (P.cell a) from h))
    have he : sSup S + δ/2 ∈ S := by
      refine ⟨show 0 ≤ sSup S + δ/2 by linarith, ?_⟩
      change f (sSup S + δ/2) ∈ P.cell a
      apply interior_subset (hball ?_)
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (by linarith : 0 < sSup S + δ/2 - sSup S)]
      linarith
    linarith [le_csSup hb he]
  refine ⟨sSup S,⟨hr,h₀,hn⟩,?_⟩
  rintro t ⟨ht,hy,hy'⟩
  have hle := le_csSup hb (show t ∈ S from ⟨ht.le,hy⟩)
  apply le_antisymm hle
  by_contra! h
  have h₁ := P.radial_interior h₀ (div_nonneg ht.le hr.le) ((div_lt_one hr).mpr h)
  unfold f at h₁
  rw [add_sub_cancel_left,← mul_assoc,← Complex.ofReal_mul,div_mul_cancel₀ _ hr.ne'] at h₁
  exact hy' h₁

omit [Fintype ι] in
/-- A support disc is empty and tangent to all active packing discs. -/
structure LocalSupport (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  small : r < P.b

structure Support (z : ℂ) (r : ℝ) : Prop extends P.LocalSupport r where
  empty : ∀ a, r + P.size a ≤ dist z (P.position a)

def tangent (z : ℂ) (r : ℝ) (a : Address ι) : Prop :=
  dist z (P.position a) = P.size a + r

omit [Fintype ι] in
theorem support_active {z : ℂ} {a d : Address ι} (hne : a ≠ d)
    (ha : a ∈ P.active z) (hd : d ∈ P.active z) :
    P.Support z (P.clearance a z) ∧
      ∀ e, P.tangent z (P.clearance a z) e ↔ e ∈ P.active z := by
  obtain ⟨hr,hb,he,_⟩ := P.support_of_tie hne ha hd
  refine ⟨⟨⟨hr,hb⟩,he⟩, fun e => ?_⟩
  rw [P.active_eq ha]
  unfold tangent clearance
  constructor <;> intro h <;> linarith

omit [Fintype ι] in
theorem support_dot {z : ℂ} {r : ℝ} (hs : P.LocalSupport r)
    {a d : Address ι} (hne : a ≠ d) (ha : P.tangent z r a) (hd : P.tangent z r d) :
    planeDot (P.position a - z) (P.position d - z) < (P.size a + r) * r := by
  have h := dist_sq_dot (P.position a - z) (P.position d - z)
  rw [dist_eq_norm,sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,
    dist_comm (P.position a) z, dist_comm (P.position d) z,ha,hd] at h
  have hsep := pow_le_pow_left₀ (add_nonneg (P.size_pos a).le (P.size_pos d).le)
    (P.separate hne) 2
  have hpos : 0 < P.size a - r := sub_pos.mpr (hs.small.trans_le (P.radius_ge _))
  nlinarith only [h,hsep,mul_pos hpos (P.size_pos d)]

omit [Fintype ι] in
theorem dot_bound (x y : ℂ) : planeDot x y ≤ ‖x‖ * ‖y‖ := by
  have h : planeDot x y = (x * star y).re := by
    simp [planeDot,Complex.mul_re]
  rw [h, ← norm_star y, ← norm_mul]
  exact Complex.re_le_norm _

omit [Fintype ι] in
/-- The radial line from the support centre to a tangent centre
strictly separates its closed packing disc from the opposite segment. -/
theorem opposite_segment {z : ℂ} {r : ℝ} (hs : P.Support z r)
    {a d e : Address ι} (had : a ≠ d) (hae : a ≠ e)
    (ha : P.tangent z r a) (hd : P.tangent z r d) (he : P.tangent z r e)
    {x : ℂ} (hx : x ∈ segment ℝ (P.position d) (P.position e)) :
    P.size a < dist x (P.position a) := by
  obtain ⟨t,u,ht,hu,htu,rfl⟩ := hx
  let w := P.position a - z
  have hw : ‖w‖ = P.size a + r := by
    unfold w
    rw [← dist_eq_norm, dist_comm, ha]
  have h₁ := P.support_dot hs.toLocalSupport had ha hd
  have h₂ := P.support_dot hs.toLocalSupport hae ha he
  have h₃ : planeDot w (t • P.position d + u • P.position e - z) < (P.size a + r)*r := by
    have hsum : t*planeDot w (P.position d-z) + u*planeDot w (P.position e-z) <
        (t+u)*((P.size a+r)*r) := by
      rw [add_mul]
      rcases ht.eq_or_lt with ht|ht
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le ht.le)
          (mul_lt_mul_of_pos_left h₂ (by linarith))
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ ht)
          (mul_le_mul_of_nonneg_left h₂.le hu)
    rw [htu,one_mul] at hsum
    have heq : t • P.position d + u • P.position e - z =
        t • (P.position d - z) + u • (P.position e - z) := by
      rw [smul_sub,smul_sub]
      calc
        _ = t • P.position d + u • P.position e - (t • z + u • z) := by
          rw [← add_smul,htu,one_smul]
        _ = _ := by abel
    rw [heq]
    convert hsum using 1
    simp [planeDot]
    ring
  have hdot := dot_bound w (P.position a - (t • P.position d + u • P.position e))
  have hmul : planeDot w (P.position a - (t • P.position d + u • P.position e)) =
      ‖w‖^2 - planeDot w (t • P.position d + u • P.position e - z) := by
    rw [← planeDot_norm_sq]
    unfold w
    simp only [planeDot,Complex.sub_re,Complex.sub_im]
    ring
  rw [hmul,hw,← dist_eq_norm,dist_comm] at hdot
  apply lt_of_mul_lt_mul_left _ (add_nonneg (P.size_pos a).le hs.nonneg)
  linarith only [hdot,h₃]

omit [Fintype ι] in
/-- The side-length bound holds for any two tangencies of the
same empty support circle, including at a non-simple vertex. -/
theorem supported_side {z : ℂ} {r : ℝ} (hs : P.Support z r)
    {a d : Address ι} (ha : P.tangent z r a) (hd : P.tangent z r d) :
    dist (P.position a) (P.position d) < P.size a + P.size d + 2*P.b := by
  have h := dist_triangle (P.position a) z (P.position d)
  rw [dist_comm (P.position a) z,ha,hd] at h
  linarith [hs.small]

/-- The maximum of these affine functions on the unit circle is the
reciprocal radial distance to the cell boundary. -/
def gradient (a d : Address ι) : ℂ :=
  (2 / P.limit a d : ℝ) • (P.position d - P.position a)

def intercept (a d : Address ι) : ℝ := 2 * (P.size d - P.size a) / P.limit a d

def score (a d : Address ι) (u : ℂ) : ℝ := planeDot u (P.gradient a d) + P.intercept a d

omit [Fintype ι] in
theorem gradient_identity (a d : Address ι) :
    ‖P.gradient a d‖^2 - P.intercept a d ^ 2 = 4 / P.limit a d := by
  unfold gradient intercept
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← dist_eq_norm,dist_comm (P.position d)]
  by_cases h : P.limit a d = 0
  · simp [h]
  field_simp
  unfold limit
  ring

omit [Fintype ι] in
theorem score_distinct {a d e : Address ι} (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e)
    (h : P.gradient a d = P.gradient a e) : P.intercept a d ≠ P.intercept a e := by
  intro he
  have h₁ := P.gradient_identity a d
  have h₂ := P.gradient_identity a e
  rw [h,he] at h₁
  have hd := P.limit_pos had
  have he' := P.limit_pos hae
  have hl : P.limit a d = P.limit a e := by
    have hx := h₁.symm.trans h₂
    field_simp at hx
    linarith
  unfold gradient at h
  rw [hl] at h
  have hz : 2 / P.limit a e ≠ 0 := by positivity
  have hp := (smul_right_injective ℂ hz) h
  exact P.position_ne hde (sub_left_inj.mp hp)

omit [Fintype ι] in
theorem score_identity {a d : Address ι} (had : a ≠ d) {u : ℂ} (hu : ‖u‖ = 1) :
    P.score a d u = P.radial a d u / P.limit a d := by
  unfold score gradient intercept radial
  rw [hu]
  simp [planeDot]
  have h := P.limit_pos had
  field_simp

omit [Fintype ι] in
theorem score_tie {a d : Address ι} (had : a ≠ d)
    {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    P.clearance a (P.position a + (t:ℂ)*u) = P.clearance d (P.position a + (t:ℂ)*u) ↔
      P.score a d u = 1 / t := by
  rw [P.radial_eq had,add_sub_cancel_left,P.radial_scale _ _ _ ht.le,P.score_identity had hu,
    div_eq_div_iff (P.limit_pos had).ne' ht.ne']
  constructor <;> intro h <;> linarith

omit [Fintype ι] in
theorem score_bound {a d : Address ι} (had : a ≠ d)
    {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    P.clearance a (P.position a + (t:ℂ)*u) ≤ P.clearance d (P.position a + (t:ℂ)*u) ↔
      P.score a d u ≤ 1 / t := by
  rw [P.radial_le,add_sub_cancel_left,P.radial_scale _ _ _ ht.le,P.score_identity had hu,
    div_le_div_iff₀ (P.limit_pos had) ht]
  constructor <;> intro h <;> linarith

omit [Fintype ι] in
theorem finite_line_circle (v : ℂ) (hv : v ≠ 0) (c : ℝ) :
    {u : ℂ | ‖u‖ = 1 ∧ planeDot u v = c}.Finite := by
  let f := fun u : ℂ => u * star v
  have hf : Function.Injective f := mul_left_injective₀ (star_ne_zero.mpr hv)
  let r := Real.sqrt (‖v‖^2 - c^2)
  apply (Set.Finite.preimage hf.injOn ((Set.finite_singleton (point c (-r))).insert (point c r))).subset
  intro u hu
  have h₁ : (f u).re = c := by
    unfold f
    simpa [planeDot,Complex.mul_re] using hu.2
  have h₂ : ‖f u‖ = ‖v‖ := by simp [f, hu.1]
  have hs := planeDot_norm_sq (f u)
  rw [h₂,planeDot,h₁] at hs
  have hr : r^2 = ‖v‖^2 - c^2 := by
    unfold r
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg (f u).im])]
  have h₃ : (f u).im ^ 2 = r^2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₃ with h | h
  · exact Or.inl (Complex.ext h₁ h)
  · exact Or.inr (Complex.ext h₁ h)

omit [Fintype ι] in
theorem finite_score_ties {a d e : Address ι} (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e) :
    {u : ℂ | ‖u‖ = 1 ∧ P.score a d u = P.score a e u}.Finite := by
  by_cases h : P.gradient a d = P.gradient a e
  · apply Set.finite_empty.subset
    intro u hu
    have he := hu.2
    unfold score at he
    rw [h] at he
    exact (P.score_distinct had hae hde h (add_left_cancel he)).elim
  · apply (finite_line_circle (P.gradient a d - P.gradient a e) (sub_ne_zero.mpr h)
      (P.intercept a e - P.intercept a d)).subset
    intro u hu
    refine ⟨hu.1,?_⟩
    have he := hu.2
    unfold score planeDot at he
    simp only [planeDot,Complex.sub_re,Complex.sub_im]
    linarith

/-- A common vertex is a point at which at least three cells meet. -/
def vertex (z : ℂ) : Prop :=
  ∃ a d e : Address ι, a ≠ d ∧ a ≠ e ∧ d ≠ e ∧
    a ∈ P.active z ∧ d ∈ P.active z ∧ e ∈ P.active z

def direction (a : Address ι) (z : ℂ) : ℂ :=
  ((dist z (P.position a))⁻¹:ℝ) • (z - P.position a)

omit [Fintype ι] in
theorem direction_norm {a : Address ι} {z : ℂ} (hz : 0 < dist z (P.position a)) :
    ‖P.direction a z‖ = 1 := by
  unfold direction
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),← dist_eq_norm,inv_mul_cancel₀ hz.ne']

omit [Fintype ι] in
theorem direction_point {a : Address ι} {z : ℂ} (hz : 0 < dist z (P.position a)) :
    P.position a + (dist z (P.position a):ℂ) * P.direction a z = z := by
  unfold direction
  change P.position a + (dist z (P.position a):ℂ) * ((((dist z (P.position a))⁻¹:ℝ):ℂ) *
    (z-P.position a)) = z
  rw [← mul_assoc]
  rw [← Complex.ofReal_mul,mul_inv_cancel₀ hz.ne',Complex.ofReal_one,one_mul,add_sub_cancel]

theorem finite_triple {a d e : Address ι} (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e) :
    (P.cell a ∩ P.cell d ∩ P.cell e).Finite := by
  let T := P.cell a ∩ P.cell d ∩ P.cell e
  have hr (z : ℂ) (hz : z ∈ T) : 0 < dist z (P.position a) := by
    have h₀ := (P.support_of_tie had hz.1.1 hz.1.2).1
    unfold clearance at h₀
    linarith [P.size_pos a]
  have hpoint (z : ℂ) (hz : z ∈ T) :
      P.position a + (dist z (P.position a):ℂ) * P.direction a z ∈ P.cell a ∧
      P.position a + (dist z (P.position a):ℂ) * P.direction a z ∉ interior (P.cell a) := by
    rw [P.direction_point (hr z hz)]
    exact ⟨hz.1.1,fun h => (P.interior_cell.mp h d had).ne ((P.active_eq hz.1.1).mp hz.1.2)⟩
  have hinj : Set.InjOn (P.direction a) T := by
    intro z hz w hw he
    obtain ⟨_,_,h⟩ := P.ray_boundary a (P.direction a z) (P.direction_norm (hr z hz))
    have hx := h _ ⟨hr z hz,hpoint z hz⟩
    have hy := h (dist w (P.position a)) (by rw [he]; exact ⟨hr w hw,hpoint w hw⟩)
    rw [← P.direction_point (hr z hz),← P.direction_point (hr w hw),he,hx,hy]
  apply Set.Finite.of_finite_image _ hinj
  apply (P.finite_score_ties had hae hde).subset
  rintro _ ⟨z,hz,rfl⟩
  have hu := P.direction_norm (hr z hz)
  have h₁ := (P.score_tie had hu (hr z hz)).mp
    (by rw [P.direction_point (hr z hz)]; exact (P.active_eq hz.1.1).mp hz.1.2)
  have h₂ := (P.score_tie hae hu (hr z hz)).mp
    (by rw [P.direction_point (hr z hz)]; exact (P.active_eq hz.1.1).mp hz.2)
  exact ⟨hu,h₁.trans h₂.symm⟩

theorem finite_vertices (a : Address ι) : {z ∈ P.cell a | P.vertex z}.Finite := by
  classical
  obtain ⟨R,_,hmax⟩ := P.radius_bounded
  let S := {d : Address ι | dist (P.position a) (P.position d) ≤ P.size a + R + 2*P.b}
  have hS : S.Finite := P.finite_near _ _
  let T := fun d e : Address ι =>
    if a ≠ d ∧ a ≠ e ∧ d ≠ e then P.cell a ∩ P.cell d ∩ P.cell e else ∅
  have hT : (⋃ d ∈ S, ⋃ e ∈ S, T d e).Finite := by
    apply hS.biUnion
    intro d _
    apply hS.biUnion
    intro e _
    unfold T
    split
    next h => exact P.finite_triple h.1 h.2.1 h.2.2
    next => exact Set.finite_empty
  apply hT.subset
  rintro z ⟨hz,p,q,r,hpq,hpr,hqr,hp,hq,hr⟩
  have hnear (d : Address ι) (hd : d ∈ P.active z) : d ∈ S := by
    have h₁ := P.cell_clearance hz
    have h₂ := P.cell_clearance hd
    have h₃ := dist_triangle (P.position a) z (P.position d)
    rw [dist_comm (P.position a) z] at h₃
    unfold clearance at h₁ h₂
    change dist (P.position a) (P.position d) ≤ _
    linarith [hmax d]
  have hcase (d e : Address ι) (hd : d ∈ P.active z) (he : e ∈ P.active z)
      (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e) :
      z ∈ ⋃ d ∈ S, ⋃ e ∈ S, T d e := by
    apply mem_iUnion₂.mpr
    refine ⟨d,hnear d hd,mem_iUnion₂.mpr ⟨e,hnear e he,?_⟩⟩
    rw [show T d e = _ from ite_eq_left ⟨had,hae,hde⟩]
    exact ⟨⟨hz,hd⟩,he⟩
  by_cases hap : a = p
  · exact hcase q r hq hr (hap ▸ hpq) (hap ▸ hpr) hqr
  by_cases haq : a = q
  · exact hcase p r hp hr hap (haq ▸ hqr) hpr
  exact hcase p q hp hq hap haq hpq

end
end GlobalOptimality.SupportedPacking

