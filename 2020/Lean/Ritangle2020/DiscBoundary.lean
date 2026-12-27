module

public import Ritangle2020.Graph
public import Mathlib.Geometry.Euclidean.Basic
public import Ritangle2020.WideConstruction

@[expose] public section

/-! Disc approximations to compact planar separators. -/
namespace Ritangle2020
open Set MeasureTheory Metric Wide
open scoped ENNReal
noncomputable section

/-- Full circles represented over a closed interval of angles. -/
def discCircle (c : Plane) (r t : ℝ) : Plane :=
  point (c 0 + r * Real.cos t) (c 1 + r * Real.sin t)

theorem discCircle_dist (c : Plane) (r : ℝ) (hr : 0 ≤ r) (s t : ℝ) :
    dist (discCircle c r s) (discCircle c r t) = r * (2 * |Real.sin ((s-t)/2)|) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [discCircle,point,PiLp.toLp_apply, Matrix.cons_val_zero, Real.dist_eq,sq_abs]
  change Real.sqrt ((_ : ℝ)^2 + (c 1 + r * Real.sin s - (c 1 + r * Real.sin t))^2) = _
  have h : (c 0 + r * Real.cos s - (c 0 + r * Real.cos t))^2 +
      (c 1 + r * Real.sin s - (c 1 + r * Real.sin t))^2 =
      (r * (2 * Real.sin ((s-t)/2)))^2 := by
    rw [mul_pow,mul_pow,Real.sin_sq_eq_half_sub,show 2*((s-t)/2) = s-t by ring,Real.cos_sub]
    linear_combination r^2 * (Real.sin_sq_add_cos_sq s) + r^2 * (Real.sin_sq_add_cos_sq t)
  rw [h, Real.sqrt_sq_eq_abs, abs_mul, abs_mul,abs_of_nonneg hr,abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem discCircle_lip (c : Plane) (r : ℝ) (hr : 0 ≤ r) :
    LipschitzWith (NNReal.mk r hr) (discCircle c r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [discCircle_dist c r hr, Real.dist_eq]
  apply mul_le_mul_of_nonneg_left _ hr
  have h := Real.abs_sin_le_abs (x := (x-y)/2)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith

theorem discCircle_covers (c : Plane) (r : ℝ) (hr : 0 < r) :
    sphere c r ⊆ discCircle c r '' Icc (-Real.pi) Real.pi := by
  intro p hp
  let X := (p 0 - c 0) / r
  let Y := (p 1 - c 1) / r
  have h : X^2 + Y^2 = 1 := by
    have hd := mem_sphere.mp hp
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two] at hd
    simp only [Real.dist_eq, sq_abs] at hd
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ (p 0 - c 0)^2 + (p 1 - c 1)^2)
    rw [hd] at hsq
    unfold X Y
    field_simp
    linarith
  have hx : -1 ≤ X ∧ X ≤ 1 := by constructor <;> nlinarith [sq_nonneg Y]
  have hsin : Real.sin (Real.arccos X) = |Y| := by
    rw [Real.sin_arccos, show 1-X^2 = Y^2 by linarith, Real.sqrt_sq_eq_abs]
  have he : ∃ t ∈ Icc (-Real.pi) Real.pi, Real.cos t = X ∧ Real.sin t = Y := by
    have h₁ := Real.arccos_nonneg X
    have h₂ := Real.arccos_le_pi X
    rcases le_total 0 Y with hy | hy
    · exact ⟨Real.arccos X, ⟨by linarith [Real.pi_pos],h₂⟩, Real.cos_arccos hx.1 hx.2,
        hsin.trans (abs_of_nonneg hy)⟩
    · refine ⟨-Real.arccos X, ⟨by linarith,by linarith [Real.pi_pos]⟩,?_⟩
      rw [Real.cos_neg,Real.sin_neg,Real.cos_arccos hx.1 hx.2, hsin, abs_of_nonpos hy, neg_neg]
      exact ⟨rfl,rfl⟩
  obtain ⟨t,ht,hc,hs⟩ := he
  refine ⟨t,ht,?_⟩
  ext i
  fin_cases i
  · simp [discCircle,hc,X, mul_div_cancel₀ _ hr.ne']
  · simp [discCircle,hs,Y, mul_div_cancel₀ _ hr.ne']

theorem discCircle_length (c : Plane) (r : ℝ) (hr : 0 < r) :
    μH[1] (sphere c r) ≤ ENNReal.ofReal (2 * Real.pi * r) := by
  apply (measure_mono (discCircle_covers c r hr)).trans
  have h := (discCircle_lip c r hr.le).hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1)
    (Icc (-Real.pi) Real.pi)
  rw [hausdorffMeasure_real,Real.volume_Icc, ENNReal.rpow_one] at h
  apply h.trans
  have he := congrArg (fun x : NNReal => (x : ENNReal)) (Real.toNNReal_of_nonneg hr.le)
  rw [← he]
  change ENNReal.ofReal r * ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_mul hr.le]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

/-- The frontier of a closed disc union is supported on the finitely many circles. -/
theorem frontier_disc_subset (t : Finset ℕ) (c : ℕ → Plane) (r : ℕ → ℝ) :
    frontier (⋃ n ∈ t, closedBall (c n) (r n)) ⊆ ⋃ n ∈ t, sphere (c n) (r n) := by
  apply (t.frontier_biUnion_subset (fun n => closedBall (c n) (r n))).trans
  exact iUnion₂_mono fun _ _ => frontier_closedBall_subset_sphere

theorem disc_boundary_length (t : Finset ℕ) (c : ℕ → Plane) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    μH[1] (frontier (⋃ n ∈ t, closedBall (c n) (r n))) ≤
      ENNReal.ofReal (2*Real.pi * ∑ n ∈ t, r n) := by
  apply (measure_mono (frontier_disc_subset t c r)).trans
  apply (measure_biUnion_finset_le t _).trans
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (by
    intro n _
    exact mul_nonneg (by positivity) (hr n).le)]
  exact Finset.sum_le_sum fun n _ => discCircle_length _ _ (hr n)

/-- A path through the complement of the frontier of a closed neighbourhood
stays outside that neighbourhood if it starts outside. -/
theorem frontier_separates {S U : Set Plane} (hc : IsClosed U) (hs : S ⊆ U)
    {p q : Plane} (hp : p ∉ U) (hsep : q ∉ connectedComponentIn Sᶜ p) :
    q ∉ connectedComponentIn (frontier U)ᶜ p := by
  intro hq
  have hp' : p ∈ (frontier U)ᶜ := fun hx => hp (hc.closure_eq ▸ hx.1)
  have hi : connectedComponentIn (frontier U)ᶜ p ⊆ Uᶜ := by
    have he : (frontier U)ᶜ ⊆ Uᶜ ∪ interior U := by
      rw [compl_frontier_eq_union_interior, hc.isOpen_compl.interior_eq, union_comm]
    apply IsPreconnected.subset_left_of_subset_union hc.isOpen_compl isOpen_interior
      (disjoint_compl_left.mono_right interior_subset) ((connectedComponentIn_subset _ _).trans he)
      ⟨p, mem_connectedComponentIn hp',hp⟩ isPreconnected_connectedComponentIn
  exact hsep (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hp') (hi.trans (compl_subset_compl.mpr hs)) hq)

/-- Distinct radii ensure finite intersection even for coincident centres. -/
theorem discCircle_pair_finite {c d : Plane} {r s : ℝ} (hrs : r ≠ s) :
    (sphere c r ∩ sphere d s).Finite := by
  let S := sphere c r ∩ sphere d s
  by_cases h : S.Subsingleton
  · exact h.finite
  obtain ⟨a,ha,b,hb,hab⟩ := Set.not_subsingleton_iff.mp h
  have hcd : c ≠ d := by
    intro he
    apply hrs
    exact (mem_sphere.mp ha.1).symm.trans ((congrArg (dist a) he).trans (mem_sphere.mp ha.2))
  refine ((finite_singleton b).insert a).subset ?_
  intro x hx
  have h' := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (V := Plane) (by simp) hcd hab
    (mem_sphere.mp ha.1) (mem_sphere.mp hb.1) (mem_sphere.mp hx.1)
    (mem_sphere.mp ha.2) (mem_sphere.mp hb.2) (mem_sphere.mp hx.2)
  exact h'

/-- The finite set of radii forbidden by one previously chosen circle. -/
private def forbidden (x y : Plane) (s : ℝ) : Set ℝ :=
  {s, dist x y - s, dist x y + s, s - dist x y}

def GenericDiscs (t : Finset ℕ) (c : ℕ → Plane) (r : ℕ → ℝ) : Prop :=
  (∀ i ∈ t, ∀ j ∈ t, i ≠ j → r i ≠ r j ∧ dist (c i) (c j) ≠ r i + r j ∧
    dist (c i) (c j) ≠ |r i - r j|) ∧
  ∀ x : Plane, ∀ i ∈ t, ∀ j ∈ t, ∀ k ∈ t, i ≠ j → i ≠ k → j ≠ k →
    x ∈ sphere (c i) (r i) → x ∈ sphere (c j) (r j) → x ∉ sphere (c k) (r k)

private theorem generic_pair {x y : Plane} {r s : ℝ} (h : r ∉ forbidden x y s) :
    r ≠ s ∧ dist x y ≠ r+s ∧ dist x y ≠ |r-s| := by
  simp only [forbidden,mem_insert_iff,mem_singleton_iff,not_or] at h
  refine ⟨h.1,by intro he; apply h.2.1; linarith,?_⟩
  intro he
  rcases le_total s r with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')] at he
    exact h.2.2.1 (by linarith)
  · rw [abs_of_nonpos (sub_nonpos.mpr h')] at he
    exact h.2.2.2 (by linarith)

/-- Radii can be increased by arbitrarily small factors while avoiding all
tangencies and triple intersections. This also handles repeated centres. -/
theorem generic_radii (t : Finset ℕ) (c : ℕ → Plane) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ s : ℕ → ℝ, (∀ n, r n < s n ∧ s n < 2*r n) ∧ GenericDiscs t c s := by
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨fun i => 3/2*r i, fun i => by constructor <;> linarith [hr i], by simp [GenericDiscs]⟩
  | @insert n t hn ih =>
    obtain ⟨s,hs,hg⟩ := ih
    let E := ⋃ i ∈ t, ⋃ j ∈ t, ⋃ _ : i ≠ j, sphere (c i) (s i) ∩ sphere (c j) (s j)
    have hE : E.Finite := by
      refine t.finite_toSet.biUnion fun i hi => t.finite_toSet.biUnion fun j hj => ?_
      exact finite_iUnion fun hij => discCircle_pair_finite (hg.1 i hi j hj hij).1
    let F := (⋃ i ∈ t, forbidden (c n) (c i) (s i)) ∪ ((fun x => dist x (c n)) '' E)
    have hF : F.Finite := by
      refine (t.finite_toSet.biUnion fun i _ => ?_).union (hE.image _)
      exact (((finite_singleton _).insert _).insert _).insert _
    obtain ⟨a,ha,ha'⟩ := ((Ioo_infinite (show r n < 2*r n by linarith [hr n])).sdiff hF).nonempty
    let u := fun i => if i = n then a else s i
    have hu : ∀ i ∈ t, u i = s i := by
      intro i hi
      exact ite_eq_right (show i ≠ n by intro he; exact hn (he ▸ hi))
    have he : u n = a := ite_eq_left rfl
    have hp (i : ℕ) (hi : i ∈ t) :
        u n ≠ u i ∧ dist (c n) (c i) ≠ u n + u i ∧ dist (c n) (c i) ≠ |u n-u i| := by
      rw [he,hu i hi]
      exact generic_pair (fun h => ha' (Or.inl (mem_iUnion₂.mpr ⟨i,hi,h⟩)))
    have htr (x : Plane) (i j : ℕ) (hi : i ∈ t) (hj : j ∈ t) (hij : i ≠ j)
        (hx : x ∈ sphere (c i) (u i)) (hy : x ∈ sphere (c j) (u j)) :
        x ∉ sphere (c n) (u n) := by
      rw [hu i hi] at hx
      rw [hu j hj] at hy
      rw [he]
      intro h
      exact ha' (Or.inr ⟨x,mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr ⟨j,hj,
        mem_iUnion.mpr ⟨hij,hx,hy⟩⟩⟩,mem_sphere.mp h⟩)
    refine ⟨u,fun i => ?_,?_,?_⟩
    · by_cases h : i = n
      · subst i
        rw [he]
        exact ha
      · unfold u; rw [ite_eq_right h]; exact hs i
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with eqi|hi' <;> rcases Finset.mem_insert.mp hj with eqj|hj'
      · exact False.elim (hij (eqi.trans eqj.symm))
      · subst i; exact hp j hj'
      · subst j
        rw [dist_comm,add_comm,abs_sub_comm]
        exact ⟨(hp i hi').1.symm,(hp i hi').2⟩
      · rw [hu i hi',hu j hj']
        exact hg.1 i hi' j hj' hij
    · intro x i hi j hj k hk hij hik hjk hx hy hz
      rcases Finset.mem_insert.mp hi with eqi|hi'
      · subst i
        exact htr x j k ((Finset.mem_insert.mp hj).resolve_left hij.symm)
          ((Finset.mem_insert.mp hk).resolve_left hik.symm) hjk hy hz hx
      rcases Finset.mem_insert.mp hj with eqj|hj'
      · subst j
        exact htr x i k hi' ((Finset.mem_insert.mp hk).resolve_left hjk.symm) hik hx hz hy
      rcases Finset.mem_insert.mp hk with eqk|hk'
      · subst k
        exact htr x i j hi' hj' hij hx hy hz
      rw [hu i hi'] at hx
      rw [hu j hj'] at hy
      rw [hu k hk'] at hz
      exact hg.2 x i hi' j hj' k hk' hij hik hjk hx hy hz

/-- For any positive resolution, a closed neighbourhood whose frontier
is a separator close to the original set and has bounded Hausdorff length. -/
theorem finite_disc_boundary {S : Set Plane} (hs : IsCompact S) (hne : S.Nonempty)
    (hlen : μH[1] S < ∞) {p q : Plane} (hp : p ∉ S) (hq : q ∉ S)
    (hsep : q ∉ connectedComponentIn Sᶜ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t : Finset ℕ) (c : ℕ → Plane) (r : ℕ → ℝ),
      let U := ⋃ n ∈ t, closedBall (c n) (r n)
      GenericDiscs t c r ∧ (∀ n, c n ∈ S) ∧ (∀ n, 0 < r n ∧ r n ≤ δ) ∧ S ⊆ interior U ∧
      IsCompact U ∧ p ∉ U ∧ q ∉ U ∧ q ∉ connectedComponentIn (frontier U)ᶜ p ∧
      (∀ x ∈ frontier U, ∃ y ∈ S, dist x y ≤ δ) ∧
      frontier U ⊆ ⋃ n ∈ t, sphere (c n) (r n) ∧
      ∑ n ∈ t, r n ≤ 2*((μH[1] S).toReal + 2) ∧
      μH[1] (frontier U) ≤ ENNReal.ofReal (4*Real.pi * ((μH[1] S).toReal + 2)) := by
  obtain ⟨e₁,h₁,h₁'⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl p hp
  obtain ⟨e₂,h₂,h₂'⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl q hq
  let b := min 1 (min (δ/4) (min (e₁/8) (e₂/8)))
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b ≤ 1 := min_le_left _ _
  have hb₂ : b ≤ δ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hb₃ : b ≤ e₁/8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb₄ : b ≤ e₂/8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨t,c,r,hc,hr,ht,hR⟩ := finite_ball_cover hs hne hlen hb
  obtain ⟨s,hs',hg⟩ := generic_radii t c r (fun n => (hr n).1)
  let U := ⋃ n ∈ t, closedBall (c n) (s n)
  have hU : IsCompact U := t.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  have hsub : S ⊆ interior U := by
    apply ht.trans
    apply iUnion₂_subset
    intro n hn
    apply isOpen_ball.subset_interior_iff.mpr
    intro x hx
    exact mem_iUnion₂.mpr ⟨n,hn,mem_closedBall.mpr ((mem_ball.mp hx).le.trans (hs' n).1.le)⟩
  have avoid (x : Plane) (e : ℝ) (he : 0 < e) (he' : ball x e ⊆ Sᶜ) (he'' : b ≤ e/8) :
      x ∉ U := by
    intro hx
    obtain ⟨n,_,hn⟩ := mem_iUnion₂.mp hx
    have hd := mem_closedBall.mp hn
    apply he' _ (hc n)
    apply mem_ball.mpr
    rw [dist_comm]
    linarith [(hr n).2,(hs' n).2]
  have hP := avoid p e₁ h₁ h₁' hb₃
  have hQ := avoid q e₂ h₂ h₂' hb₄
  have hsum := Finset.sum_le_sum (s := t) (fun i _ => (hs' i).2.le)
  rw [← Finset.mul_sum] at hsum
  refine ⟨t,c,s,hg,hc,fun n => ⟨(hr n).1.trans (hs' n).1, by linarith [(hr n).2,(hs' n).2]⟩,hsub,hU,hP,hQ,
    frontier_separates hU.isClosed (hsub.trans interior_subset) hP hsep,?_,
    frontier_disc_subset t c s,by linarith,?_⟩
  · intro x hx
    obtain ⟨n,_,hn⟩ := mem_iUnion₂.mp (frontier_disc_subset t c s hx)
    exact ⟨c n, hc n, by linarith [mem_sphere.mp hn, (hr n).2,(hs' n).2]⟩
  · apply (disc_boundary_length t c s (fun n => (hr n).1.trans (hs' n).1)).trans
    apply ENNReal.ofReal_le_ofReal
    rw [show 4*Real.pi *((μH[1] S).toReal+2) = 2*Real.pi * (2*((μH[1] S).toReal+2)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem discCircle_mem (c : Plane) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    discCircle c r t ∈ sphere c r := by
  rw [mem_sphere,EuclideanSpace.dist_eq,Fin.sum_univ_two]
  simp only [discCircle,point,PiLp.toLp_apply,Matrix.cons_val_zero,Real.dist_eq,sq_abs]
  change Real.sqrt ((c 0+r*Real.cos t-c 0)^2 + (c 1+r*Real.sin t-c 1)^2) = _
  rw [show (c 0+r*Real.cos t-c 0)^2 + (c 1+r*Real.sin t-c 1)^2 = r^2 by
    linear_combination r^2*(Real.sin_sq_add_cos_sq t),Real.sqrt_sq hr]

private theorem discCircle_preimage_finite {c : Plane} {r : ℝ} (hr : 0 < r)
    {A : Set Plane} (hA : A.Finite) :
    (Icc (-Real.pi) Real.pi ∩ discCircle c r ⁻¹' A).Finite := by
  have h (x y : ℝ) (he : discCircle c r x = discCircle c r y) :
      Real.cos x = Real.cos y := by
    have H := congrArg (fun p : Plane => p 0) he
    change c 0 + r*Real.cos x = c 0 + r*Real.cos y at H
    exact mul_left_cancel₀ hr.ne' (add_left_cancel H)
  have h₁ : InjOn (discCircle c r) (Icc (-Real.pi) 0) := by
    intro x hx y hy he
    have hc := h x y he
    have he' := Real.injOn_cos (show -x ∈ Icc 0 Real.pi from ⟨by linarith [hx.2],by linarith [hx.1]⟩)
      (show -y ∈ Icc 0 Real.pi from ⟨by linarith [hy.2],by linarith [hy.1]⟩)
      (by rw [Real.cos_neg,Real.cos_neg,hc])
    exact neg_injective he'
  have h₂ : InjOn (discCircle c r) (Icc 0 Real.pi) := fun x hx y hy he =>
    Real.injOn_cos hx hy (h x y he)
  have h₃ : ∀ I : Set ℝ, InjOn (discCircle c r) I → (I ∩ discCircle c r ⁻¹' A).Finite :=
    fun _ hi => (hA.subset ((image_mono inter_subset_right).trans (image_preimage_subset _ _))).of_finite_image
      (hi.mono inter_subset_left)
  rw [← Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos] : -Real.pi ≤ 0) Real.pi_pos.le,union_inter_distrib_right]
  exact (h₃ _ h₁).union (h₃ _ h₂)

/-- The parameter angles of one circle that remain on the frontier. -/
def exposedAngles (t : Finset ℕ) (c : ℕ → Plane) (r : ℕ → ℝ) (i : ℕ) :=
  Icc (-Real.pi) Real.pi ∩ (discCircle (c i) (r i)) ⁻¹' frontier (⋃ n ∈ t, closedBall (c n) (r n))

theorem exposedAngles_compact (t : Finset ℕ) (c : ℕ → Plane) (r : ℕ → ℝ)
    (i : ℕ) (hr : 0 < r i) : IsCompact (exposedAngles t c r i) :=
  isCompact_Icc.inter_right (isClosed_frontier.preimage (discCircle_lip _ _ hr.le).continuous)

/-- The only possible endpoints of an exposed arc are the parameter seam
and the finitely many intersections with other circles. -/
theorem exposedAngles_frontier_finite {t : Finset ℕ} {c : ℕ → Plane} {r : ℕ → ℝ}
    (hg : GenericDiscs t c r) (i : ℕ) (hi : i ∈ t) (hr : 0 < r i) :
    (frontier (exposedAngles t c r i)).Finite := by
  let U := ⋃ n ∈ t, closedBall (c n) (r n)
  let f := discCircle (c i) (r i)
  let A := ⋃ j ∈ t.erase i, sphere (c i) (r i) ∩ sphere (c j) (r j)
  have hf : Continuous f := (discCircle_lip _ _ hr.le).continuous
  have hA : A.Finite := (t.erase i).finite_toSet.biUnion (fun j hj =>
    discCircle_pair_finite (hg.1 i hi j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm).1)
  refine (((finite_singleton Real.pi).insert (-Real.pi)).union
    (discCircle_preimage_finite (c := c i) hr hA)).subset ?_
  intro x hx
  have hx' := frontier_subset_closure hx
  rw [(exposedAngles_compact t c r i hr).isClosed.closure_eq] at hx'
  rcases hx'.1.1.eq_or_lt with he|he
  · exact Or.inl (Or.inl he.symm)
  rcases hx'.1.2.eq_or_lt with he'|he'
  · exact Or.inl (Or.inr he')
  right
  refine ⟨hx'.1,?_⟩
  change f x ∈ A
  by_contra h
  have h₁ : ∀ j ∈ t.erase i, f x ∈ (closedBall (c j) (r j))ᶜ := by
    intro j hj hmem
    have hd := mem_closedBall.mp hmem
    rcases hd.eq_or_lt with heq|hlt
    · exact h (mem_iUnion₂.mpr ⟨j,hj,discCircle_mem _ hr.le x,mem_sphere.mpr heq⟩)
    · have hsub : ball (c j) (r j) ⊆ U := fun z hz =>
        mem_iUnion₂.mpr ⟨j,(Finset.mem_erase.mp hj).2,ball_subset_closedBall hz⟩
      exact hx'.2.2 (isOpen_ball.subset_interior_iff.mpr hsub (mem_ball.mpr hlt))
  let V := ⋃ j ∈ t.erase i, closedBall (c j) (r j)
  have hV : IsCompact V := (t.erase i).isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  have hVx : f x ∈ Vᶜ := fun hmem => by
    obtain ⟨j,hj,hm⟩ := mem_iUnion₂.mp hmem
    exact h₁ j hj hm
  have hsub : Ioo (-Real.pi) Real.pi ∩ f ⁻¹' Vᶜ ⊆ exposedAngles t c r i := by
    rintro y ⟨hy,hy'⟩
    refine ⟨Ioo_subset_Icc_self hy,?_⟩
    change f y ∈ frontier U
    have hU : U = closedBall (c i) (r i) ∪ V := by
      unfold U V
      rw [← Finset.insert_erase hi,Finset.set_biUnion_insert]
      simp [hi]
    rw [hU]
    have hz : f y ∈ frontier (closedBall (c i) (r i)) := by
      rw [frontier_closedBall _ hr.ne']
      exact discCircle_mem _ hr.le _
    have h₄ : f y ∈ closure (closedBall (c i) (r i) ∪ V) :=
      closure_mono subset_union_left hz.1
    refine ⟨h₄,fun hh => hz.2 ?_⟩
    have h₅ := ((isOpen_interior (s := closedBall (c i) (r i) ∪ V)).inter hV.isClosed.isOpen_compl).subset_interior_iff
      (t := closedBall (c i) (r i))
    exact h₅.mpr (fun z hz' => (interior_subset hz'.1).resolve_right hz'.2) ⟨hh,hy'⟩
  exact hx.2 ((isOpen_Ioo.inter (hV.isClosed.isOpen_compl.preimage hf)).subset_interior_iff.mpr
    hsub ⟨⟨he,he'⟩,hVx⟩)

/-- Each point of a compact subset of the real line lies between two
frontier points with the whole interval in the set. -/
private theorem compact_interval_from_frontier {A : Set ℝ} (hA : IsCompact A)
    {x : ℝ} (hx : x ∈ A) :
    ∃ a ∈ frontier A, ∃ b ∈ frontier A, x ∈ Icc a b ∧ Icc a b ⊆ A := by
  let L := Aᶜ ∩ Iic x
  let R := Aᶜ ∩ Ici x
  have hl : L.Nonempty := by
    obtain ⟨m,hm⟩ := hA.bddBelow
    refine ⟨min m x - 1, ?_, by change min m x - 1 ≤ x; linarith [min_le_right m x]⟩
    intro ha
    linarith [hm ha,min_le_left m x]
  have hr : R.Nonempty := by
    obtain ⟨m,hm⟩ := hA.bddAbove
    refine ⟨max m x + 1, ?_, by change x ≤ max m x + 1; linarith [le_max_right m x]⟩
    intro ha
    linarith [hm ha,le_max_left m x]
  have hL : BddAbove L := ⟨x,fun _ h => h.2⟩
  have hR : BddBelow R := ⟨x,fun _ h => h.2⟩
  let a := sSup L
  let b := sInf R
  have ha : a ≤ x := csSup_le hl fun _ h => h.2
  have hb : x ≤ b := le_csInf hr fun _ h => h.2
  have ha' : a ∈ A := by
    by_contra h
    have hlt := lt_of_le_of_ne ha (fun e => h (e.symm ▸ hx))
    obtain ⟨δ,hδ,he⟩ := Metric.isOpen_iff.mp hA.isClosed.isOpen_compl a h
    let v := min (δ/2) ((x-a)/2)
    have hv : 0 < v := by unfold v; positivity
    have hg : a+v ∈ L := by
      refine ⟨he (mem_ball.mpr ?_),?_⟩
      · rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hv]
        linarith [min_le_left (δ/2) ((x-a)/2)]
      · change a+v ≤ x
        linarith [min_le_right (δ/2) ((x-a)/2)]
    exact (show ¬ a+v ≤ a by linarith) (le_csSup hL hg)
  have hb' : b ∈ A := by
    by_contra h
    have hlt := lt_of_le_of_ne hb (fun e => h (e ▸ hx))
    obtain ⟨δ,hδ,he⟩ := Metric.isOpen_iff.mp hA.isClosed.isOpen_compl b h
    let v := min (δ/2) ((b-x)/2)
    have hv : 0 < v := by unfold v; positivity
    have hg : b-v ∈ R := by
      refine ⟨he (mem_ball.mpr ?_),?_⟩
      · rw [Real.dist_eq,show b-v-b = -v by ring,abs_neg,abs_of_pos hv]
        linarith [min_le_left (δ/2) ((b-x)/2)]
      · change x ≤ b-v
        linarith [min_le_right (δ/2) ((b-x)/2)]
    exact (show ¬ b ≤ b-v by linarith) (csInf_le hR hg)
  rw [frontier_eq_closure_inter_closure]
  refine ⟨a,⟨subset_closure ha',closure_mono inter_subset_left (csSup_mem_closure hl hL)⟩,
    b,⟨subset_closure hb',closure_mono inter_subset_left (csInf_mem_closure hr hR)⟩,⟨ha,hb⟩,?_⟩
  intro y hy
  by_contra he
  rcases le_total y x with h|h
  · have h₁ : y ≤ a := le_csSup hL ⟨he,h⟩
    exact he ((le_antisymm h₁ hy.1).symm ▸ ha')
  · have h₁ : b ≤ y := csInf_le hR ⟨he,h⟩
    exact he ((le_antisymm hy.2 h₁).symm ▸ hb')

/-- A finite list of angle intervals on each circle covers the frontier exactly.
Degenerate intervals are allowed. -/
theorem frontier_disc_arcs {t : Finset ℕ} {c : ℕ → Plane} {r : ℕ → ℝ}
    (hg : GenericDiscs t c r) (hr : ∀ i, 0 < r i) :
    ∃ J : Finset (ℕ × ℝ × ℝ),
      (∀ z ∈ J, z.1 ∈ t ∧ -Real.pi ≤ z.2.1 ∧ z.2.1 ≤ z.2.2 ∧ z.2.2 ≤ Real.pi) ∧
      frontier (⋃ n ∈ t, closedBall (c n) (r n)) =
        ⋃ z ∈ J, discCircle (c z.1) (r z.1) '' Icc z.2.1 z.2.2 := by
  classical
  let A := exposedAngles t c r
  let J : Set (ℕ × ℝ × ℝ) := {z | z.1 ∈ t ∧ z.2.1 ∈ frontier (A z.1) ∧
     z.2.2 ∈ frontier (A z.1) ∧ z.2.1 ≤ z.2.2 ∧ Icc z.2.1 z.2.2 ⊆ A z.1}
  have hJ : J.Finite := by
    have hF : ∀ i ∈ t, (frontier (A i)).Finite := fun i hi =>
      exposedAngles_frontier_finite hg i hi (hr i)
    refine (t.finite_toSet.biUnion (fun i hi => (finite_singleton i).prod
      ((hF i hi).prod (hF i hi)))).subset ?_
    intro z hz
    exact mem_iUnion₂.mpr ⟨z.1,hz.1,rfl,hz.2.1,hz.2.2.1⟩
  refine ⟨hJ.toFinset,?_,?_⟩
  · intro z hz
    have h := hJ.mem_toFinset.mp hz
    have hA := exposedAngles_compact t c r z.1 (hr z.1)
    have hsub : frontier (A z.1) ⊆ A z.1 := frontier_subset_closure.trans hA.isClosed.closure_eq.subset
    exact ⟨h.1,(hsub h.2.1).1.1,h.2.2.2.1,(hsub h.2.2.1).1.2⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (frontier_disc_subset t c r hx)
    obtain ⟨y,hy,rfl⟩ := discCircle_covers (c i) (r i) (hr i) hm
    obtain ⟨a,ha,b,hb,hy',hsub⟩ := compact_interval_from_frontier
      (exposedAngles_compact t c r i (hr i)) (show y ∈ A i from ⟨hy,hx⟩)
    have hz : (i,a,b) ∈ J := ⟨hi,ha,hb,hy'.1.trans hy'.2,hsub⟩
    exact mem_iUnion₂.mpr ⟨(i,a,b), hJ.mem_toFinset.mpr hz,y,hy',rfl⟩
  · intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := mem_iUnion₂.mp hx
    exact ((hJ.mem_toFinset.mp hz).2.2.2.2 hy).2

end
end Ritangle2020
