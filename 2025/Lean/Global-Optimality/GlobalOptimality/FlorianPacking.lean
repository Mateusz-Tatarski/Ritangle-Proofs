import GlobalOptimality.FlorianFaces

/-! # Integration of the Florian estimate -/

namespace GlobalOptimality.Florian
open Real Finset
open scoped EuclideanGeometry
noncomputable section

theorem minimum {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    π ≤ 2*√3 * florian (u/v) := by
  have hv := hu.trans_le huv
  have hs : u/v ∈ Set.Ioc (0:ℝ) 1 := ⟨by positivity,(div_le_one hv).mpr huv⟩
  have h := antitone hs (by norm_num : (1:ℝ) ∈ Set.Ioc 0 1) hs.2
  have hf : florian 1 = π/(2*√3) := by
    unfold florian
    norm_num
    ring
  rw [hf] at h
  exact (div_le_iff₀ (by positivity : 0 < 2*√3)).mp h |>.trans_eq (mul_comm _ _)

variable {A : Arrangement} {ι : Type} (P : SupportedPacking A ι)

theorem face (hm : Mixed) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hb : P.b = u) (hr : ∀ i, P.radius i = u ∨ P.radius i = v) (f : P.Face) :
    (∑ i : Fin 3, P.size (f.corner i)^2*P.cornerAngle (f,i)) ≤
      florian (u/v)*(2*P.faceArea f) := by
  let a := fun i => P.size (f.corner i)
  let θ := fun i => P.cornerAngle (f,i)
  let T := P.faceTriangle f
  let x := fun i => P.position (f.corner i)
  let s := P.clearance (f.corner 0) f.centre
  have hs : 0 ≤ s := f.support.1.nonneg
  have hs' : s ≤ u := f.support.1.small.le.trans_eq hb
  have htan (i : Fin 3) : dist f.centre (x i) = a i+s := f.support.2 i
  have hsep (i j : Fin 3) (hij : i ≠ j) : a i+a j ≤ dist (x i) (x j) :=
    P.separate (fun he => hij (T.independent.injective (congrArg P.position he)))
  have hθ (i : Fin 3) : θ i = ∠ (x (i+1)) (x i) (x (i+2)) := rfl
  have hθ' (i : Fin 3) : θ i ∈ Set.Ioo 0 π := P.corner_angle_range (f,i)
  have hsum : ∑ i, θ i = π := by
    rw [Fin.sum_univ_three]
    change ∠ (x 1) (x 0) (x 2) + ∠ (x 2) (x 1) (x 0) + ∠ (x 0) (x 2) (x 1) = π
    have he := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (x 1)
      (p₁ := x 2) (p₂ := x 0) (T.independent.injective.ne (by decide))
    rw [EuclideanGeometry.angle_comm (x 2) (x 0) (x 1),
      EuclideanGeometry.angle_comm (x 0) (x 1) (x 2),
      EuclideanGeometry.angle_comm (x 1) (x 2) (x 0)] at he
    exact he
  have hD (i : Fin 3) : 2*P.faceArea f = dist (x (i+2)) (x i) *
      dist (x (i+1)) (x i) * sin (θ i) := P.faceArea_at f i
  have ha (i : Fin 3) : a i = u ∨ a i = v := hr _
  have hsame (b : ℝ) (hb : 0 < b) (hb' : u ≤ b) (h₁ : ∀ i, a i = b) :
      (∑ i, a i^2*θ i) ≤ florian (u/v)*(2*P.faceArea f) := by
    have harea : Collar.weight*b^2 ≤ 2*P.faceArea f := by
      apply Collar.equal_face T hb hs (hs'.trans hb') f.centre
        (fun i => (htan i).trans (by rw [h₁])) _ θ hθ hθ' hsum hD
      intro i j hij
      have h₂ := hsep i j hij
      rw [h₁,h₁,← two_mul] at h₂
      exact h₂
    have hmin := minimum hu huv
    have hf : 0 ≤ florian (u/v) := by
      by_contra! hn
      exact (mul_neg_of_pos_of_neg (by positivity) hn).not_ge (pi_pos.le.trans hmin)
    simp_rw [h₁,← mul_sum,hsum]
    unfold Collar.weight at harea
    linarith only [mul_le_mul_of_nonneg_left harea hf,mul_le_mul_of_nonneg_right hmin (sq_nonneg b)]
  by_cases hl : ∃ i, a i = u
  · by_cases hg : ∃ i, a i = v
    · rw [hD 0]
      apply hm u v s T a f.centre hu huv hs hs' ha hl hg htan hsep
      intro i y hy
      have hne (j : Fin 3) (h : i ≠ j) : f.corner i ≠ f.corner j :=
        fun he => h (T.independent.injective (congrArg P.position he))
      exact P.opposite_segment f.support.1 (hne _ (by fin_cases i <;> decide))
        (hne _ (by fin_cases i <;> decide)) (f.support.2 i) (f.support.2 (i+1))
        (f.support.2 (i+2)) hy
    exact hsame _ hu le_rfl (fun i => (ha i).resolve_right (fun h => hg ⟨i,h⟩))
  exact hsame _ (hu.trans_le huv) huv (fun i => (ha i).resolve_left (fun h => hl ⟨i,h⟩))

theorem aggregate [Fintype ι] (hm : Mixed) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hb : P.b = u) (hr : ∀ i, P.radius i = u ∨ P.radius i = v) :
    ∑ i, π*P.radius i^2 ≤ florian (u/v)*A.cellArea := by
  classical
  let C := fun j : P.Incidence => P.radius j.first.1 ^ 2 * P.cornerAngle j
  have hsum : (∑ j, C j) ≤ florian (u/v)*(2*(∑ f : P.Face, P.faceArea f)) := by
    rw [Fintype.sum_prod_type,mul_sum,mul_sum]
    exact sum_le_sum fun f _ => face P hm hu huv hb hr f
  have hp := P.pieces.area_sum P.faceArea (fun f => (P.faceArea_pos f).le)
    (fun f => (P.faceArea_volume f).symm.le)
  have h : (∑ j, C j) = ∑ i, (2*π)*P.radius i^2 := by
    calc
      _ = ∑ j : P.Incidence, ∑ i, if j.first.1 = i then
          P.radius i^2 * P.cornerAngle j else 0 := by simp [C]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [mul_comm,← P.turn_sum i,mul_sum]
        apply sum_congr rfl
        intro j _
        split <;> simp
  have hf : 0 ≤ florian (u/v) := by
    by_contra! hn
    exact (mul_neg_of_pos_of_neg (by positivity) hn).not_ge (pi_pos.le.trans (minimum hu huv))
  rw [h] at hsum
  simp only [mul_assoc,← mul_sum] at hsum
  rw [← mul_sum]
  linarith only [hsum,mul_le_mul_of_nonneg_left hp hf]

theorem packing (hm : Mixed) : Initial.FlorianPacking := by
  intro A C u v hu huv hsep
  let I := C.middle ∪ C.large
  let ρ := fun i => if i ∈ C.middle then u else v
  have hmin (i : Fin A.orbitCount) (_ : i ∈ I) : u ≤ ρ i := by
    unfold ρ
    split <;> linarith
  have hf : 0 ≤ florian (u/v) := by
    by_contra! hn
    exact (mul_neg_of_pos_of_neg (by positivity) hn).not_ge (pi_pos.le.trans (minimum hu huv))
  by_cases hI : I.Nonempty
  · obtain ⟨X,P,hb,hreal,hfill⟩ := A.separated_saturated_packing hI hu ρ hmin hsep
    have hr (i : I ⊕ X) : P.radius i = u ∨ P.radius i = v := by
      rcases i with i | x
      · rw [(hreal i).2]
        unfold ρ
        split <;> simp
      · exact Or.inl (hfill x).2
    have ha := aggregate P hm hu huv hb hr
    rw [Fintype.sum_sum_type] at ha
    have hnon : 0 ≤ ∑ x : X, π*P.radius (.inr x)^2 :=
      sum_nonneg fun _ _ => by positivity
    have hr' : (∑ i : I, π*P.radius (.inl i)^2) =
        (C.middle.card:ℝ)*(π*u^2)+(C.large.card:ℝ)*(π*v^2) := by
      simp_rw [fun i => (hreal i).2]
      rw [sum_coe_sort I (fun i => π*ρ i^2),sum_union C.middle_large]
      have h₁ : (∑ i ∈ C.middle, π*ρ i^2) = (C.middle.card:ℝ)*(π*u^2) := by
        rw [sum_congr rfl (g := fun _ => π*u^2) (fun i hi => by simp [ρ,hi]),sum_const,nsmul_eq_mul]
      have h₂ : (∑ i ∈ C.large, π*ρ i^2) = (C.large.card:ℝ)*(π*v^2) := by
        rw [sum_congr rfl (g := fun _ => π*v^2) (fun i hi => by
          have hn : i ∉ C.middle := fun h => disjoint_left.mp C.middle_large h hi
          simp [ρ,hn]),sum_const,nsmul_eq_mul]
      exact congrArg₂ (·+·) h₁ h₂
    rw [hr'] at ha
    unfold Classes.J Classes.K Arrangement.largeDensity
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ A.cellArea_pos]
    unfold Classes.middle Classes.large at ha
    linarith
  · have hh := not_nonempty_iff_eq_empty.mp hI
    have h₁ : C.middle = ∅ := eq_empty_of_forall_notMem fun i hi =>
      notMem_empty i (hh ▸ mem_union_left _ hi)
    have h₂ : C.large = ∅ := eq_empty_of_forall_notMem fun i hi =>
      notMem_empty i (hh ▸ mem_union_right _ hi)
    unfold Classes.J Classes.K Arrangement.largeDensity
    rw [← Classes.middle,← Classes.large,h₁,h₂]
    simpa using hf

end
end GlobalOptimality.Florian
