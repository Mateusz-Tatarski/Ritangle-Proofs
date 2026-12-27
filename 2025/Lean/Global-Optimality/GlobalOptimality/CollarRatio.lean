import GlobalOptimality.Collar

/-! # The ratio restriction for the preliminary packing bounds

The two-radius Florian inequality is isolated as an external input.
The value at ratio one eighth is bounded by the quintic arctangent
enclosure. The only additional finite computation is the small mesh
estimate on middle radii from 9.375 to 20.
-/

namespace GlobalOptimality
open Real Finset
noncomputable section

def florian (x : ℝ) : ℝ :=
  ((1-x^2)*arcsin (x/(1+x)) + π*x^2/2) / (x*√(1+2*x))

/-- Florian's two-radius packing bound at one eighth. -/
def FlorianEighth : Prop :=
  ∀ (A : Arrangement) (C : Classes A), C.R ≤ 8*C.r →
    C.M+C.Q ≤ florian (1/8)

theorem florian_eighth : florian (1/8) ≤ 0.960 := by
  let z := 1 / √(80:ℝ)
  have hpos : 0 < z := by unfold z; positivity
  have hz : z^2 = 1/80 := by
    unfold z
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hz' : z ≤ 0.1118034 := le_of_sq_le_sq (by rw [hz];norm_num) (by norm_num)
  have ha : arcsin (1/9) = arctan z := by
    rw [arctan_eq_arcsin,hz]
    congr 1
    apply le_antisymm
    · apply le_of_sq_le_sq _ (by positivity)
      rw [div_pow,div_pow,hz,Real.sq_sqrt (by norm_num)]
      norm_num
    · apply le_of_sq_le_sq _ (by positivity)
      rw [div_pow,hz,div_pow,Real.sq_sqrt (by norm_num)]
      norm_num
  have h₁ := arctan_upper_quintic hpos.le
  have h₂ : arctan z ≤ 0.1113411 := by
    rw [show z^3 = z*z^2 by ring,show z^5 = z*(z^2)^2 by ring,hz] at h₁
    linarith
  have h₃ : 1.11803 ≤ √(1+2*(1/8:ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  unfold florian
  rw [show (1/8:ℝ)/(1+1/8) = 1/9 by norm_num,ha,div_le_iff₀ (by positivity)]
  linarith [Real.pi_lt_d6]

/-- The finite threshold tables for the five small-radius bands.
The exponent of the mesh denominator is included in both endpoints:
360000 = (64·9.375)² and 1638400 = (64·20)². -/
def RatioMesh : Prop :=
  ∀ k rate : ℕ, (k,rate) ∈ [(4,321384),(5,320128),(6,319499),(7,318871),(9,317929)] →
    ∃ rows, MeshCount.packingCheck 64 20 k rate 1638400 360000 rows = true

theorem ratio_mesh_cap (h : RatioMesh) {k rate : ℕ}
    (hk : (k,rate) ∈ [(4,321384),(5,320128),(6,319499),(7,318871),(9,317929)])
    {r : ℝ} (hr : 9.375 ≤ r) (hr' : r < 20) :
    SiteCap r (k+rate/100000*r^2) := by
  obtain ⟨rows,hrows⟩ := h k rate hk
  apply MeshCount.packingCheck_sound (by decide) hrows (by exact_mod_cast hr'.le)
  · norm_num
    nlinarith
  · norm_num
    nlinarith

theorem ratio_cap (disc : BoundedCounts) (h : RatioMesh) {r : ℝ} (hr : 9.375 ≤ r)
    (hr' : r < 900) {k rate : ℕ}
    (hk : (k,rate) ∈ [(4,321384),(5,320128),(6,319499),(7,318871),(9,317929)])
    {l : ℝ} (hl' : (rate:ℝ)/100000 ≤ l * 3.141592)
    (hl : 1.012 ≤ l) :
    SiteCap r (k+l*(π*r^2)) := by
  have hp := Real.pi_gt_d6
  have hco : (rate:ℝ)/100000 ≤ l * π :=
    hl'.trans (mul_le_mul_of_nonneg_left hp.le (by linarith))
  by_cases hr₁ : r < 20
  · apply (ratio_mesh_cap h hk hr hr₁).mono le_rfl
    linarith [mul_le_mul_of_nonneg_right hco (sq_nonneg r)]
  have h₁ : 20 ≤ r := le_of_not_gt hr₁
  have hk₀ : 4 ≤ k := by
    simp at hk
    rcases hk with h|h|h|h|h <;> omega
  by_cases h₀ : r < 75
  · apply (SiteCap.packing_20 h₁ h₀).mono le_rfl
    have h₃ : 1 ≤ (l * π - 0.91562*(2*√3))*r^2 := by
      have hb : 0.0025 ≤ l*π - 0.91562*(2*√3) := by
        linarith [mul_le_mul_of_nonneg_right hl Real.pi_pos.le,Collar.sqrt_bounds.2]
      nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg r)]
    linarith [show (4:ℝ) ≤ k by exact_mod_cast hk₀]
  have h₂ : 75 ≤ r := le_of_not_gt h₀
  apply (disc.small h₂ hr').mono le_rfl
  have h₃ : 3.141592 + 0.54/75 ≤ l * π := by
    linarith [mul_le_mul_of_nonneg_right hl Real.pi_pos.le]
  linarith [mul_le_mul_of_nonneg_right h₃ (sq_nonneg r),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ r by linarith),Nat.cast_nonneg (α := ℝ) k]

namespace Candidate
variable {A : Arrangement} (C : Candidate A)

/-- Above the comparison threshold the site caps and two-radius
area bound already contradict the assumed score. -/
theorem ratio (disc : BoundedCounts) (hfl : FlorianEighth) (hmesh : RatioMesh)
    (hs : bound ≤ A.score) (h : C.StraightBounds) :
    8*C.classes.r < C.classes.R := by
  by_contra! hr
  let c := C.classes
  have hR : 75 ≤ c.R := C.radius_lower
  have hm : 9.375 ≤ c.r := by unfold c; linarith
  have hm' : c.r < 900 := c.hrR.trans h.upper
  have hN := c.outer_site_cap disc hR h.upper
  have harea := (hfl A c hr).trans florian_eighth
  have test {k rate : ℕ} {l : ℝ}
      (hk : SiteCap c.s k)
      (hpair : (k,rate) ∈ [(4,321384),(5,320128),(6,319499),(7,318871),(9,317929)])
      (h₁ : (rate:ℝ)/100000 ≤ l*3.141592) (h₂ : 1.012 ≤ l)
      (h₃ : (k:ℝ)/322+l*0.960 < 1) : False := by
    exact c.comparable_test hs hk (ratio_cap disc hmesh hm hm' hpair h₁ h₂)
      hN hR harea (by linarith) h₃
  by_cases h₁ : c.s < 1
  · apply test (k := 4) (rate := 321384) (l := 1.023) (by simpa using SiteCap.small h₁)
      (by decide) <;> norm_num
  by_cases h₂ : c.s < 1.118
  · apply test (k := 5) (rate := 320128) (l := 1.019) _ (by decide) <;> norm_num
    intro z
    exact_mod_cast MeshCount.card_le_5 (c := z) (r := c.s) (by nlinarith [c.hs])
  by_cases h₃ : c.s < 1.25
  · apply test (k := 6) (rate := 319499) (l := 1.017) _ (by decide) <;> norm_num
    intro z
    exact_mod_cast MeshCount.card_le_6 (c := z) (r := c.s) (by nlinarith [c.hs])
  by_cases h₄ : c.s < 1.408
  · apply test (k := 7) (rate := 318871) (l := 1.015) _ (by decide) <;> norm_num
    intro z
    exact_mod_cast MeshCount.card_le_7 (c := z) (r := c.s) (by nlinarith [c.hs])
  apply test (k := 9) (rate := 317929) (l := 1.012) _ (by decide) <;> norm_num
  intro z
  exact_mod_cast MeshCount.card_le_9 (c := z) (r := c.s) (by nlinarith [c.hs,h.start])

theorem collar_from_rows (disc : BoundedCounts) (hnum : Collar.TwoLargeCheck)
    (hfl : FlorianEighth) (hmesh : RatioMesh)
    (hs : bound ≤ A.score) (h : C.StraightBounds) :
    2*√3*C.classes.r^2*C.classes.J + (1+C.classes.collarGain)*C.classes.Q ≤ 1 :=
  C.collar hnum (C.ratio disc hfl hmesh hs h).le

end Candidate

/-- The collar estimate applies to selected classes after any
simultaneous radius reduction preserving the 8-to-1 ratio. -/
theorem Arrangement.collar_reduced (A : Arrangement) (hnum : Collar.TwoLargeCheck)
    (I J : Finset (Fin A.orbitCount)) (hIJ : Disjoint I J) {r R : ℝ}
    (hr : 0 < r) (hR : 8*r ≤ R)
    (hI : ∀ i ∈ I, r ≤ A.radius i) (hJ : ∀ i ∈ J, R ≤ A.radius i) :
    2*√3*r^2*(I.card/A.cellArea) +
      (1+(if 12*r ≤ R then 0.22*r/R else 0.16*r/R))*(π*R^2*(J.card/A.cellArea)) ≤ 1 := by
  by_cases hm : (I ∪ J).Nonempty
  · let ρ := fun i => if i ∈ I then r else R
    have hmin (i : Fin A.orbitCount) (_ : i ∈ I ∪ J) : r ≤ ρ i := by
      unfold ρ
      split <;> linarith
    have hmax (i : Fin A.orbitCount) (hi : i ∈ I ∪ J) : ρ i ≤ A.radius i := by
      unfold ρ
      split
      · exact hI i ‹i ∈ I›
      · exact hJ i ((mem_union.mp hi).resolve_left ‹i ∉ I›)
    obtain ⟨X,P,hb,hreal,hfill⟩ := A.reduced_saturated_packing hm hr ρ hmin hmax
    have hradii (i : ↥(I ∪ J) ⊕ X) : P.radius i = r ∨ P.radius i = R := by
      rcases i with i|x
      · rw [(hreal i).2]
        unfold ρ
        split <;> simp
      · exact Or.inl (hfill x).2
    have harea := Collar.packing P hnum hr hR hb hradii
    rw [Fintype.sum_sum_type] at harea
    have hfill' : 0 ≤ ∑ x : X, π * Collar.charge r R (P.radius (.inr x)) := by
      apply sum_nonneg
      intro x _
      rw [(hfill x).2,Collar.charge_unit hr hR]
      positivity
    let f := fun i => π * Collar.charge r R (ρ i)
    have hreal' : (∑ i : ↥(I ∪ J), π * Collar.charge r R (P.radius (.inl i))) =
        (I.card:ℝ)*(2*√3*r^2) +
          (J.card:ℝ)*((1+(if 12*r ≤ R then 0.22*r/R else 0.16*r/R))*(π*R^2)) := by
      simp_rw [fun i => (hreal i).2]
      rw [sum_coe_sort (I ∪ J) f,sum_union hIJ]
      have h₁ : (∑ i ∈ I, f i) = (I.card:ℝ) * (2*√3*r^2) := by
        rw [sum_congr rfl (g := fun _ => 2*√3*r^2) (fun i hi => ?_),sum_const,nsmul_eq_mul]
        unfold f ρ
        rw [ite_eq_left hi]
        exact Collar.charge_unit hr hR
      have h₂ : (∑ i ∈ J, f i) =
          (J.card:ℝ)*((1+(if 12*r ≤ R then 0.22*r/R else 0.16*r/R))*(π*R^2)) := by
        rw [sum_congr rfl (g := fun _ =>
          (1+(if 12*r ≤ R then 0.22*r/R else 0.16*r/R))*(π*R^2)) (fun i hi => ?_),
          sum_const,nsmul_eq_mul]
        unfold f ρ
        rw [ite_eq_right (fun he => disjoint_left.mp hIJ he hi)]
        exact Collar.charge_large hr hR
      exact congrArg₂ (·+·) h₁ h₂
    rw [hreal'] at harea
    have hp := A.cellArea_pos
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_add, mul_one, ← mul_assoc]
    have hQ : A.cellArea * (I.card/A.cellArea) = I.card := mul_div_cancel₀ _ hp.ne'
    have hQ' : A.cellArea * (J.card/A.cellArea) = J.card := mul_div_cancel₀ _ hp.ne'
    calc
      _ = (I.card:ℝ)*(2*√3*r^2) + (J.card:ℝ)*((1+(if 12*r ≤ R then 0.22*r/R else 0.16*r/R))*(π*R^2)) := by
        linear_combination 2*√3*r^2*hQ + (1+(if 12*r ≤ R then 0.22*r/R else 0.16*r/R))*(π*R^2)*hQ'
      _ ≤ A.cellArea := by linarith
  · obtain ⟨hI,hJ⟩ := union_eq_empty.mp (not_nonempty_iff_eq_empty.mp hm)
    simp [hI,hJ]

end
end GlobalOptimality

