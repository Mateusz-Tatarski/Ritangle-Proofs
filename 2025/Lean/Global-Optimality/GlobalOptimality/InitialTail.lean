import GlobalOptimality.InitialCover
import GlobalOptimality.InitialGrowth

/-! # The initial comparison when the middle radius is at least fourteen -/

namespace GlobalOptimality.Initial
open Real Finset
noncomputable section

variable {A : Arrangement} (C : Classes A)

private theorem charged {k l t x : ℝ} (hx : 14 ≤ x) (hx' : x ≤ 75)
    (h : ∀ (z : ℝ), 14 ≤ z → z ≤ 75 → ∀ d : DiscAddress A, d.size = z →
      totalCap z ≤ k+l*π*(z+t)^2) :
    totalCap x*A.largeDensity x ≤ (k+l*π*(x+t)^2)*A.largeDensity x := by
  by_cases hn : (A.largeOrbits x).Nonempty
  · obtain ⟨i,hi⟩ := hn
    exact mul_le_mul_of_nonneg_right (h x hx hx' ⟨i,0,0⟩ (mem_filter.mp hi).2)
      (A.largeDensity_nonneg x)
  · simp [Arrangement.largeDensity,not_nonempty_iff_eq_empty.mp hn]

private theorem tail_impossible (hs : 322 ≤ A.score) (hr : 14 ≤ C.r) (hR : C.R ≤ 75)
    {k l : ℝ} {t f : ℚ} (hk : SiteCap C.s k) (hl : 0 ≤ l)
    (ht : 0 ≤ t) (hf : testF ((14+t)/(75+t)) f = true)
    (hg : t = 0 ∨ ∃ b : ℚ, (b:ℝ) ≤ C.s ∧ forbiddenTriple h₀ 14 14 b = true ∧
      shift 14 b t = true)
    (hn : k/322+l*(f:ℝ) < 1)
    (h : ∀ (z : ℝ), 14 ≤ z → z ≤ 75 → ∀ d : DiscAddress A, d.size = z →
      totalCap z ≤ k+l*π*(z+t)^2) : False := by
  have ht' : 0 ≤ (t:ℝ) := by exact_mod_cast ht
  have hp := C.hs'
  have hp' := C.hR
  have hu : C.r+t ≤ C.R+(t:ℝ) := by linarith [C.hrR]
  have hb : π*(C.r+t)^2*C.J + π*(C.R+t)^2*C.K ≤ florian ((C.r+t)/(C.R+t)) := by
    rcases hg with rfl | ⟨b,hb,hg,hg'⟩
    · simpa using plain_packing C hp le_rfl
    · exact shifted_packing C (by positivity) hu (by norm_num; exact hr)
        (by norm_num; linarith [C.hrR]) hb hg hg hg' hg' le_rfl le_rfl (Or.inr hg)
  have hfl : florian ((C.r+t)/(C.R+t)) ≤ (f:ℝ) := by
    apply testF_sound hf _ ((div_le_one (by positivity)).mpr hu)
    push_cast
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
  have hr' := C.hrR.le.trans hR
  have hR' := hr.trans C.hrR.le
  have h₁ := C.coverage hk (total_bound hr hr') (total_bound hR' hR)
  have h₂ := mul_le_mul_of_nonneg_left (C.density_le hs) hk.nonneg
  have h₃ := mul_le_mul_of_nonneg_left (hb.trans hfl) hl
  have hj : totalCap C.r*C.J ≤ (k+l*π*(C.r+t)^2)*C.J := charged hr hr' h
  have hk' : totalCap C.R*C.K ≤ (k+l*π*(C.R+t)^2)*C.K := charged hR' hR h
  linarith only [h₁,h₂,h₃,hj,hk',hn]

private theorem envelope_le {z : ℝ} (_h : 14 ≤ z) (_h' : z ≤ 75) :
    totalCap z ≤ 44+3.141592*z^2 := min_le_right _ _

theorem tail (hs : 322 ≤ A.score) (hr : 14 ≤ C.r) (hR : C.R ≤ 75)
    {s : Small} (hm : s ∈ smalls) (hs₁ : (s.low:ℝ) ≤ 1000*C.s)
    (hs₂ : 1000*C.s < s.high) : False := by
  have hk : ∀ k : ℕ, s.k ≤ k → SiteCap C.s k := fun k hh =>
    (smalls_valid s hm C.s C.hs.le hs₂).mono le_rfl (Nat.cast_le.mpr hh)
  have h : smalls.all (fun s => decide (s.k ≤ 9 ∨ 1578 ≤ s.low ∧ s.k ≤ 21 ∨
      2500 ≤ s.low ∧ s.k ≤ 32 ∨ 3097 ≤ s.low ∧ s.k ≤ 48)) = true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp h s hm) with h | ⟨a,h⟩ | ⟨a,h⟩ | ⟨a,h⟩
  · refine tail_impossible C hs hr hR (l := 1.023) (t := 0) (f := 0.948)
      (hk 9 h) (by norm_num) (by norm_num) (by decide +kernel) (.inl rfl) (by norm_num) ?_
    intro z hz hz' d hd
    norm_num
    apply (show totalCap z ≤ 9+1.023*3.141592*z^2 from min_le_left _ _).trans
    linarith only [mul_le_mul_of_nonneg_right pi_gt_d6.le (sq_nonneg z)]
  · have ha : (1578:ℝ) ≤ s.low := by exact_mod_cast a
    refine tail_impossible C hs hr hR (l := 0.979) (t := 1.3) (f := 0.948)
      (hk 21 h) (by norm_num) (by norm_num) (by decide +kernel)
      (.inr ⟨1.578,by norm_num; linarith,by decide +kernel,by decide +kernel⟩) (by norm_num) ?_
    intro z hz hz' d hd
    norm_num
    linarith only [envelope_le hz hz',hz,
      mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hz'),
      mul_le_mul_of_nonneg_right pi_gt_d6.le (sq_nonneg (z+1.3))]
  · have ha : (2500:ℝ) ≤ s.low := by exact_mod_cast a
    refine tail_impossible C hs hr hR (l := 0.952) (t := 2.15) (f := 0.945)
      (hk 32 h) (by norm_num) (by norm_num) (by decide +kernel)
      (.inr ⟨2.5,by norm_num; linarith,by decide +kernel,by decide +kernel⟩) (by norm_num) ?_
    intro z hz hz' d hd
    norm_num
    linarith only [envelope_le hz hz',hz,hz',
      mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hz'),
      mul_le_mul_of_nonneg_right pi_gt_d6.le (sq_nonneg (z+2.15))]
  · have ha : (3097:ℝ) ≤ s.low := by exact_mod_cast a
    have hb : ((3.097:ℚ):ℝ) ≤ C.s := by norm_num; linarith
    refine tail_impossible C hs hr hR (l := 0.88) (t := 2.5) (f := 0.945)
      (hk 48 h) (by norm_num) (by norm_num) (by decide +kernel)
      (.inr ⟨3.097,hb,by decide +kernel,by decide +kernel⟩) (by norm_num) ?_
    intro z hz hz' d hd
    have hx := A.radius_lt_of_forbidden_pair d (R := 24)
      (by decide +kernel) (fun e => hb.trans (C.radius_min e))
    rw [hd] at hx
    norm_num at hx ⊢
    linarith only [envelope_le hz hz',hz,hx,
      mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hx.le),
      mul_le_mul_of_nonneg_right pi_gt_d6.le (sq_nonneg (z+2.5))]

end
end GlobalOptimality.Initial
