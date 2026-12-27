import GlobalOptimality.MixedCases

/-! # Transfers on a mixed face

Only a side between two original middle vertices can carry a transfer.
The sum of the endpoint allowances at angle π/6 pays for that side.
-/

namespace GlobalOptimality.Mixed.Layout
open Real
open scoped EuclideanGeometry
noncomputable section
set_option maxHeartbeats 900000

private theorem angle_estimate {a b c : ℂ} {r : ℝ} (hr : 0 < r)
    (hx : 8.5*r ≤ dist a b) (hd : dist a b - dist a c ≤ 1.655*r)
    (hl : 2*r ≤ dist c b) (hu : dist c b ≤ 3.54*r) : π/6 ≤ ∠ a b c := by
  let x := dist a b/r
  let y := dist a c/r
  let l := dist c b/r
  have hx₀ : 8.5 ≤ x := (le_div_iff₀ hr).mpr hx
  have hl₀ : 2 ≤ l := (le_div_iff₀ hr).mpr hl
  have hu₀ : l ≤ 3.54 := (div_le_iff₀ hr).mpr hu
  have hy : x - 1.655 ≤ y := by
    have he : x-y ≤ 1.655 := by unfold x y;rw [← sub_div];exact (div_le_iff₀ hr).mpr hd
    linarith
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ x - 1.655) hy 2
  have hcos : y*y = x*x + l*l - 2*x*l*cos (∠ a b c) := by
    unfold x y l
    field_simp
    linarith only [EuclideanGeometry.law_cos a b c]
  have h₁ : 2*x*l*cos (∠ a b c) ≤ 2*x*1.655 + l^2 - 1.655^2 := by
    linarith only [hcos,hsq]
  have h₂ : 2*x*1.655 + l^2 - 1.655^2 ≤ l/2*(2*x*1.655 + 4 - 1.655^2) := by
    have h₃ : 0 ≤ (l - 2)*(2*x*1.655 - 1.655^2 - 2*l) := mul_nonneg (by linarith) (by linarith)
    linarith only [h₃]
  have h₄ : 2*x*1.655 + 4 - 1.655^2 ≤ 4*x*0.866 := by linarith
  have hx' : 0 < x := by linarith
  have hl' : 0 < l := by linarith
  have h₅ : cos (∠ a b c) ≤ 0.866 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*x*l by positivity)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ l/2)]
  by_contra! h
  have h₆ : 0.866 < cos (π/6) := by rw [cos_pi_div_six];linarith [Collar.sqrt_bounds.1]
  have h₇ := strictAntiOn_cos
    (show ∠ a b c ∈ Set.Icc 0 π from ⟨EuclideanGeometry.angle_nonneg _ _ _,
      EuclideanGeometry.angle_le_pi _ _ _⟩)
    (show π/6 ∈ Set.Icc 0 π from ⟨by positivity,by linarith [pi_pos]⟩) h
  linarith

variable {d : Fee} {r R : ℝ} (F : Layout d r R)

theorem at_middle {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : F.tag i ≠ .mid) (hj : F.tag j = .mid) (hk : F.tag k = .mid)
    (hb : d.scale = .weighted) : π/6 ≤ F.θ j := by
  by_cases h : F.tag i = .large
  · have hs := F.upper
    have ht := F.small (i := j) (by simp [hj])
    have hu := F.small (i := k) (by simp [hk])
    norm_num [hb,Scale.base] at hs ht hu
    have hz := F.big h
    rw [F.angle hij.symm hjk hik]
    apply angle_estimate F.hr
    · linarith [F.large,F.outside hij h hj]
    · linarith [dist_triangle_left (F.x i) (F.x j) F.o,F.outside hik h hk]
    · exact F.middle hjk.symm hk hj
    · linarith [dist_triangle_left (F.x k) (F.x j) F.o]
  have hn : ∀ l, F.tag l ≠ .large := by
    intro l
    rcases (show l = i ∨ l = j ∨ l = k by omega) with rfl|rfl|rfl <;> simp [*]
  obtain ⟨hρ,hsep⟩ := F.minor hn
  exact F.minimum F.base_pos hρ hsep j

/-- Prices include the multiplicative rate, but no angle factor.
The last sum is the doubled charge for short edges. -/
theorem charge (hm : ¬∀ l, F.tag l = .mid) {μ : ℝ} (hμ : 0 < μ)
    (price transfer fee : Fin 3 → ℝ)
    (hprice : ∀ i, price i ≤ μ*π*F.coeff i)
    (hfee : ∀ i, fee i ≤ μ*F.edge i (i+1))
    (htransfer : ∀ j, 0 < transfer j →
      F.tag j = .mid ∧ F.tag (j+1) = .mid ∧ d.scale = .weighted ∧
      6*transfer j ≤ (μ*r^2*d.W-price j)+(μ*r^2*d.W-price (j+1))) :
    (∑ i, F.θ i/π*price i) + (∑ i, transfer i) + ∑ i, fee i ≤ μ*F.D := by
  have ha (i : Fin 3) : F.θ i/π*price i ≤ μ*F.corner i := by
    have hg := mul_le_mul_of_nonneg_left (hprice i) (div_nonneg (F.range i).1.le pi_pos.le)
    apply hg.trans
    rw [corner]
    exact le_of_eq (by field_simp)
  have hb (i : Fin 3) (hi : F.tag i = .mid) (hθ : π/6 ≤ F.θ i) :
      F.θ i/π*price i+(μ*r^2*d.W-price i)/6 ≤ μ*F.corner i := by
    have hp := hprice i
    simp only [coeff,hi] at hp
    have he : μ*π*(r^2*d.W/π) = μ*r^2*d.W := by field_simp
    rw [he] at hp
    have hg := mul_le_mul_of_nonneg_right ((le_div_iff₀ pi_pos).mpr
      (show 1/6*π ≤ F.θ i by linarith)) (sub_nonneg.mpr hp)
    simp only [corner,coeff,hi]
    rw [show μ*(r^2*d.W/π*F.θ i) = F.θ i/π*(μ*r^2*d.W) by field_simp]
    linarith only [hg]
  apply le_trans _ (mul_le_mul_of_nonneg_left (F.bound hm) hμ.le)
  rw [mul_add,Finset.mul_sum,Finset.mul_sum]
  apply add_le_add _ (Finset.sum_le_sum (fun i _ => hfee i))
  obtain ⟨i,hi⟩ := not_forall.mp hm
  let j := i+1
  let k := i+2
  have hij : i ≠ j := by unfold j;omega
  have hik : i ≠ k := by unfold k;omega
  have hjk : j ≠ k := by unfold j k;omega
  have hti : transfer i ≤ 0 := le_of_not_gt fun h => hi (htransfer i h).1
  have htk : transfer k ≤ 0 := le_of_not_gt fun h =>
    hi (by rw [← show k+1 = i by unfold k;omega];exact (htransfer k h).2.1)
  rw [sum_three _ hij hik hjk,sum_three transfer hij hik hjk,sum_three _ hij hik hjk]
  by_cases ht : 0 < transfer j
  · obtain ⟨hj,hk,hs,hh⟩ := htransfer j ht
    rw [show j+1 = k by unfold j k;omega] at hk hh
    linarith only [hti,htk,hh,ha i,
      hb j hj (F.at_middle hij hik hjk hi hj hk hs),
      hb k hk (F.at_middle hik hij hjk.symm hi hk hj hs)]
  linarith only [hti,htk,ht,ha i,ha j,ha k]

end
end GlobalOptimality.Mixed.Layout
