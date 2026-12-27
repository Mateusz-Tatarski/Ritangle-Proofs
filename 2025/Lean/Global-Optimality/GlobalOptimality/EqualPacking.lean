module

public import GlobalOptimality.PowerFan
public import GlobalOptimality.DensityInequalities

@[expose] public section

open scoped BigOperators

open Achievability

namespace GlobalOptimality

/-- Equal-radius subpackings occupy at most the triangular packing
fraction, even inside an arrangement with other radii. -/
theorem Arrangement.equal_radius_areaFraction (A : Arrangement)
    (I : Finset (Fin A.orbitCount)) {r : ℝ} (hr : 0 < r)
    (hI : ∀ i ∈ I, A.radius i = r) :
    A.areaFraction I ≤ Real.pi/(2*Real.sqrt 3) := by
  have hp := A.radius_ratio_packing I A.radius hr
    (fun i hi => (hI i hi).ge) (fun d e _ _ hne => DiscAddress.separation hne)
  have ha : Real.sqrt (r*r^2/(r+2*r))/r=(Real.sqrt 3)⁻¹ := by
    have he : r*r^2/(r+2*r)=r^2/3 := by field_simp; ring
    rw [he,Real.sqrt_div (sq_nonneg r),Real.sqrt_sq hr.le]
    have hs : Real.sqrt (3:ℝ) ≠ 0 := by positivity
    field_simp
  have hsum : (∑ i ∈ I, Real.pi*(A.radius i)^2*
      sectorRatio (Real.sqrt (A.radius i*r^2/(A.radius i+2*r))/A.radius i)) =
      (∑ i ∈ I, Real.pi*(A.radius i)^2)*(2*Real.sqrt 3/Real.pi) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hI i hi,ha,sectorRatio_equal]
  rw [hsum] at hp
  unfold Arrangement.areaFraction
  apply (div_le_div_iff₀ A.cellArea_pos (by positivity : 0 < 2*Real.sqrt 3)).2
  have hh := (div_le_iff₀ Real.pi_pos).1
    (show (∑ i ∈ I, Real.pi*(A.radius i)^2)*(2*Real.sqrt 3)/Real.pi ≤ A.cellArea by
      rw [mul_div_assoc]
      exact hp)
  linarith only [hh,mul_comm A.cellArea Real.pi]

/-- The two selected classes satisfy the radius-ratio area constraint. -/
theorem Arrangement.two_radius_areaFraction (A : Arrangement)
    (I J : Finset (Fin A.orbitCount)) (hIJ : Disjoint I J) {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R)
    (hi : ∀ i ∈ I, A.radius i = r) (hj : ∀ i ∈ J, A.radius i = R) :
    (2*Real.sqrt 3/Real.pi)*A.areaFraction I +
      sectorRatio (Real.sqrt (R*r^2/(R+2*r))/R)*A.areaFraction J ≤ 1 := by
  classical
  have h := A.radius_ratio_packing (I ∪ J) A.radius hr
    (fun i h => (Finset.mem_union.mp h).elim
      (fun hm => (hi i hm).ge) (fun hm => hR.trans_eq (hj i hm).symm))
    (fun _ _ _ _ hn => DiscAddress.separation hn)
  rw [Finset.sum_union hIJ] at h
  have ha : Real.sqrt (r*r^2/(r+2*r))/r=(Real.sqrt 3)⁻¹ := by
    have he : r*r^2/(r+2*r)=r^2/3 := by field_simp; ring
    rw [he,Real.sqrt_div (sq_nonneg r),Real.sqrt_sq hr.le]
    have hs : Real.sqrt (3:ℝ) ≠ 0 := by positivity
    field_simp
  have he (K : Finset (Fin A.orbitCount)) (a : ℝ)
      (ha' : ∀ i ∈ K, sectorRatio (Real.sqrt (A.radius i*r^2/(A.radius i+2*r))/A.radius i)=a) :
      (∑ i ∈ K, Real.pi*(A.radius i)^2*
        sectorRatio (Real.sqrt (A.radius i*r^2/(A.radius i+2*r))/A.radius i)) =
        a*(∑ i ∈ K, Real.pi*(A.radius i)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hm => by rw [ha' i hm,mul_comm]
  rw [he I _ (fun i hm => by rw [hi i hm,ha,sectorRatio_equal]),
    he J _ (fun i hm => by rw [hj i hm])] at h
  unfold Arrangement.areaFraction
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact (div_le_one A.cellArea_pos).2 h

end GlobalOptimality

end
