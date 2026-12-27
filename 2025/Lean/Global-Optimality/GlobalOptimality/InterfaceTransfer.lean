module

public import GlobalOptimality.ArctanEnclosures
public import GlobalOptimality.PowerCellPeriod

@[expose] public section

open Achievability

namespace GlobalOptimality

noncomputable def sectorRatio (x : ℝ) : ℝ := x / Real.arctan x

/-- At the equal-radius vertex clearance, the sector coefficient is the
reciprocal of the triangular packing fraction. -/
theorem sectorRatio_equal : sectorRatio (Real.sqrt 3)⁻¹ =
    2*Real.sqrt 3/Real.pi := by
  unfold sectorRatio
  rw [Real.arctan_inv_sqrt_three]
  have hs : 0 < Real.sqrt (3:ℝ) := by positivity
  have hp := Real.pi_pos
  field_simp
  nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

/-- A sector satisfying a stronger cost can reserve the baseline and
transfer the remaining fraction of its area. -/
theorem sector_surplus {area baseline stronger amount : ℝ}
    (hs : 0 < stronger) (hb : 0 ≤ baseline)
    (hcost : stronger*amount ≤ area) :
    baseline*amount + (1-baseline/stronger)*area ≤ area := by
  have h₁ : amount ≤ area/stronger := (le_div_iff₀ hs).2 (by simpa [mul_comm] using hcost)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hb
  nlinarith only [h₂,show baseline*(area/stronger)=baseline/stronger*area by ring]

/-- A medium/large interface transfers the unused part of its medium
triangle's area to the large sector. The inputs are the per-sector area
and side-length estimates obtained from the two cells. -/
theorem interface_transfer {M R ell thetaM thetaR AM AR baseline gm gr : ℝ}
    (hM : 0 ≤ M) (hgm : 0 < gm) (hbase : 0 ≤ baseline) (hbg : baseline ≤ gm)
    (hm : gm*(M^2*thetaM/2) ≤ AM) (hr : gr*(R^2*thetaR/2) ≤ AR)
    (htriangle : M*ell/2 ≤ AM) (hangle : R*thetaR ≤ ell) :
    baseline*(M^2*thetaM/2) +
      ((gr*R^2)*thetaR/2+(1-baseline/gm)*(M*R*thetaR/2)) ≤ AM+AR := by
  have h := sector_surplus hgm hbase hm
  have hcoef : 0 ≤ 1-baseline/gm := sub_nonneg.mpr ((div_le_one hgm).2 hbg)
  have hlen := mul_le_mul_of_nonneg_left hangle hM
  have harea : M*R*thetaR/2 ≤ AM := by nlinarith only [hlen,htriangle]
  have hsave := mul_le_mul_of_nonneg_left harea hcoef
  nlinarith only [h,hr,hsave]

end GlobalOptimality

end
