import GlobalOptimality.CellOrder

/-! # Translating a face invoice back into the global ledger -/
namespace GlobalOptimality.Cells
open Mixed Real FinalDensity SupportedPacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {d : Fee} {w : Line}

namespace Cut
variable {E : Run C P d w} {f : P.Face} {z : FinalDensity.Period} (H : Cut E f z)

abbrev angle (_H : Cut E f z) (l : Fin 3) := (E.face f).θ l

def total := invoice w.j H.counts H.survey.direction (H.angle H.i/π) (H.angle H.j/π) (H.angle H.k/π)

theorem shared :
    Repairs.overlaps C E.grants f z = H.plot.sharedCount := by
  have he (l : Fin 3) : grantedAt (C.original X) C.classes.r E.grants (f.corner l) z =
      E.cluster f z l := by
    simp only [Run.cluster,Run.sites,vertexAt,SupportedPacking.shift,grantedAt,zero_add]
  let I := fun i j => ((E.cluster f z i ∩ E.cluster f z j).card:ℝ)
  have hi (i j) : I i j = I j i := by simp only [I,Finset.inter_comm]
  simp only [Repairs.overlaps,Incidence.first,Incidence.second,he]
  rw [side_sum I hi H.ij H.ik H.jk]
  simp only [plot,Plot.sharedCount,overlap,I,Nat.cast_add]
  ring

private theorem circulates (T : Repairs.Transfers (C.relevant ⊕ X)) :
    (∑ l, T.charge (f,l) z) =
      sign H.p * T.value (P.vertexAt (f,z) H.i) (P.vertexAt (f,z) H.j) +
      sign H.p * T.value (P.vertexAt (f,z) H.j) (P.vertexAt (f,z) H.k) +
      sign (!H.p) * T.value (P.vertexAt (f,z) H.i) (P.vertexAt (f,z) H.k) := by
  change (∑ l, T.value (P.vertexAt (f,z) l) (P.vertexAt (f,z) (l+1))) = _
  rw [sum_three _ H.ij H.ik H.jk]
  rcases H.orientations with ⟨hp,ha,_,hb,hc⟩|⟨hp,ha,_,hb,hc⟩
  · simp only [hp,ha,hb,hc,sign,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul]
    rw [T.antisymm (P.vertexAt (f,z) H.k)]
  simp only [hp,ha,hb,hc,sign,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul]
  rw [T.antisymm (P.vertexAt (f,z) H.j),T.antisymm (P.vertexAt (f,z) H.k)]
  ring

theorem balance (μ v c : ℝ) :
    angles C E.grants μ w.j.unit w.j.fixed v c f z +
      (∑ l, E.transfers.charge (f,l) z) = H.total / 3000000 := by
  have hh := (E.face f).angles H.ij H.ik H.jk
  have h₁ : H.angle H.i/π + H.angle H.j/π + H.angle H.k/π = 1 := by
    rw [← add_div,← add_div,hh,div_self pi_ne_zero]
  have b (i : Fin 3) :
      bill C E.grants μ w.j.unit w.j.fixed v c (f.corner i) z =
        w.j.unit*(E.cluster f z i).card-w.j.fixed := bill_mid (H.middle i) .. 
  rw [angles,sum_three _ H.ij H.ik H.jk,b,b,b,H.circulates,E.transfer_eq (H.mid H.i) (H.mid H.j),
    E.transfer_eq (H.mid H.j) (H.mid H.k),E.transfer_eq (H.mid H.i) (H.mid H.k)]
  simp only [total,invoice,Survey.direction,survey,plot,counts,angle,
    Run.cluster,Job.unit,Job.fixed]
  change P.cornerAngle (f,H.i)/π + P.cornerAngle (f,H.j)/π + P.cornerAngle (f,H.k)/π = 1 at h₁
  change _ = (_ * (_* (P.cornerAngle (f,H.i)/π) + _ * (P.cornerAngle (f,H.j)/π) +
    _ * (P.cornerAngle (f,H.k)/π)) - _ + _ + _ + _)/_
  linarith only [congrArg (fun y : ℝ => y*(w.j.k:ℝ)) h₁]

theorem bound {v c μ K : ℝ} (hm : w.j.mult ≤ μ)
    (ht : H.total ≤ w.j.p*(2*P.faceArea f)+(w.j.g*H.plot.sharedCount+2*K)) :
    angles C E.grants μ w.j.unit w.j.fixed v c f z +
      (∑ l, E.transfers.charge (f,l) z) - w.j.unit*Repairs.overlaps C E.grants f z ≤
        2*μ*P.faceArea f + 2*(K/3000000) := by
  rw [H.balance,H.shared]
  unfold Job.unit
  unfold Job.mult at hm
  linarith only [ht,mul_le_mul_of_nonneg_right hm (P.faceArea_pos f).le]

end Cut
end
end GlobalOptimality.Cells
