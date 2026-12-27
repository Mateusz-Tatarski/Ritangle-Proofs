import GlobalOptimality.PositivePolynomial
import GlobalOptimality.PairProjection

/-! # Algebraic endpoint bounds for faces with two large discs -/

namespace GlobalOptimality.Mixed
open Real GlobalOptimality.Positive
noncomputable section

structure Endpoint where
  a : ℚ
  c : ℚ
  Z : ℚ
  t : ℚ
  u : ℚ
  cost : ℚ

namespace Endpoint

def surplusCheck (d : Domain) (e : Endpoint) : Bool :=
  let D := d.den
  let N := d.num
  let H := N+e.t*D
  let Y := (N+e.a*D).sq-H.sq
  let C := N.sq+(2*e.c)*(N*D)-((3183/10000)*e.Z)*D.sq
  let K := (3:ℚ)*H.sq+(18/10:ℚ)*Y
  let P := (H.sq-C)*K+C*Y
  let M := e.Z*D.sq+(2*e.cost)*((N+e.u*D).sq-H.sq)
  P.nonneg && ((4:ℚ)*(Y*P.sq)-(H*K*M).sq).nonneg

def enough (Y C H M : ℝ) : Prop :=
  let K := 3*H^2+18/10*Y
  let P := (H^2-C)*K+C*Y
  0 ≤ P ∧ (H*K*M)^2 ≤ 4*Y*P^2

private theorem reduce {D N a c z t u cost : ℝ} (hD : 0 < D)
    (h :
      let R := N*D
      let H := R+t*D
      let Y := (R+a*D)^2-H^2
      let C := R^2+(2*c)*(R*D)-(3183/10000*z)*D^2
      let K := 3*H^2+18/10*Y
      let P := (H^2-C)*K+C*Y
      let M := z*D^2+(2*cost)*((R+u*D)^2-H^2)
      0 ≤ P ∧ 0 ≤ 4*(Y*P^2)-(H*K*M)^2) :
    enough ((N+a)^2-(N+t)^2) (N^2+2*c*N-3183/10000*z)
      (N+t) (z+2*cost*((N+u)^2-(N+t)^2)) := by
  let H := N+t
  let Y := (N+a)^2-H^2
  let C := N^2+2*c*N-3183/10000*z
  let K := 3*H^2+18/10*Y
  let P := (H^2-C)*K+C*Y
  let M := z+2*cost*((N+u)^2-H^2)
  have hH : N*D+t*D = H*D := (add_mul _ _ _).symm
  have hY : (N*D+a*D)^2-(H*D)^2 = Y*D^2 := by unfold Y; ring
  have hC' : (N*D)^2+(2*c)*(N*D*D)-3183/10000*z*D^2 = C*D^2 := by unfold C; ring
  have hK : 3*(H*D)^2+18/10*(Y*D^2) = K*D^2 := by unfold K; ring
  have hP : ((H*D)^2-C*D^2)*(K*D^2)+(C*D^2)*(Y*D^2) = P*D^4 := by unfold P; ring
  have hM : z*D^2+2*cost*((N*D+u*D)^2-(H*D)^2) = M*D^2 := by unfold M; ring
  dsimp only at h
  rw [hH,hY,hC',hK,hP,hM] at h
  change 0 ≤ P ∧ (H*K*M)^2 ≤ 4*Y*P^2
  refine ⟨nonneg_of_mul_nonneg_left h.1 (by positivity),?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < D^10 by positivity)
  linarith only [h.2]

theorem evaluated {e : Endpoint} {d : Domain} {A : ℝ}
    (h : e.surplusCheck d = true) (hd : d.contains A) :
    enough ((A+e.a)^2-(A+e.t)^2) (A^2+2*e.c*A-3183/10000*e.Z)
      (A+e.t) (e.Z+2*e.cost*((A+e.u)^2-(A+e.t)^2)) := by
  obtain ⟨z,hz,hD,hN⟩ := Domain.param hd
  simp only [surplusCheck,Bool.and_eq_true] at h
  have h₁ := Poly.ok hz h.1
  have h₂ := Poly.ok hz h.2
  simp only [Poly.at_add,Poly.at_sub,Poly.at_mul,Poly.at_sq,Poly.at_scale,hN,
    Rat.cast_ofNat,Rat.cast_mul,Rat.cast_div] at h₁ h₂
  exact reduce hD ⟨h₁,h₂⟩

theorem arithmetic {y C H M : ℝ} (hy : 0 < y) (hh : 0 < H) (hc : 0 ≤ C)
    (h : enough (y^2) C H M) :
    M+2*C*arctan (y/H) ≤ 2*H*y := by
  let K := 3*H^2+18/10*y^2
  let P := (H^2-C)*K+C*y^2
  have hk : 0 < K := by unfold K; positivity
  change 0 ≤ P ∧ (H*K*M)^2 ≤ 4*y^2*P^2 at h
  have hs : H*K*M ≤ 2*y*P := by
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) h.1)
    linarith only [h.2]
  have hu : arctan (y/H)*(H*K) ≤ y*(K-y^2) := by
    apply (mul_le_mul_of_nonneg_right (Collar.atan_upper (div_pos hy hh).le)
      (mul_pos hh hk).le).trans
    unfold K
    field_simp
    ring_nf
    nlinarith
  apply le_of_mul_le_mul_left _ (mul_pos hh hk)
  unfold P at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hu hc]

theorem bound {e : Endpoint} {d : Domain} {A : ℝ}
    (h : e.surplusCheck d = true) (hd : d.contains A)
    (hA : 7.5 ≤ A) (hc : 0 ≤ (e.c:ℝ)) (hz : 0 ≤ (e.Z:ℝ)) (hz' : (e.Z:ℝ) ≤ 3.81)
    (ht : 0 ≤ (e.t:ℝ)) (ha : (e.t:ℝ) < e.a) :
    0 ≤ FaceCharges.surplus (A+e.a) (A^2+2*e.c*A-e.Z/π) e.Z e.cost 1 (A+e.u) (A+e.t) := by
  let Y := √((A+e.a)^2-(A+e.t)^2)
  have hp : 0 < (A+e.a)^2-(A+e.t)^2 := by nlinarith
  have hy : 0 < Y := sqrt_pos.mpr hp
  have hs : Y^2 = (A+e.a)^2-(A+e.t)^2 := sq_sqrt hp.le
  have hC : 0 ≤ A^2+2*e.c*A-3183/10000*e.Z := by nlinarith
  have hH : 0 < A+e.t := by linarith
  have he := evaluated h hd
  rw [← hs] at he
  have hh := arithmetic hy hH hC he
  have hl : 3183/10000*(e.Z:ℝ) ≤ e.Z/π := by
    rw [le_div_iff₀ pi_pos]
    linarith only [mul_le_mul_of_nonneg_right (show 3183/10000*π ≤ 1 by linarith [pi_lt_d6]) hz]
  have hu := mul_le_mul_of_nonneg_right hl (arctan_nonneg.mpr (div_pos hy hH).le)
  unfold FaceCharges.surplus
  unfold Y at hh hu
  linarith only [hh,hu]

end Endpoint
end
end GlobalOptimality.Mixed
