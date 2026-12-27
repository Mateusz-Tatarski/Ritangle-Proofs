import GlobalOptimality.CellRotation
import GlobalOptimality.ExcessBudget
import GlobalOptimality.ExcessTriangle
import GlobalOptimality.RasterGrants

/-! # Signed equilateral projection with unit-square uncertainty -/
namespace GlobalOptimality.Cells
open Interior Real SupportedPacking FinalDensity
noncomputable section
set_option maxHeartbeats 1200000

def Placed (a : Site) (A : ℂ) : Prop :=
  a.1 ≤ A.re ∧ A.re ≤ a.1+1 ∧ a.2 ≤ A.im ∧ A.im ≤ a.2+1

variable {a b c : Site} {A B C : ℂ}

theorem Placed.edge (ha : Placed a A) (hb : Placed b B) :
    Box.Length (b-a) (1024*dist A B^2) := by
  rw [dist_comm,dist_sq_coordinates]
  apply Box.length <;> simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub,abs_le] <;>
    constructor <;> linarith [ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]

private theorem snap {p : Bool} {u v w : ℤ} {U V W e : ℝ}
    (h : |W-U/2-sign p*(√3/2)*V| ≤ e)
    (hx : |(W-U/2)-(w-u/2:ℝ)| ≤ 1) (hy : |V-v| ≤ 1) :
    Tracks p u v w e := by
  have hs : |sign p| = 1 := by cases p <;> norm_num [sign]
  have ht : |sign p*(√3/2)*(V-v)| ≤ 0.867 := by
    rw [abs_mul,abs_mul,hs,one_mul,abs_of_nonneg (by positivity : 0 ≤ √3/2)]
    linarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ √3 by positivity),sqrt_coeff.2]
  unfold Tracks
  rw [abs_le] at *
  constructor <;> linarith

private theorem deviation {X Y Z D L : ℝ} {i j k : ℝ}
    (F : Near L X Y Z D i j k) :
    ((L+X + (L+Y) + (L+Z))/2 - √3*D) * (3*L) ≤ (X+Y+Z)^2 ∨
      ((L+X + (L+Y) + (L+Z))/2 - √3*D) < 0 := by
  let S := ((L+X + (L+Y) + (L+Z))/2)
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hu : 3*L ≤ S + √3*D := by
    have h := mul_le_mul_of_nonneg_left F.lower (sqrt_nonneg 3)
    unfold S
    linarith only [h,F.x₀,F.y₀,F.z₀,congrArg (fun x => x*L) hs]
  have hm : (S - √3*D)*(S + √3*D) ≤ (X+Y+Z)^2 := by
    have h := F.area
    unfold heron at h
    unfold S
    linarith only [h,mul_nonneg F.x₀ F.y₀,mul_nonneg F.y₀ F.z₀,mul_nonneg F.z₀ F.x₀,
      congrArg (fun x => x*D^2) hs]
  by_cases hn : 0 ≤ S - √3*D
  · exact Or.inl ((mul_le_mul_of_nonneg_left hu hn).trans hm)
  exact Or.inr (lt_of_not_ge hn)

private theorem norm_projection (A B C : ℂ) (p : Bool) :
    1024*((C.re-A.re-(B.re-A.re)/2-sign (!p)*(√3/2)*(B.im-A.im))^2+
      (C.im-A.im-(B.im-A.im)/2-sign p*(√3/2)*(B.re-A.re))^2) =
    (1024*dist B C^2 + 1024*dist A C^2 + 1024*dist A B^2)/2 -
      √3*(1024*sign p*turn A B C) := by
  simp only [dist_sq_coordinates,turn,det,Complex.sub_re,Complex.sub_im,sign_neg]
  have hh := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hs : sign p ^ 2 * √3^2 = 3 := by rw [sign_sq,one_mul,hh]
  linear_combination 256*((B.re-A.re)^2+(B.im-A.im)^2)*hs

theorem projected {L : ℕ} {p : Bool} {X Y Z D i j k : ℝ}
    (F : Near L X Y Z D i j k)
    (ha : Placed a A) (hb : Placed b B) (hc : Placed c C)
    (hx : (L:ℝ)+X = 1024*dist B C^2) (hy : (L:ℝ)+Y = 1024*dist A C^2)
    (hz : (L:ℝ)+Z = 1024*dist A B^2) (hd : D = 1024*sign p*turn A B C)
    (hv : 0 ≤ (b-a).2) (hu : (b-a).2 ≤ (b-a).1) :
    Alignment p L (b-a) (c-a) (X+Y+Z) := by
  let x := C.re-A.re-(B.re-A.re)/2-sign (!p)*(√3/2)*(B.im-A.im)
  let y := C.im-A.im-(B.im-A.im)/2-sign p*(√3/2)*(B.re-A.re)
  have hen : 1024*(x^2+y^2) = (L+X+(L+Y)+(L+Z))/2 - √3*D := by
    rw [hx,hy,hz,hd];exact norm_projection A B C p
  have hdev := deviation F
  rw [← hen] at hdev
  have h₁ := hdev.resolve_right (not_lt.mpr (by positivity))
  have hep : 0 ≤ X+Y+Z := by linarith [F.x₀,F.y₀,F.z₀]
  have hL : 0 < (L:ℝ) := F.pos
  have hcomp (t : ℝ) (ht : t^2 ≤ x^2+y^2) : |t| ≤ (X+Y+Z)/√(3072*L) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ hep
    rw [mul_pow,sq_abs,sq_sqrt (by positivity)]
    linarith only [h₁,mul_le_mul_of_nonneg_right ht hL.le]
  have h₂ := hcomp x (le_add_of_nonneg_right (sq_nonneg _))
  have h₃ := hcomp y (le_add_of_nonneg_left (sq_nonneg _))
  obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := ha
  obtain ⟨hb₁,hb₂,hb₃,hb₄⟩ := hb
  obtain ⟨hc₁,hc₂,hc₃,hc₄⟩ := hc
  refine ⟨hv,hu,snap h₂ ?_ ?_,snap h₃ ?_ ?_⟩ <;>
    simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub,abs_le] <;> constructor <;> linarith

end
end GlobalOptimality.Cells
