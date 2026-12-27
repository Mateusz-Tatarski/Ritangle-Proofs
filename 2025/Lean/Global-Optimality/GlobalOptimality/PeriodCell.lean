module

public import Achievability.Areas
public import GlobalOptimality.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

open Achievability

namespace GlobalOptimality

noncomputable section

def Arrangement.periodDet (A : Arrangement) : ℝ :=
  A.u.re*A.v.im-A.u.im*A.v.re

theorem Arrangement.periodDet_ne (A : Arrangement) : A.periodDet ≠ 0 := A.det_ne

def Arrangement.periodPoint (A : Arrangement) (s t : ℝ) : ℂ :=
  point (s*A.u.re+t*A.v.re) (s*A.u.im+t*A.v.im)

def Arrangement.firstCoord (A : Arrangement) (x : ℂ) : ℝ :=
  (x.re*A.v.im-x.im*A.v.re)/A.periodDet

def Arrangement.secondCoord (A : Arrangement) (x : ℂ) : ℝ :=
  (A.u.re*x.im-A.u.im*x.re)/A.periodDet

theorem Arrangement.periodPoint_eq (A : Arrangement) (s t : ℝ) :
    A.periodPoint s t = (s:ℂ)*A.u+(t:ℂ)*A.v := by
  apply Complex.ext <;> simp [Arrangement.periodPoint,point,Complex.mul_re,Complex.mul_im]

theorem Arrangement.firstCoord_periodPoint (A : Arrangement) (s t : ℝ) :
    A.firstCoord (A.periodPoint s t) = s := by
  unfold firstCoord
  apply (div_eq_iff A.periodDet_ne).2
  simp only [periodPoint,point,periodDet]
  ring

theorem Arrangement.secondCoord_periodPoint (A : Arrangement) (s t : ℝ) :
    A.secondCoord (A.periodPoint s t) = t := by
  unfold secondCoord
  apply (div_eq_iff A.periodDet_ne).2
  simp only [periodPoint,point,periodDet]
  ring

theorem Arrangement.firstCoord_add (A : Arrangement) (x y : ℂ) :
    A.firstCoord (x+y)=A.firstCoord x+A.firstCoord y := by
  unfold firstCoord
  simp only [Complex.add_re,Complex.add_im,add_mul]
  ring

theorem Arrangement.secondCoord_add (A : Arrangement) (x y : ℂ) :
    A.secondCoord (x+y)=A.secondCoord x+A.secondCoord y := by
  unfold secondCoord
  simp only [Complex.add_re,Complex.add_im,mul_add]
  ring

/-- A half-open period parallelogram, using the two real period coordinates. -/
def Arrangement.periodCell (A : Arrangement) : Set ℂ :=
  {x | A.firstCoord x ∈ Ico 0 1 ∧ A.secondCoord x ∈ Ico 0 1}

theorem Arrangement.periodCell_measurable (A : Arrangement) : MeasurableSet A.periodCell := by
  have h₁ : Continuous A.firstCoord := by
    unfold firstCoord
    fun_prop
  have h₂ : Continuous A.secondCoord := by
    unfold secondCoord
    fun_prop
  exact (measurableSet_Ico.preimage h₁.measurable).inter
    (measurableSet_Ico.preimage h₂.measurable)

def Arrangement.periodTranslation (A : Arrangement) : (ℤ × ℤ) →+ ℂ where
  toFun g := A.periodPoint g.1 g.2
  map_zero' := by apply Complex.ext <;> simp [periodPoint,point]
  map_add' g j := by
    apply Complex.ext <;> simp [periodPoint,point,add_mul] <;> ring

@[implicit_reducible] def Arrangement.translationAction (A : Arrangement) : AddAction (ℤ × ℤ) ℂ :=
  AddAction.compHom ℂ A.periodTranslation

theorem Arrangement.periodCell_fundamental (A : Arrangement) :
    letI := A.translationAction
    IsAddFundamentalDomain (ℤ × ℤ) A.periodCell volume := by
  letI := A.translationAction
  refine IsAddFundamentalDomain.mk' A.periodCell_measurable.nullMeasurableSet ?_
  intro x
  have hcoord (g : ℤ × ℤ) :
      g +ᵥ x ∈ A.periodCell ↔
        (g.1:ℝ)+A.firstCoord x ∈ Ico 0 1 ∧
        (g.2:ℝ)+A.secondCoord x ∈ Ico 0 1 := by
    change A.firstCoord (A.periodPoint g.1 g.2+x) ∈ Ico 0 1 ∧
      A.secondCoord (A.periodPoint g.1 g.2+x) ∈ Ico 0 1 ↔ _
    rw [A.firstCoord_add,A.secondCoord_add,A.firstCoord_periodPoint,A.secondCoord_periodPoint]
  let m := ⌊A.firstCoord x⌋
  let n := ⌊A.secondCoord x⌋
  have hm : (m:ℝ) ≤ A.firstCoord x := Int.floor_le _
  have hm' : A.firstCoord x < (m:ℝ)+1 := Int.lt_floor_add_one _
  have hn : (n:ℝ) ≤ A.secondCoord x := Int.floor_le _
  have hn' : A.secondCoord x < (n:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨(-m,-n),(hcoord _).2 ?_,?_⟩
  · simp only [mem_Ico,Int.cast_neg]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · intro g hg
    obtain ⟨⟨hg₁,hg₁'⟩,⟨hg₂,hg₂'⟩⟩ := (hcoord g).1 hg
    have hi : (-(1:ℝ)) < (g.1:ℝ)+m ∧ (g.1:ℝ)+m < 1 := by constructor <;> linarith
    have hj : (-(1:ℝ)) < (g.2:ℝ)+n ∧ (g.2:ℝ)+n < 1 := by constructor <;> linarith
    have hi' : (-1:ℤ) < g.1+m ∧ g.1+m < 1 := by exact_mod_cast hi
    have hj' : (-1:ℤ) < g.2+n ∧ g.2+n < 1 := by exact_mod_cast hj
    exact Prod.ext (by change g.1 = -m; omega) (by change g.2 = -n; omega)

private def planeEquiv : (Fin 2 → ℝ) ≃ᵐ ℂ :=
  MeasurableEquiv.finTwoArrow.trans Complex.measurableEquivRealProd.symm

private theorem planeEquiv_preserving : MeasurePreserving planeEquiv volume volume :=
  Complex.volume_preserving_equiv_real_prod.symm.comp (volume_preserving_finTwoArrow ℝ)

private theorem planeEquiv_apply (x : Fin 2 → ℝ) : planeEquiv x = point (x 0) (x 1) := by
  apply Complex.ext <;> rfl

private def Arrangement.periodMatrix (A : Arrangement) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![A.u.re,A.v.re;A.u.im,A.v.im]

/-- A square in period coordinates. Its physical area is the period
determinant times the square of its side length. -/
def Arrangement.periodSquare (A : Arrangement) (L : ℝ) : Set ℂ :=
  {x | A.firstCoord x ∈ Ico 0 L ∧ A.secondCoord x ∈ Ico 0 L}

theorem Arrangement.periodSquare_measurable (A : Arrangement) (L : ℝ) :
    MeasurableSet (A.periodSquare L) := by
  have h₁ : Continuous A.firstCoord := by unfold firstCoord; fun_prop
  have h₂ : Continuous A.secondCoord := by unfold secondCoord; fun_prop
  exact (measurableSet_Ico.preimage h₁.measurable).inter
    (measurableSet_Ico.preimage h₂.measurable)

theorem Arrangement.periodSquare_volume (A : Arrangement) {L : ℝ} (hL : 0 ≤ L) :
    volume (A.periodSquare L) = ENNReal.ofReal (A.cellArea*L^2) := by
  let M := A.periodMatrix
  have hdet : M.det = A.periodDet := by
    simp [Matrix.det_fin_two,M,Arrangement.periodMatrix,Arrangement.periodDet,mul_comm]
  have hM : M.det ≠ 0 := hdet ▸ A.periodDet_ne
  let S := planeEquiv ⁻¹' A.periodSquare L
  have hS : MeasurableSet S := (A.periodSquare_measurable L).preimage planeEquiv.measurable
  have hvol : volume S = volume (A.periodSquare L) :=
    planeEquiv_preserving.measure_preimage (A.periodSquare_measurable L).nullMeasurableSet
  have hpre : (Matrix.toLin' M) ⁻¹' S = univ.pi (fun _ : Fin 2 => Ico (0:ℝ) L) := by
    ext x
    have hx : planeEquiv (Matrix.toLin' M x) = A.periodPoint (x 0) (x 1) := by
      rw [planeEquiv_apply,Matrix.toLin'_apply]
      apply Complex.ext <;> simp [M,Arrangement.periodMatrix,Arrangement.periodPoint,point,
        Matrix.mulVec, dotProduct,Fin.sum_univ_two] <;> ring
    change planeEquiv (Matrix.toLin' M x) ∈ A.periodSquare L ↔ _
    rw [hx]
    simp [Arrangement.periodSquare, A.firstCoord_periodPoint,A.secondCoord_periodPoint,Fin.forall_fin_two]
  have hmap := congrArg (fun μ : Measure (Fin 2 → ℝ) => μ S)
    (Real.map_matrix_volume_pi_eq_smul_volume_pi hM)
  change (Measure.map (Matrix.toLin' M) volume) S = (ENNReal.ofReal |M.det⁻¹| • volume) S at hmap
  rw [Measure.map_apply (Matrix.toLin' M).continuous_of_finiteDimensional.measurable hS,
    hpre,Real.volume_pi_Ico,Measure.smul_apply,hvol,hdet] at hmap
  have harea : A.cellArea = |A.periodDet| := rfl
  have ha : 0 < A.cellArea := abs_pos.mpr A.periodDet_ne
  have hi : ENNReal.ofReal |A.periodDet⁻¹| = (ENNReal.ofReal A.cellArea)⁻¹ := by
    rw [abs_inv,← harea,ENNReal.ofReal_inv_of_pos ha]
  rw [hi] at hmap
  simp only [sub_zero,Fin.prod_univ_two,smul_eq_mul,← ENNReal.ofReal_mul hL,← pow_two] at hmap
  have hn : ENNReal.ofReal A.cellArea ≠ 0 := by simp [ha]
  have ht : ENNReal.ofReal A.cellArea ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    volume (A.periodSquare L) = ENNReal.ofReal A.cellArea *
      ((ENNReal.ofReal A.cellArea)⁻¹ * volume (A.periodSquare L)) := by
        rw [← mul_assoc,ENNReal.mul_inv_cancel hn ht,one_mul]
    _ = ENNReal.ofReal (A.cellArea*L^2) := by
      rw [← hmap,ENNReal.ofReal_mul ha.le]

theorem Arrangement.periodCell_volume (A : Arrangement) :
    volume A.periodCell = ENNReal.ofReal A.cellArea := by
  have h := A.periodSquare_volume (L := 1) zero_le_one
  simpa [Arrangement.periodCell,Arrangement.periodSquare] using h

end

end GlobalOptimality

end
