import GlobalOptimality.FaceLedger

/-! # Barycentric coordinates in the translated support triangle -/
namespace GlobalOptimality.SupportedPacking
open Real
noncomputable section
set_option maxHeartbeats 1100000

variable {A : Arrangement} {ι : Type} (P : SupportedPacking A ι)

def translatedTriangle (f : P.Lifted) : Affine.Triangle ℝ ℂ where
  points := P.positionAt f
  independent := by
    have he : P.positionAt f = A.periodTranslation f.2 +ᵥ P.facePoints f.1 := by
      funext i
      exact P.position_shift f.2 (f.1.corner i)
    rw [he]
    exact AffineIndependent.vadd ℝ (P.faceIndependent _)

def bary (f : P.Lifted) : AffineBasis (Fin 3) ℝ ℂ :=
  ⟨P.positionAt f,(P.translatedTriangle f).independent,
    (P.translatedTriangle f).affineSpan_eq_top Complex.finrank_real_complex⟩

theorem bary_apply (f : P.Lifted) (i : Fin 3) : P.bary f i = P.positionAt f i := rfl

private theorem component (V : AffineBasis (Fin 3) ℝ ℂ) (x : ℂ) (i : Fin 3) :
    turn (V (i+1)) (V (i+2)) x =
      V.coord i x * turn (V i) (V (i+1)) (V (i+2)) := by
  let w := fun j => V.coord j x
  have hs : ∑ j, w j = 1 := V.sum_coord_apply_eq_one x
  have hv : ∑ j, w j • V j = x := V.linear_combination_coord_eq_self x
  have hx : ∑ j, w j * (V j).re = x.re := by
    simpa [Complex.re_sum, Complex.real_smul, Complex.mul_re] using congrArg Complex.re hv
  have hy : ∑ j, w j * (V j).im = x.im := by
    simpa [Complex.im_sum, Complex.real_smul, Complex.mul_im] using congrArg Complex.im hv
  rw [Fin.sum_univ_three] at hs hx hy
  change _ = w i * _
  simp only [turn,det,Complex.sub_re,Complex.sub_im,← hx,← hy]
  fin_cases i
  · change _ = w 0 * _
    norm_num
    linear_combination ((V 1).im*(V 2).re-(V 1).re*(V 2).im)*hs
  · norm_num
    linear_combination ((V 2).im*(V 0).re-(V 2).re*(V 0).im)*hs
  norm_num
  linear_combination ((V 0).im*(V 1).re-(V 0).re*(V 1).im)*hs

theorem bary_inside (f : P.Lifted) (x : ℂ) :
    x ∈ P.region f ↔ ∀ i, 0 < (P.bary f).coord i x := by
  have h (i : Fin 3) : 0 < (P.bary f).coord i x ↔
      0 < turn (P.positionAt f (i+1)) (P.positionAt f (i+2)) x := by
    have he := component (P.bary f) x i
    simp only [bary_apply] at he
    rw [he,mul_pos_iff_of_pos_right (P.positiveAt ..)]
  constructor
  · intro hx i
    rw [h]
    rw [P.region_cycle f i] at hx
    exact hx.2.1
  intro hx
  exact ⟨(h 2).mp (hx 2),(h 0).mp (hx 0),(h 1).mp (hx 1)⟩

end
end GlobalOptimality.SupportedPacking
