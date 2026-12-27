module

public import Achievability.Geometry

@[expose] public section

namespace GlobalOptimality

export Achievability (point grid dist_point_sq)

/-- A periodic cover with arbitrary real periods and centres. Each index
labels one disc orbit. The separation hypothesis ranges over the entire
periodic extension, including distinct translates of the same index. -/
structure Arrangement where
  orbitCount : ℕ
  orbitCount_pos : 0 < orbitCount
  u : ℂ
  v : ℂ
  det_ne : u.re*v.im-u.im*v.re ≠ 0
  centre : Fin orbitCount → ℂ
  radius : Fin orbitCount → ℝ
  radius_pos : ∀ i, 0 < radius i
  sizes : Finset ℝ
  sizes_card : sizes.card ≤ 3
  radius_mem : ∀ i, radius i ∈ sizes
  separate : ∀ (i j : Fin orbitCount) (a b c d : ℤ),
    (i ≠ j ∨ a ≠ c ∨ b ≠ d) →
    radius i + radius j ≤
      dist (centre i + (a:ℂ)*u + (b:ℂ)*v) (centre j + (c:ℂ)*u + (d:ℂ)*v)
  cover : ∀ x y : ℤ, ∃ (i : Fin orbitCount) (a b : ℤ),
    dist (grid x y) (centre i + (a:ℂ)*u + (b:ℂ)*v) ≤ radius i

noncomputable def Arrangement.cellArea (A : Arrangement) : ℝ :=
  |A.u.re*A.v.im-A.u.im*A.v.re|

noncomputable def Arrangement.score (A : Arrangement) : ℝ :=
  A.cellArea / A.orbitCount

theorem Arrangement.score_pos (A : Arrangement) : 0 < A.score :=
  div_pos (abs_pos.mpr A.det_ne) (by exact_mod_cast A.orbitCount_pos)

noncomputable def allScores : Set ℝ := Set.range Arrangement.score

noncomputable def Pstar : ℝ := sSup allScores

private theorem dist_grid_sq (z : ℂ) (x y : ℤ) :
    dist z (grid x y)^2 = (z.re-x)^2+(z.im-y)^2 := by
  have hz : point z.re z.im = z := by
    apply Complex.ext <;> rfl
  conv_lhs => rw [← hz]
  exact dist_point_sq _ _ _ _

/-- A nearest integer pair lies within the grid's covering radius. -/
theorem exists_grid_near (z : ℂ) :
    ∃ x y : ℤ, dist z (grid x y) ≤ Real.sqrt (1/2) := by
  let x := ⌊z.re+1/2⌋
  let y := ⌊z.im+1/2⌋
  refine ⟨x,y,?_⟩
  have hx : (x:ℝ) ≤ z.re+1/2 := Int.floor_le _
  have hx' : z.re+1/2 < (x:ℝ)+1 := Int.lt_floor_add_one _
  have hy : (y:ℝ) ≤ z.im+1/2 := Int.floor_le _
  have hy' : z.im+1/2 < (y:ℝ)+1 := Int.lt_floor_add_one _
  have hdx := mul_nonneg (show 0 ≤ 1/2-(z.re-(x:ℝ)) by linarith)
    (show 0 ≤ 1/2+(z.re-(x:ℝ)) by linarith)
  have hdy := mul_nonneg (show 0 ≤ 1/2-(z.im-(y:ℝ)) by linarith)
    (show 0 ≤ 1/2+(z.im-(y:ℝ)) by linarith)
  have hsq := dist_grid_sq z x y
  have hs := Real.sq_sqrt (show 0 ≤ (1/2:ℝ) by norm_num)
  nlinarith [dist_nonneg (x := z) (y := grid x y), Real.sqrt_nonneg (1/2)]

/-- Enlarging each disc by the grid's covering radius covers the plane. -/
theorem Arrangement.enlarged_cover (A : Arrangement) (z : ℂ) :
    ∃ (i : Fin A.orbitCount) (a b : ℤ),
      dist z (A.centre i + (a:ℂ)*A.u + (b:ℂ)*A.v) ≤ A.radius i + Real.sqrt (1/2) := by
  obtain ⟨x,y,hz⟩ := exists_grid_near z
  obtain ⟨i,a,b,hc⟩ := A.cover x y
  exact ⟨i,a,b,by linarith [dist_triangle z (grid x y) (A.centre i + (a:ℂ)*A.u + (b:ℂ)*A.v)]⟩

private theorem unitTranslate (a b : ℤ) :
    (a:ℂ) * point 1 0 + (b:ℂ) * point 0 1 = grid a b := by
  apply Complex.ext <;> simp [point, grid, Complex.mul_re, Complex.mul_im]

/-- The class is nonempty, as witnessed by discs of radius 1/2 at all grid sites. -/
noncomputable def unitArrangement : Arrangement where
  orbitCount := 1
  orbitCount_pos := by decide
  u := point 1 0
  v := point 0 1
  det_ne := by norm_num [point]
  centre := fun _ => 0
  radius := fun _ => 1/2
  radius_pos := fun _ => by norm_num
  sizes := {1/2}
  sizes_card := by simp
  radius_mem := fun _ => by simp
  separate := by
    intro i j a b c d h
    simp only [zero_add, unitTranslate]
    have h' : a ≠ c ∨ b ≠ d := h.resolve_left (fun hn => hn (Subsingleton.elim i j))
    have hi : (1:ℤ) ≤ (a-c)^2+(b-d)^2 := by
      rcases h' with h' | h'
      · have hh : 0 < (a-c)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h')
        linarith [sq_nonneg (b-d)]
      · have hh : 0 < (b-d)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h')
        linarith [sq_nonneg (a-c)]
    have hr : (1:ℝ) ≤ ((a:ℝ)-c)^2+((b:ℝ)-d)^2 := by exact_mod_cast hi
    have hs := dist_grid_sq (grid a b) c d
    change dist (grid a b) (grid c d)^2 = ((a:ℝ)-c)^2+((b:ℝ)-d)^2 at hs
    nlinarith [dist_nonneg (x := grid a b) (y := grid c d)]
  cover := by
    intro x y
    exact ⟨0,x,y,by simp [unitTranslate]⟩

theorem allScores_nonempty : allScores.Nonempty :=
  ⟨unitArrangement.score, ⟨unitArrangement,rfl⟩⟩

end GlobalOptimality

end
