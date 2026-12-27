module

public import GlobalOptimality.PowerVertex
public import GlobalOptimality.PackingArea
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open Set MeasureTheory

namespace GlobalOptimality

noncomputable section

/-- Power relative to a disc with centre c and radius r. -/
def discPower (c : ℂ) (r : ℝ) (x : ℂ) : ℝ := dist x c ^ 2 - r^2

theorem discPower_continuous (c : ℂ) (r : ℝ) : Continuous (discPower c r) := by
  unfold discPower
  fun_prop

/-- The power cell of a translated orbit in the selected subpacking. -/
def Arrangement.powerCell (A : Arrangement) (I : Finset (Fin A.orbitCount))
    (ρ : Fin A.orbitCount → ℝ) (d : DiscAddress A) : Set ℂ :=
  {x | ∀ e : DiscAddress A, e.index ∈ I →
    discPower d.position (ρ d.index) x ≤ discPower e.position (ρ e.index) x}

theorem Arrangement.powerCell_closed (A : Arrangement) (I : Finset (Fin A.orbitCount))
    (ρ : Fin A.orbitCount → ℝ) (d : DiscAddress A) :
    IsClosed (A.powerCell I ρ d) := by
  have he : A.powerCell I ρ d =
      ⋂ e : DiscAddress A, ⋂ _ : e.index ∈ I,
        {x | discPower d.position (ρ d.index) x ≤ discPower e.position (ρ e.index) x} := by
    ext x
    simp [Arrangement.powerCell]
  rw [he]
  exact isClosed_iInter fun e => isClosed_iInter fun _ =>
    isClosed_le (discPower_continuous _ _) (discPower_continuous _ _)

theorem Arrangement.periodPoint_coords (A : Arrangement) (x : ℂ) :
    A.periodPoint (A.firstCoord x) (A.secondCoord x) = x := by
  apply Complex.ext
  · simp only [Arrangement.periodPoint,Arrangement.firstCoord,Arrangement.secondCoord,point]
    field_simp [A.periodDet_ne]
    unfold Arrangement.periodDet
    ring
  · simp only [Arrangement.periodPoint,Arrangement.firstCoord,Arrangement.secondCoord,point]
    field_simp [A.periodDet_ne]
    unfold Arrangement.periodDet
    ring

/-- Every orbit has a translate within a uniform distance of any point,
even when the periods and centre have real coefficients. -/
theorem Arrangement.orbit_relatively_dense (A : Arrangement) (i : Fin A.orbitCount) (x : ℂ) :
    ∃ d : DiscAddress A, d.index = i ∧ dist x d.position ≤ ‖A.u‖+‖A.v‖ := by
  let y := x-A.centre i
  let s := A.firstCoord y
  let t := A.secondCoord y
  let a := ⌊s⌋
  let b := ⌊t⌋
  have ha : (a:ℝ) ≤ s := Int.floor_le _
  have hb : (b:ℝ) ≤ t := Int.floor_le _
  have ha' : s < (a:ℝ)+1 := Int.lt_floor_add_one _
  have hb' : t < (b:ℝ)+1 := Int.lt_floor_add_one _
  let d : DiscAddress A := ⟨i,a,b⟩
  refine ⟨d,rfl,?_⟩
  have hcoord := A.periodPoint_coords y
  change A.periodPoint s t = y at hcoord
  rw [A.periodPoint_eq] at hcoord
  have he : x-d.position = ((s-(a:ℝ):ℝ):ℂ)*A.u+((t-(b:ℝ):ℝ):ℂ)*A.v := by
    have hh : x=y+A.centre i := by dsimp [y]; abel
    conv_lhs => rw [hh,← hcoord]
    dsimp [d,DiscAddress.position]
    push_cast
    ring
  rw [dist_eq_norm,he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonneg (sub_nonneg.mpr hb)]
  exact add_le_add
    (by simpa using mul_le_mul_of_nonneg_right (show s-(a:ℝ) ≤ 1 by linarith) (norm_nonneg A.u))
    (by simpa using mul_le_mul_of_nonneg_right (show t-(b:ℝ) ≤ 1 by linarith) (norm_nonneg A.v))

/-- Every point has a minimum-power disc in any nonempty periodic
subfamily, for arbitrary replacement radii on its finitely many orbits. -/
theorem Arrangement.exists_powerCell (A : Arrangement) (I : Finset (Fin A.orbitCount))
    (hI : I.Nonempty) (ρ : Fin A.orbitCount → ℝ) (x : ℂ) :
    ∃ d : DiscAddress A, d.index ∈ I ∧ x ∈ A.powerCell I ρ d := by
  classical
  obtain ⟨i,hi⟩ := hI
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image I (fun i => (ρ i)^2) ⟨i,hi⟩
  obtain ⟨d,hd,hnear⟩ := A.orbit_relatively_dense i x
  let D := ‖A.u‖+‖A.v‖
  let R := D+|ρ j|+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  let S : Set (DiscAddress A) :=
    {e | e.position ∈ Metric.closedBall x R ∧ e.index ∈ I}
  have hS : S.Finite := (A.finite_positions_in_closedBall x R).subset (fun _ h => h.1)
  let F := hS.toFinset
  have hdF : d ∈ F := hS.mem_toFinset.mpr ⟨by
    rw [Metric.mem_closedBall, dist_comm]
    exact hnear.trans (by dsimp [R,D]; linarith [abs_nonneg (ρ j)]), hd.symm ▸ hi⟩
  obtain ⟨e,he,hmin⟩ := Finset.exists_min_image F (fun f => discPower f.position (ρ f.index) x)
    ⟨d,hdF⟩
  have hpow : discPower e.position (ρ e.index) x ≤ D^2 := by
    exact (hmin d hdF).trans (by
      unfold discPower
      exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ dist_nonneg hnear 2))
  refine ⟨e,(hS.mem_toFinset.mp he).2,?_⟩
  intro f hf
  by_cases hfin : f ∈ F
  · exact hmin f hfin
  · apply hpow.trans
    have hfar : R < dist x f.position := by
      by_contra! hn
      exact hfin (hS.mem_toFinset.mpr ⟨by simpa [Metric.mem_closedBall, dist_comm] using hn,hf⟩)
    have hs := pow_lt_pow_left₀ hfar hR.le (by decide : 2 ≠ 0)
    have hself := hmax f.index hf
    unfold discPower
    dsimp [R] at hs
    nlinarith only [hs,hself,hD,abs_nonneg (ρ j),
      mul_nonneg hD (abs_nonneg (ρ j)), sq_abs (ρ j)]

/-- In a separated subpacking, each closed disc lies in its power cell. -/
theorem Arrangement.ball_subset_powerCell (A : Arrangement) (I : Finset (Fin A.orbitCount))
    (ρ : Fin A.orbitCount → ℝ) (d : DiscAddress A)
    (hρ : ∀ i ∈ I, 0 ≤ ρ i)
    (hsep : ∀ e : DiscAddress A, e.index ∈ I → d ≠ e →
      ρ d.index+ρ e.index ≤ dist d.position e.position) :
    Metric.closedBall d.position (ρ d.index) ⊆ A.powerCell I ρ d := by
  intro x hx e he
  by_cases hn : d=e
  · subst e
    exact le_rfl
  · have hdx := Metric.mem_closedBall.mp hx
    have hxe : ρ e.index ≤ dist x e.position := by
      linarith [hsep e he hn,dist_triangle d.position x e.position,dist_comm d.position x]
    unfold discPower
    linarith [pow_le_pow_left₀ dist_nonneg hdx 2,pow_le_pow_left₀ (hρ e.index he) hxe 2]

end

end GlobalOptimality

end
