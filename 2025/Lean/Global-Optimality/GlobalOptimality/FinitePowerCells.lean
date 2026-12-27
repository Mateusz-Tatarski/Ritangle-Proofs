module

public import GlobalOptimality.InterfaceTransfer

@[expose] public section

open Set MeasureTheory

namespace GlobalOptimality

noncomputable section

/-- Only finitely many comparisons are needed to describe a power cell.
A nearby translate of the same orbit excludes points on a fixed sphere.
By affinity that comparison also excludes points farther out on the
same ray. Inside the sphere, sufficiently remote centres cannot win. -/
theorem Arrangement.powerCell_finite_comparisons (A : Arrangement)
    (I : Finset (Fin A.orbitCount)) (ρ : Fin A.orbitCount → ℝ)
    (d : DiscAddress A) (hd : d.index ∈ I) :
    ∃ F : Finset (DiscAddress A), (∀ e ∈ F, e.index ∈ I) ∧
      A.powerCell I ρ d = {x | ∀ e ∈ F,
        discPower d.position (ρ d.index) x ≤ discPower e.position (ρ e.index) x} := by
  classical
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image I (fun i => (ρ i)^2) ⟨d.index,hd⟩
  let D := ‖A.u‖+‖A.v‖
  let L := D+1
  let B := 2*L+|ρ j|+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  let S := {e : DiscAddress A | e.position ∈ Metric.closedBall d.position B ∧ e.index ∈ I}
  have hS : S.Finite := (A.finite_positions_in_closedBall _ _).subset (fun _ h => h.1)
  let F := hS.toFinset
  have Fmem (e : DiscAddress A) :
      e ∈ F ↔ dist e.position d.position ≤ B ∧ e.index ∈ I := hS.mem_toFinset
  refine ⟨F,fun e he => ((Fmem e).mp he).2,?_⟩
  ext x
  constructor
  · intro hx e he
    exact hx e ((Fmem e).mp he).2
  · intro hx
    change ∀ e ∈ F, discPower d.position (ρ d.index) x ≤ discPower e.position (ρ e.index) x at hx
    have hxL : dist x d.position ≤ L := by
      by_contra! hfar
      let t := L/dist x d.position
      have ht : 0 ≤ t := by dsimp [t]; positivity
      have ht₁ : t ≤ 1 := (div_le_iff₀ (hL.trans hfar)).2 (by simpa using hfar.le)
      let p := t • x+(1-t) • d.position
      have hp : dist p d.position = L := by
        rw [dist_eq_norm]
        have he : p-d.position=(t:ℂ)*(x-d.position) := by
          change (t:ℂ)*x+((1-t:ℝ):ℂ)*d.position-d.position=(t:ℂ)*(x-d.position)
          push_cast
          ring
        rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,← dist_eq_norm]
        exact div_mul_cancel₀ _ (hL.trans hfar).ne'
      obtain ⟨e,hei,he⟩ := A.orbit_relatively_dense d.index p
      have heB : dist e.position d.position ≤ B := by
        have hh := dist_triangle e.position p d.position
        rw [dist_comm e.position p,hp] at hh
        dsimp [B,L,D]
        linarith [abs_nonneg (ρ j)]
      have heF := (Fmem e).mpr ⟨heB,hei.symm ▸ hd⟩
      have hxx := hx e heF
      have hdd : discPower d.position (ρ d.index) d.position ≤
          discPower e.position (ρ e.index) d.position := by
        simp [discPower,hei]
      have hpp : discPower d.position (ρ d.index) p ≤ discPower e.position (ρ e.index) p :=
        power_comparison_convex d.position e.position _ _ hxx hdd ht (sub_nonneg.mpr ht₁) (by ring)
      unfold discPower at hpp
      rw [hp,hei] at hpp
      have hs := pow_le_pow_left₀ dist_nonneg he 2
      dsimp [L,D] at hpp hs
      nlinarith only [hpp,hs,hD]
    intro e he
    by_cases heF : e ∈ F
    · exact hx e heF
    · have hfar : B < dist e.position d.position := by
        by_contra! hnear
        exact heF ((Fmem e).mpr ⟨hnear,he⟩)
      have hsep : L+|ρ j|+1 < dist x e.position := by
        have htri := dist_triangle e.position x d.position
        rw [dist_comm e.position x] at htri
        dsimp [B] at hfar
        linarith
      have hright := pow_lt_pow_left₀ hsep (by positivity) (by decide : 2 ≠ 0)
      have hleft := pow_le_pow_left₀ dist_nonneg hxL 2
      have hm := hmax e.index he
      unfold discPower
      nlinarith only [hright,hleft,hm,hL,abs_nonneg (ρ j),sq_abs (ρ j),
        sq_nonneg (ρ d.index),mul_nonneg hL.le (abs_nonneg (ρ j))]

end

end GlobalOptimality

end
