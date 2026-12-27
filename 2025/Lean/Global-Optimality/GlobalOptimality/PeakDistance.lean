import GlobalOptimality.PeakCells

/-! # Separation of two 37-site peaks without a shared grant -/

namespace GlobalOptimality.Cells
open Finset
noncomputable section
set_option maxHeartbeats 700000

theorem norm2_ge {v : Lattice} (h : 37 < norm2 v)
    (hn : ∀ u : Lattice, norm2 u ≤ 10 → 2 • u ≠ v) : 41 ≤ norm2 v := by
  by_contra! ht
  let x := v.1.natAbs
  let y := v.2.natAbs
  have e : (x:ℤ)^2+(y:ℤ)^2 = norm2 v := by simp [norm2,x,y]
  have lh : 37 < x^2+y^2 := by exact_mod_cast e.symm ▸ h
  have uh : x^2+y^2 < 41 := by exact_mod_cast e.symm ▸ ht
  have lx : x ≤ 6 := by nlinarith
  have ly : y ≤ 6 := by nlinarith
  have test : ∀ i j : Fin 7, 37 < i.val^2+j.val^2 → i.val^2+j.val^2 < 41 →
      i.val%2=0 ∧ j.val%2=0 := by decide +kernel
  have ev : x%2=0 ∧ y%2=0 := test ⟨x,by omega⟩ ⟨y,by omega⟩ lh uh
  have h₁ : 2*(v.1/2)=v.1 := by unfold x at ev;omega
  have h₂ : 2*(v.2/2)=v.2 := by unfold y at ev;omega
  apply hn (v.1/2,v.2/2)
  · have eq : norm2 v = 4*norm2 (v.1/2,v.2/2) := by
      unfold norm2
      dsimp only
      linear_combination - (2*(v.1/2)+v.1)*h₁ - (2*(v.2/2)+v.2)*h₂
    omega
  exact Prod.ext (by simpa [two_smul,two_mul] using h₁) (by simpa [two_smul,two_mul] using h₂)

namespace Peak
variable {A B : Pt} {S T : Finset Lattice} {d : ℝ} (a : Peak A S d) (b : Peak B T d)

theorem close (hd : d ≤ 1/64) :
    |(A.1-B.1)-(a.z.1-b.z.1:ℝ)| ≤ 1/32 ∧ |(A.2-B.2)-(a.z.2-b.z.2:ℝ)| ≤ 1/32 := by
  rw [abs_le,abs_le]
  have h₁ := abs_le.mp a.x
  have h₂ := abs_le.mp a.y
  have h₃ := abs_le.mp b.x
  have h₄ := abs_le.mp b.y
  constructor <;> constructor <;> linarith

theorem separated (hd : d ≤ 1/64) (hl : 40 ≤ sqdist A B)
    (h : Disjoint S T) : 41 ≤ norm2 (a.z-b.z) := by
  obtain ⟨hx,hy⟩ := a.close b hd
  apply norm2_ge
  · have h₁ := sq_padding hx (show (0:ℝ) < 1/100 by norm_num)
    have h₂ := sq_padding hy (show (0:ℝ) < 1/100 by norm_num)
    have hh : (37:ℝ) < norm2 (a.z-b.z) := by
      rw [← point_dist]
      simp only [point,sqdist] at hl ⊢
      linarith only [hl,h₁,h₂]
    exact_mod_cast hh
  intro u hu he
  have hb : b.z+u-b.z = u := by abel
  have ha : b.z+u-a.z = -u := by
    rw [two_smul] at he
    rw [show a.z=u+u+b.z from (eq_sub_iff_add_eq.mp he).symm]
    abel
  exact disjoint_left.mp h (a.full _ (by rw [ha];simpa [norm2] using hu)) (b.full _ (hb.symm ▸ hu))

theorem strong (hd : d ≤ 1/64) (h : 41 ≤ norm2 (a.z-b.z)) : 6.358^2 ≤ sqdist A B := by
  obtain ⟨hx,hy⟩ := a.close b hd
  have h₁ := sq_padding (by rw [abs_sub_comm];exact hx :
    |(a.z.1-b.z.1:ℝ)-(A.1-B.1)| ≤ 1/32) (show (0:ℝ) < 0.007 by norm_num)
  have h₂ := sq_padding (by rw [abs_sub_comm];exact hy :
    |(a.z.2-b.z.2:ℝ)-(A.2-B.2)| ≤ 1/32) (show (0:ℝ) < 0.007 by norm_num)
  have hh : (41:ℝ) ≤ norm2 (a.z-b.z) := by exact_mod_cast h
  rw [← point_dist] at hh
  simp only [point,sqdist] at hh ⊢
  linarith only [hh,h₁,h₂]

theorem stronger (hd : d ≤ 1/128) (h : 41 ≤ norm2 (a.z-b.z)) : 6.375^2 ≤ sqdist A B := by
  have hx : |(a.z.1-b.z.1:ℝ)-(A.1-B.1)| ≤ 1/64 := by
    rw [abs_le];constructor <;> linarith [abs_le.mp a.x,abs_le.mp b.x]
  have hy : |(a.z.2-b.z.2:ℝ)-(A.2-B.2)| ≤ 1/64 := by
    rw [abs_le];constructor <;> linarith [abs_le.mp a.y,abs_le.mp b.y]
  have h₁ := sq_padding hx (show (0:ℝ) < 0.0035 by norm_num)
  have h₂ := sq_padding hy (show (0:ℝ) < 0.0035 by norm_num)
  have hh : (41:ℝ) ≤ norm2 (a.z-b.z) := by exact_mod_cast h
  rw [← point_dist] at hh
  simp only [point,sqdist] at hh ⊢
  linarith only [hh,h₁,h₂]

end Peak
end
end GlobalOptimality.Cells
