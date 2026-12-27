import GlobalOptimality.CellPlot

/-! # The 37-site peak near squared radius ten

In a fundamental square centred at a lattice point we check that the
maximizers are confined to one or two mesh cells on either side of it.
Their grants then consist of the full 37-site lattice ball. -/

namespace GlobalOptimality.Cells
open Finset MeshWords
noncomputable section
set_option maxHeartbeats 700000

def norm2 (z : Lattice) := z.1^2+z.2^2

def ball10 : Finset Lattice :=
  ((Icc (-3:ℤ) 3) ×ˢ (Icc (-3:ℤ) 3)).filter (fun z => norm2 z ≤ 10)

theorem ball10_card : ball10.card = 37 := by decide +kernel

theorem mem_ball10 {u : Lattice} : u ∈ ball10 ↔ norm2 u ≤ 10 := by
  rw [ball10,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc,and_iff_right_iff_imp]
  unfold norm2
  intro h
  have b (x y : ℤ) (h : x^2+y^2 ≤ 10) : -3 ≤ x ∧ x ≤ 3 := by
    by_cases hx : x < -3
    · have : x ≤ -4 := by omega
      nlinarith [sq_nonneg y]
    by_cases hy : 3 < x
    · have : 4 ≤ x := by omega
      nlinarith [sq_nonneg y]
    omega
  exact ⟨b _ _ h,b _ _ (by rwa [add_comm])⟩

theorem point_dist (z u : Lattice) : sqdist (point z) (point u) = norm2 (z-u) := by
  simp [sqdist,point,norm2]

theorem sq_padding {a b d k : ℝ} (ha : |a-b| ≤ d) (hk : 0 < k) :
    a^2 ≤ (1+k)*b^2+(1+1/k)*d^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h
  field_simp
  linarith only [sq_nonneg (k*b-(a-b)),mul_le_mul_of_nonneg_left h (show 0 ≤ k+1 by linarith)]

structure Peak (A : Pt) (S : Finset Lattice) (d : ℝ) where
  z : Lattice
  x : |A.1-z.1| ≤ d
  y : |A.2-z.2| ≤ d
  full : ∀ u, norm2 (u-z) ≤ 10 → u ∈ S

theorem peak_of_close {A : Pt} {z : Lattice} {S : Finset Lattice} {d : ℝ}
    (hx : |A.1-z.1| ≤ d) (hy : |A.2-z.2| ≤ d) (hd : d ≤ 1/64)
    (hs : S.card = 37) (hu : ∀ u ∈ S, sqdist A (point u) ≤ 10.52) :
    Nonempty (Peak A S d) := by
  let B := ball10.image (fun t => t+z)
  have hsub : S ⊆ B := by
    intro u h
    refine mem_image.mpr ⟨u-z,mem_ball10.mpr ?_,sub_add_cancel _ _⟩
    have h₁ := sq_padding (a := (z.1:ℝ)-u.1) (b := A.1-u.1)
      (show |(z.1:ℝ)-u.1-(A.1-u.1)| ≤ 1/64 by
        rw [sub_sub_sub_cancel_right,abs_sub_comm];exact hx.trans hd) (show (0:ℝ) < 1/64 by norm_num)
    have h₂ := sq_padding (a := (z.2:ℝ)-u.2) (b := A.2-u.2)
      (show |(z.2:ℝ)-u.2-(A.2-u.2)| ≤ 1/64 by
        rw [sub_sub_sub_cancel_right,abs_sub_comm];exact hy.trans hd) (show (0:ℝ) < 1/64 by norm_num)
    have hh := hu u h
    have he : (norm2 (u-z):ℝ) < 11 := by
      rw [← point_dist]
      simp only [sqdist,point] at hh ⊢
      linarith only [h₁,h₂,hh]
    have he' : norm2 (u-z) < 11 := by exact_mod_cast he
    omega
  have he : S = B := eq_of_subset_of_card_le hsub (by
    apply card_image_le.trans
    rw [hs,ball10_card])
  exact ⟨⟨z,hx,hy,fun u hm => he.symm ▸ (show u ∈ B from
    mem_image.mpr ⟨u-z,mem_ball10.mpr hm,sub_add_cancel _ _⟩)⟩⟩

def centreTest (r : Raster) (k : ℕ) :=
  let a : Span := ⟨64,191⟩
  let b : Span := ⟨128-k,127+k⟩
  (Box.mk a a).cropTest r 36 (Box.mk b b)

def shifted (m : ℕ) (a u : Lattice) : Lattice := (a.1+m*u.1,a.2+m*u.2)

theorem Foot.translate {r : Raster} {a : Lattice} {S : Finset Lattice} (h : Foot r a S)
    (u : Lattice) : Foot r (shifted r.m a u) (S.image (fun z => z+u)) := by
  intro z
  obtain ⟨w,rfl⟩ := show ∃ w, w+u=z from ⟨z-u,sub_add_cancel _ _⟩
  rw [show r.has (shifted r.m a u) (w+u) ↔ r.has a w from Raster.has_shift ..,← h w]
  simp

theorem peak_of_cell {r : Raster} {A : Pt} {a : Lattice} {S : Finset Lattice}
    (hr : r.Valid) (hm : r.m = 128) (hp : Plot.placed r.m a A) (hf : Foot r a S)
    (hs : S.card = 37) (hu : ∀ u ∈ S, sqdist A (point u) ≤ 10.52) {k : ℕ}
    (hk : k ≤ 2) (ht : centreTest r k = true) : Nonempty (Peak A S (k/128)) := by
  let u : Lattice := (1-(a.1+64)/128,1-(a.2+64)/128)
  let z : Lattice := (1-u.1,1-u.2)
  let v := shifted r.m a u
  let S' := S.image fun w => w+u
  have hn : S'.card = 37 := by
    rw [show S' = S.image (fun w => w+u) by rfl,card_image_of_injective _ (add_left_injective u),hs]
  have hc := counted hr S' (hf.translate u)
  have ha : (Box.mk ⟨64,191⟩ ⟨64,191⟩).Holds v := by
    simp only [Box.Holds,Span.Holds,v,shifted,hm,u]
    omega
  have hv := ha.crop (t := ⟨⟨128-k,127+k⟩,⟨128-k,127+k⟩⟩) hr hc (by omega : 36 < S'.card) ht
  simp only [Box.Holds,Span.Holds,v,shifted,hm] at hv
  have hx : (128:ℝ)*(1-u.1)-k ≤ a.1 ∧ (a.1:ℝ) ≤ 128*(1-u.1)+k-1 := by
    exact_mod_cast (by omega : 128*(1-u.1)-(k:ℤ) ≤ a.1 ∧ a.1 ≤ 128*(1-u.1)+(k:ℤ)-1)
  have hy : (128:ℝ)*(1-u.2)-k ≤ a.2 ∧ (a.2:ℝ) ≤ 128*(1-u.2)+k-1 := by
    exact_mod_cast (by omega : 128*(1-u.2)-(k:ℤ) ≤ a.2 ∧ a.2 ≤ 128*(1-u.2)+(k:ℤ)-1)
  simp only [Plot.placed,hm,Nat.cast_ofNat] at hp
  apply peak_of_close (z := z) _ _ _ hs hu
  · simp only [z,Int.cast_sub,Int.cast_one,abs_le]
    constructor <;> linarith
  · simp only [z,Int.cast_sub,Int.cast_one,abs_le]
    constructor <;> linarith
  linarith only [show (k:ℝ) ≤ 2 by exact_mod_cast hk]

end
end GlobalOptimality.Cells
