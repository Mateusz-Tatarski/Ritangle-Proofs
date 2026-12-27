import GlobalOptimality.CellBonuses

/-! # Soundness of weighted repair witnesses -/
namespace GlobalOptimality.Cells
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 150000

variable {j : Job} {t : Plot} {s : Frame} {n w R : ℕ} {r K : ℝ}

private theorem good_arith {g c d e n b : ℕ} (hg : g ≤ d) (hc : c+e ≤ n)
    (h₀ : (b:ℝ)*n ≤ K)
    (h₁ : (b:ℝ)*n+3000000*((d:ℝ)-e) ≤ K) :
    ((b*n+3000000*(g+c-n):ℕ):ℝ) ≤ K := by
  rcases le_total (g+c) n with h | h
  · simpa [Nat.sub_eq_zero_of_le h] using h₀
  have h' : (↑(g+c-n:ℕ):ℝ)+(e:ℝ) ≤ d := by
    exact_mod_cast (show g+c-n+e ≤ d by omega)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h₁,h']

theorem bonus_sound (hs : t.Fits s j.mesh) (hg : Gauge j.mesh.m j.L R r)
    (h : RepairsPaid t r j.rebate K)
    (hw : Marks.ok (s.missed j.mesh t.p) n w 0 = true) (tag : ℕ) :
    (bonus j s t.p R tag n w:ℝ) ≤ K := by
  let T := Marks.set n w
  have hc : T.card = n := Marks.card hw
  have hm : ∀ z ∈ T, t.missed z := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := Marks.membership hw hz
    exact hs.missed hk
  have hb := h.base T hm
  rw [hc] at hb
  simp only [bonus]
  split
  · let f := fun i u => u%2 == 1 && s.alone j.mesh.m j.L R (decode i) (u >>> 1)
    have hh := Marks.count_le hw f (t.lonely r) (w >>> (16*n)) (by
      intro i u hu
      exact hs.box.lonely hg (Bool.and_eq_true_iff.mp hu).2)
    have h₀ := h.single T hm
    rw [hc] at h₀
    push_cast
    apply le_trans _ h₀
    gcongr
  split
  · let f := fun i (_ : ℕ) => decide (colour (tag-3) (decode i)) && s.deep j.mesh t.p (decode i)
    have hh := Marks.count_le hw f (fun z => colour (tag-3) z ∧ t.deep z) 0 (by
      intro i u hu
      simp only [f,Bool.and_eq_true,decide_eq_true_eq] at hu
      exact ⟨hu.1,hs.deep hu.2⟩)
    push_cast
    apply le_trans _ (h.deep T hm (tag-3))
    gcongr
  split
  · let c := fun i (_ : ℕ) => decide (colour (tag-5) (decode i))
    let f := fun i (_ : ℕ) => c i 0 && s.good j.mesh t.p n w (decode i)
    have hh := Marks.count_le hw f (fun z => colour (tag-5) z ∧ t.good T z) 0 (by
      intro i u hu
      simp only [f,c,Bool.and_eq_true,decide_eq_true_eq] at hu
      exact ⟨hu.1,hs.good hu.2⟩)
    have cc := Marks.count_le hw c (colour (tag-5)) 0 (fun i u hu => of_decide_eq_true hu)
    have h₀ := h.good T hm (tag-5)
    rw [hc] at h₀
    have he := card_filter_add_card_filter_not (s := T) (colour (tag-5))
    rw [hc] at he
    have ha := (Nat.add_le_add_right cc _).trans he.le
    exact good_arith hh ha hb h₀
  push_cast
  exact hb

theorem repair_sound (hs : t.Fits s j.mesh) (hg : Gauge j.mesh.m j.L R r)
    (h : RepairsPaid t r j.rebate K) (w : ℕ) :
    (repair j s t.p R w:ℝ) ≤ K := by
  simp only [repair]
  split_ifs with h₁ h₂
  · simpa using h.nonneg
  · exact bonus_sound hs hg h h₂ _
  simpa using h.nonneg

theorem weighted_permitted {F : Triangle t.p j.L} (ht : t.On j.mesh F)
    (hg : Gauge j.mesh.m j.L R r) (h : RepairsPaid t r j.rebate K) (n : Counts) :
    Permitted (weighted j t.p R) j F n ((j.g:ℝ)*t.sharedCount+2*K) := by
  intro u hu w
  have h₁ := shared_le hu.frame ht.a ht.b ht.c w
  have h₂ := repair_sound (ht.fits hu.frame) hg h (tail w)
  unfold weighted Plot.sharedCount
  push_cast
  gcongr

end
end GlobalOptimality.Cells
