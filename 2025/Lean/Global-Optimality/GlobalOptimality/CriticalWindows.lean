import GlobalOptimality.CriticalSending

/-! # The critical-shell count on enlarged windows -/

namespace GlobalOptimality.Critical

open Finset FinalDensity Filter
open scoped Classical Topology

noncomputable section

variable {A : Arrangement} (C : Classes A)

theorem short_window (A : Arrangement) (D : ℝ) (B : ℕ) :
    ∃ L : ℕ, ∀ n : ℕ, ∀ a b : Label A, a.2 ∈ window B n →
      dist (address a).position (address b).position ≤ D → b.2 ∈ window (B+L) n := by
  obtain ⟨L,hL⟩ := A.short_displacement D
  refine ⟨L, ?_⟩
  intro n a b ha hd
  let f : Period := (B,B)
  have ha' : a.2+f ∈ window 0 (n+2*B) := by
    simp only [window,mem_product,mem_Icc,Prod.fst_add,Prod.snd_add,f] at ha ⊢
    omega
  have h : dist (A.orbitPosition a.1 (a.2+f)) (A.orbitPosition b.1 (b.2+f)) ≤ D := by
    rw [A.orbitPosition_eq,A.orbitPosition_eq,dist_eq_norm]
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
    rw [show A.centre a.1 + ((a.2.1:ℂ)+f.1)*A.u + ((a.2.2:ℂ)+f.2)*A.v -
      (A.centre b.1 + ((b.2.1:ℂ)+f.1)*A.u + ((b.2.2:ℂ)+f.2)*A.v) =
      (address a).position - (address b).position by
        simp only [DiscAddress.position,address]
        ring]
    rw [dist_eq_norm] at hd
    exact hd
  have hb := hL _ _ _ _ h (n+2*B) ha'
  simp only [window,mem_product,mem_Icc,Prod.fst_add,Prod.snd_add,f] at hb ⊢
  omega

theorem window_sub (B L n : ℕ) : window B n ⊆ window (B+L) n := by
  intro x hx
  simp only [window,mem_product,mem_Icc] at hx ⊢
  omega

theorem window_payment (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (hR : 75 ≤ C.R) (hs : C.s < 1/Real.sqrt 2)
    (B : ℕ) :
    ∃ (L : ℕ) (c : ℝ), ∀ n : ℕ,
      let W := window B n
      2*(∑ a ∈ C.middle ×ˢ W, assignedCount a) ≤
        60*C.middle.card*(W.card:ℝ) +
        27*(2*C.small.card*(W.card:ℝ) - ∑ a ∈ C.large ×ˢ W, ((C.nearMisses.sites a).card:ℝ)) +
        9*(∑ a ∈ C.large ×ˢ W, ((C.collarMiddle (address a)).card:ℝ)) +
        c*((window (B+L) n).card - (W.card:ℝ)) := by
  obtain ⟨L,hL⟩ := short_window A (2*C.R+10) B
  let D := 2*Real.pi*(C.R+5.24)/5.38
  refine ⟨L, 27*(2*C.small.card + 32*C.middle.card) + 9*D*C.large.card, ?_⟩
  intro n
  let W := window B n
  let V := window (B+L) n
  let p := C.middle ×ˢ W
  let p' := C.middle ×ˢ V
  let q := C.large ×ˢ V
  let q' := C.large ×ˢ W
  let v := C.small ×ˢ V
  have hp : ∀ a ∈ p, (address a).size = C.r := fun _ h => (mem_filter.mp (mem_product.mp h).1).2
  have hp' : ∀ a ∈ p', (address a).size = C.r := fun _ h => (mem_filter.mp (mem_product.mp h).1).2
  have hq : ∀ a ∈ q, (address a).size = C.R := fun _ h => (mem_filter.mp (mem_product.mp h).1).2
  have hv : ∀ a ∈ v, (address a).size = C.s := fun _ h => (mem_filter.mp (mem_product.mp h).1).2
  have hp0 : p ⊆ p' := fun _ h =>
    mem_product.mpr ⟨(mem_product.mp h).1,window_sub _ _ _ (mem_product.mp h).2⟩
  have hq0 : q' ⊆ q := fun _ h =>
    mem_product.mpr ⟨(mem_product.mp h).1,window_sub _ _ _ (mem_product.mp h).2⟩
  have hsize : ∀ a ∈ p ∪ q', ∀ b : Label A,
      dist (address a).position (address b).position ≤ 2*C.R+10 →
      ((address b).size = C.s → b ∈ v) ∧
      ((address b).size = C.r → b ∈ p') ∧
      ((address b).size = C.R → b ∈ q) := by
    intro a ha b hd
    have h : a.2 ∈ W := (mem_union.mp ha).elim (fun ha => (mem_product.mp ha).2)
      (fun ha => (mem_product.mp ha).2)
    have hb := hL n a b h hd
    exact ⟨fun he => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hb⟩,
      fun he => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hb⟩,
      fun he => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hb⟩⟩
  have h1 := Nat.cast_le (α := ℝ) |>.mpr (transport hr hr' hp hq)
  have h2 := Nat.cast_le (α := ℝ) |>.mpr (far_bound hr hr' hs hp hp' hq hv hq0 hsize)
  have h3 : ∑ a ∈ q, ((C.collarMiddle (address a)).card:ℝ) ≤
      ∑ a ∈ q', ((C.collarMiddle (address a)).card:ℝ) + (q.card-(q'.card:ℝ))*D := by
    have h4 : ∑ a ∈ q \ q', ((C.collarMiddle (address a)).card:ℝ) ≤
        ((q \ q').card:ℝ)*D := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun a ha => C.collar_middle_count hR hr hr' _ (hq _ (mem_sdiff.mp ha).1)
    rw [card_sdiff_of_subset hq0,Nat.cast_sub (card_le_card hq0)] at h4
    rw [← show q' ∪ (q \ q') = q from union_sdiff_of_subset hq0,
      sum_union (by exact disjoint_sdiff)]
    rw [union_sdiff_of_subset hq0]
    linarith
  rw [card_sdiff_of_subset hp0] at h2
  push_cast at h1 h2
  rw [Nat.cast_sub (card_le_card hp0)] at h2
  rw [card_product] at h1
  rw [card_product,card_product,card_product] at h2
  rw [card_product,card_product] at h3
  push_cast at h1 h2 h3
  change 2*(∑ a ∈ p, ((asg a).card:ℝ)) ≤
    60*C.middle.card*(W.card:ℝ) + 27*(2*C.small.card*(W.card:ℝ) -
      ∑ a ∈ q', ((C.nearMisses.sites a).card:ℝ)) +
      9*(∑ a ∈ q', ((C.collarMiddle (address a)).card:ℝ)) +
      (27*(2*C.small.card + 32*C.middle.card) + 9*D*C.large.card)*(V.card - (W.card:ℝ))
  linarith

theorem tally (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (hR : 75 ≤ C.R) (hs : C.s < 1/Real.sqrt 2) : Tally C := by
  intro ε hε B
  obtain ⟨L,c,hc⟩ := window_payment C hr hr' hR hs B
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)+2*B+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ => c*((1+2*(L:ℝ)*((n:ℝ)+2*B+1)⁻¹)^2-1))
      atTop (𝓝 0) := by
    simpa using ((((tendsto_const_nhds (x := (1:ℝ))).add
      (hnat.inv_tendsto_atTop.const_mul (2*(L:ℝ)))).pow 2).sub_const 1).const_mul c
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  have h1 : c*((window (B+L) n).card - ((window B n).card:ℝ)) ≤
      ε*((window B n).card:ℝ) := by
    rw [card_window_real,card_window_real]
    have h0 : 0 < (n:ℝ)+2*B+1 := by positivity
    have h := mul_le_mul_of_nonneg_right (show c*((1+2*(L:ℝ)*((n:ℝ)+2*B+1)⁻¹)^2-1) ≤ ε
      from hn.le) (sq_nonneg ((n:ℝ)+2*B+1))
    push_cast
    field_simp at h
    linarith
  exact (hc n).trans (add_le_add_right h1 _)

end
end GlobalOptimality.Critical
