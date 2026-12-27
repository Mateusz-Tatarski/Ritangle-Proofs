import GlobalOptimality.CellMarks

/-! # Counting all marks on any finite collection of interior sites -/
namespace GlobalOptimality.Cells.Marking
open FinalDensity Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {G : Grants A C.classes.r}

def price (C : Candidate A) (w : Repairs.Rate) (d : DiscAddress A) : ℝ :=
  if d.size = C.classes.s then
    w.β + if (assigned d).card ≤ 1 then 1 else 0
  else w.g

variable (w : Repairs.Rate) (G : Grants A C.classes.r) (f : P.Face) (z : Period)

def ticket (y : Site) (j : Index C P) :=
  if j.val.1 = f ∧ y ∈ (scheme C P G).sites j z then price C w (source j z) else 0

def fee (y : Site) := ∑ j, ticket w G f z y j

def fund := ∑ j, if (scheme C P G).face j = f then (scheme C P G).amount w j z else 0

theorem positive (d : DiscAddress A) : 0 ≤ price C w d := by
  have := w.g_pos
  have := w.nonneg
  unfold price
  split_ifs <;> positivity

theorem ticket_nonneg (y : Site) (j : Index C P) : 0 ≤ ticket w G f z y j := by
  unfold ticket
  split
  · exact positive w _
  exact le_rfl

theorem fund_nonneg : 0 ≤ fund w G f z := by
  unfold fund
  exact sum_nonneg fun j _ => by split; exact Repairs.Marks.amount_nonneg _ _ _ _; exact le_rfl

theorem amount_eq (j : Index C P) : (scheme C P G).amount w j z =
    price C w (source j z) * ((scheme C P G).sites j z).card := by
  unfold Repairs.Marks.amount price
  rw [at_source]
  split_ifs <;> first | rfl | contradiction

theorem total (T : Finset Site) : ∑ y ∈ T, fee w G f z y ≤ fund w G f z := by
  unfold fee fund
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [amount_eq]
  by_cases h : j.val.1 = f
  · rw [ite_eq_left (show (scheme C P G).face j = f from h)]
    simp only [ticket,h,true_and,← sum_filter,sum_const,nsmul_eq_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (show T.filter (fun y => y ∈ (scheme C P G).sites j z) ⊆ (scheme C P G).sites j z from fun _ h => (mem_filter.mp h).2))) (positive w _)
  rw [ite_eq_right (show (scheme C P G).face j ≠ f from h)]
  simp [ticket,h]

variable {G f z} {y : Site} {d : DiscAddress A}

theorem small_slot (hi : grid y.1 y.2 ∈ P.region (f,z)) (hd : d.size = C.classes.s)
    (hy : y ∈ assigned d) :
    ∃ j : Index C P, source j z = d ∧ ticket w G f z y j =
      w.β + if (assigned d).card ≤ 1 then 1 else 0 := by
  obtain ⟨j,hj,he,hy⟩ := represented (G := G) hi (.inl hd) (by simpa [target,hd] using hy)
  exact ⟨j,he,by rw [ticket,ite_eq_left ⟨hj,hy⟩,he,price,ite_eq_left hd]⟩

theorem basic (hi : grid y.1 y.2 ∈ P.region (f,z)) (hd : d.size = C.classes.s)
    (hy : y ∈ assigned d) :
    (w.β + if (assigned d).card ≤ 1 then 1 else 0) ≤ fee w G f z y := by
  obtain ⟨j,_,he⟩ := small_slot w (G := G) hi hd hy
  rw [← he]
  exact single_le_sum (fun _ _ => ticket_nonneg ..) (mem_univ j)

theorem double (hi : grid y.1 y.2 ∈ P.region (f,z)) (hd : d.size = C.classes.s)
    (hy : y ∈ assigned d) (hg : ∃ e, y ∈ G.sites e) :
    1 ≤ fee w G f z y := by
  obtain ⟨j,hj,he⟩ := small_slot w (G := G) hi hd hy
  have hmem := G.preferred_mem hg
  have hr := G.radius _ ⟨y,hmem⟩
  have hne : d ≠ G.preferred y := by
    intro h
    exact C.classes.hsr.ne (hd.symm.trans ((congrArg DiscAddress.size h).trans hr))
  have htar : y ∈ target C G (G.preferred y) := by
    rw [target,ite_eq_right (hr.trans_ne C.classes.hsr.ne.symm)]
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hmem,rfl⟩,fun h =>
      hne ((assigned_mem.mp hy).1.symm.trans (assigned_mem.mp h).1)⟩
  obtain ⟨k,hk,hm,ht⟩ := represented hi (.inr hr) htar
  have hdiff : j ≠ k := fun h => hne (hj.symm.trans ((congrArg (fun b => source b z) h).trans hm))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ ({j,k} : Finset (Index C P)))
    (f := ticket w G f z y) (fun _ _ _ => ticket_nonneg ..))
  have hv : ticket w G f z y k = w.g := by
    rw [ticket,ite_eq_left ⟨hk,ht⟩,hm,price,ite_eq_right (hr.trans_ne C.classes.hsr.ne.symm)]
  rw [sum_pair hdiff,hv,he]
  unfold Repairs.Rate.g
  split <;> linarith

end
end GlobalOptimality.Cells.Marking
