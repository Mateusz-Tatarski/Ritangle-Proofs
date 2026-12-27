import GlobalOptimality.CellSquare

/-! # A lower bound on the unused part of a four-site allowance -/
namespace GlobalOptimality.Cells
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {c : ℂ} {r s : ℝ} {z : Lattice} {u v : Bool}
    {f : Frame} {t : Plot} {j : Job} {R w d : ℕ} {U : Finset Lattice}

private theorem insert_bound (T : Finset Lattice) (a : Lattice) (b : Bool)
    (h : b = true → a ∉ U) :
    ((insert a T) ∩ U).card + b.toNat ≤ (T ∩ U).card + 1 := by
  cases b
  · have hs : insert a T ∩ U ⊆ insert a (T ∩ U) := by
      intro y hy
      simp only [mem_inter,mem_insert] at hy ⊢
      tauto
    exact (card_le_card hs).trans (card_insert_le ..)
  have he : insert a T ∩ U = T ∩ U := by
    ext y
    simp only [mem_inter,mem_insert]
    constructor
    · rintro ⟨rfl|ha,hy⟩
      · exact (h rfl hy).elim
      exact ⟨ha,hy⟩
    exact fun ⟨ha,hy⟩ => ⟨Or.inr ha,hy⟩
  rw [he]; exact le_rfl

theorem neighbors_bound (h : t.Fits f j.mesh)
    (hU : U ⊆ block z u v) (hu : ∀ y ∈ U, ¬t.granted y) :
    U.card + f.neighbors j.mesh z u v ≤ 4 := by
  have step (T : Finset Lattice) (a : Lattice) :=
    insert_bound (U := U) T a (f.granted j.mesh a) (fun h' ha => hu a ha (h.granted h'))
  have ha := step {above z v,diagonal z u v,z} (along z u)
  rw [show insert (along z u) _ = block z u v from rfl,inter_eq_right.mpr hU] at ha
  have hb := step {diagonal z u v,z} (above z v)
  have hc := step {z} (diagonal z u v)
  have he := card_le_card (inter_subset_left (s₁ := ({z} : Finset Lattice)) (s₂ := U))
  rw [card_singleton] at he
  unfold Frame.neighbors count3
  omega

theorem vacant_bound (h : t.Fits f j.mesh) (g : Gauge j.mesh.m j.L R r)
    (hl : 707/1000 ≤ s) (hs : s < 1) (hz : dist (grid z.1 z.2) c ≤ s)
    (sep : ∀ x, t.vertex x → r+s ≤ dist c (asComplex x))
    (hc : ∀ y ∈ U, dist (grid y.1 y.2) c ≤ s)
    (hu : ∀ y ∈ U, ¬t.granted y)
    (hv : vacant j f R z d w = true) : U.card + d ≤ 4 := by
  obtain ⟨u,v,hb⟩ := small_block hs hz
  have hU : U ⊆ block z u v := fun y hy => hb y (hc y hy)
  have hh := four.all hv u v
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at hh
  rcases hh with he|⟨rfl,he⟩
  · exact (Nat.add_le_add_left he _).trans (neighbors_bound (j := j) h hU hu)
  have hlt : U ⊂ block z u v := by
    refine ⟨hU,fun hh => ?_⟩
    exact corners_sound h g hl hs.le he sep (fun y hy => hc y (hh hy))
  have hcard : (block z u v).card ≤ 4 := by
    unfold block
    exact (card_insert_le ..).trans (Nat.add_le_add_right card_le_three _)
  exact (card_lt_card hlt).trans_le hcard

end
end GlobalOptimality.Cells
