module

public import GlobalOptimality.ArcSound

@[expose] public section

namespace GlobalOptimality.MovingArc

open Real Set MeasureTheory

open scoped Classical
noncomputable section

theorem Band.bin_clip (b : Band) (i : ℕ) : b.m i ≤ b.clip := by
  unfold Band.m
  by_cases hi : i < b.bins.length
  · have h : b.bins.all (fun n => decide (n ≤ b.clip)) = true := by
      cases b <;> decide +kernel
    rw [List.getD_eq_getElem _ _ hi]
    exact of_decide_eq_true (List.all_eq_true.mp h _ (List.getElem_mem hi))
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hi)]

def sector (j i : ℕ) : Set ℝ := octant j '' Icc (slopeAngle i) (slopeAngle (i+1))

theorem sector_measurable (j i : ℕ) : MeasurableSet (sector j i) := by
  have hf : Continuous (octant j) := by unfold octant; split <;> fun_prop
  exact (isCompact_Icc.image hf).isClosed.measurableSet

/-- At boundaries, take the maximum of all applicable bin values. -/
def binValue (b : Band) (j i : ℕ) (θ : ℝ) : ℕ :=
  if θ ∈ sector j i then b.m i else 0

def binFunction (b : Band) (θ : ℝ) : ℝ :=
  ((Finset.range 8 ×ˢ Finset.range 256).sup fun p => binValue b p.1 p.2 θ : ℕ)

theorem binFunction_clip (b : Band) (θ : ℝ) : binFunction b θ ≤ b.clip := by
  unfold binFunction
  apply Nat.cast_le.mpr
  apply Finset.sup_le
  intro p _
  unfold binValue
  split
  · exact b.bin_clip _
  · exact Nat.zero_le _

theorem binFunction_lower (b : Band) (j : ℕ) (hj : j < 8) (i : ℕ) (hi : i < 256)
    (α : ℝ) (ha : α ∈ Icc (slopeAngle i) (slopeAngle (i+1))) :
    (b.m i:ℝ) ≤ binFunction b (octant j α) := by
  unfold binFunction
  apply Nat.cast_le.mpr
  have h := Finset.le_sup (s := Finset.range 8 ×ˢ Finset.range 256) (b := (j,i)) (f := fun p : ℕ × ℕ => binValue b p.1 p.2 (octant j α))
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hi⟩)
  simpa [binValue, show octant j α ∈ sector j i from ⟨α,ha,rfl⟩] using h

theorem binFunction_upper (b : Band) (θ g : ℝ) (hg : 0 ≤ g)
    (h : ∀ j < 8, ∀ i < 256, ∀ α ∈ Icc (slopeAngle i) (slopeAngle (i+1)),
      θ = octant j α → (b.m i:ℝ) ≤ g) : binFunction b θ ≤ g := by
  unfold binFunction
  have hne : (Finset.range 8 ×ˢ Finset.range 256).Nonempty := ⟨(0,0), by simp⟩
  obtain ⟨⟨j,i⟩,hp,he⟩ := Finset.exists_mem_eq_sup _ hne
    (fun p => binValue b p.1 p.2 θ)
  rw [he]
  unfold binValue
  split
  · rename_i hx
    obtain ⟨α,ha,rfl⟩ := hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact h j hp.1 i hp.2 α ha rfl
  · simpa using hg

theorem binFunction_integrable (b : Band) :
    IntervalIntegrable (binFunction b) volume 0 (2*π) := by
  have hm : Measurable (binFunction b) := by
    have hb (j i : ℕ) : Measurable (binValue b j i) :=
      measurable_const.piecewise (sector_measurable j i) measurable_const
    unfold binFunction
    apply (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
    have hsup (s : Finset (ℕ × ℕ)) (h : s.Nonempty) :
        Measurable (fun θ => s.sup fun p => binValue b p.1 p.2 θ) := by
      have hm := Finset.measurable_sup' h (f := fun p => binValue b p.1 p.2)
        (fun p _ => hb p.1 p.2)
      rw [show (fun θ => s.sup fun p => binValue b p.1 p.2 θ) =
        s.sup (fun p => binValue b p.1 p.2) by
          funext θ
          rw [Finset.sup_apply]]
      simpa only [Finset.sup'_eq_sup] using hm
    exact hsup _ ⟨(0,0), by simp⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)]
  apply Integrable.mono' (integrableOn_const (C := (b.clip:ℝ)) measure_Icc_lt_top.ne)
    hm.aestronglyMeasurable
  apply ae_of_all
  intro θ
  rw [Real.norm_of_nonneg (by unfold binFunction; positivity)]
  exact binFunction_clip b θ

end
end GlobalOptimality.MovingArc
