module

public import Ritangle2020.Crosscut
public import Ritangle2020.WallPath

@[expose] public section

/-! The positive orientation of the rectangle wall parametrisation. -/
namespace Ritangle2020
open Set

theorem wallPath_ccw {a s t : ℝ} (ha : 1 ≤ a) (hs : s ∈ Ico 0 4)
    (hst : s < t) (ht : t < s+4) : (wallPath ha s t).CCW a := by
  have hs' : s+4 ≤ 8 := by linarith [hs.2]
  have ht' : 0 ≤ t := hs.1.trans hst.le
  have he := wallPath_pair ha hs hst ht
  refine ⟨wallPath ha t (s+4),by simp,by simp [frame_period a (Ico_subset_Icc_self hs)],
    wallPath_simple ha ht' ht (by linarith) hs',wallPath_subset ha ht' ht hs',?_,?_⟩
  · rw [wallPath_core ha ht,wallPath_trace ha hst]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u,hu,rfl⟩
      refine ⟨frame_mem ha ⟨ht'.trans hu.1.le,hu.2.le.trans hs'⟩,?_⟩
      rintro ⟨v,hv,h⟩
      exact (hv.2.trans_lt hu.1).ne (frame_inj ha (hs.1.trans hv.1)
        (by linarith [hu.2,hv.1]) (hu.2.le.trans hs') (hv.2.trans hu.1.le) h)
    · rintro x ⟨hx,hx'⟩
      have h := (he.1.symm ▸ hx : x ∈ (wallPath ha s t).trace ∪ (wallPath ha t (s+4)).trace)
      rw [wallPath_trace ha hst,wallPath_trace ha ht] at h
      obtain ⟨u,hu,rfl⟩ := h.resolve_left hx'
      refine ⟨u,⟨hu.1.lt_of_ne ?_,hu.2.lt_of_ne ?_⟩,rfl⟩
      · intro h
        exact hx' ⟨t,right_mem_Icc.mpr hst.le,congrArg (frame a) h⟩
      · intro h
        exact hx' ⟨s,left_mem_Icc.mpr hst.le,
          (frame_period a (Ico_subset_Icc_self hs)).symm.trans (congrArg (frame a) h.symm)⟩
  · rw [wallPath_moment ha hs.1 hst (ht.le.trans hs'),wallPath_moment ha ht' ht hs',
      wallPrimitive_period a (Ico_subset_Icc_self hs)]
    ring

end Ritangle2020

