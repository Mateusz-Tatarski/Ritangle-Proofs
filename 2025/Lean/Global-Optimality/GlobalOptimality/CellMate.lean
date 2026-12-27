import GlobalOptimality.CellShort

/-! # The partner of a small-disc assignment -/
namespace GlobalOptimality.Cells
open FinalDensity Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

theorem adjacent_of_close {x y : Site} (h : sqdist (point x) (point y) < 2) (hne : y ≠ x) :
    Adj x y := by
  simp only [sqdist,point] at h
  have hi : (x.1-y.1)^2 + (x.2-y.2)^2 < 2 := by exact_mod_cast h
  have hor : x.1 = y.1 ∨ x.2 = y.2 := by
    by_contra! hn
    have hp : 1 ≤ (x.1-y.1)^2 := Int.add_one_le_of_lt (sq_pos_of_ne_zero (sub_ne_zero.mpr hn.1))
    have hq : 1 ≤ (x.2-y.2)^2 := Int.add_one_le_of_lt (sq_pos_of_ne_zero (sub_ne_zero.mpr hn.2))
    omega
  have ha : -1 ≤ x.1-y.1 ∧ x.1-y.1 ≤ 1 := by
    constructor <;> by_contra! he <;> nlinarith [sq_nonneg (x.2-y.2)]
  have hb : -1 ≤ x.2-y.2 ∧ x.2-y.2 ≤ 1 := by
    constructor <;> by_contra! he <;> nlinarith [sq_nonneg (x.1-y.1)]
  simp only [Adj,Bool.exists_bool,hop,Bool.false_eq_true,ite_false,ite_true]
  rw [Ne,Prod.ext_iff] at hne
  simp only [Prod.ext_iff]
  omega

theorem half_sq {s : ℝ} (hs : 0 < s) (hu : s < 1/√2) : s^2 < 1/2 := by
  have h := pow_lt_pow_left₀ hu hs.le (by decide : 2 ≠ 0)
  rwa [div_pow,one_pow,sq_sqrt (by norm_num)] at h

namespace Partner
variable {A : Arrangement} {C : Candidate A} {y u : Site}

def mate (A : Arrangement) (y : Site) : Site :=
  if h : ∃ u, u ≠ y ∧ A.siteOwner u = A.siteOwner y then h.choose else y

theorem mem (A : Arrangement) (y : Site) : y ∈ assigned (A.siteOwner y) :=
  assigned_mem.mpr ⟨rfl,A.siteOwner_covers y⟩

theorem owner (A : Arrangement) (y : Site) : A.siteOwner (mate A y) = A.siteOwner y := by
  unfold mate
  split
  · next h => exact h.choose_spec.2
  rfl

theorem other (h : u ≠ y) (he : A.siteOwner u = A.siteOwner y) : mate A y ≠ y := by
  have hm : ∃ v, v ≠ y ∧ A.siteOwner v = A.siteOwner y := ⟨u,h,he⟩
  rw [mate,dite_eq_left hm]
  exact hm.choose_spec.1

theorem single (h : mate A y = y) : (assigned (A.siteOwner y)).card ≤ 1 := by
  have ht (u : Site) (hu : u ∈ assigned (A.siteOwner y)) : u = y :=
    by_contra fun hn => other hn (assigned_mem.mp hu).1 h
  exact card_le_one.mpr (fun a ha b hb => (ht a ha).trans (ht b hb).symm)

theorem back (hs : C.classes.s < 1/√2) (h : (A.siteOwner y).size = C.classes.s) :
    mate A (mate A y) = y := by
  by_cases he : mate A y = y
  · rw [he,he]
  have hn := other (Ne.symm he) (owner A y).symm
  let U := assigned (A.siteOwner y)
  have hy : y ∈ U := mem A y
  have hm : mate A y ∈ U := by
    have ht := mem A (mate A y)
    rwa [owner] at ht
  have hb : mate A (mate A y) ∈ U := by
    have ht := mem A (mate A (mate A y))
    rwa [owner,owner] at ht
  have hsub : U ⊆ discSiteFinset (A.siteOwner y).position C.classes.s :=
    fun _ ht => mem_discSiteFinset.mpr ((assigned_mem.mp ht).2.trans_eq h)
  have hcap : U.card ≤ 2 := (card_le_card hsub).trans (by exact_mod_cast SiteCap.two hs _)
  have hu : (U.erase (mate A y)).card ≤ 1 := by rw [card_erase_of_mem hm]; omega
  exact card_le_one.mp hu _ (mem_erase.mpr ⟨hn,hb⟩) _ (mem_erase.mpr ⟨Ne.symm he,hy⟩)

theorem close (hs : C.classes.s < 1/√2) (h : (A.siteOwner y).size = C.classes.s) :
    sqdist (point y) (point (mate A y)) < 2 := by
  have hm := A.siteOwner_covers (mate A y)
  rw [owner,h,dist_comm] at hm
  have hd := (dist_triangle _ _ _).trans
    (add_le_add ((A.siteOwner_covers y).trans_eq h) hm)
  have hh := pow_le_pow_left₀ dist_nonneg hd 2
  rw [← xy_grid,← xy_grid,xy_dist]
  linarith only [hh,half_sq C.classes.hs hs]

end Partner
end
end GlobalOptimality.Cells
