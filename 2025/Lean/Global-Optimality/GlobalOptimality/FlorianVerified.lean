import GlobalOptimality.AngularTriangle
import GlobalOptimality.FlorianMixed
import GlobalOptimality.FlorianPacking

/-! # The two-radius bound for periodic packings

Compare the two possible contact densities at the smaller-to-larger
radius ratio and apply the local result to the supported faces.
-/

namespace GlobalOptimality.Florian
open Real
noncomputable section

private theorem small_contact {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    contactRatio (a/(b+a)) = florian (a/b) := by
  rw [← density_eq (by positivity : 0 < a/b),
    show a/b/(1+a/b) = a/(b+a) by field_simp]
  rfl

theorem comparison {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    Comparison (r/(R+r)) (florian (min r R / max r R)) := by
  have ht : r/(R+r) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  rcases le_total r R with h|h
  · rw [min_eq_left h,max_eq_right h]
    have hhalf : r/(R+r) ≤ 1/2 := by field_simp; linarith
    exact ⟨ht,minimum hr h,(small_contact hr hR).le,
      (contact_order ⟨ht.1,hhalf⟩).trans (small_contact hr hR).le⟩
  rw [min_eq_right h,max_eq_left h]
  have hhalf : R/(r+R) ≤ 1/2 := by field_simp; linarith
  have hu : 1-r/(R+r) = R/(r+R) := by rw [add_comm r R]; field_simp; ring
  refine ⟨ht,minimum hR h,?_,by rw [hu,small_contact hR hr]⟩
  rw [show r/(R+r) = 1-R/(r+R) by linarith only [hu]]
  exact (contact_order ⟨by positivity,hhalf⟩).trans (small_contact hR hr).le

theorem mixed_verified : Mixed := by
  apply mixed_of_scalar
  intro x y z o r R s hr hR hs hs' hs'' hx hy hz hxy hza hzb hcol _ _ _
  exact (comparison hr hR).local_bound hr hR hs hs' hs'' hx hy hz hxy hza hzb hcol

theorem verified : Initial.FlorianPacking := packing mixed_verified

theorem verified_eighth : FlorianEighth := eighth verified

end
end GlobalOptimality.Florian
