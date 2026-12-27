import GlobalOptimality.PackedGamma.Band200
import GlobalOptimality.PackedGamma.Band300
import GlobalOptimality.PackedGamma.Band330
import GlobalOptimality.PackedGamma.Band340
import GlobalOptimality.PackedBounded
import GlobalOptimality.BoundedDiscrepancy

/-! # Complete translated-disc certificates for the bounded range -/

namespace GlobalOptimality

open FinalDensity MeshCount.Packed

theorem packedBoundedCounts : BoundedCounts := by
  refine ⟨fun hR hR' => MeshCount.Packed.bounded hR hR'.le,?_⟩
  intro R _ _ b hb hband
  simp only [bands, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl <;>
    norm_num [Band.Contains,band200,band300,band330,band340] at hband ⊢
  · exact (gamma_200 hband.1 hband.2.le).mono le_rfl (by norm_num)
  · exact (gamma_300 hband.1 hband.2.le).mono le_rfl (by norm_num)
  · exact (gamma_330 hband.1 hband.2.le).mono le_rfl (by norm_num)
  · exact (gamma_340 hband.1 hband.2.le).mono le_rfl (by norm_num)

end GlobalOptimality
