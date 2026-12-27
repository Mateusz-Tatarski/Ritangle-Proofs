import GlobalOptimality.MixedFee
/-! # Parameters for the two-site repair estimates -/

namespace GlobalOptimality.Mixed

def distant : Fee := ⟨.weighted,⟨90,0⟩,3.8,0.045,0,0.67,0⟩
def close_small : Fee := ⟨.weighted,⟨22,0⟩,3.81,0.035,0,0.67,0⟩
def close_medium : Fee := ⟨.weighted,⟨12,0⟩,3.73,0.035,0,0.67,0⟩
def close_big : Fee := ⟨.weighted,⟨7.5,0⟩,3.6,0.025,0,0.67,0⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem distant_ok : distant.certified = true := by decide +kernel
theorem close_small_ok : close_small.certified = true := by decide +kernel
theorem close_medium_ok : close_medium.certified = true := by decide +kernel
theorem close_big_ok : close_big.certified = true := by decide +kernel

end GlobalOptimality.Mixed
