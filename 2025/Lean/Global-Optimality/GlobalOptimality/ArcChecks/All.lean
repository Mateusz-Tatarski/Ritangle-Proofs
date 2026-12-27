import GlobalOptimality.ArcChecks.Band75
import GlobalOptimality.ArcChecks.Band85
import GlobalOptimality.ArcChecks.Band110
import GlobalOptimality.ArcChecks.Band150
import GlobalOptimality.ArcChecks.Band200
import GlobalOptimality.ArcChecks.Band250
import GlobalOptimality.ArcChecks.Band900

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem all_bins (b : Band) : ∀ i < 256, checkBin b i = true := by
  cases b
  · exact band_75
  · exact band_85
  · exact band_110
  · exact band_150
  · exact band_200
  · exact band_250
  · exact band_900

end GlobalOptimality.MovingArc.PackedTicks
