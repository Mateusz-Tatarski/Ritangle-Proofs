import GlobalOptimality.ArcChecks.B110_000
import GlobalOptimality.ArcChecks.B110_016
import GlobalOptimality.ArcChecks.B110_032
import GlobalOptimality.ArcChecks.B110_048
import GlobalOptimality.ArcChecks.B110_064
import GlobalOptimality.ArcChecks.B110_080
import GlobalOptimality.ArcChecks.B110_096
import GlobalOptimality.ArcChecks.B110_112
import GlobalOptimality.ArcChecks.B110_128
import GlobalOptimality.ArcChecks.B110_144
import GlobalOptimality.ArcChecks.B110_160
import GlobalOptimality.ArcChecks.B110_176
import GlobalOptimality.ArcChecks.B110_192
import GlobalOptimality.ArcChecks.B110_208
import GlobalOptimality.ArcChecks.B110_224
import GlobalOptimality.ArcChecks.B110_240

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem band_110 : ∀ i < 256, checkBin .r110 i = true :=
  checked (join (join (join (join (range_110_0) (range_110_16)) (join (range_110_32) (range_110_48))) (join (join (range_110_64) (range_110_80)) (join (range_110_96) (range_110_112)))) (join (join (join (range_110_128) (range_110_144)) (join (range_110_160) (range_110_176))) (join (join (range_110_192) (range_110_208)) (join (range_110_224) (range_110_240)))))

end GlobalOptimality.MovingArc.PackedTicks
