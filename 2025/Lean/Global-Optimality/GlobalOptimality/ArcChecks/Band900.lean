import GlobalOptimality.ArcChecks.B900_000
import GlobalOptimality.ArcChecks.B900_016
import GlobalOptimality.ArcChecks.B900_032
import GlobalOptimality.ArcChecks.B900_048
import GlobalOptimality.ArcChecks.B900_064
import GlobalOptimality.ArcChecks.B900_080
import GlobalOptimality.ArcChecks.B900_096
import GlobalOptimality.ArcChecks.B900_112
import GlobalOptimality.ArcChecks.B900_128
import GlobalOptimality.ArcChecks.B900_144
import GlobalOptimality.ArcChecks.B900_160
import GlobalOptimality.ArcChecks.B900_176
import GlobalOptimality.ArcChecks.B900_192
import GlobalOptimality.ArcChecks.B900_208
import GlobalOptimality.ArcChecks.B900_224
import GlobalOptimality.ArcChecks.B900_240

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem band_900 : ∀ i < 256, checkBin .r900 i = true :=
  checked (join (join (join (join (range_900_0) (range_900_16)) (join (range_900_32) (range_900_48))) (join (join (range_900_64) (range_900_80)) (join (range_900_96) (range_900_112)))) (join (join (join (range_900_128) (range_900_144)) (join (range_900_160) (range_900_176))) (join (join (range_900_192) (range_900_208)) (join (range_900_224) (range_900_240)))))

end GlobalOptimality.MovingArc.PackedTicks
