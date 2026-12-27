import GlobalOptimality.ArcChecks.B250_000
import GlobalOptimality.ArcChecks.B250_016
import GlobalOptimality.ArcChecks.B250_032
import GlobalOptimality.ArcChecks.B250_048
import GlobalOptimality.ArcChecks.B250_064
import GlobalOptimality.ArcChecks.B250_080
import GlobalOptimality.ArcChecks.B250_096
import GlobalOptimality.ArcChecks.B250_112
import GlobalOptimality.ArcChecks.B250_128
import GlobalOptimality.ArcChecks.B250_144
import GlobalOptimality.ArcChecks.B250_160
import GlobalOptimality.ArcChecks.B250_176
import GlobalOptimality.ArcChecks.B250_192
import GlobalOptimality.ArcChecks.B250_208
import GlobalOptimality.ArcChecks.B250_224
import GlobalOptimality.ArcChecks.B250_240

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem band_250 : ∀ i < 256, checkBin .r250 i = true :=
  checked (join (join (join (join (range_250_0) (range_250_16)) (join (range_250_32) (range_250_48))) (join (join (range_250_64) (range_250_80)) (join (range_250_96) (range_250_112)))) (join (join (join (range_250_128) (range_250_144)) (join (range_250_160) (range_250_176))) (join (join (range_250_192) (range_250_208)) (join (range_250_224) (range_250_240)))))

end GlobalOptimality.MovingArc.PackedTicks
