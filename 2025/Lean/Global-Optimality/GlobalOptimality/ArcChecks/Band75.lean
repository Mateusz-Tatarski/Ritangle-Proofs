import GlobalOptimality.ArcChecks.B75_000
import GlobalOptimality.ArcChecks.B75_016
import GlobalOptimality.ArcChecks.B75_032
import GlobalOptimality.ArcChecks.B75_048
import GlobalOptimality.ArcChecks.B75_064
import GlobalOptimality.ArcChecks.B75_080
import GlobalOptimality.ArcChecks.B75_096
import GlobalOptimality.ArcChecks.B75_112
import GlobalOptimality.ArcChecks.B75_128
import GlobalOptimality.ArcChecks.B75_144
import GlobalOptimality.ArcChecks.B75_160
import GlobalOptimality.ArcChecks.B75_176
import GlobalOptimality.ArcChecks.B75_192
import GlobalOptimality.ArcChecks.B75_208
import GlobalOptimality.ArcChecks.B75_224
import GlobalOptimality.ArcChecks.B75_240

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem band_75 : ∀ i < 256, checkBin .r75 i = true :=
  checked (join (join (join (join (range_75_0) (range_75_16)) (join (range_75_32) (range_75_48))) (join (join (range_75_64) (range_75_80)) (join (range_75_96) (range_75_112)))) (join (join (join (range_75_128) (range_75_144)) (join (range_75_160) (range_75_176))) (join (join (range_75_192) (range_75_208)) (join (range_75_224) (range_75_240)))))

end GlobalOptimality.MovingArc.PackedTicks
