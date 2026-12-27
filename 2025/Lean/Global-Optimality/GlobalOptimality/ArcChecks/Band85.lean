import GlobalOptimality.ArcChecks.B85_000
import GlobalOptimality.ArcChecks.B85_016
import GlobalOptimality.ArcChecks.B85_032
import GlobalOptimality.ArcChecks.B85_048
import GlobalOptimality.ArcChecks.B85_064
import GlobalOptimality.ArcChecks.B85_080
import GlobalOptimality.ArcChecks.B85_096
import GlobalOptimality.ArcChecks.B85_112
import GlobalOptimality.ArcChecks.B85_128
import GlobalOptimality.ArcChecks.B85_144
import GlobalOptimality.ArcChecks.B85_160
import GlobalOptimality.ArcChecks.B85_176
import GlobalOptimality.ArcChecks.B85_192
import GlobalOptimality.ArcChecks.B85_208
import GlobalOptimality.ArcChecks.B85_224
import GlobalOptimality.ArcChecks.B85_240

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem band_85 : ∀ i < 256, checkBin .r85 i = true :=
  checked (join (join (join (join (range_85_0) (range_85_16)) (join (range_85_32) (range_85_48))) (join (join (range_85_64) (range_85_80)) (join (range_85_96) (range_85_112)))) (join (join (join (range_85_128) (range_85_144)) (join (range_85_160) (range_85_176))) (join (join (range_85_192) (range_85_208)) (join (range_85_224) (range_85_240)))))

end GlobalOptimality.MovingArc.PackedTicks
