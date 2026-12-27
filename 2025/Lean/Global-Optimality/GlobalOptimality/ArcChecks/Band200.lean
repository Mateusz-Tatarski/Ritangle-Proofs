import GlobalOptimality.ArcChecks.B200_000
import GlobalOptimality.ArcChecks.B200_016
import GlobalOptimality.ArcChecks.B200_032
import GlobalOptimality.ArcChecks.B200_048
import GlobalOptimality.ArcChecks.B200_064
import GlobalOptimality.ArcChecks.B200_080
import GlobalOptimality.ArcChecks.B200_096
import GlobalOptimality.ArcChecks.B200_112
import GlobalOptimality.ArcChecks.B200_128
import GlobalOptimality.ArcChecks.B200_144
import GlobalOptimality.ArcChecks.B200_160
import GlobalOptimality.ArcChecks.B200_176
import GlobalOptimality.ArcChecks.B200_192
import GlobalOptimality.ArcChecks.B200_208
import GlobalOptimality.ArcChecks.B200_224
import GlobalOptimality.ArcChecks.B200_240

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem band_200 : ∀ i < 256, checkBin .r200 i = true :=
  checked (join (join (join (join (range_200_0) (range_200_16)) (join (range_200_32) (range_200_48))) (join (join (range_200_64) (range_200_80)) (join (range_200_96) (range_200_112)))) (join (join (join (range_200_128) (range_200_144)) (join (range_200_160) (range_200_176))) (join (join (range_200_192) (range_200_208)) (join (range_200_224) (range_200_240)))))

end GlobalOptimality.MovingArc.PackedTicks
