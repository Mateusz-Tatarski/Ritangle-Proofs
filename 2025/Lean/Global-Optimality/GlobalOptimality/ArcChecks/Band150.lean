import GlobalOptimality.ArcChecks.B150_000
import GlobalOptimality.ArcChecks.B150_016
import GlobalOptimality.ArcChecks.B150_032
import GlobalOptimality.ArcChecks.B150_048
import GlobalOptimality.ArcChecks.B150_064
import GlobalOptimality.ArcChecks.B150_080
import GlobalOptimality.ArcChecks.B150_096
import GlobalOptimality.ArcChecks.B150_112
import GlobalOptimality.ArcChecks.B150_128
import GlobalOptimality.ArcChecks.B150_144
import GlobalOptimality.ArcChecks.B150_160
import GlobalOptimality.ArcChecks.B150_176
import GlobalOptimality.ArcChecks.B150_192
import GlobalOptimality.ArcChecks.B150_208
import GlobalOptimality.ArcChecks.B150_224
import GlobalOptimality.ArcChecks.B150_240

namespace GlobalOptimality.MovingArc.PackedTicks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem band_150 : ∀ i < 256, checkBin .r150 i = true :=
  checked (join (join (join (join (range_150_0) (range_150_16)) (join (range_150_32) (range_150_48))) (join (join (range_150_64) (range_150_80)) (join (range_150_96) (range_150_112)))) (join (join (join (range_150_128) (range_150_144)) (join (range_150_160) (range_150_176))) (join (join (range_150_192) (range_150_208)) (join (range_150_224) (range_150_240)))))

end GlobalOptimality.MovingArc.PackedTicks
