import GlobalOptimality.PriceGrid
import GlobalOptimality.PriceCases.Band0Part0
import GlobalOptimality.PriceCases.Band0Part1
import GlobalOptimality.PriceCases.Band0Part2

namespace GlobalOptimality.Prices.Table0Part0
open Cells.PriceCases
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.style.longLine false

def r0 : Row := ⟨⟨2490368, 2614927, 2643657, 3.464102⟩, (.disc ⟨160, 4, 255363⟩ 33),
  [⟨75, 460, 0.54, 0.69365, 3.082207, ⟨.weighted, ⟨23.7466, 149.2438⟩, 3.464102, 0.1263944, 0.219624, 0.819034, 0.049397⟩⟩]⟩

theorem ok0 : r0.verified ⟨4, 707, 460⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r1 : Row := ⟨⟨2614927, 2619804, 2604548, 3.464102⟩, (.disc ⟨320, 4, 1023360⟩ 34),
  [⟨75, 460, 0.54, 0.69365, 3.1583468, ⟨.weighted, ⟨23.7244, 145.6459⟩, 3.464102, 0.1263873, 0.219419, 0.818973, 0.049973⟩⟩]⟩

theorem ok1 : r1.verified ⟨4, 707, 460⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r2 : Row := ⟨⟨2619804, 2620417, 2599700, 3.464102⟩, (.disc ⟨512, 4, 2620416⟩ 34),
  [⟨75, 460, 0.54, 0.69365, 3.1612907, ⟨.weighted, ⟨23.7217, 145.5102⟩, 3.464102, 0.1263865, 0.219394, 0.818965, 0.049993⟩⟩]⟩

theorem ok2 : r2.verified ⟨4, 707, 460⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r3 : Row := ⟨⟨2620416, 2621440, 2664331, 3.491922⟩, (.refined Band0Part0.w0),
  [⟨75, 213, 0.54, 0.69365, 3.1616599, ⟨.weighted, ⟨23.717, 67.3697⟩, 3.491922, 0.11943, 0.219351, 0.818952, 0.071049⟩⟩,
   ⟨213, 455, 0.54, 0.70229, 3.1616599, ⟨.weighted, ⟨67.3565, 143.9118⟩, 3.491922, 0.1243471, 0.222083, 0.861743, 0.047586⟩⟩,
   ⟨455, 460, 0.54, 0.70479, 3.1616599, ⟨.weighted, ⟨143.8836, 145.4932⟩, 3.491922, 0.1257684, 0.222874, 0.874113, 0.046328⟩⟩]⟩

theorem ok3 : r3.verified ⟨4, 707, 460⟩ := by
  refine ⟨Band0Part0.verified0, ?_⟩
  decide +kernel

def r4 : Row := ⟨⟨2621440, 2629632, 2645000, 3.742912⟩, (.refined Band0Part0.w1),
  [⟨75, 168, 0.54, 0.69365, 3.1622776, ⟨.weighted, ⟨23.6801, 53.1263⟩, 3.742912, 0.0566706, 0.219009, 0.818849, 0.093143⟩⟩,
   ⟨168, 460, 0.54, 0.70104, 3.1622776, ⟨.weighted, ⟨53.0434, 145.4648⟩, 3.742912, 0.0608785, 0.221342, 0.855468, 0.057201⟩⟩]⟩

theorem ok4 : r4.verified ⟨4, 707, 460⟩ := by
  refine ⟨Band0Part0.verified1, ?_⟩
  decide +kernel

def r5 : Row := ⟨⟨2629632, 2633728, 2645000, 3.731251⟩, (.refined Band0Part0.w2),
  [⟨75, 115, 0.54, 0.69365, 3.1672148, ⟨.weighted, ⟨23.6616, 36.3096⟩, 3.731251, 0.0595799, 0.218839, 0.818797, 0.105332⟩⟩,
   ⟨115, 460, 0.54, 0.69829, 3.1672148, ⟨.weighted, ⟨36.2812, 145.2381⟩, 3.731251, 0.062226, 0.220302, 0.841824, 0.058142⟩⟩]⟩

theorem ok5 : r5.verified ⟨4, 707, 460⟩ := by
  refine ⟨Band0Part0.verified2, ?_⟩
  decide +kernel

def r6 : Row := ⟨⟨2633728, 2641920, 2646000, 3.724041⟩, (.refined Band0Part1.w3),
  [⟨75, 135, 0.54, 0.69365, 3.1696805, ⟨.weighted, ⟨23.6249, 42.5911⟩, 3.724041, 0.0613706, 0.218499, 0.818694, 0.099265⟩⟩,
   ⟨135, 460, 0.54, 0.69958, 3.1696805, ⟨.weighted, ⟨42.5249, 145.1251⟩, 3.724041, 0.0647569, 0.220367, 0.848163, 0.057203⟩⟩]⟩

theorem ok6 : r6.verified ⟨4, 707, 460⟩ := by
  refine ⟨Band0Part1.verified3, ?_⟩
  decide +kernel

def r7 : Row := ⟨⟨2641920, 2646016, 2647000, 3.711091⟩, (.refined Band0Part2.w4),
  [⟨75, 135, 0.54, 0.69365, 3.1746062, ⟨.weighted, ⟨23.6066, 42.525⟩, 3.711091, 0.0646022, 0.21833, 0.818643, 0.098379⟩⟩,
   ⟨135, 460, 0.54, 0.69958, 3.1746062, ⟨.weighted, ⟨42.492, 144.8999⟩, 3.711091, 0.0679911, 0.220196, 0.848135, 0.056733⟩⟩]⟩

theorem ok7 : r7.verified ⟨4, 707, 460⟩ := by
  refine ⟨Band0Part2.verified4, ?_⟩
  decide +kernel

end
end GlobalOptimality.Prices.Table0Part0
