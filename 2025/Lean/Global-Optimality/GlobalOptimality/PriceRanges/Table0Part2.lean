import GlobalOptimality.PriceGrid
import GlobalOptimality.PriceCases.Band0Part4

namespace GlobalOptimality.Prices.Table0Part2
open Cells.PriceCases
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.style.longLine false

def r20 : Row := ⟨⟨3116864, 3145728, 2670126, 3.496338⟩, (.refined Band0Part4.w13),
  [⟨75, 213, 0.54, 0.69365, 3.4481723, ⟨.weighted, ⟨21.6506, 61.7719⟩, 3.496338, 0.1176016, 0.200239, 0.812648, 0.070072⟩⟩,
   ⟨213, 455, 0.54, 0.70229, 3.4481723, ⟨.weighted, ⟨61.4878, 131.954⟩, 3.496338, 0.122988, 0.202733, 0.859524, 0.0473⟩⟩,
   ⟨455, 460, 0.54, 0.70479, 3.4481723, ⟨.weighted, ⟨131.3471, 133.4041⟩, 3.496338, 0.124545, 0.203455, 0.873073, 0.045956⟩⟩]⟩

theorem ok20 : r20.verified ⟨4, 707, 460⟩ := by
  refine ⟨Band0Part4.verified13, ?_⟩
  decide +kernel

def r21 : Row := ⟨⟨3145728, 3276800, 2670246, 3.464102⟩, (.disc ⟨16, 4, 3199⟩ 41),
  [⟨75, 95, 0.54, 0.69365, 3.4641016, ⟨.weighted, ⟨21.2132, 27.4242⟩, 3.464102, 0.1254892, 0.196193, 0.811156, 0.087005⟩⟩,
   ⟨95, 460, 0.54, 0.69646, 3.4641016, ⟨.wide, ⟨26.87, 132.7906⟩, 3.464102, 0.1276477, 0.196988, 0.908515, 0.043287⟩⟩]⟩

theorem ok21 : r21.verified ⟨4, 707, 460⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

end
end GlobalOptimality.Prices.Table0Part2
