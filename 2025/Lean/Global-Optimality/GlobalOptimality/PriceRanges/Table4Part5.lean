import GlobalOptimality.PriceGrid
import GlobalOptimality.PriceCases.Band4Part3
import GlobalOptimality.PriceCases.Band4Part4
import GlobalOptimality.PriceCases.Band4Part5
import GlobalOptimality.PriceCases.Band4Part6

namespace GlobalOptimality.Prices.Table4Part5
open Cells.PriceCases
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.style.longLine false

def r52 : Row := ⟨⟨8511624, 8517633, 2693889, 3.464102⟩, (.disc ⟨384, 6, 4791168⟩ 107),
  [⟨75, 95, 0.54, 1.09577, 5.6981811, ⟨.weighted, ⟨13.1574, 16.672⟩, 3.464102, 0.1202939, 0.192233, 0.765945, 0.106325⟩⟩,
   ⟨95, 190, 0.54, 1.10045, 5.6981811, ⟨.weighted, ⟨16.6661, 33.344⟩, 3.464102, 0.1231741, 0.193054, 0.791009, 0.085079⟩⟩]⟩

theorem ok52 : r52.verified ⟨6, 1118, 190⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r53 : Row := ⟨⟨8517633, 8518145, 2691988, 3.464102⟩, (.disc ⟨512, 6, 8518144⟩ 107),
  [⟨75, 95, 0.54, 1.09577, 5.7001922, ⟨.weighted, ⟨13.157, 16.6662⟩, 3.464102, 0.1202935, 0.192228, 0.765941, 0.106331⟩⟩,
   ⟨95, 190, 0.54, 1.10045, 5.7001922, ⟨.weighted, ⟨16.6656, 33.3323⟩, 3.464102, 0.1231738, 0.193049, 0.791006, 0.085087⟩⟩]⟩

theorem ok53 : r53.verified ⟨6, 1118, 190⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r54 : Row := ⟨⟨8518144, 8519680, 2700785, 3.486795⟩, (.refined Band4Part3.w15),
  [⟨75, 95, 0.54, 1.09577, 5.7003632, ⟨.weighted, ⟨13.1558, 16.6657⟩, 3.486795, 0.114619, 0.19221, 0.76593, 0.108779⟩⟩,
   ⟨95, 180, 0.54, 1.10045, 5.7003632, ⟨.weighted, ⟨16.6641, 31.577⟩, 3.486795, 0.1174995, 0.193031, 0.790998, 0.088253⟩⟩,
   ⟨180, 190, 0.54, 1.10873, 5.7003632, ⟨.weighted, ⟨31.574, 33.3313⟩, 3.486795, 0.1226003, 0.194484, 0.835387, 0.079517⟩⟩]⟩

theorem ok54 : r54.verified ⟨6, 1118, 190⟩ := by
  refine ⟨Band4Part3.verified15, ?_⟩
  decide +kernel

def r55 : Row := ⟨⟨8519680, 8544256, 2645070, 3.69919⟩, (.refined Band4Part4.w16),
  [⟨75, 115, 0.54, 1.09577, 5.7008771, ⟨.weighted, ⟨13.1369, 20.1724⟩, 3.69919, 0.0615006, 0.191934, 0.765759, 0.12578⟩⟩,
   ⟨115, 180, 0.54, 1.1035, 5.7008771, ⟨.weighted, ⟨20.1433, 31.5741⟩, 3.69919, 0.0662665, 0.193288, 0.807234, 0.101984⟩⟩,
   ⟨180, 190, 0.54, 1.10873, 5.7008771, ⟨.weighted, ⟨31.5286, 33.3283⟩, 3.69919, 0.0694933, 0.194204, 0.835316, 0.095052⟩⟩]⟩

theorem ok55 : r55.verified ⟨6, 1118, 190⟩ := by
  refine ⟨Band4Part4.verified16, ?_⟩
  decide +kernel

def r56 : Row := ⟨⟨8544256, 8568832, 2649723, 3.682073⟩, (.refined Band4Part5.w17),
  [⟨75, 115, 0.54, 1.09577, 5.7090936, ⟨.weighted, ⟨13.118, 20.1434⟩, 3.682073, 0.0657601, 0.191658, 0.765587, 0.124037⟩⟩,
   ⟨115, 180, 0.54, 1.1035, 5.7090936, ⟨.weighted, ⟨20.1143, 31.5287⟩, 3.682073, 0.0705328, 0.19301, 0.807122, 0.100621⟩⟩,
   ⟨180, 190, 0.54, 1.10873, 5.7090936, ⟨.weighted, ⟨31.4834, 33.2803⟩, 3.682073, 0.0737644, 0.193925, 0.835245, 0.09377⟩⟩]⟩

theorem ok56 : r56.verified ⟨6, 1118, 190⟩ := by
  refine ⟨Band4Part5.verified17, ?_⟩
  decide +kernel

def r57 : Row := ⟨⟨8568832, 8593408, 2654364, 3.665093⟩, (.refined Band4Part6.w18),
  [⟨75, 115, 0.54, 1.09577, 5.7172983, ⟨.weighted, ⟨13.0993, 20.1144⟩, 3.665093, 0.0699855, 0.191384, 0.765417, 0.122305⟩⟩,
   ⟨115, 180, 0.54, 1.1035, 5.7172983, ⟨.weighted, ⟨20.0856, 31.4835⟩, 3.665093, 0.0747651, 0.192734, 0.807011, 0.099267⟩⟩,
   ⟨180, 190, 0.54, 1.10873, 5.7172983, ⟨.weighted, ⟨31.4383, 33.2325⟩, 3.665093, 0.0780012, 0.193648, 0.835173, 0.092497⟩⟩]⟩

theorem ok57 : r57.verified ⟨6, 1118, 190⟩ := by
  refine ⟨Band4Part6.verified18, ?_⟩
  decide +kernel

end
end GlobalOptimality.Prices.Table4Part5
