import GlobalOptimality.PriceGrid

namespace GlobalOptimality.Prices.Table5Part6

noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.style.longLine false

def r73 : Row := ⟨⟨22282240, 23040000, 2822225, 3.464102⟩, (.disc ⟨16, 10, 22499⟩ 284),
  [⟨75, 95, 0.54, 1.22444, 9.2195444, ⟨.weighted, ⟨8, 10.3042⟩, 3.464102, 0.1114745, 0.130606, 0.689193, 0.103827⟩⟩,
   ⟨95, 135, 0.54, 1.22982, 9.2195444, ⟨.weighted, ⟨10.1333, 14.6429⟩, 3.464102, 0.1162112, 0.13118, 0.730415, 0.091183⟩⟩]⟩

theorem ok73 : r73.verified ⟨7, 1250, 135⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r74 : Row := ⟨⟨23040000, 75759616, 2761505, 3.464102⟩, (.ratio 318871),
  [⟨75, 135, 0.54, 1.22444, 9.375, ⟨.weighted, ⟨8, 14.4001⟩, 3.464102, 0.1114745, 0.072025, 0.689193, 0.073348⟩⟩]⟩

theorem ok74 : r74.verified ⟨7, 1250, 135⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

end
end GlobalOptimality.Prices.Table5Part6
