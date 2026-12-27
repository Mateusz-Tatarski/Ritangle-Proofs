import GlobalOptimality.PriceGrid

namespace GlobalOptimality.Prices.Table6Part4

noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.style.longLine false

def r61 : Row := ⟨⟨22282240, 23040000, 2801848, 3.464102⟩, (.disc ⟨16, 10, 22499⟩ 284),
  [⟨75, 95, 0.54, 1.37815, 9.2195444, ⟨.weighted, ⟨8, 10.3042⟩, 3.464102, 0.1114745, 0.147002, 0.689193, 0.112462⟩⟩]⟩

theorem ok61 : r61.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r62 : Row := ⟨⟨23040000, 37748736, 2753347, 3.464102⟩, (.ratio 317929),
  [⟨75, 95, 0.54, 1.37815, 9.375, ⟨.weighted, ⟨8, 10.1334⟩, 3.464102, 0.1114745, 0.114845, 0.689193, 0.09527⟩⟩]⟩

theorem ok62 : r62.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

end
end GlobalOptimality.Prices.Table6Part4
