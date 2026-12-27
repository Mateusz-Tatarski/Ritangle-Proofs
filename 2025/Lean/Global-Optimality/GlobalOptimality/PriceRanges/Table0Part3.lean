import GlobalOptimality.PriceGrid

namespace GlobalOptimality.Prices.Table0Part3

noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.style.longLine false

def r22 : Row := ⟨⟨34668544, 51380224, 2783268, 3.464102⟩, (.ratio 321384),
  [⟨75, 460, 0.54, 0.69365, 11.5, ⟨.weighted, ⟨8, 40.0001⟩, 3.464102, 0.1114745, 0.049546, 0.689193, 0.056293⟩⟩]⟩

theorem ok22 : r22.verified ⟨4, 707, 460⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

end
end GlobalOptimality.Prices.Table0Part3
