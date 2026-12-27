import GlobalOptimality.PriceGrid

namespace GlobalOptimality.Prices.Table2Part11

noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.style.longLine false

def r112 : Row := ⟨⟨22282240, 23040000, 2842602, 3.464102⟩, (.disc ⟨16, 10, 22499⟩ 284),
  [⟨75, 95, 0.54, 0.98055, 9.2195444, ⟨.weighted, ⟨8, 10.3042⟩, 3.464102, 0.1114745, 0.104592, 0.689193, 0.089844⟩⟩,
   ⟨95, 200, 0.54, 0.98464, 9.2195444, ⟨.weighted, ⟨10.1333, 21.6931⟩, 3.464102, 0.1162112, 0.105028, 0.730415, 0.076054⟩⟩,
   ⟨200, 225, 0.372, 0.9927, 9.2195444, ⟨.weighted, ⟨21.3333, 24.4047⟩, 3.464102, 0.1255369, 0.105888, 0.811572, 0.062432⟩⟩,
   ⟨225, 235, 0.372, 0.99351, 9.2195444, ⟨.wide, ⟨24, 25.4894⟩, 3.464102, 0.1268911, 0.105974, 0.899966, 0.054492⟩⟩]⟩

theorem ok112 : r112.verified ⟨5, 1000, 235⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r113 : Row := ⟨⟨23040000, 235929600, 2772391, 3.464102⟩, (.ratio 320128),
  [⟨75, 235, 0.54, 0.98055, 9.375, ⟨.weighted, ⟨8, 25.0667⟩, 3.464102, 0.1114745, 0.032685, 0.689193, 0.054745⟩⟩]⟩

theorem ok113 : r113.verified ⟨5, 1000, 235⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

end
end GlobalOptimality.Prices.Table2Part11
