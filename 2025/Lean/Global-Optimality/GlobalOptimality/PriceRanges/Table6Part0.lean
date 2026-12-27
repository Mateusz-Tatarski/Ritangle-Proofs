import GlobalOptimality.PriceGrid
import GlobalOptimality.PriceCases.Band6Part0

namespace GlobalOptimality.Prices.Table6Part0
open Cells.PriceCases
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.style.longLine false

def r0 : Row := ⟨⟨2490368, 2621440, 2461336, 3.464102⟩, (.disc ⟨16, 4, 2559⟩ 36),
  [⟨75, 95, 0.54, 1.37815, 3.082207, ⟨.weighted, ⟨23.717, 30.8221⟩, 3.464102, 0.126385, 0.435809, 0.818952, 0.129999⟩⟩]⟩

theorem ok0 : r0.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r1 : Row := ⟨⟨2621440, 2949120, 2424872, 3.464102⟩, (.disc ⟨48, 4, 25919⟩ 37),
  [⟨75, 95, 0.54, 1.37815, 3.1622776, ⟨.weighted, ⟨22.3606, 30.0417⟩, 3.464102, 0.1259246, 0.410884, 0.814945, 0.129999⟩⟩]⟩

theorem ok1 : r1.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r2 : Row := ⟨⟨2949120, 3276800, 2463362, 3.464102⟩, (.disc ⟨16, 4, 3199⟩ 41),
  [⟨75, 95, 0.54, 1.37815, 3.3541019, ⟨.weighted, ⟨21.2132, 28.3236⟩, 3.464102, 0.1254892, 0.389799, 0.811156, 0.129999⟩⟩]⟩

theorem ok2 : r2.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r3 : Row := ⟨⟨3276800, 3539320, 2494154, 3.464102⟩, (.disc ⟨112, 4, 169361⟩ 45),
  [⟨75, 95, 0.54, 1.37815, 3.5355339, ⟨.weighted, ⟨20.4113, 26.8701⟩, 3.464102, 0.1251558, 0.375064, 0.808255, 0.129999⟩⟩]⟩

theorem ok3 : r3.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r4 : Row := ⟨⟨3539320, 3793070, 2501586, 3.464102⟩, (.disc ⟨160, 4, 370416⟩ 48),
  [⟨75, 95, 0.54, 1.37815, 3.6744297, ⟨.weighted, ⟨19.7167, 25.8544⟩, 3.464102, 0.1248451, 0.362302, 0.805552, 0.129999⟩⟩]⟩

theorem ok4 : r4.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r5 : Row := ⟨⟨3793070, 3801088, 2513791, 3.464102⟩, (.disc ⟨16, 4, 3711⟩ 51),
  [⟨75, 95, 0.54, 1.37815, 3.8038682, ⟨.weighted, ⟨19.6959, 24.9746⟩, 3.464102, 0.1248355, 0.361919, 0.805468, 0.129999⟩⟩]⟩

theorem ok5 : r5.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r6 : Row := ⟨⟨3801088, 3825664, 2545107, 3.495552⟩, (.refined Band6Part0.w0),
  [⟨75, 95, 0.54, 1.37815, 3.8078865, ⟨.weighted, ⟨19.6325, 24.9483⟩, 3.495552, 0.1169435, 0.360755, 0.805211, 0.129999⟩⟩]⟩

theorem ok6 : r6.verified ⟨9, 1408, 95⟩ := by
  refine ⟨Band6Part0.verified0, ?_⟩
  decide +kernel

def r7 : Row := ⟨⟨3825664, 4253084, 2551716, 3.464102⟩, (.disc ⟨192, 5, 598089⟩ 52),
  [⟨75, 95, 0.54, 1.37815, 3.8201766, ⟨.weighted, ⟨18.6199, 24.868⟩, 3.464102, 0.1243074, 0.342148, 0.800872, 0.129999⟩⟩]⟩

theorem ok7 : r7.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r8 : Row := ⟨⟨4253084, 4524032, 2562170, 3.464102⟩, (.disc ⟨16, 5, 4417⟩ 57),
  [⟨75, 95, 0.54, 1.37815, 4.0279309, ⟨.weighted, ⟨18.0537, 23.5854⟩, 3.464102, 0.1240042, 0.331744, 0.798233, 0.129999⟩⟩]⟩

theorem ok8 : r8.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r9 : Row := ⟨⟨4524032, 4718592, 2559265, 3.464102⟩, (.disc ⟨16, 5, 4607⟩ 60),
  [⟨75, 95, 0.54, 1.37815, 4.1542523, ⟨.weighted, ⟨17.6776, 22.8682⟩, 3.464102, 0.1237921, 0.324833, 0.796387, 0.129999⟩⟩]⟩

theorem ok9 : r9.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r10 : Row := ⟨⟨4718592, 4914053, 2549965, 3.464102⟩, (.disc ⟨160, 5, 479887⟩ 62),
  [⟨75, 95, 0.54, 1.37815, 4.2426406, ⟨.weighted, ⟨17.3225, 22.3918⟩, 3.464102, 0.1235833, 0.318307, 0.794571, 0.129999⟩⟩]⟩

theorem ok10 : r10.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r11 : Row := ⟨⟨4914053, 5236336, 2587134, 3.464102⟩, (.disc ⟨160, 5, 511360⟩ 65),
  [⟨75, 95, 0.54, 1.37815, 4.3296217, ⟨.weighted, ⟨16.7809, 21.9419⟩, 3.464102, 0.123248, 0.308356, 0.791652, 0.129999⟩⟩]⟩

theorem ok11 : r11.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r12 : Row := ⟨⟨5236336, 5242880, 2557969, 3.464102⟩, (.disc ⟨16, 5, 5119⟩ 68),
  [⟨75, 95, 0.54, 1.37815, 4.469344, ⟨.weighted, ⟨16.7705, 21.256⟩, 3.464102, 0.1232413, 0.308163, 0.791594, 0.129999⟩⟩]⟩

theorem ok12 : r12.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r13 : Row := ⟨⟨5242880, 5570560, 2598077, 3.464102⟩, (.disc ⟨24, 5, 12239⟩ 69),
  [⟨75, 95, 0.54, 1.37815, 4.4721359, ⟨.weighted, ⟨16.2697, 21.2427⟩, 3.464102, 0.1229109, 0.298962, 0.788719, 0.129999⟩⟩]⟩

theorem ok13 : r13.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r14 : Row := ⟨⟨5570560, 5832704, 2608266, 3.464102⟩, (.disc ⟨16, 5, 5695⟩ 73),
  [⟨75, 95, 0.54, 1.37815, 4.6097722, ⟨.weighted, ⟨15.8999, 20.6084⟩, 3.464102, 0.1226536, 0.292167, 0.78648, 0.129999⟩⟩]⟩

theorem ok14 : r14.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r15 : Row := ⟨⟨5832704, 6139008, 2607808, 3.464102⟩, (.disc ⟨128, 5, 383687⟩ 76),
  [⟨75, 95, 0.54, 1.37815, 4.7169905, ⟨.weighted, ⟨15.4982, 20.14⟩, 3.464102, 0.1223602, 0.284785, 0.783926, 0.129999⟩⟩]⟩

theorem ok15 : r15.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r16 : Row := ⟨⟨6139008, 6400313, 2588633, 3.464102⟩, (.disc ⟨112, 5, 306264⟩ 79),
  [⟨75, 95, 0.54, 1.37815, 4.839262, ⟨.weighted, ⟨15.1785, 19.6311⟩, 3.464102, 0.1221156, 0.278911, 0.781798, 0.129999⟩⟩]⟩

theorem ok16 : r16.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

end
end GlobalOptimality.Prices.Table6Part0
