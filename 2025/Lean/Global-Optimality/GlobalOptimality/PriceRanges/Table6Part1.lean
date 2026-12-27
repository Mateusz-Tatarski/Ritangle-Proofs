import GlobalOptimality.PriceGrid
import GlobalOptimality.PriceCases.Band6Part0

namespace GlobalOptimality.Prices.Table6Part1
open Cells.PriceCases
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.style.longLine false

def r17 : Row := ⟨⟨6400313, 6701888, 2624830, 3.464102⟩, (.disc ⟨64, 6, 104716⟩ 83),
  [⟨75, 95, 0.54, 1.37815, 4.9411796, ⟨.weighted, ⟨14.8331, 19.2262⟩, 3.464102, 0.1218394, 0.272563, 0.779394, 0.129999⟩⟩]⟩

theorem ok17 : r17.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r18 : Row := ⟨⟨6701888, 6809231, 2608340, 3.464102⟩, (.disc ⟨80, 6, 166240⟩ 86),
  [⟨75, 95, 0.54, 1.37815, 5.0562509, ⟨.weighted, ⟨14.7157, 18.7887⟩, 3.464102, 0.1217426, 0.270406, 0.778552, 0.129999⟩⟩]⟩

theorem ok18 : r18.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r19 : Row := ⟨⟨6809231, 6815744, 2633903, 3.464102⟩, (.disc ⟨16, 6, 6655⟩ 88),
  [⟨75, 95, 0.54, 1.37815, 5.0965826, ⟨.weighted, ⟨14.7087, 18.64⟩, 3.464102, 0.1217368, 0.270277, 0.778501, 0.129999⟩⟩]⟩

theorem ok19 : r19.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r20 : Row := ⟨⟨6815744, 6877184, 2614789, 3.530216⟩, (.refined Band6Part0.w1),
  [⟨75, 95, 0.54, 1.37815, 5.0990195, ⟨.weighted, ⟨14.6428, 18.6311⟩, 3.530216, 0.1051532, 0.269067, 0.778022, 0.129999⟩⟩]⟩

theorem ok20 : r20.verified ⟨9, 1408, 95⟩ := by
  refine ⟨Band6Part0.verified1, ?_⟩
  decide +kernel

def r21 : Row := ⟨⟨6877184, 7111111, 2640888, 3.464102⟩, (.disc ⟨24, 6, 15624⟩ 89),
  [⟨75, 95, 0.54, 1.37815, 5.1219503, ⟨.weighted, ⟨14.4, 18.5477⟩, 3.464102, 0.1214745, 0.264604, 0.776218, 0.129999⟩⟩]⟩

theorem ok21 : r21.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r22 : Row := ⟨⟨7111111, 7265536, 2617864, 3.464102⟩, (.disc ⟨64, 6, 113523⟩ 91),
  [⟨75, 95, 0.54, 1.37815, 5.2083332, ⟨.weighted, ⟨14.2461, 18.2401⟩, 3.464102, 0.1213394, 0.261777, 0.775043, 0.129999⟩⟩]⟩

theorem ok22 : r22.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r23 : Row := ⟨⟨7265536, 7508239, 2624716, 3.464102⟩, (.disc ⟨112, 6, 359280⟩ 93),
  [⟨75, 95, 0.54, 1.37815, 5.2645816, ⟨.weighted, ⟨14.014, 18.0452⟩, 3.464102, 0.1211302, 0.257511, 0.773222, 0.129999⟩⟩]⟩

theorem ok23 : r23.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r24 : Row := ⟨⟨7508239, 7602176, 2630582, 3.464102⟩, (.disc ⟨16, 6, 7423⟩ 96),
  [⟨75, 95, 0.54, 1.37815, 5.3517902, ⟨.weighted, ⟨13.9271, 17.7511⟩, 3.464102, 0.12105, 0.255916, 0.772525, 0.129999⟩⟩]⟩

theorem ok24 : r24.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r25 : Row := ⟨⟨7602176, 7932160, 2627940, 3.464102⟩, (.disc ⟨64, 6, 123939⟩ 97),
  [⟨75, 95, 0.54, 1.37815, 5.3851648, ⟨.weighted, ⟨13.6343, 17.6411⟩, 3.464102, 0.1207725, 0.250536, 0.770109, 0.129418⟩⟩]⟩

theorem ok25 : r25.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r26 : Row := ⟨⟨7932160, 8192000, 2661719, 3.464102⟩, (.disc ⟨16, 6, 7999⟩ 102),
  [⟨75, 95, 0.54, 1.37815, 5.5007989, ⟨.weighted, ⟨13.4164, 17.2703⟩, 3.464102, 0.120558, 0.24653, 0.768243, 0.128747⟩⟩]⟩

theorem ok26 : r26.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r27 : Row := ⟨⟨8192000, 8512516, 2660431, 3.464102⟩, (.disc ⟨256, 6, 2128128⟩ 105),
  [⟨75, 95, 0.54, 1.37815, 5.5901699, ⟨.weighted, ⟨13.1614, 16.9942⟩, 3.464102, 0.1202981, 0.241845, 0.765981, 0.127717⟩⟩]⟩

theorem ok27 : r27.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r28 : Row := ⟨⟨8512516, 8519680, 2666937, 3.464102⟩, (.disc ⟨16, 6, 8319⟩ 109),
  [⟨75, 95, 0.54, 1.37815, 5.6984797, ⟨.weighted, ⟨13.1558, 16.6712⟩, 3.464102, 0.1202923, 0.241743, 0.76593, 0.128211⟩⟩]⟩

theorem ok28 : r28.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r29 : Row := ⟨⟨8519680, 8650752, 2587295, 3.674762⟩, (.refined Band6Part0.w2),
  [⟨75, 95, 0.54, 1.37815, 5.7008771, ⟨.weighted, ⟨13.0558, 16.6642⟩, 3.674762, 0.0675225, 0.239905, 0.765018, 0.129999⟩⟩]⟩

theorem ok29 : r29.verified ⟨9, 1408, 95⟩ := by
  refine ⟨Band6Part0.verified2, ?_⟩
  decide +kernel

def r30 : Row := ⟨⟨8650752, 8740864, 2641262, 3.545138⟩, (.refined Band6Part0.w3),
  [⟨75, 95, 0.54, 1.37815, 5.7445626, ⟨.weighted, ⟨12.9883, 16.5374⟩, 3.545138, 0.0998568, 0.238665, 0.764395, 0.129999⟩⟩]⟩

theorem ok30 : r30.verified ⟨9, 1408, 95⟩ := by
  refine ⟨Band6Part0.verified3, ?_⟩
  decide +kernel

def r31 : Row := ⟨⟨8740864, 9023296, 2675183, 3.464102⟩, (.disc ⟨192, 6, 1268900⟩ 112),
  [⟨75, 95, 0.54, 1.37815, 5.7744047, ⟨.weighted, ⟨12.7834, 16.452⟩, 3.464102, 0.1198937, 0.2349, 0.762462, 0.12643⟩⟩]⟩

theorem ok31 : r31.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r32 : Row := ⟨⟨9023296, 9256960, 2666929, 3.464102⟩, (.disc ⟨40, 6, 56499⟩ 115),
  [⟨75, 95, 0.54, 1.37815, 5.8669534, ⟨.weighted, ⟨12.621, 16.1924⟩, 3.464102, 0.1197125, 0.231916, 0.760885, 0.125929⟩⟩]⟩

theorem ok32 : r32.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r33 : Row := ⟨⟨9256960, 9568256, 2673184, 3.464102⟩, (.disc ⟨16, 7, 9343⟩ 118),
  [⟨75, 95, 0.54, 1.37815, 5.9424321, ⟨.weighted, ⟨12.414, 15.9868⟩, 3.464102, 0.1194747, 0.228113, 0.758815, 0.125099⟩⟩]⟩

theorem ok33 : r33.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

end
end GlobalOptimality.Prices.Table6Part1
