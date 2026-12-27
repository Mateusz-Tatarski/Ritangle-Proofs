import GlobalOptimality.PriceGrid
import GlobalOptimality.PriceCases.Band6Part0

namespace GlobalOptimality.Prices.Table6Part2
open Cells.PriceCases
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.style.longLine false

def r34 : Row := ⟨⟨9568256, 9960212, 2681121, 3.464102⟩, (.disc ⟨256, 7, 2490052⟩ 122),
  [⟨75, 95, 0.54, 1.37815, 6.0415229, ⟨.weighted, ⟨12.1673, 15.7246⟩, 3.464102, 0.1191807, 0.223579, 0.756257, 0.12415⟩⟩]⟩

theorem ok34 : r34.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r35 : Row := ⟨⟨9960212, 10289152, 2689578, 3.464102⟩, (.disc ⟨32, 7, 40191⟩ 127),
  [⟨75, 95, 0.54, 1.37815, 6.1640241, ⟨.weighted, ⟨11.9713, 15.4121⟩, 3.464102, 0.1189385, 0.219976, 0.754149, 0.123568⟩⟩]⟩

theorem ok35 : r35.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r36 : Row := ⟨⟨10289152, 10633792, 2691851, 3.464102⟩, (.disc ⟨192, 7, 1495376⟩ 131),
  [⟨75, 95, 0.54, 1.37815, 6.264982, ⟨.weighted, ⟨11.7757, 15.1637⟩, 3.464102, 0.1186887, 0.216382, 0.751976, 0.122898⟩⟩]⟩

theorem ok36 : r36.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r37 : Row := ⟨⟨10633792, 10747904, 2690005, 3.464102⟩, (.disc ⟨16, 7, 10495⟩ 135),
  [⟨75, 95, 0.54, 1.37815, 6.369042, ⟨.weighted, ⟨11.713, 14.916⟩, 3.464102, 0.1186069, 0.21523, 0.751263, 0.12294⟩⟩]⟩

theorem ok37 : r37.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r38 : Row := ⟨⟨10747904, 11141120, 2703690, 3.464102⟩, (.disc ⟨24, 7, 24479⟩ 137),
  [⟨75, 95, 0.54, 1.37815, 6.4031242, ⟨.weighted, ⟨11.5044, 14.8366⟩, 3.464102, 0.1183283, 0.211398, 0.748839, 0.121959⟩⟩]⟩

theorem ok38 : r38.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r39 : Row := ⟨⟨11141120, 11443172, 2710151, 3.464102⟩, (.disc ⟨256, 7, 2860792⟩ 142),
  [⟨75, 95, 0.54, 1.37815, 6.5192024, ⟨.weighted, ⟨11.3516, 14.5724⟩, 3.464102, 0.1181177, 0.208589, 0.747006, 0.121556⟩⟩]⟩

theorem ok39 : r39.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r40 : Row := ⟨⟨11443172, 11658407, 2698132, 3.464102⟩, (.disc ⟨112, 7, 557872⟩ 145),
  [⟨75, 95, 0.54, 1.37815, 6.6069839, ⟨.weighted, ⟨11.2463, 14.3788⟩, 3.464102, 0.1179692, 0.206655, 0.745714, 0.121298⟩⟩]⟩

theorem ok40 : r40.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r41 : Row := ⟨⟨11658407, 12118983, 2706738, 3.464102⟩, (.disc ⟨96, 7, 426057⟩ 148),
  [⟨75, 95, 0.54, 1.37815, 6.6688299, ⟨.weighted, ⟨11.0305, 14.2454⟩, 3.464102, 0.1176561, 0.20269, 0.742989, 0.120395⟩⟩]⟩

theorem ok41 : r41.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r42 : Row := ⟨⟨12118983, 12570726, 2716267, 3.464102⟩, (.disc ⟨160, 7, 1227609⟩ 154),
  [⟨75, 95, 0.54, 1.37815, 6.7992831, ⟨.weighted, ⟨10.8305, 13.9721⟩, 3.464102, 0.1173547, 0.199015, 0.740366, 0.119786⟩⟩]⟩

theorem ok42 : r42.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r43 : Row := ⟨⟨12570726, 13104742, 2727014, 3.464102⟩, (.disc ⟨40, 8, 79984⟩ 160),
  [⟨75, 95, 0.54, 1.37815, 6.9248475, ⟨.weighted, ⟨10.6075, 13.7188⟩, 3.464102, 0.1170053, 0.194918, 0.737326, 0.11905⟩⟩]⟩

theorem ok43 : r43.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r44 : Row := ⟨⟨13104742, 13503425, 2719831, 3.464102⟩, (.disc ⟨56, 8, 161539⟩ 166),
  [⟨75, 95, 0.54, 1.37815, 7.0704047, ⟨.weighted, ⟨10.4498, 13.4363⟩, 3.464102, 0.1167492, 0.192019, 0.735097, 0.118678⟩⟩]⟩

theorem ok44 : r44.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r45 : Row := ⟨⟨13503425, 13781702, 2723590, 3.464102⟩, (.disc ⟨112, 8, 659475⟩ 171),
  [⟨75, 95, 0.54, 1.37815, 7.1771497, ⟨.weighted, ⟨10.3437, 13.2365⟩, 3.464102, 0.1165726, 0.19007, 0.733559, 0.118444⟩⟩]⟩

theorem ok45 : r45.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r46 : Row := ⟨⟨13781702, 13893632, 2734488, 3.464102⟩, (.disc ⟨16, 8, 13567⟩ 175),
  [⟨75, 95, 0.54, 1.37815, 7.2507255, ⟨.weighted, ⟨10.302, 13.1022⟩, 3.464102, 0.1165021, 0.189303, 0.732947, 0.118424⟩⟩]⟩

theorem ok46 : r46.verified ⟨9, 1408, 95⟩ := by
  refine ⟨trivial, ?_⟩
  decide +kernel

def r47 : Row := ⟨⟨13893632, 13910016, 2739590, 3.471116⟩, (.refined Band6Part0.w4),
  [⟨75, 95, 0.54, 1.37815, 7.2801098, ⟨.weighted, ⟨10.2959, 13.0493⟩, 3.471116, 0.1147383, 0.189191, 0.732856, 0.119342⟩⟩]⟩

theorem ok47 : r47.verified ⟨9, 1408, 95⟩ := by
  refine ⟨Band6Part0.verified4, ?_⟩
  decide +kernel

end
end GlobalOptimality.Prices.Table6Part2
