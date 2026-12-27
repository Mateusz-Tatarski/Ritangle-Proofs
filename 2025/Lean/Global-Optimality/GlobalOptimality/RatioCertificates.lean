import GlobalOptimality.PackingCount

/-! # The five middle-radius bounds for the ratio test

The same profile works for all five linear majorants. We check the geometric
counts once and verify the five affine upper bounds separately.
-/

namespace GlobalOptimality.MeshCount

private def block0 : List (ℕ × ℕ) := [
  (365209, 286), (368257, 290), (368640, 292), (378305, 293), (385345, 300), (392657, 306)
]

private def block6 : List (ℕ × ℕ) := [
  (399877, 311), (406656, 317), (413569, 322), (419840, 328), (427365, 333), (434176, 339)
]

private def block12 : List (ℕ × ℕ) := [
  (441641, 344), (451369, 350), (459776, 357), (468130, 364), (473236, 370), (477184, 374)
]

private def block18 : List (ℕ × ℕ) := [
  (482560, 377), (491508, 382), (500873, 389), (508405, 396), (518085, 402), (525013, 409)
]

private def block24 : List (ℕ × ℕ) := [
  (532097, 415), (532480, 420), (542720, 421), (550721, 429), (559793, 435), (569458, 442)
]

private def block30 : List (ℕ × ℕ) := [
  (581197, 450), (591872, 459), (600064, 467), (605849, 473), (609409, 478), (616997, 481)
]

private def block36 : List (ℕ × ℕ) := [
  (626688, 487), (638905, 494), (649492, 504), (659025, 512), (665600, 520), (672800, 525)
]

private def block42 : List (ℕ × ℕ) := [
  (679760, 530), (689284, 536), (696320, 543), (707722, 549), (717824, 557), (728050, 565)
]

private def block48 : List (ℕ × ℕ) := [
  (740225, 573), (751538, 583), (757760, 592), (767626, 596), (772096, 604), (783290, 608)
]

private def block54 : List (ℕ × ℕ) := [
  (796153, 616), (809981, 626), (823300, 637), (833506, 647), (839680, 655), (846873, 660)
]

private def block60 : List (ℕ × ℕ) := [
  (857713, 666), (870400, 674), (884930, 684), (895556, 695), (908389, 704), (919552, 714)
]

private def block66 : List (ℕ × ℕ) := [
  (933178, 722), (947330, 733), (956545, 744), (972360, 751), (988160, 763), (1002010, 776)
]

private def block72 : List (ℕ × ℕ) := [
  (1009664, 786), (1022965, 792), (1034240, 803), (1042432, 811), (1057040, 818), (1073060, 829)
]

private def block78 : List (ℕ × ℕ) := [
  (1085440, 841), (1100788, 851), (1116160, 863), (1133273, 875), (1148146, 888), (1164101, 900)
]

private def block84 : List (ℕ × ℕ) := [
  (1181077, 912), (1196296, 925), (1209105, 937), (1220608, 947), (1237050, 956), (1252225, 969)
]

private def block90 : List (ℕ × ℕ) := [
  (1269505, 980), (1284484, 994), (1296532, 1006), (1309060, 1015), (1326208, 1025), (1343233, 1038)
]

private def block96 : List (ℕ × ℕ) := [
  (1356800, 1051), (1372969, 1062), (1388549, 1074), (1403936, 1086), (1421017, 1098), (1432196, 1111)
]

private def block102 : List (ℕ × ℕ) := [
  (1450697, 1120), (1469665, 1135), (1489540, 1149), (1510569, 1165), (1526402, 1181), (1542676, 1193)
]

private def block108 : List (ℕ × ℕ) := [
  (1561600, 1206), (1582785, 1221), (1602913, 1237), (1623925, 1253), (1639873, 1269)
]

private def commonRows : List (ℕ × ℕ) :=
  block0 ++ block6 ++ block12 ++ block18 ++ block24 ++ block30 ++ 
  block36 ++ block42 ++ block48 ++ block54 ++ block60 ++ block66 ++ 
  block72 ++ block78 ++ block84 ++ block90 ++ block96 ++ block102 ++ 
  block108

private def slopeCheck (k rate : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | low, [] => decide (1638400 ≤ low)
  | low, (next, cap) :: rows =>
    decide (100000 * 64^2 * cap ≤ 100000 * 64^2 * k + rate * low) &&
    slopeCheck k rate next rows

private theorem combine {k rate low : ℕ} {rows : List (ℕ × ℕ)}
    (hp : profileCheck 64 20 rows = true) (hs : slopeCheck k rate low rows = true) :
    packingCheck 64 20 k rate 1638400 low rows = true := by
  induction rows generalizing low with
  | nil => exact hs
  | cons p ps ih =>
    obtain ⟨q,n⟩ := p
    simp only [profileCheck, List.all_cons, slopeCheck, packingCheck, Bool.and_eq_true] at *
    exact ⟨⟨hs.1,hp.1⟩,ih hp.2 hs.2⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

private theorem append_ok {xs ys : List (ℕ × ℕ)}
    (hx : profileCheck 64 20 xs = true) (hy : profileCheck 64 20 ys = true) :
    profileCheck 64 20 (xs ++ ys) = true := by
  simp only [profileCheck, List.all_append, Bool.and_eq_true] at *
  exact ⟨hx, hy⟩

private theorem block0_ok : profileCheck 64 20 block0 = true := by decide +kernel

private theorem block6_ok : profileCheck 64 20 block6 = true := by decide +kernel

private theorem block12_ok : profileCheck 64 20 block12 = true := by decide +kernel

private theorem block18_ok : profileCheck 64 20 block18 = true := by decide +kernel

private theorem block24_ok : profileCheck 64 20 block24 = true := by decide +kernel

private theorem block30_ok : profileCheck 64 20 block30 = true := by decide +kernel

private theorem block36_ok : profileCheck 64 20 block36 = true := by decide +kernel

private theorem block42_ok : profileCheck 64 20 block42 = true := by decide +kernel

private theorem block48_ok : profileCheck 64 20 block48 = true := by decide +kernel

private theorem block54_ok : profileCheck 64 20 block54 = true := by decide +kernel

private theorem block60_ok : profileCheck 64 20 block60 = true := by decide +kernel

private theorem block66_ok : profileCheck 64 20 block66 = true := by decide +kernel

private theorem block72_ok : profileCheck 64 20 block72 = true := by decide +kernel

private theorem block78_ok : profileCheck 64 20 block78 = true := by decide +kernel

private theorem block84_ok : profileCheck 64 20 block84 = true := by decide +kernel

private theorem block90_ok : profileCheck 64 20 block90 = true := by decide +kernel

private theorem block96_ok : profileCheck 64 20 block96 = true := by decide +kernel

private theorem block102_ok : profileCheck 64 20 block102 = true := by decide +kernel

private theorem block108_ok : profileCheck 64 20 block108 = true := by decide +kernel

private theorem counts : profileCheck 64 20 commonRows = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (block0_ok) block6_ok) block12_ok) block18_ok) block24_ok) block30_ok) block36_ok) block42_ok) block48_ok) block54_ok) block60_ok) block66_ok) block72_ok) block78_ok) block84_ok) block90_ok) block96_ok) block102_ok) block108_ok

theorem ratioMesh : ∀ k rate : ℕ, (k,rate) ∈ [(4,321384),(5,320128),(6,319499),(7,318871),(9,317929)] →
    ∃ rows, packingCheck 64 20 k rate 1638400 360000 rows = true := by
  intro k rate hk
  refine ⟨commonRows, combine counts ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
  rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

end GlobalOptimality.MeshCount
