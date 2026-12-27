import GlobalOptimality.InitialCaps

/-! # Verified small and middle radius caps through r = 14 -/

namespace GlobalOptimality.Initial

set_option maxRecDepth 32000
set_option maxHeartbeats 32000000

private def smalls_0 : List Small := [
  ⟨0,1000,4,4⟩]

private theorem smalls_0_ok : smalls_0.all Small.test = true := by decide +kernel

private def smalls_1 : List Small := [
  ⟨1000,1118,5,8⟩]

private theorem smalls_1_ok : smalls_1.all Small.test = true := by decide +kernel

private def smalls_2 : List Small := [
  ⟨1118,1250,6,4⟩]

private theorem smalls_2_ok : smalls_2.all Small.test = true := by decide +kernel

private def smalls_3 : List Small := [
  ⟨1250,1408,7,128⟩]

private theorem smalls_3_ok : smalls_3.all Small.test = true := by decide +kernel

private def smalls_4 : List Small := [
  ⟨1408,1578,9,128⟩]

private theorem smalls_4_ok : smalls_4.all Small.test = true := by decide +kernel

private def smalls_5 : List Small := [
  ⟨1578,1834,12,64⟩]

private theorem smalls_5_ok : smalls_5.all Small.test = true := by decide +kernel

private def smalls_6 : List Small := [
  ⟨1834,2057,14,128⟩]

private theorem smalls_6_ok : smalls_6.all Small.test = true := by decide +kernel

private def smalls_7 : List Small := [
  ⟨2057,2164,16,128⟩]

private theorem smalls_7_ok : smalls_7.all Small.test = true := by decide +kernel

private def smalls_8 : List Small := [
  ⟨2164,2500,21,32⟩]

private theorem smalls_8_ok : smalls_8.all Small.test = true := by decide +kernel

private def smalls_9 : List Small := [
  ⟨2500,2688,24,128⟩]

private theorem smalls_9_ok : smalls_9.all Small.test = true := by decide +kernel

private def smalls_10 : List Small := [
  ⟨2688,2910,28,128⟩]

private theorem smalls_10_ok : smalls_10.all Small.test = true := by decide +kernel

private def smalls_11 : List Small := [
  ⟨2910,3097,32,128⟩]

private theorem smalls_11_ok : smalls_11.all Small.test = true := by decide +kernel

private def smalls_12 : List Small := [
  ⟨3097,3354,37,128⟩]

private theorem smalls_12_ok : smalls_12.all Small.test = true := by decide +kernel

private def smalls_13 : List Small := [
  ⟨3354,3535,41,16⟩]

private theorem smalls_13_ok : smalls_13.all Small.test = true := by decide +kernel

private def smalls_14 : List Small := [
  ⟨3535,3605,44,8⟩]

private theorem smalls_14_ok : smalls_14.all Small.test = true := by decide +kernel

private def smalls_15 : List Small := [
  ⟨3605,3800,48,128⟩]

private theorem smalls_15_ok : smalls_15.all Small.test = true := by decide +kernel

def smalls : List Small :=
  smalls_0 ++ smalls_1 ++ smalls_2 ++ smalls_3 ++ smalls_4 ++
  smalls_5 ++ smalls_6 ++ smalls_7 ++ smalls_8 ++ smalls_9 ++
  smalls_10 ++ smalls_11 ++ smalls_12 ++ smalls_13 ++ smalls_14 ++
  smalls_15

theorem smalls_valid (a : Small) (h : a ∈ smalls) : a.valid := by
  have hh : smalls.all Small.test = true := by
    simp only [smalls,List.all_append,
      smalls_0_ok, smalls_1_ok, smalls_2_ok, smalls_3_ok,
      smalls_4_ok, smalls_5_ok, smalls_6_ok, smalls_7_ok,
      smalls_8_ok, smalls_9_ok, smalls_10_ok, smalls_11_ok,
      smalls_12_ok, smalls_13_ok, smalls_14_ok, smalls_15_ok,Bool.and_self]
  exact Small.sound (List.all_eq_true.mp hh a h)

private def fences_0 : List Fence := [
  ⟨139264,28,0⟩, ⟨153920,32,16⟩, ⟨160000,33,8⟩, ⟨161856,34,16⟩,
  ⟨163840,35,4⟩, ⟨182592,37,16⟩, ⟨183424,38,16⟩, ⟨189440,39,8⟩,
  ⟨194112,40,16⟩, ⟨204800,41,16⟩, ⟨212992,44,8⟩, ⟨217600,45,8⟩,
  ⟨220480,46,16⟩, ⟨225792,47,16⟩, ⟨236356,48,64⟩, ⟨236804,49,64⟩]

private theorem fences_0_ok : fences_0.all Fence.test = true := by decide +kernel

private def fences_16 : List Fence := [
  ⟨237568,50,4⟩, ⟨262208,52,16⟩, ⟨265280,53,16⟩, ⟨266240,54,8⟩,
  ⟨277632,56,16⟩, ⟨282752,57,16⟩, ⟨286784,58,16⟩, ⟨288832,59,16⟩,
  ⟨294912,60,8⟩, ⟨299520,61,16⟩, ⟨306340,62,64⟩, ⟨312148,63,64⟩,
  ⟨315044,64,64⟩, ⟨323648,65,16⟩, ⟨327680,67,4⟩, ⟨346240,69,16⟩]

private theorem fences_16_ok : fences_16.all Fence.test = true := by decide +kernel

private def fences_32 : List Fence := [
  ⟨350272,70,16⟩, ⟨353600,71,16⟩, ⟨359488,72,16⟩, ⟨364544,73,16⟩,
  ⟨368640,74,16⟩, ⟨380224,76,16⟩, ⟨385600,77,16⟩, ⟨393472,78,16⟩,
  ⟨395072,79,16⟩, ⟨408832,81,16⟩, ⟨413824,82,16⟩, ⟨415808,83,16⟩,
  ⟨422144,85,8⟩, ⟨424000,86,16⟩, ⟨425984,87,8⟩, ⟨443008,89,16⟩]

private theorem fences_32_ok : fences_32.all Fence.test = true := by decide +kernel

private def fences_48 : List Fence := [
  ⟨446720,90,16⟩, ⟨449152,91,16⟩, ⟨453440,92,16⟩, ⟨464000,93,16⟩,
  ⟨471104,94,16⟩, ⟨475136,95,16⟩, ⟨491840,97,16⟩, ⟨495616,98,16⟩,
  ⟨501824,99,16⟩, ⟨506432,100,16⟩, ⟨510016,101,16⟩, ⟨512000,102,8⟩,
  ⟨525376,104,16⟩, ⟨529472,106,16⟩, ⟨532480,108,4⟩, ⟨558400,112,16⟩]

private theorem fences_48_ok : fences_48.all Fence.test = true := by decide +kernel

private def fences_64 : List Fence := [
  ⟨560960,113,16⟩, ⟨567360,114,16⟩, ⟨575296,115,16⟩, ⟨591680,116,16⟩,
  ⟨592960,117,16⟩, ⟨598016,118,16⟩, ⟨606208,120,16⟩, ⟨611456,121,16⟩,
  ⟨617600,122,16⟩, ⟨620800,123,16⟩, ⟨629824,125,16⟩, ⟨635392,126,16⟩,
  ⟨641664,127,16⟩, ⟨643648,128,16⟩, ⟨651584,129,16⟩, ⟨655360,130,16⟩]

private theorem fences_64_ok : fences_64.all Fence.test = true := by decide +kernel

private def fences_80 : List Fence := [
  ⟨661568,131,16⟩, ⟨663616,133,16⟩, ⟨671744,135,8⟩, ⟨694912,137,16⟩,
  ⟨696320,138,16⟩, ⟨708736,140,16⟩, ⟨709696,141,16⟩, ⟨709952,142,16⟩,
  ⟨714880,143,16⟩, ⟨723200,144,8⟩, ⟨726080,145,16⟩, ⟨729088,146,8⟩,
  ⟨752256,148,16⟩, ⟨755776,149,16⟩, ⟨758336,150,16⟩, ⟨766208,152,16⟩]

private theorem fences_80_ok : fences_80.all Fence.test = true := by decide +kernel

private def fences_96 : List Fence := [
  ⟨767104,153,16⟩, ⟨782912,154,16⟩, ⟨783360,155,8⟩, ⟨794240,156,16⟩,
  ⟨801280,157,16⟩, ⟨805120,158,16⟩, ⟨809216,159,16⟩, ⟨814144,160,16⟩,
  ⟨818240,161,16⟩, ⟨827392,162,16⟩, ⟨835840,164,16⟩, ⟨835904,165,16⟩,
  ⟨839808,166,16⟩, ⟨844096,167,16⟩, ⟨848192,169,16⟩, ⟨854080,171,16⟩]

private theorem fences_96_ok : fences_96.all Fence.test = true := by decide +kernel

private def fences_112 : List Fence := [
  ⟨864320,173,16⟩, ⟨868352,175,4⟩, ⟨900160,177,16⟩, ⟨904000,178,16⟩,
  ⟨912448,179,16⟩, ⟨914560,180,16⟩, ⟨922688,181,16⟩, ⟨924800,182,16⟩,
  ⟨934144,183,16⟩, ⟨937984,184,16⟩, ⟨940096,185,16⟩, ⟨946240,186,16⟩,
  ⟨954368,187,16⟩, ⟨957760,188,16⟩, ⟨961024,189,16⟩, ⟨968320,190,16⟩]

private theorem fences_112_ok : fences_112.all Fence.test = true := by decide +kernel

private def fences_128 : List Fence := [
  ⟨972352,191,16⟩, ⟨974912,192,16⟩, ⟨983552,193,16⟩, ⟨992576,195,16⟩,
  ⟨993920,196,16⟩, ⟨1002560,197,16⟩, ⟨1003328,198,16⟩, ⟨1010752,199,16⟩,
  ⟨1014016,200,16⟩, ⟨1014848,201,16⟩, ⟨1018944,202,16⟩, ⟨1024000,204,4⟩,
  ⟨1062720,208,16⟩, ⟨1064960,209,16⟩, ⟨1081408,213,16⟩, ⟨1081600,214,16⟩]

private theorem fences_128_ok : fences_128.all Fence.test = true := by decide +kernel

private def fences_144 : List Fence := [
  ⟨1087616,215,16⟩, ⟨1106176,217,16⟩, ⟨1110080,218,16⟩, ⟨1114112,219,16⟩,
  ⟨1128256,221,16⟩, ⟨1131520,222,16⟩, ⟨1132160,223,16⟩, ⟨1134400,224,16⟩,
  ⟨1144064,225,16⟩, ⟨1148480,226,16⟩, ⟨1153280,227,16⟩, ⟨1161472,228,16⟩,
  ⟨1168192,229,16⟩, ⟨1172480,230,16⟩, ⟨1181504,231,16⟩, ⟨1189952,232,16⟩]

private theorem fences_144_ok : fences_144.all Fence.test = true := by decide +kernel

private def fences_160 : List Fence := [
  ⟨1192192,233,16⟩, ⟨1196032,234,16⟩, ⟨1198144,235,16⟩, ⟨1202240,237,16⟩,
  ⟨1212416,239,8⟩, ⟨1227008,241,16⟩, ⟨1229440,242,16⟩, ⟨1234496,243,16⟩,
  ⟨1241600,244,16⟩, ⟨1249792,246,16⟩, ⟨1250624,247,16⟩, ⟨1256768,248,16⟩,
  ⟨1268800,250,16⟩, ⟨1276160,252,8⟩, ⟨1281088,253,16⟩, ⟨1286144,254,8⟩]

private theorem fences_160_ok : fences_160.all Fence.test = true := by decide +kernel

private def fences_176 : List Fence := [
  ⟨1311872,256,16⟩, ⟨1319488,257,16⟩, ⟨1321472,258,16⟩, ⟨1327360,259,16⟩,
  ⟨1331200,260,16⟩, ⟨1341504,262,16⟩, ⟨1345600,263,16⟩, ⟨1348736,264,16⟩,
  ⟨1349696,265,16⟩, ⟨1362176,266,16⟩, ⟨1364032,267,16⟩, ⟨1371200,268,16⟩,
  ⟨1378112,269,16⟩, ⟨1380416,270,16⟩, ⟨1385280,271,16⟩, ⟨1392640,273,16⟩]

private theorem fences_176_ok : fences_176.all Fence.test = true := by decide +kernel

private def fences_192 : List Fence := [
  ⟨1414400,277,16⟩, ⟨1419392,278,16⟩, ⟨1421568,279,16⟩, ⟨1425728,280,16⟩,
  ⟨1428032,281,16⟩, ⟨1429760,282,16⟩, ⟨1438336,283,16⟩, ⟨1444160,284,16⟩,
  ⟨1450496,285,16⟩, ⟨1454400,286,16⟩, ⟨1458176,287,8⟩, ⟨1468480,289,16⟩,
  ⟨1474560,291,8⟩, ⟨1506112,293,16⟩, ⟨1511680,294,16⟩, ⟨1512512,295,16⟩]

private theorem fences_192_ok : fences_192.all Fence.test = true := by decide +kernel

private def fences_208 : List Fence := [
  ⟨1515520,296,16⟩, ⟨1532992,300,16⟩, ⟨1540160,301,16⟩, ⟨1544192,302,16⟩,
  ⟨1556992,304,16⟩, ⟨1568320,306,16⟩, ⟨1572160,307,16⟩, ⟨1574464,308,16⟩,
  ⟨1585280,309,16⟩, ⟨1588480,310,16⟩, ⟨1593920,311,16⟩, ⟨1594368,312,16⟩,
  ⟨1600576,313,16⟩, ⟨1605440,314,16⟩, ⟨1619264,316,16⟩, ⟨1624640,317,16⟩]

private theorem fences_208_ok : fences_208.all Fence.test = true := by decide +kernel

private def fences_224 : List Fence := [
  ⟨1628800,318,16⟩, ⟨1636160,319,16⟩, ⟨1638400,320,16⟩, ⟨1644800,321,16⟩,
  ⟨1646144,322,16⟩, ⟨1654784,323,16⟩, ⟨1668160,325,16⟩, ⟨1671488,326,16⟩,
  ⟨1672256,327,16⟩, ⟨1677440,328,16⟩, ⟨1679360,329,8⟩, ⟨1696000,332,16⟩,
  ⟨1704960,333,16⟩, ⟨1707136,334,16⟩, ⟨1716800,335,16⟩, ⟨1726528,337,16⟩]

private theorem fences_224_ok : fences_224.all Fence.test = true := by decide +kernel

private def fences_240 : List Fence := [
  ⟨1734976,339,16⟩, ⟨1747008,341,16⟩, ⟨1751360,342,16⟩, ⟨1755200,343,16⟩,
  ⟨1760384,344,16⟩, ⟨1768000,345,16⟩, ⟨1784320,347,16⟩, ⟨1785856,348,16⟩,
  ⟨1787200,349,16⟩, ⟨1800320,350,16⟩, ⟨1800704,351,16⟩, ⟨1811456,352,16⟩,
  ⟨1812992,353,16⟩, ⟨1820992,354,16⟩, ⟨1822720,355,16⟩, ⟨1832000,356,16⟩]

private theorem fences_240_ok : fences_240.all Fence.test = true := by decide +kernel

private def fences_256 : List Fence := [
  ⟨1839104,357,16⟩, ⟨1841984,358,16⟩, ⟨1843200,359,16⟩, ⟨1845376,360,16⟩,
  ⟨1858624,362,16⟩, ⟨1862720,364,16⟩, ⟨1867904,366,16⟩, ⟨1871168,367,16⟩,
  ⟨1874048,369,16⟩, ⟨1887296,370,16⟩, ⟨1898752,372,16⟩, ⟨1903680,373,16⟩,
  ⟨1908736,374,16⟩, ⟨1921664,376,16⟩, ⟨1924672,377,16⟩, ⟨1928768,378,16⟩]

private theorem fences_256_ok : fences_256.all Fence.test = true := by decide +kernel

private def fences_272 : List Fence := [
  ⟨1930240,379,8⟩, ⟨1946944,380,16⟩, ⟨1950208,381,16⟩, ⟨1958400,382,16⟩,
  ⟨1960576,383,16⟩, ⟨1971520,384,16⟩, ⟨1985600,386,16⟩, ⟨1993792,388,16⟩,
  ⟨1999936,389,16⟩, ⟨2004544,390,16⟩, ⟨2007040,391,16⟩, ⟨2010688,392,16⟩,
  ⟨2021632,394,16⟩, ⟨2025728,395,16⟩, ⟨2027840,396,16⟩, ⟨2032704,397,16⟩]

private theorem fences_272_ok : fences_272.all Fence.test = true := by decide +kernel

private def fences_288 : List Fence := [
  ⟨2044160,398,16⟩, ⟨2048000,399,16⟩, ⟨2061440,401,16⟩, ⟨2067008,402,16⟩,
  ⟨2068480,403,16⟩, ⟨2078848,404,16⟩, ⟨2081088,406,16⟩, ⟨2089600,408,16⟩,
  ⟨2091328,409,16⟩, ⟨2099520,410,16⟩, ⟨2105984,411,16⟩, ⟨2111552,412,16⟩,
  ⟨2115648,413,16⟩, ⟨2123840,415,16⟩, ⟨2129920,417,16⟩, ⟨2163200,421,16⟩]

private theorem fences_288_ok : fences_288.all Fence.test = true := by decide +kernel

private def fences_304 : List Fence := [
  ⟨2170880,423,16⟩, ⟨2175232,424,16⟩, ⟨2177152,425,16⟩, ⟨2180160,426,16⟩,
  ⟨2195968,428,8⟩, ⟨2200640,429,16⟩, ⟨2203648,430,8⟩, ⟨2223424,432,16⟩,
  ⟨2225984,433,16⟩, ⟨2230400,434,16⟩, ⟨2236928,436,16⟩, ⟨2254144,438,16⟩,
  ⟨2256192,439,16⟩, ⟨2263616,440,16⟩, ⟨2267200,441,16⟩, ⟨2270336,442,16⟩]

private theorem fences_304_ok : fences_304.all Fence.test = true := by decide +kernel

private def fences_320 : List Fence := [
  ⟨2280512,443,16⟩, ⟨2282048,444,16⟩, ⟨2288896,445,16⟩, ⟨2292544,446,16⟩,
  ⟨2301184,447,16⟩, ⟨2305280,448,16⟩, ⟨2309760,449,16⟩, ⟨2312000,450,16⟩,
  ⟨2322944,451,16⟩, ⟨2327040,452,16⟩, ⟨2334848,453,16⟩, ⟨2340416,455,16⟩,
  ⟨2346560,456,16⟩, ⟨2354752,457,16⟩, ⟨2358592,458,16⟩, ⟨2363008,459,16⟩]

private theorem fences_320_ok : fences_320.all Fence.test = true := by decide +kernel

private def fences_336 : List Fence := [
  ⟨2365696,460,16⟩, ⟨2367488,461,16⟩, ⟨2380864,462,16⟩, ⟨2384960,464,16⟩,
  ⟨2396288,466,16⟩, ⟨2400256,467,16⟩, ⟨2400320,468,16⟩, ⟨2404480,469,16⟩,
  ⟨2412800,471,16⟩, ⟨2414656,472,16⟩, ⟨2416896,473,16⟩, ⟨2420800,474,16⟩,
  ⟨2424832,475,16⟩, ⟨2426944,477,16⟩, ⟨2441216,479,8⟩, ⟨2457856,481,16⟩]

private theorem fences_336_ok : fences_336.all Fence.test = true := by decide +kernel

private def fences_352 : List Fence := [
  ⟨2461760,482,16⟩, ⟨2470208,483,16⟩, ⟨2476160,484,16⟩, ⟨2491200,485,16⟩,
  ⟨2494784,486,16⟩, ⟨2501696,487,16⟩, ⟨2503232,488,16⟩, ⟨2516032,489,16⟩,
  ⟨2524160,490,16⟩, ⟨2525760,492,16⟩, ⟨2538560,493,16⟩, ⟨2549312,494,16⟩,
  ⟨2550080,496,16⟩, ⟨2557504,497,16⟩, ⟨2566208,498,16⟩, ⟨2573440,499,16⟩]

private theorem fences_352_ok : fences_352.all Fence.test = true := by decide +kernel

private def fences_368 : List Fence := [
  ⟨2574400,500,16⟩, ⟨2576384,501,16⟩, ⟨2586688,503,16⟩, ⟨2592064,504,16⟩,
  ⟨2595968,505,16⟩, ⟨2600000,506,16⟩, ⟨2608768,507,16⟩, ⟨2609408,508,16⟩,
  ⟨2613824,509,16⟩, ⟨2616640,510,16⟩, ⟨2617920,511,16⟩, ⟨2633024,512,16⟩,
  ⟨2638080,513,16⟩, ⟨2651200,514,16⟩, ⟨2657344,516,16⟩, ⟨2662400,518,16⟩]

private theorem fences_368_ok : fences_368.all Fence.test = true := by decide +kernel

private def fences_384 : List Fence := [
  ⟨2685184,524,16⟩, ⟨2686016,525,16⟩, ⟨2688064,526,16⟩, ⟨2697472,527,16⟩,
  ⟨2700608,528,16⟩, ⟨2714240,530,16⟩, ⟨2716992,531,16⟩, ⟨2719040,532,16⟩,
  ⟨2735168,534,16⟩, ⟨2749504,536,16⟩, ⟨2753600,537,16⟩, ⟨2760704,538,8⟩,
  ⟨2783296,540,16⟩, ⟨2785280,541,16⟩, ⟨2803840,545,16⟩, ⟨2807872,547,16⟩]

private theorem fences_384_ok : fences_384.all Fence.test = true := by decide +kernel

private def fences_400 : List Fence := [
  ⟨2826496,549,16⟩, ⟨2830400,550,16⟩, ⟨2834432,551,16⟩, ⟨2844736,553,16⟩,
  ⟨2849920,554,16⟩, ⟨2854912,555,16⟩, ⟨2859520,556,16⟩, ⟨2866304,557,16⟩,
  ⟨2871296,558,16⟩, ⟨2876480,559,16⟩, ⟨2885248,560,16⟩, ⟨2890816,561,16⟩,
  ⟨2891392,562,16⟩, ⟨2892800,563,16⟩, ⟨2899520,564,16⟩, ⟨2903680,565,16⟩]

private theorem fences_400_ok : fences_400.all Fence.test = true := by decide +kernel

private def fences_416 : List Fence := [
  ⟨2913920,566,16⟩, ⟨2922112,568,16⟩, ⟨2931200,569,16⟩, ⟨2937664,570,16⟩,
  ⟨2941952,571,16⟩, ⟨2947136,572,16⟩, ⟨2949120,573,16⟩, ⟨2961920,575,16⟩,
  ⟨2976064,577,16⟩, ⟨2978048,578,16⟩, ⟨2984000,579,16⟩, ⟨2986048,580,16⟩,
  ⟨2986240,581,16⟩, ⟨2988352,582,16⟩, ⟨2998528,583,16⟩, ⟨3004544,584,16⟩]

private theorem fences_416_ok : fences_416.all Fence.test = true := by decide +kernel

private def fences_432 : List Fence := [
  ⟨3014720,585,16⟩, ⟨3022912,587,16⟩, ⟨3031040,589,16⟩, ⟨3050560,593,16⟩,
  ⟨3050816,594,16⟩, ⟨3055744,595,16⟩, ⟨3059008,596,16⟩, ⟨3064896,598,16⟩,
  ⟨3073088,600,16⟩, ⟨3083328,602,16⟩, ⟨3088384,604,8⟩, ⟨3124544,608,16⟩,
  ⟨3127424,609,16⟩, ⟨3138880,610,16⟩, ⟨3151168,612,16⟩, ⟨3161920,613,16⟩]

private theorem fences_432_ok : fences_432.all Fence.test = true := by decide +kernel

private def fences_448 : List Fence := [
  ⟨3165440,614,16⟩, ⟨3166720,615,16⟩, ⟨3174656,616,16⟩, ⟨3183616,617,16⟩,
  ⟨3187264,618,16⟩, ⟨3188800,619,16⟩, ⟨3189312,620,16⟩, ⟨3194944,621,16⟩,
  ⟨3200000,622,16⟩, ⟨3208768,623,16⟩, ⟨3211264,624,16⟩]

private theorem fences_448_ok : fences_448.all Fence.test = true := by decide +kernel

def fences : List Fence :=
  fences_0 ++ fences_16 ++ fences_32 ++ fences_48 ++ fences_64 ++
  fences_80 ++ fences_96 ++ fences_112 ++ fences_128 ++ fences_144 ++
  fences_160 ++ fences_176 ++ fences_192 ++ fences_208 ++ fences_224 ++
  fences_240 ++ fences_256 ++ fences_272 ++ fences_288 ++ fences_304 ++
  fences_320 ++ fences_336 ++ fences_352 ++ fences_368 ++ fences_384 ++
  fences_400 ++ fences_416 ++ fences_432 ++ fences_448

theorem fences_valid (a : Fence) (h : a ∈ fences) : a.valid := by
  have hh : fences.all Fence.test = true := by
    simp only [fences,List.all_append,
      fences_0_ok, fences_16_ok, fences_32_ok, fences_48_ok,
      fences_64_ok, fences_80_ok, fences_96_ok, fences_112_ok,
      fences_128_ok, fences_144_ok, fences_160_ok, fences_176_ok,
      fences_192_ok, fences_208_ok, fences_224_ok, fences_240_ok,
      fences_256_ok, fences_272_ok, fences_288_ok, fences_304_ok,
      fences_320_ok, fences_336_ok, fences_352_ok, fences_368_ok,
      fences_384_ok, fences_400_ok, fences_416_ok, fences_432_ok,
      fences_448_ok,Bool.and_self]
  exact Fence.sound (List.all_eq_true.mp hh a h)

def fence (i : ℕ) : Fence := fences.getD i ⟨0,0,0⟩

theorem fence_valid (i : ℕ) : (fence i).valid := by
  unfold fence List.getD
  cases h : fences[i]? with
  | none =>
    intro r hr
    norm_num at hr
    nlinarith [sq_nonneg r]
  | some f =>
    exact fences_valid f (List.mem_of_getElem? h)

end GlobalOptimality.Initial
