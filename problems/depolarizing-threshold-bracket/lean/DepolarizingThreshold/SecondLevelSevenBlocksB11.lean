import DepolarizingThreshold.SecondLevelSevenBlocksB10
import DepolarizingThreshold.SecondLevelBaseSplit

/-! Blocks of the second-level law on 7 uses with their checks, evaluated by the kernel on the
fixed tables: the shape, the diagonally dominant remainders of both frames and the tables of the
entries (pairs of columns, keys in base 8). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The entries of block 49, part 37. -/
def sevenEntries49_37 : List SixEntry :=
  [
    (2, 10,
      [(30855196123136, 6600), (30795184021504, .negSucc 2999), (30855078912000, .negSucc 2399),
       (30795066810368, .negSucc 1199), (30855181471744, 4200), (30787667857408, .negSucc 2399),
       (30855064260608, .negSucc 7199), (30795052158976, 1800), (30787550646272, 0),
       (30794934947840, 1200), (30787433435136, 2400), (30855049609216, .negSucc 1199),
       (30787535994880, .negSucc 599), (30794920296448, 1200), (30787418783744, 600),
       (30794949599232, 0)]
     ,
      [(30863655968768, 6600), (30803643867136, .negSucc 2999), (30856154456064, .negSucc 2399),
       (30796142354432, .negSucc 1199), (30863641317376, 4200), (30803512004608, .negSucc 2399),
       (30856139804672, .negSucc 7199), (30796127703040, 1800), (30796010491904, 0),
       (30788626190336, 1200), (30788508979200, 2400), (30856125153280, .negSucc 1199),
       (30795995840512, .negSucc 599), (30788611538944, 1200), (30788494327808, 600),
       (30788640841728, 0)]
     )
  ]

/-- The tables of the entries of block 49, part 37; evaluated by the kernel. -/
theorem sevenEntries49_37_ok :
    sevenEntries49_37.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 38. -/
def sevenEntries49_38 : List SixEntry :=
  [
    (3, 10,
      [(30923781382144, 4200), (30863769280512, .negSucc 4199), (30863652069376, .negSucc 1199),
       (30923766730752, 3000), (30856253116416, .negSucc 2999), (30863637417984, .negSucc 1799),
       (30856135905280, .negSucc 3599), (30796123803648, 5400), (30796006592512, 1200),
       (30856121253888, .negSucc 599), (30795991941120, 600), (30803639967744, 1200),
       (30803508105216, .negSucc 1199), (30788607639552, 600), (30788490428416, .negSucc 599),
       (30803522756608, 0)]
     ,
      [(30923785510912, 4200), (30863773409280, .negSucc 4199), (30856271896576, .negSucc 1199),
       (30923770859520, 3000), (30863641546752, .negSucc 2999), (30856257245184, .negSucc 1799),
       (30856140034048, .negSucc 3599), (30796127932416, 5400), (30788626419712, 1200),
       (30856125382656, .negSucc 599), (30788611768320, 600), (30796259794944, 1200),
       (30788743630848, .negSucc 1199), (30795996069888, 600), (30788494557184, .negSucc 599),
       (30788758282240, 0)]
     )
  ]

/-- The tables of the entries of block 49, part 38; evaluated by the kernel. -/
theorem sevenEntries49_38_ok :
    sevenEntries49_38.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 39. -/
def sevenEntries49_39 : List SixEntry :=
  [
    (4, 10,
      [(30923781382144, 6600), (30863769280512, 600), (30863652069376, .negSucc 5999),
       (30923766730752, 4200), (30856253116416, .negSucc 599), (30863637417984, .negSucc 5399),
       (30856135905280, .negSucc 7199), (30796123803648, 1800), (30796006592512, 6000),
       (30856121253888, .negSucc 2999), (30795991941120, 3000), (30803639967744, .negSucc 1199),
       (30803522756608, 0), (30803508105216, 1200), (30788607639552, .negSucc 599),
       (30788490428416, 600)]
     ,
      [(30923785510912, 6600), (30863773409280, 600), (30856271896576, .negSucc 5999),
       (30923770859520, 4200), (30863641546752, .negSucc 599), (30856257245184, .negSucc 5399),
       (30856140034048, .negSucc 7199), (30796127932416, 1800), (30788626419712, 6000),
       (30856125382656, .negSucc 2999), (30788611768320, 3000), (30796259794944, .negSucc 1199),
       (30788758282240, 0), (30788743630848, 1200), (30795996069888, .negSucc 599),
       (30788494557184, 600)]
     )
  ]

/-- The tables of the entries of block 49, part 39; evaluated by the kernel. -/
theorem sevenEntries49_39_ok :
    sevenEntries49_39.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 40. -/
def sevenEntries49_40 : List SixEntry :=
  [
    (5, 10,
      [(30932354539520, 1200), (30872225226752, .negSucc 1199), (30924838375424, 600),
       (30864709062656, .negSucc 1799), (30804579749888, 1200), (30857192898560, .negSucc 599),
       (30797063585792, 600), (30812095913984, 0)]
     ,
      [(30923902951424, 1200), (30856389337088, .negSucc 1199), (30923771088896, 600),
       (30856257474560, .negSucc 1799), (30788743860224, 1200), (30856125612032, .negSucc 599),
       (30788611997696, 600), (30788875722752, 0)]
     )
  ]

/-- The tables of the entries of block 49, part 40; evaluated by the kernel. -/
theorem sevenEntries49_40_ok :
    sevenEntries49_40.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 41. -/
def sevenEntries49_41 : List SixEntry :=
  [
    (6, 10,
      [(30786644353024, 0), (30786629701632, 1800), (30786512490496, .negSucc 1799),
       (30786615050240, 0), (30786497839104, .negSucc 1799), (30786380627968, 1800)]
     ,
      [(30803555786752, 0), (30803541135360, 1800), (30796039622656, .negSucc 1799),
       (30803526483968, 0), (30796024971264, .negSucc 1799), (30788523458560, 1800)]
     )
  ]

/-- The tables of the entries of block 49, part 41; evaluated by the kernel. -/
theorem sevenEntries49_41_ok :
    sevenEntries49_41.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The tables of entry (7, 10) of block 49 over the rows [0, 47). -/
def sevenMid49_42_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855229612032, 1460), (30795217510400, .negSucc 1459), (30855214960640, 6324),
     (30795202859008, .negSucc 3895), (30787701346304, .negSucc 1947),
     (30855097749504, .negSucc 3891), (30795085647872, 1464), (30787584135168, 1948),
     (30855200309248, 2920), (30795188207616, 0), (30787686694912, .negSucc 2919),
     (30855083098112, .negSucc 6811), (30795070996480, 3896), (30787569483776, 2436),
     (30794953785344, .negSucc 3), (30787452272640, 484)]
   ,
    [(30863685328896, 1460), (30803673227264, .negSucc 1459), (30863670677504, 6324),
     (30803658575872, .negSucc 3895), (30803541364736, .negSucc 1947),
     (30856169164800, .negSucc 3891), (30796157063168, 1464), (30796039852032, 1948),
     (30863656026112, 2920), (30803643924480, 0), (30803526713344, .negSucc 2919),
     (30856154513408, .negSucc 6811), (30796142411776, 3896), (30796025200640, 2436),
     (30788640899072, .negSucc 3), (30788523687936, 484)]
  )

/-- The rows [0, 47) of entry (7, 10) of block 49; evaluated by the kernel. -/
theorem sevenPiece49_42_0 :
    pairTablesW weightEight (sevenCols49.getD 10 []) ([], [])
      (((sevenCols49.getD 7 []).drop 0).take 47) = sevenMid49_42_0 := by
  decide +kernel

/-- The tables of entry (7, 10) of block 49 over the rows [0, 94). -/
def sevenMid49_42_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855229612032, 2939), (30795217510400, .negSucc 2938), (30855214960640, 12507),
     (30795202859008, .negSucc 8065), (30787701346304, .negSucc 4032),
     (30855097749504, .negSucc 7722), (30795085647872, 3282), (30787584135168, 4033),
     (30855200309248, 5878), (30795188207616, 0), (30787686694912, .negSucc 5877),
     (30855083098112, .negSucc 13600), (30795070996480, 8066), (30787569483776, 5127),
     (30794953785344, .negSucc 342), (30787452272640, 751)]
   ,
    [(30863685328896, 2939), (30803673227264, .negSucc 2938), (30863670677504, 12507),
     (30803658575872, .negSucc 8065), (30803541364736, .negSucc 4032),
     (30856169164800, .negSucc 7722), (30796157063168, 3282), (30796039852032, 4033),
     (30863656026112, 5878), (30803643924480, 0), (30803526713344, .negSucc 5877),
     (30856154513408, .negSucc 13600), (30796142411776, 8066), (30796025200640, 5127),
     (30788640899072, .negSucc 342), (30788523687936, 751)]
  )

/-- The rows [47, 94) of entry (7, 10) of block 49; evaluated by the kernel. -/
theorem sevenPiece49_42_1 :
    pairTablesW weightEight (sevenCols49.getD 10 []) sevenMid49_42_0
      (((sevenCols49.getD 7 []).drop 47).take 47) = sevenMid49_42_1 := by
  decide +kernel

/-- The tables of entry (7, 10) of block 49. -/
def sevenTab49_42 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855229612032, 3000), (30795217510400, .negSucc 2999), (30855214960640, 12600),
     (30795202859008, .negSucc 8399), (30787701346304, .negSucc 4199),
     (30855097749504, .negSucc 7799), (30795085647872, 3600), (30787584135168, 4200),
     (30855200309248, 6000), (30795188207616, 0), (30787686694912, .negSucc 5999),
     (30855083098112, .negSucc 13799), (30795070996480, 8400), (30787569483776, 5400),
     (30794953785344, .negSucc 599), (30787452272640, 600)]
   ,
    [(30863685328896, 3000), (30803673227264, .negSucc 2999), (30863670677504, 12600),
     (30803658575872, .negSucc 8399), (30803541364736, .negSucc 4199),
     (30856169164800, .negSucc 7799), (30796157063168, 3600), (30796039852032, 4200),
     (30863656026112, 6000), (30803643924480, 0), (30803526713344, .negSucc 5999),
     (30856154513408, .negSucc 13799), (30796142411776, 8400), (30796025200640, 5400),
     (30788640899072, .negSucc 599), (30788523687936, 600)]
  )

/-- The rows from 94 on of entry (7, 10) of block 49; evaluated by the kernel. -/
theorem sevenPiece49_42_2 :
    pairTablesW weightEight (sevenCols49.getD 10 []) sevenMid49_42_1
      ((sevenCols49.getD 7 []).drop 94) = sevenTab49_42 := by
  decide +kernel

/-- The entries of block 49, part 42. -/
def sevenEntries49_42 : List SixEntry := [(7, 10, sevenTab49_42.1, sevenTab49_42.2)]

/-- The tables of entry (7, 10) of block 49, from its pieces of rows. -/
theorem sevenEntries49_42_ok :
    sevenEntries49_42.all (entryOkW weightEight sevenCols49) = true := by
  have h2 := sevenPiece49_42_2
  have h1 := (pairTablesW_drop_step 94 rfl sevenPiece49_42_1).trans h2
  have h0 := (pairTablesW_drop_step 47 rfl sevenPiece49_42_0).trans h1
  exact entries_single_ok h0

/-- The entries of block 49, part 43. -/
def sevenEntries49_43 : List SixEntry :=
  [
    (8, 10,
      [(30855229612032, 1200), (30795217510400, .negSucc 1199), (30855214960640, 7200),
       (30795202859008, .negSucc 1199), (30787701346304, .negSucc 599),
       (30855097749504, .negSucc 4199), (30795085647872, .negSucc 1799), (30787584135168, 600),
       (30855200309248, 2400), (30795188207616, 0), (30787686694912, .negSucc 2399),
       (30855083098112, .negSucc 6599), (30795070996480, 1200), (30787569483776, 0),
       (30794953785344, 3000), (30787452272640, 2400)]
     ,
      [(30863685328896, 1200), (30803673227264, .negSucc 1199), (30863670677504, 7200),
       (30803658575872, .negSucc 1199), (30803541364736, .negSucc 599),
       (30856169164800, .negSucc 4199), (30796157063168, .negSucc 1799), (30796039852032, 600),
       (30863656026112, 2400), (30803643924480, 0), (30803526713344, .negSucc 2399),
       (30856154513408, .negSucc 6599), (30796142411776, 1200), (30796025200640, 0),
       (30788640899072, 3000), (30788523687936, 2400)]
     )
  ]

/-- The tables of the entries of block 49, part 43; evaluated by the kernel. -/
theorem sevenEntries49_43_ok :
    sevenEntries49_43.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The tables of entry (9, 10) of block 49 over the rows [0, 47). -/
def sevenMid49_44_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923814871040, 272), (30863802769408, .negSucc 487), (30923800219648, 1792),
     (30863788118016, .negSucc 1959), (30856286605312, .negSucc 1359), (30796274503680, 1296),
     (30863670906880, 56), (30856169394176, .negSucc 215), (30796157292544, 280),
     (30923785568256, 924), (30863773466624, .negSucc 595), (30856271953920, .negSucc 1139),
     (30796259852288, 596), (30863656255488, 0), (30856154742784, .negSucc 271),
     (30796142641152, 664), (30796025430016, 152), (30803790667776, 216), (30803776016384, 268),
     (30803658805248, .negSucc 155), (30788758339584, 216), (30803644153856, .negSucc 267),
     (30788641128448, .negSucc 159), (30803526942720, .negSucc 59),
     (30788523917312, .negSucc 55)]
   ,
    [(30923814871040, 272), (30863802769408, .negSucc 487), (30923800219648, 1792),
     (30863788118016, .negSucc 1959), (30863670906880, .negSucc 1359), (30803658805248, 1296),
     (30856286605312, 56), (30856169394176, .negSucc 215), (30796157292544, 280),
     (30923785568256, 924), (30863773466624, .negSucc 595), (30863656255488, .negSucc 1139),
     (30803644153856, 596), (30856271953920, 0), (30856154742784, .negSucc 271),
     (30796142641152, 664), (30788641128448, 152), (30803790667776, 216), (30803776016384, 268),
     (30796274503680, .negSucc 155), (30803526942720, 216), (30796259852288, .negSucc 267),
     (30796025430016, .negSucc 159), (30788758339584, .negSucc 59),
     (30788523917312, .negSucc 55)]
  )

/-- The rows [0, 47) of entry (9, 10) of block 49; evaluated by the kernel. -/
theorem sevenPiece49_44_0 :
    pairTablesW weightEight (sevenCols49.getD 10 []) ([], [])
      (((sevenCols49.getD 9 []).drop 0).take 47) = sevenMid49_44_0 := by
  decide +kernel

/-- The tables of entry (9, 10) of block 49 over the rows [0, 94). -/
def sevenMid49_44_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923814871040, 476), (30863802769408, .negSucc 915), (30923800219648, 3180),
     (30863788118016, .negSucc 3687), (30856286605312, .negSucc 2539), (30796274503680, 2480),
     (30863670906880, 276), (30856169394176, .negSucc 359), (30796157292544, 420),
     (30923785568256, 1648), (30863773466624, .negSucc 1135), (30856271953920, .negSucc 2087),
     (30796259852288, 1136), (30863656255488, 160), (30856154742784, .negSucc 315),
     (30796142641152, 1048), (30796025430016, 220), (30803790667776, 440),
     (30803776016384, 544), (30803658805248, .negSucc 311), (30788758339584, 440),
     (30803644153856, .negSucc 543), (30788641128448, .negSucc 323),
     (30803526942720, .negSucc 127), (30788523917312, .negSucc 115)]
   ,
    [(30923814871040, 476), (30863802769408, .negSucc 915), (30923800219648, 3180),
     (30863788118016, .negSucc 3687), (30863670906880, .negSucc 2539), (30803658805248, 2480),
     (30856286605312, 276), (30856169394176, .negSucc 359), (30796157292544, 420),
     (30923785568256, 1648), (30863773466624, .negSucc 1135), (30863656255488, .negSucc 2087),
     (30803644153856, 1136), (30856271953920, 160), (30856154742784, .negSucc 315),
     (30796142641152, 1048), (30788641128448, 220), (30803790667776, 440),
     (30803776016384, 544), (30796274503680, .negSucc 311), (30803526942720, 440),
     (30796259852288, .negSucc 543), (30796025430016, .negSucc 323),
     (30788758339584, .negSucc 127), (30788523917312, .negSucc 115)]
  )

/-- The rows [47, 94) of entry (9, 10) of block 49; evaluated by the kernel. -/
theorem sevenPiece49_44_1 :
    pairTablesW weightEight (sevenCols49.getD 10 []) sevenMid49_44_0
      (((sevenCols49.getD 9 []).drop 47).take 47) = sevenMid49_44_1 := by
  decide +kernel

/-- The tables of entry (9, 10) of block 49. -/
def sevenTab49_44 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923814871040, 480), (30863802769408, .negSucc 959), (30923800219648, 3240),
     (30863788118016, .negSucc 3839), (30856286605312, .negSucc 2639), (30796274503680, 2640),
     (30863670906880, 360), (30856169394176, .negSucc 359), (30796157292544, 360),
     (30923785568256, 1680), (30863773466624, .negSucc 1199), (30856271953920, .negSucc 2159),
     (30796259852288, 1200), (30863656255488, 240), (30856154742784, .negSucc 239),
     (30796142641152, 960), (30796025430016, 240), (30803790667776, 480), (30803776016384, 600),
     (30803658805248, .negSucc 359), (30788758339584, 480), (30803644153856, .negSucc 599),
     (30788641128448, .negSucc 359), (30803526942720, .negSucc 119),
     (30788523917312, .negSucc 119)]
   ,
    [(30923814871040, 480), (30863802769408, .negSucc 959), (30923800219648, 3240),
     (30863788118016, .negSucc 3839), (30863670906880, .negSucc 2639), (30803658805248, 2640),
     (30856286605312, 360), (30856169394176, .negSucc 359), (30796157292544, 360),
     (30923785568256, 1680), (30863773466624, .negSucc 1199), (30863656255488, .negSucc 2159),
     (30803644153856, 1200), (30856271953920, 240), (30856154742784, .negSucc 239),
     (30796142641152, 960), (30788641128448, 240), (30803790667776, 480), (30803776016384, 600),
     (30796274503680, .negSucc 359), (30803526942720, 480), (30796259852288, .negSucc 599),
     (30796025430016, .negSucc 359), (30788758339584, .negSucc 119),
     (30788523917312, .negSucc 119)]
  )

/-- The rows from 94 on of entry (9, 10) of block 49; evaluated by the kernel. -/
theorem sevenPiece49_44_2 :
    pairTablesW weightEight (sevenCols49.getD 10 []) sevenMid49_44_1
      ((sevenCols49.getD 9 []).drop 94) = sevenTab49_44 := by
  decide +kernel

/-- The entries of block 49, part 44. -/
def sevenEntries49_44 : List SixEntry := [(9, 10, sevenTab49_44.1, sevenTab49_44.2)]

/-- The tables of entry (9, 10) of block 49, from its pieces of rows. -/
theorem sevenEntries49_44_ok :
    sevenEntries49_44.all (entryOkW weightEight sevenCols49) = true := by
  have h2 := sevenPiece49_44_2
  have h1 := (pairTablesW_drop_step 94 rfl sevenPiece49_44_1).trans h2
  have h0 := (pairTablesW_drop_step 47 rfl sevenPiece49_44_0).trans h1
  exact entries_single_ok h0

end DepolarizingThreshold
