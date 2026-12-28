import DepolarizingThreshold.SecondLevelSevenBlocksA16
import DepolarizingThreshold.SecondLevelBaseSplit

/-! Blocks of the second-level law on 7 uses with their checks, evaluated by the kernel on the
fixed tables: the shape, the diagonally dominant remainders of both frames and the tables of the
entries (pairs of columns, keys in base 8). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The tables of entry (2, 5) of block 51 over the rows [0, 44). -/
def sevenMid51_14_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923781382144, 726), (30863769280512, 1452), (30863652069376, .negSucc 2903),
     (30803639967744, .negSucc 1451), (30803522756608, 2178), (30923766730752, .negSucc 725),
     (30856253116416, .negSucc 1451), (30863637417984, 1452), (30856135905280, 1452),
     (30796123803648, 1452), (30803508105216, .negSucc 725), (30796006592512, .negSucc 1451),
     (30856121253888, 0), (30795991941120, 0), (30788607639552, 0), (30788490428416, 0)]
   ,
    [(30923785510912, 726), (30863773409280, 1452), (30856271896576, .negSucc 2903),
     (30796259794944, .negSucc 1451), (30788758282240, 2178), (30923770859520, .negSucc 725),
     (30863641546752, .negSucc 1451), (30856257245184, 1452), (30856140034048, 1452),
     (30796127932416, 1452), (30788743630848, .negSucc 725), (30788626419712, .negSucc 1451),
     (30856125382656, 0), (30788611768320, 0), (30795996069888, 0), (30788494557184, 0)]
  )

/-- The rows [0, 44) of entry (2, 5) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_14_0 :
    pairTablesW weightEight (sevenCols51.getD 5 []) ([], [])
      (((sevenCols51.getD 2 []).drop 0).take 44) = sevenMid51_14_0 := by
  decide +kernel

/-- The tables of entry (2, 5) of block 51 over the rows [0, 88). -/
def sevenMid51_14_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923781382144, 982), (30863769280512, 1964), (30863652069376, .negSucc 3927),
     (30803639967744, .negSucc 1963), (30803522756608, 2946), (30923766730752, .negSucc 981),
     (30856253116416, .negSucc 1963), (30863637417984, 1964), (30856135905280, 1964),
     (30796123803648, 1964), (30803508105216, .negSucc 981), (30796006592512, .negSucc 1963),
     (30856121253888, 0), (30795991941120, 0), (30788607639552, 0), (30788490428416, 0)]
   ,
    [(30923785510912, 982), (30863773409280, 1964), (30856271896576, .negSucc 3927),
     (30796259794944, .negSucc 1963), (30788758282240, 2946), (30923770859520, .negSucc 981),
     (30863641546752, .negSucc 1963), (30856257245184, 1964), (30856140034048, 1964),
     (30796127932416, 1964), (30788743630848, .negSucc 981), (30788626419712, .negSucc 1963),
     (30856125382656, 0), (30788611768320, 0), (30795996069888, 0), (30788494557184, 0)]
  )

/-- The rows [44, 88) of entry (2, 5) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_14_1 :
    pairTablesW weightEight (sevenCols51.getD 5 []) sevenMid51_14_0
      (((sevenCols51.getD 2 []).drop 44).take 44) = sevenMid51_14_1 := by
  decide +kernel

/-- The tables of entry (2, 5) of block 51. -/
def sevenTab51_14 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923781382144, 1080), (30863769280512, 2160), (30863652069376, .negSucc 4319),
     (30803639967744, .negSucc 2159), (30803522756608, 3240), (30923766730752, .negSucc 1079),
     (30856253116416, .negSucc 2159), (30863637417984, 2160), (30856135905280, 2160),
     (30796123803648, 2160), (30803508105216, .negSucc 1079), (30796006592512, .negSucc 2159),
     (30856121253888, 0), (30795991941120, 0), (30788607639552, 0), (30788490428416, 0)]
   ,
    [(30923785510912, 1080), (30863773409280, 2160), (30856271896576, .negSucc 4319),
     (30796259794944, .negSucc 2159), (30788758282240, 3240), (30923770859520, .negSucc 1079),
     (30863641546752, .negSucc 2159), (30856257245184, 2160), (30856140034048, 2160),
     (30796127932416, 2160), (30788743630848, .negSucc 1079), (30788626419712, .negSucc 2159),
     (30856125382656, 0), (30788611768320, 0), (30795996069888, 0), (30788494557184, 0)]
  )

/-- The rows from 88 on of entry (2, 5) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_14_2 :
    pairTablesW weightEight (sevenCols51.getD 5 []) sevenMid51_14_1
      ((sevenCols51.getD 2 []).drop 88) = sevenTab51_14 := by
  decide +kernel

/-- The entries of block 51, part 14. -/
def sevenEntries51_14 : List SixEntry := [(2, 5, sevenTab51_14.1, sevenTab51_14.2)]

/-- The tables of entry (2, 5) of block 51, from its pieces of rows. -/
theorem sevenEntries51_14_ok :
    sevenEntries51_14.all (entryOkW weightEight sevenCols51) = true := by
  have h2 := sevenPiece51_14_2
  have h1 := (pairTablesW_drop_step 88 rfl sevenPiece51_14_1).trans h2
  have h0 := (pairTablesW_drop_step 44 rfl sevenPiece51_14_0).trans h1
  exact entries_single_ok h0

/-- The entries of block 51, part 15. -/
def sevenEntries51_15 : List SixEntry :=
  [
    (3, 5,
      [(30932354539520, 1080), (30872225226752, .negSucc 2159), (30812095913984, 1080),
       (30924838375424, .negSucc 1079), (30864709062656, 2160), (30804579749888, .negSucc 1079),
       (30857192898560, 0), (30797063585792, 0)]
     ,
      [(30923902951424, 1080), (30856389337088, .negSucc 2159), (30788875722752, 1080),
       (30923771088896, .negSucc 1079), (30856257474560, 2160), (30788743860224, .negSucc 1079),
       (30856125612032, 0), (30788611997696, 0)]
     )
  ]

/-- The tables of the entries of block 51, part 15; evaluated by the kernel. -/
theorem sevenEntries51_15_ok :
    sevenEntries51_15.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The tables of entry (4, 5) of block 51 over the rows [0, 44). -/
def sevenMid51_16_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855229612032, 0), (30795217510400, 0), (30855214960640, 542),
     (30795202859008, .negSucc 541), (30787701346304, 0), (30855097749504, .negSucc 541),
     (30795085647872, 542), (30787584135168, 0), (30855200309248, .negSucc 541),
     (30795188207616, 813), (30787686694912, .negSucc 270), (30855083098112, 542),
     (30795070996480, .negSucc 1083), (30787569483776, 542), (30794953785344, 271),
     (30787452272640, .negSucc 270)]
   ,
    [(30863685328896, 0), (30803673227264, 0), (30863670677504, 542),
     (30803658575872, .negSucc 541), (30803541364736, 0), (30856169164800, .negSucc 541),
     (30796157063168, 542), (30796039852032, 0), (30863656026112, .negSucc 541),
     (30803643924480, 813), (30803526713344, .negSucc 270), (30856154513408, 542),
     (30796142411776, .negSucc 1083), (30796025200640, 542), (30788640899072, 271),
     (30788523687936, .negSucc 270)]
  )

/-- The rows [0, 44) of entry (4, 5) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_16_0 :
    pairTablesW weightEight (sevenCols51.getD 5 []) ([], [])
      (((sevenCols51.getD 4 []).drop 0).take 44) = sevenMid51_16_0 := by
  decide +kernel

/-- The tables of entry (4, 5) of block 51 over the rows [0, 88). -/
def sevenMid51_16_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855229612032, 0), (30795217510400, 0), (30855214960640, 1944),
     (30795202859008, .negSucc 1943), (30787701346304, 0), (30855097749504, .negSucc 1943),
     (30795085647872, 1944), (30787584135168, 0), (30855200309248, .negSucc 1943),
     (30795188207616, 2916), (30787686694912, .negSucc 971), (30855083098112, 1944),
     (30795070996480, .negSucc 3887), (30787569483776, 1944), (30794953785344, 972),
     (30787452272640, .negSucc 971)]
   ,
    [(30863685328896, 0), (30803673227264, 0), (30863670677504, 1944),
     (30803658575872, .negSucc 1943), (30803541364736, 0), (30856169164800, .negSucc 1943),
     (30796157063168, 1944), (30796039852032, 0), (30863656026112, .negSucc 1943),
     (30803643924480, 2916), (30803526713344, .negSucc 971), (30856154513408, 1944),
     (30796142411776, .negSucc 3887), (30796025200640, 1944), (30788640899072, 972),
     (30788523687936, .negSucc 971)]
  )

/-- The rows [44, 88) of entry (4, 5) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_16_1 :
    pairTablesW weightEight (sevenCols51.getD 5 []) sevenMid51_16_0
      (((sevenCols51.getD 4 []).drop 44).take 44) = sevenMid51_16_1 := by
  decide +kernel

/-- The tables of entry (4, 5) of block 51. -/
def sevenTab51_16 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855229612032, 0), (30795217510400, 0), (30855214960640, 2160),
     (30795202859008, .negSucc 2159), (30787701346304, 0), (30855097749504, .negSucc 2159),
     (30795085647872, 2160), (30787584135168, 0), (30855200309248, .negSucc 2159),
     (30795188207616, 3240), (30787686694912, .negSucc 1079), (30855083098112, 2160),
     (30795070996480, .negSucc 4319), (30787569483776, 2160), (30794953785344, 1080),
     (30787452272640, .negSucc 1079)]
   ,
    [(30863685328896, 0), (30803673227264, 0), (30863670677504, 2160),
     (30803658575872, .negSucc 2159), (30803541364736, 0), (30856169164800, .negSucc 2159),
     (30796157063168, 2160), (30796039852032, 0), (30863656026112, .negSucc 2159),
     (30803643924480, 3240), (30803526713344, .negSucc 1079), (30856154513408, 2160),
     (30796142411776, .negSucc 4319), (30796025200640, 2160), (30788640899072, 1080),
     (30788523687936, .negSucc 1079)]
  )

/-- The rows from 88 on of entry (4, 5) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_16_2 :
    pairTablesW weightEight (sevenCols51.getD 5 []) sevenMid51_16_1
      ((sevenCols51.getD 4 []).drop 88) = sevenTab51_16 := by
  decide +kernel

/-- The entries of block 51, part 16. -/
def sevenEntries51_16 : List SixEntry := [(4, 5, sevenTab51_16.1, sevenTab51_16.2)]

/-- The tables of entry (4, 5) of block 51, from its pieces of rows. -/
theorem sevenEntries51_16_ok :
    sevenEntries51_16.all (entryOkW weightEight sevenCols51) = true := by
  have h2 := sevenPiece51_16_2
  have h1 := (pairTablesW_drop_step 88 rfl sevenPiece51_16_1).trans h2
  have h0 := (pairTablesW_drop_step 44 rfl sevenPiece51_16_0).trans h1
  exact entries_single_ok h0

/-- The tables of entry (5, 5) of block 51 over the rows [0, 44). -/
def sevenMid51_17_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923814871040, 210), (30863802769408, .negSucc 419), (30803790667776, 210),
     (30923800219648, .negSucc 29), (30863788118016, 840), (30803776016384, .negSucc 809),
     (30856286605312, .negSucc 659), (30796274503680, 660), (30863670906880, .negSucc 779),
     (30803658805248, 780), (30856169394176, 660), (30796157292544, .negSucc 659),
     (30923785568256, .negSucc 179), (30863773466624, 360), (30856271953920, .negSucc 119),
     (30796259852288, .negSucc 179), (30863656255488, 0), (30803644153856, .negSucc 359),
     (30856154742784, 120), (30796142641152, 480), (30803526942720, 180),
     (30796025430016, .negSucc 299), (30788758339584, 120), (30788641128448, .negSucc 239),
     (30788523917312, 120)]
   ,
    [(30923814871040, 210), (30863802769408, .negSucc 419), (30803790667776, 210),
     (30923800219648, .negSucc 29), (30863788118016, 840), (30803776016384, .negSucc 809),
     (30863670906880, .negSucc 659), (30803658805248, 660), (30856286605312, .negSucc 779),
     (30796274503680, 780), (30856169394176, 660), (30796157292544, .negSucc 659),
     (30923785568256, .negSucc 179), (30863773466624, 360), (30863656255488, .negSucc 119),
     (30803644153856, .negSucc 179), (30856271953920, 0), (30796259852288, .negSucc 359),
     (30856154742784, 120), (30796142641152, 480), (30788758339584, 180),
     (30788641128448, .negSucc 299), (30803526942720, 120), (30796025430016, .negSucc 239),
     (30788523917312, 120)]
  )

/-- The rows [0, 44) of entry (5, 5) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_17_0 :
    pairTablesW weightEight (sevenCols51.getD 5 []) ([], [])
      (((sevenCols51.getD 5 []).drop 0).take 44) = sevenMid51_17_0 := by
  decide +kernel

/-- The tables of entry (5, 5) of block 51 over the rows [0, 88). -/
def sevenMid51_17_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923814871040, 358), (30863802769408, .negSucc 715), (30803790667776, 358),
     (30923800219648, .negSucc 53), (30863788118016, 1432), (30803776016384, .negSucc 1377),
     (30856286605312, .negSucc 1127), (30796274503680, 1128), (30863670906880, .negSucc 1323),
     (30803658805248, 1324), (30856169394176, 1128), (30796157292544, .negSucc 1127),
     (30923785568256, .negSucc 303), (30863773466624, 608), (30856271953920, .negSucc 195),
     (30796259852288, .negSucc 313), (30863656255488, 0), (30803644153856, .negSucc 607),
     (30856154742784, 196), (30796142641152, 824), (30803526942720, 304),
     (30796025430016, .negSucc 509), (30788758339584, 206), (30788641128448, .negSucc 411),
     (30788523917312, 206)]
   ,
    [(30923814871040, 358), (30863802769408, .negSucc 715), (30803790667776, 358),
     (30923800219648, .negSucc 53), (30863788118016, 1432), (30803776016384, .negSucc 1377),
     (30863670906880, .negSucc 1127), (30803658805248, 1128), (30856286605312, .negSucc 1323),
     (30796274503680, 1324), (30856169394176, 1128), (30796157292544, .negSucc 1127),
     (30923785568256, .negSucc 303), (30863773466624, 608), (30863656255488, .negSucc 195),
     (30803644153856, .negSucc 313), (30856271953920, 0), (30796259852288, .negSucc 607),
     (30856154742784, 196), (30796142641152, 824), (30788758339584, 304),
     (30788641128448, .negSucc 509), (30803526942720, 206), (30796025430016, .negSucc 411),
     (30788523917312, 206)]
  )

/-- The rows [44, 88) of entry (5, 5) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_17_1 :
    pairTablesW weightEight (sevenCols51.getD 5 []) sevenMid51_17_0
      (((sevenCols51.getD 5 []).drop 44).take 44) = sevenMid51_17_1 := by
  decide +kernel

/-- The tables of entry (5, 5) of block 51 over the rows [0, 132). -/
def sevenMid51_17_2 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923814871040, 468), (30863802769408, .negSucc 935), (30803790667776, 468),
     (30923800219648, .negSucc 35), (30863788118016, 1872), (30803776016384, .negSucc 1835),
     (30856286605312, .negSucc 1439), (30796274503680, 1440), (30863670906880, .negSucc 1799),
     (30803658805248, 1800), (30856169394176, 1440), (30796157292544, .negSucc 1439),
     (30923785568256, .negSucc 431), (30863773466624, 864), (30856271953920, .negSucc 359),
     (30796259852288, .negSucc 323), (30863656255488, 0), (30803644153856, .negSucc 863),
     (30856154742784, 360), (30796142641152, 1008), (30803526942720, 432),
     (30796025430016, .negSucc 683), (30788758339584, 252), (30788641128448, .negSucc 503),
     (30788523917312, 252)]
   ,
    [(30923814871040, 468), (30863802769408, .negSucc 935), (30803790667776, 468),
     (30923800219648, .negSucc 35), (30863788118016, 1872), (30803776016384, .negSucc 1835),
     (30863670906880, .negSucc 1439), (30803658805248, 1440), (30856286605312, .negSucc 1799),
     (30796274503680, 1800), (30856169394176, 1440), (30796157292544, .negSucc 1439),
     (30923785568256, .negSucc 431), (30863773466624, 864), (30863656255488, .negSucc 359),
     (30803644153856, .negSucc 323), (30856271953920, 0), (30796259852288, .negSucc 863),
     (30856154742784, 360), (30796142641152, 1008), (30788758339584, 432),
     (30788641128448, .negSucc 683), (30803526942720, 252), (30796025430016, .negSucc 503),
     (30788523917312, 252)]
  )

/-- The rows [88, 132) of entry (5, 5) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_17_2 :
    pairTablesW weightEight (sevenCols51.getD 5 []) sevenMid51_17_1
      (((sevenCols51.getD 5 []).drop 88).take 44) = sevenMid51_17_2 := by
  decide +kernel

/-- The tables of entry (5, 5) of block 51 over the rows [0, 176). -/
def sevenMid51_17_3 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923814871040, 644), (30863802769408, .negSucc 1287), (30803790667776, 644),
     (30923800219648, .negSucc 203), (30863788118016, 2576), (30803776016384, .negSucc 2371),
     (30856286605312, .negSucc 2135), (30796274503680, 2136), (30863670906880, .negSucc 2167),
     (30803658805248, 2168), (30856169394176, 2136), (30796157292544, .negSucc 2135),
     (30923785568256, .negSucc 439), (30863773466624, 880), (30856271953920, .negSucc 31),
     (30796259852288, .negSucc 831), (30863656255488, 0), (30803644153856, .negSucc 879),
     (30856154742784, 32), (30796142641152, 1696), (30803526942720, 440),
     (30796025430016, .negSucc 863), (30788758339584, 424), (30788641128448, .negSucc 847),
     (30788523917312, 424)]
   ,
    [(30923814871040, 644), (30863802769408, .negSucc 1287), (30803790667776, 644),
     (30923800219648, .negSucc 203), (30863788118016, 2576), (30803776016384, .negSucc 2371),
     (30863670906880, .negSucc 2135), (30803658805248, 2136), (30856286605312, .negSucc 2167),
     (30796274503680, 2168), (30856169394176, 2136), (30796157292544, .negSucc 2135),
     (30923785568256, .negSucc 439), (30863773466624, 880), (30863656255488, .negSucc 31),
     (30803644153856, .negSucc 831), (30856271953920, 0), (30796259852288, .negSucc 879),
     (30856154742784, 32), (30796142641152, 1696), (30788758339584, 440),
     (30788641128448, .negSucc 863), (30803526942720, 424), (30796025430016, .negSucc 847),
     (30788523917312, 424)]
  )

/-- The rows [132, 176) of entry (5, 5) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_17_3 :
    pairTablesW weightEight (sevenCols51.getD 5 []) sevenMid51_17_2
      (((sevenCols51.getD 5 []).drop 132).take 44) = sevenMid51_17_3 := by
  decide +kernel

/-- The tables of entry (5, 5) of block 51. -/
def sevenTab51_17 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923814871040, 648), (30863802769408, .negSucc 1295), (30803790667776, 648),
     (30923800219648, .negSucc 215), (30863788118016, 2592), (30803776016384, .negSucc 2375),
     (30856286605312, .negSucc 2159), (30796274503680, 2160), (30863670906880, .negSucc 2159),
     (30803658805248, 2160), (30856169394176, 2160), (30796157292544, .negSucc 2159),
     (30923785568256, .negSucc 431), (30863773466624, 864), (30856271953920, 0),
     (30796259852288, .negSucc 863), (30863656255488, 0), (30803644153856, .negSucc 863),
     (30856154742784, 0), (30796142641152, 1728), (30803526942720, 432),
     (30796025430016, .negSucc 863), (30788758339584, 432), (30788641128448, .negSucc 863),
     (30788523917312, 432)]
   ,
    [(30923814871040, 648), (30863802769408, .negSucc 1295), (30803790667776, 648),
     (30923800219648, .negSucc 215), (30863788118016, 2592), (30803776016384, .negSucc 2375),
     (30863670906880, .negSucc 2159), (30803658805248, 2160), (30856286605312, .negSucc 2159),
     (30796274503680, 2160), (30856169394176, 2160), (30796157292544, .negSucc 2159),
     (30923785568256, .negSucc 431), (30863773466624, 864), (30863656255488, 0),
     (30803644153856, .negSucc 863), (30856271953920, 0), (30796259852288, .negSucc 863),
     (30856154742784, 0), (30796142641152, 1728), (30788758339584, 432),
     (30788641128448, .negSucc 863), (30803526942720, 432), (30796025430016, .negSucc 863),
     (30788523917312, 432)]
  )

/-- The rows from 176 on of entry (5, 5) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_17_4 :
    pairTablesW weightEight (sevenCols51.getD 5 []) sevenMid51_17_3
      ((sevenCols51.getD 5 []).drop 176) = sevenTab51_17 := by
  decide +kernel

/-- The entries of block 51, part 17. -/
def sevenEntries51_17 : List SixEntry := [(5, 5, sevenTab51_17.1, sevenTab51_17.2)]

/-- The tables of entry (5, 5) of block 51, from its pieces of rows. -/
theorem sevenEntries51_17_ok :
    sevenEntries51_17.all (entryOkW weightEight sevenCols51) = true := by
  have h4 := sevenPiece51_17_4
  have h3 := (pairTablesW_drop_step 176 rfl sevenPiece51_17_3).trans h4
  have h2 := (pairTablesW_drop_step 132 rfl sevenPiece51_17_2).trans h3
  have h1 := (pairTablesW_drop_step 88 rfl sevenPiece51_17_1).trans h2
  have h0 := (pairTablesW_drop_step 44 rfl sevenPiece51_17_0).trans h1
  exact entries_single_ok h0

/-- The entries of block 51, part 18. -/
def sevenEntries51_18 : List SixEntry :=
  [
    (0, 6,
      [(30786610864128, 2160), (30786493652992, .negSucc 3239), (30786376441856, 1080),
       (30786596212736, .negSucc 2159), (30786479001600, 2160), (30786464350208, 1080),
       (30786347139072, .negSucc 1079), (30786361790464, 0)]
     ,
      [(30803526426624, 2160), (30796024913920, .negSucc 3239), (30788523401216, 1080),
       (30803511775232, .negSucc 2159), (30796010262528, 2160), (30795995611136, 1080),
       (30788494098432, .negSucc 1079), (30788508749824, 0)]
     )
  ]

/-- The tables of the entries of block 51, part 18; evaluated by the kernel. -/
theorem sevenEntries51_18_ok :
    sevenEntries51_18.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The tables of entry (1, 6) of block 51 over the rows [0, 45). -/
def sevenMid51_19_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855196123136, 2880), (30795184021504, 1440), (30855078912000, .negSucc 2159),
     (30795066810368, .negSucc 4319), (30794949599232, 2160), (30855181471744, .negSucc 2879),
     (30787667857408, .negSucc 1439), (30855064260608, 1440), (30795052158976, 1440),
     (30787550646272, 1440), (30855049609216, 720), (30787535994880, 1440),
     (30794920296448, .negSucc 719), (30787418783744, .negSucc 1439), (30794934947840, 0),
     (30787433435136, 0)]
   ,
    [(30863655968768, 2880), (30803643867136, 1440), (30856154456064, .negSucc 2159),
     (30796142354432, .negSucc 4319), (30788640841728, 2160), (30863641317376, .negSucc 2879),
     (30803512004608, .negSucc 1439), (30856139804672, 1440), (30796127703040, 1440),
     (30796010491904, 1440), (30856125153280, 720), (30795995840512, 1440),
     (30788611538944, .negSucc 719), (30788494327808, .negSucc 1439), (30788626190336, 0),
     (30788508979200, 0)]
  )

/-- The rows [0, 45) of entry (1, 6) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_19_0 :
    pairTablesW weightEight (sevenCols51.getD 6 []) ([], [])
      (((sevenCols51.getD 1 []).drop 0).take 45) = sevenMid51_19_0 := by
  decide +kernel

/-- The tables of entry (1, 6) of block 51 over the rows [0, 90). -/
def sevenMid51_19_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855196123136, 3960), (30795184021504, 1980), (30855078912000, .negSucc 2969),
     (30795066810368, .negSucc 5939), (30794949599232, 2970), (30855181471744, .negSucc 3959),
     (30787667857408, .negSucc 1979), (30855064260608, 1980), (30795052158976, 1980),
     (30787550646272, 1980), (30855049609216, 990), (30787535994880, 1980),
     (30794920296448, .negSucc 989), (30787418783744, .negSucc 1979), (30794934947840, 0),
     (30787433435136, 0)]
   ,
    [(30863655968768, 3960), (30803643867136, 1980), (30856154456064, .negSucc 2969),
     (30796142354432, .negSucc 5939), (30788640841728, 2970), (30863641317376, .negSucc 3959),
     (30803512004608, .negSucc 1979), (30856139804672, 1980), (30796127703040, 1980),
     (30796010491904, 1980), (30856125153280, 990), (30795995840512, 1980),
     (30788611538944, .negSucc 989), (30788494327808, .negSucc 1979), (30788626190336, 0),
     (30788508979200, 0)]
  )

/-- The rows [45, 90) of entry (1, 6) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_19_1 :
    pairTablesW weightEight (sevenCols51.getD 6 []) sevenMid51_19_0
      (((sevenCols51.getD 1 []).drop 45).take 45) = sevenMid51_19_1 := by
  decide +kernel

/-- The tables of entry (1, 6) of block 51. -/
def sevenTab51_19 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855196123136, 4320), (30795184021504, 2160), (30855078912000, .negSucc 3239),
     (30795066810368, .negSucc 6479), (30794949599232, 3240), (30855181471744, .negSucc 4319),
     (30787667857408, .negSucc 2159), (30855064260608, 2160), (30795052158976, 2160),
     (30787550646272, 2160), (30855049609216, 1080), (30787535994880, 2160),
     (30794920296448, .negSucc 1079), (30787418783744, .negSucc 2159), (30794934947840, 0),
     (30787433435136, 0)]
   ,
    [(30863655968768, 4320), (30803643867136, 2160), (30856154456064, .negSucc 3239),
     (30796142354432, .negSucc 6479), (30788640841728, 3240), (30863641317376, .negSucc 4319),
     (30803512004608, .negSucc 2159), (30856139804672, 2160), (30796127703040, 2160),
     (30796010491904, 2160), (30856125153280, 1080), (30795995840512, 2160),
     (30788611538944, .negSucc 1079), (30788494327808, .negSucc 2159), (30788626190336, 0),
     (30788508979200, 0)]
  )

/-- The rows from 90 on of entry (1, 6) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_19_2 :
    pairTablesW weightEight (sevenCols51.getD 6 []) sevenMid51_19_1
      ((sevenCols51.getD 1 []).drop 90) = sevenTab51_19 := by
  decide +kernel

/-- The entries of block 51, part 19. -/
def sevenEntries51_19 : List SixEntry := [(1, 6, sevenTab51_19.1, sevenTab51_19.2)]

/-- The tables of entry (1, 6) of block 51, from its pieces of rows. -/
theorem sevenEntries51_19_ok :
    sevenEntries51_19.all (entryOkW weightEight sevenCols51) = true := by
  have h2 := sevenPiece51_19_2
  have h1 := (pairTablesW_drop_step 90 rfl sevenPiece51_19_1).trans h2
  have h0 := (pairTablesW_drop_step 45 rfl sevenPiece51_19_0).trans h1
  exact entries_single_ok h0

/-- The tables of entry (2, 6) of block 51 over the rows [0, 45). -/
def sevenMid51_20_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923781382144, 1470), (30863769280512, 2940), (30863652069376, .negSucc 4409),
     (30803639967744, .negSucc 2204), (30803522756608, 2205), (30923766730752, .negSucc 1469),
     (30856253116416, .negSucc 2939), (30863637417984, 1470), (30856135905280, 1470),
     (30796123803648, 1470), (30856121253888, 1470), (30788607639552, 735),
     (30795991941120, .negSucc 1469), (30788490428416, .negSucc 734), (30803508105216, 0),
     (30796006592512, 0)]
   ,
    [(30923785510912, 1470), (30863773409280, 2940), (30856271896576, .negSucc 4409),
     (30796259794944, .negSucc 2204), (30788758282240, 2205), (30923770859520, .negSucc 1469),
     (30863641546752, .negSucc 2939), (30856257245184, 1470), (30856140034048, 1470),
     (30796127932416, 1470), (30856125382656, 1470), (30795996069888, 735),
     (30788611768320, .negSucc 1469), (30788494557184, .negSucc 734), (30788743630848, 0),
     (30788626419712, 0)]
  )

/-- The rows [0, 45) of entry (2, 6) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_20_0 :
    pairTablesW weightEight (sevenCols51.getD 6 []) ([], [])
      (((sevenCols51.getD 2 []).drop 0).take 45) = sevenMid51_20_0 := by
  decide +kernel

/-- The tables of entry (2, 6) of block 51 over the rows [0, 90). -/
def sevenMid51_20_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923781382144, 1980), (30863769280512, 3960), (30863652069376, .negSucc 5939),
     (30803639967744, .negSucc 2969), (30803522756608, 2970), (30923766730752, .negSucc 1979),
     (30856253116416, .negSucc 3959), (30863637417984, 1980), (30856135905280, 1980),
     (30796123803648, 1980), (30856121253888, 1980), (30788607639552, 990),
     (30795991941120, .negSucc 1979), (30788490428416, .negSucc 989), (30803508105216, 0),
     (30796006592512, 0)]
   ,
    [(30923785510912, 1980), (30863773409280, 3960), (30856271896576, .negSucc 5939),
     (30796259794944, .negSucc 2969), (30788758282240, 2970), (30923770859520, .negSucc 1979),
     (30863641546752, .negSucc 3959), (30856257245184, 1980), (30856140034048, 1980),
     (30796127932416, 1980), (30856125382656, 1980), (30795996069888, 990),
     (30788611768320, .negSucc 1979), (30788494557184, .negSucc 989), (30788743630848, 0),
     (30788626419712, 0)]
  )

/-- The rows [45, 90) of entry (2, 6) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_20_1 :
    pairTablesW weightEight (sevenCols51.getD 6 []) sevenMid51_20_0
      (((sevenCols51.getD 2 []).drop 45).take 45) = sevenMid51_20_1 := by
  decide +kernel

/-- The tables of entry (2, 6) of block 51. -/
def sevenTab51_20 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923781382144, 2160), (30863769280512, 4320), (30863652069376, .negSucc 6479),
     (30803639967744, .negSucc 3239), (30803522756608, 3240), (30923766730752, .negSucc 2159),
     (30856253116416, .negSucc 4319), (30863637417984, 2160), (30856135905280, 2160),
     (30796123803648, 2160), (30856121253888, 2160), (30788607639552, 1080),
     (30795991941120, .negSucc 2159), (30788490428416, .negSucc 1079), (30803508105216, 0),
     (30796006592512, 0)]
   ,
    [(30923785510912, 2160), (30863773409280, 4320), (30856271896576, .negSucc 6479),
     (30796259794944, .negSucc 3239), (30788758282240, 3240), (30923770859520, .negSucc 2159),
     (30863641546752, .negSucc 4319), (30856257245184, 2160), (30856140034048, 2160),
     (30796127932416, 2160), (30856125382656, 2160), (30795996069888, 1080),
     (30788611768320, .negSucc 2159), (30788494557184, .negSucc 1079), (30788743630848, 0),
     (30788626419712, 0)]
  )

/-- The rows from 90 on of entry (2, 6) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_20_2 :
    pairTablesW weightEight (sevenCols51.getD 6 []) sevenMid51_20_1
      ((sevenCols51.getD 2 []).drop 90) = sevenTab51_20 := by
  decide +kernel

/-- The entries of block 51, part 20. -/
def sevenEntries51_20 : List SixEntry := [(2, 6, sevenTab51_20.1, sevenTab51_20.2)]

/-- The tables of entry (2, 6) of block 51, from its pieces of rows. -/
theorem sevenEntries51_20_ok :
    sevenEntries51_20.all (entryOkW weightEight sevenCols51) = true := by
  have h2 := sevenPiece51_20_2
  have h1 := (pairTablesW_drop_step 90 rfl sevenPiece51_20_1).trans h2
  have h0 := (pairTablesW_drop_step 45 rfl sevenPiece51_20_0).trans h1
  exact entries_single_ok h0

end DepolarizingThreshold
