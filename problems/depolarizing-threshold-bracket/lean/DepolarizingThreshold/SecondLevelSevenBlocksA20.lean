import DepolarizingThreshold.SecondLevelSevenBlocksA19
import DepolarizingThreshold.SecondLevelBaseSplit

/-! Blocks of the second-level law on 7 uses with their checks, evaluated by the kernel on the
fixed tables: the shape, the diagonally dominant remainders of both frames and the tables of the
entries (pairs of columns, keys in base 8). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The tables of entry (7, 7) of block 51 over the rows [0, 44). -/
def sevenMid51_32_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992517570560, 221), (30932505468928, .negSucc 441), (30872493367296, 221),
     (30992502919168, 782), (30932490817536, .negSucc 781), (30924989304832, .negSucc 645),
     (30864977203200, 646), (30932373606400, .negSucc 781), (30872361504768, 782),
     (30924872093696, .negSucc 118), (30864859992064, 884), (30804847890432, .negSucc 764),
     (30992488267776, 170), (30924974653440, .negSucc 271), (30932358955008, .negSucc 339),
     (30924857442304, .negSucc 135), (30864845340672, 680), (30872229642240, 170),
     (30864728129536, 136), (30804716027904, .negSucc 407), (30857461039104, 102),
     (30857343827968, 0), (30797331726336, .negSucc 203), (30857226616832, .negSucc 101),
     (30797214515200, 204)]
   ,
    [(30992517570560, 221), (30932505468928, .negSucc 441), (30872493367296, 221),
     (30992502919168, 782), (30932490817536, .negSucc 781), (30932373606400, .negSucc 645),
     (30872361504768, 646), (30924989304832, .negSucc 781), (30864977203200, 782),
     (30924872093696, .negSucc 118), (30864859992064, 884), (30804847890432, .negSucc 764),
     (30992488267776, 170), (30932358955008, .negSucc 271), (30924974653440, .negSucc 339),
     (30924857442304, .negSucc 135), (30864845340672, 680), (30857461039104, 170),
     (30857343827968, 136), (30797331726336, .negSucc 407), (30872229642240, 102),
     (30864728129536, 0), (30804716027904, .negSucc 203), (30857226616832, .negSucc 101),
     (30797214515200, 204)]
  )

/-- The rows [0, 44) of entry (7, 7) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_32_0 :
    pairTablesW weightEight (sevenCols51.getD 7 []) ([], [])
      (((sevenCols51.getD 7 []).drop 0).take 44) = sevenMid51_32_0 := by
  decide +kernel

/-- The tables of entry (7, 7) of block 51 over the rows [0, 88). -/
def sevenMid51_32_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992517570560, 424), (30932505468928, .negSucc 847), (30872493367296, 424),
     (30992502919168, 1512), (30932490817536, .negSucc 1511), (30924989304832, .negSucc 1215),
     (30864977203200, 1216), (30932373606400, .negSucc 1511), (30872361504768, 1512),
     (30924872093696, .negSucc 239), (30864859992064, 1696), (30804847890432, .negSucc 1455),
     (30992488267776, 332), (30924974653440, .negSucc 515), (30932358955008, .negSucc 663),
     (30924857442304, .negSucc 295), (30864845340672, 1328), (30872229642240, 332),
     (30864728129536, 296), (30804716027904, .negSucc 811), (30857461039104, 184),
     (30857343827968, 0), (30797331726336, .negSucc 367), (30857226616832, .negSucc 183),
     (30797214515200, 368)]
   ,
    [(30992517570560, 424), (30932505468928, .negSucc 847), (30872493367296, 424),
     (30992502919168, 1512), (30932490817536, .negSucc 1511), (30932373606400, .negSucc 1215),
     (30872361504768, 1216), (30924989304832, .negSucc 1511), (30864977203200, 1512),
     (30924872093696, .negSucc 239), (30864859992064, 1696), (30804847890432, .negSucc 1455),
     (30992488267776, 332), (30932358955008, .negSucc 515), (30924974653440, .negSucc 663),
     (30924857442304, .negSucc 295), (30864845340672, 1328), (30857461039104, 332),
     (30857343827968, 296), (30797331726336, .negSucc 811), (30872229642240, 184),
     (30864728129536, 0), (30804716027904, .negSucc 367), (30857226616832, .negSucc 183),
     (30797214515200, 368)]
  )

/-- The rows [44, 88) of entry (7, 7) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_32_1 :
    pairTablesW weightEight (sevenCols51.getD 7 []) sevenMid51_32_0
      (((sevenCols51.getD 7 []).drop 44).take 44) = sevenMid51_32_1 := by
  decide +kernel

/-- The tables of entry (7, 7) of block 51 over the rows [0, 132). -/
def sevenMid51_32_2 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992517570560, 510), (30932505468928, .negSucc 1019), (30872493367296, 510),
     (30992502919168, 1794), (30932490817536, .negSucc 1793), (30924989304832, .negSucc 1511),
     (30864977203200, 1512), (30932373606400, .negSucc 1793), (30872361504768, 1794),
     (30924872093696, .negSucc 263), (30864859992064, 2040), (30804847890432, .negSucc 1775),
     (30992488267776, 387), (30924974653440, .negSucc 632), (30932358955008, .negSucc 773),
     (30924857442304, .negSucc 281), (30864845340672, 1548), (30872229642240, 387),
     (30864728129536, 282), (30804716027904, .negSucc 914), (30857461039104, 246),
     (30857343827968, 0), (30797331726336, .negSucc 491), (30857226616832, .negSucc 245),
     (30797214515200, 492)]
   ,
    [(30992517570560, 510), (30932505468928, .negSucc 1019), (30872493367296, 510),
     (30992502919168, 1794), (30932490817536, .negSucc 1793), (30932373606400, .negSucc 1511),
     (30872361504768, 1512), (30924989304832, .negSucc 1793), (30864977203200, 1794),
     (30924872093696, .negSucc 263), (30864859992064, 2040), (30804847890432, .negSucc 1775),
     (30992488267776, 387), (30932358955008, .negSucc 632), (30924974653440, .negSucc 773),
     (30924857442304, .negSucc 281), (30864845340672, 1548), (30857461039104, 387),
     (30857343827968, 282), (30797331726336, .negSucc 914), (30872229642240, 246),
     (30864728129536, 0), (30804716027904, .negSucc 491), (30857226616832, .negSucc 245),
     (30797214515200, 492)]
  )

/-- The rows [88, 132) of entry (7, 7) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_32_2 :
    pairTablesW weightEight (sevenCols51.getD 7 []) sevenMid51_32_1
      (((sevenCols51.getD 7 []).drop 88).take 44) = sevenMid51_32_2 := by
  decide +kernel

/-- The tables of entry (7, 7) of block 51 over the rows [0, 176). -/
def sevenMid51_32_3 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992517570560, 620), (30932505468928, .negSucc 1239), (30872493367296, 620),
     (30992502919168, 2102), (30932490817536, .negSucc 2101), (30924989304832, .negSucc 1995),
     (30864977203200, 1996), (30932373606400, .negSucc 2101), (30872361504768, 2102),
     (30924872093696, .negSucc 241), (30864859992064, 2480), (30804847890432, .negSucc 2237),
     (30992488267776, 431), (30924974653440, .negSucc 808), (30932358955008, .negSucc 861),
     (30924857442304, .negSucc 105), (30864845340672, 1724), (30872229642240, 431),
     (30864728129536, 106), (30804716027904, .negSucc 914), (30857461039104, 378),
     (30857343827968, 0), (30797331726336, .negSucc 755), (30857226616832, .negSucc 377),
     (30797214515200, 756)]
   ,
    [(30992517570560, 620), (30932505468928, .negSucc 1239), (30872493367296, 620),
     (30992502919168, 2102), (30932490817536, .negSucc 2101), (30932373606400, .negSucc 1995),
     (30872361504768, 1996), (30924989304832, .negSucc 2101), (30864977203200, 2102),
     (30924872093696, .negSucc 241), (30864859992064, 2480), (30804847890432, .negSucc 2237),
     (30992488267776, 431), (30932358955008, .negSucc 808), (30924974653440, .negSucc 861),
     (30924857442304, .negSucc 105), (30864845340672, 1724), (30857461039104, 431),
     (30857343827968, 106), (30797331726336, .negSucc 914), (30872229642240, 378),
     (30864728129536, 0), (30804716027904, .negSucc 755), (30857226616832, .negSucc 377),
     (30797214515200, 756)]
  )

/-- The rows [132, 176) of entry (7, 7) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_32_3 :
    pairTablesW weightEight (sevenCols51.getD 7 []) sevenMid51_32_2
      (((sevenCols51.getD 7 []).drop 132).take 44) = sevenMid51_32_3 := by
  decide +kernel

/-- The tables of entry (7, 7) of block 51. -/
def sevenTab51_32 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992517570560, 648), (30932505468928, .negSucc 1295), (30872493367296, 648),
     (30992502919168, 2160), (30932490817536, .negSucc 2159), (30924989304832, .negSucc 2159),
     (30864977203200, 2160), (30932373606400, .negSucc 2159), (30872361504768, 2160),
     (30924872093696, .negSucc 215), (30864859992064, 2592), (30804847890432, .negSucc 2375),
     (30992488267776, 432), (30924974653440, .negSucc 863), (30932358955008, .negSucc 863),
     (30924857442304, 0), (30864845340672, 1728), (30872229642240, 432), (30864728129536, 0),
     (30804716027904, .negSucc 863), (30857461039104, 432), (30857343827968, 0),
     (30797331726336, .negSucc 863), (30857226616832, .negSucc 431), (30797214515200, 864)]
   ,
    [(30992517570560, 648), (30932505468928, .negSucc 1295), (30872493367296, 648),
     (30992502919168, 2160), (30932490817536, .negSucc 2159), (30932373606400, .negSucc 2159),
     (30872361504768, 2160), (30924989304832, .negSucc 2159), (30864977203200, 2160),
     (30924872093696, .negSucc 215), (30864859992064, 2592), (30804847890432, .negSucc 2375),
     (30992488267776, 432), (30932358955008, .negSucc 863), (30924974653440, .negSucc 863),
     (30924857442304, 0), (30864845340672, 1728), (30857461039104, 432), (30857343827968, 0),
     (30797331726336, .negSucc 863), (30872229642240, 432), (30864728129536, 0),
     (30804716027904, .negSucc 863), (30857226616832, .negSucc 431), (30797214515200, 864)]
  )

/-- The rows from 176 on of entry (7, 7) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_32_4 :
    pairTablesW weightEight (sevenCols51.getD 7 []) sevenMid51_32_3
      ((sevenCols51.getD 7 []).drop 176) = sevenTab51_32 := by
  decide +kernel

/-- The entries of block 51, part 32. -/
def sevenEntries51_32 : List SixEntry := [(7, 7, sevenTab51_32.1, sevenTab51_32.2)]

/-- The tables of entry (7, 7) of block 51, from its pieces of rows. -/
theorem sevenEntries51_32_ok :
    sevenEntries51_32.all (entryOkW weightEight sevenCols51) = true := by
  have h4 := sevenPiece51_32_4
  have h3 := (pairTablesW_drop_step 176 rfl sevenPiece51_32_3).trans h4
  have h2 := (pairTablesW_drop_step 132 rfl sevenPiece51_32_2).trans h3
  have h1 := (pairTablesW_drop_step 88 rfl sevenPiece51_32_1).trans h2
  have h0 := (pairTablesW_drop_step 44 rfl sevenPiece51_32_0).trans h1
  exact entries_single_ok h0

/-- The entries of block 51, part 33. -/
def sevenEntries51_33 : List SixEntry :=
  [
    (0, 8,
      [(30786728304640, 1080), (30786611093504, .negSucc 1079), (30786596442112, .negSucc 2159),
       (30786479230976, 2160), (30786464579584, 1080), (30786347368448, .negSucc 1079),
       (30786493882368, 0), (30786362019840, 0)]
     ,
      [(30812099584000, 1080), (30804598071296, .negSucc 1079), (30804583419904, .negSucc 2159),
       (30797081907200, 2160), (30797067255808, 1080), (30789565743104, .negSucc 1079),
       (30797096558592, 0), (30789580394496, 0)]
     )
  ]

/-- The tables of the entries of block 51, part 33; evaluated by the kernel. -/
theorem sevenEntries51_33_ok :
    sevenEntries51_33.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The tables of entry (1, 8) of block 51 over the rows [0, 44). -/
def sevenMid51_34_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855313563648, 2148), (30855196352512, .negSucc 1431), (30795184250880, .negSucc 715),
     (30855181701120, .negSucc 2863), (30787668086784, .negSucc 1431), (30855064489984, 1432),
     (30795052388352, 1432), (30787550875648, 1432), (30855049838592, 716),
     (30787536224256, 1432), (30794920525824, .negSucc 715), (30787419013120, .negSucc 1431),
     (30855079141376, 0), (30795067039744, 0), (30794935177216, 0), (30787433664512, 0)]
   ,
    [(30872229126144, 2148), (30864727613440, .negSucc 1431), (30804715511808, .negSucc 715),
     (30864712962048, .negSucc 2863), (30804583649280, .negSucc 1431), (30857211449344, 1432),
     (30797199347712, 1432), (30797082136576, 1432), (30857196797952, 716),
     (30797067485184, 1432), (30789683183616, .negSucc 715), (30789565972480, .negSucc 1431),
     (30857226100736, 0), (30797213999104, 0), (30789697835008, 0), (30789580623872, 0)]
  )

/-- The rows [0, 44) of entry (1, 8) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_34_0 :
    pairTablesW weightEight (sevenCols51.getD 8 []) ([], [])
      (((sevenCols51.getD 1 []).drop 0).take 44) = sevenMid51_34_0 := by
  decide +kernel

/-- The tables of entry (1, 8) of block 51 over the rows [0, 88). -/
def sevenMid51_34_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855313563648, 2916), (30855196352512, .negSucc 1943), (30795184250880, .negSucc 971),
     (30855181701120, .negSucc 3887), (30787668086784, .negSucc 1943), (30855064489984, 1944),
     (30795052388352, 1944), (30787550875648, 1944), (30855049838592, 972),
     (30787536224256, 1944), (30794920525824, .negSucc 971), (30787419013120, .negSucc 1943),
     (30855079141376, 0), (30795067039744, 0), (30794935177216, 0), (30787433664512, 0)]
   ,
    [(30872229126144, 2916), (30864727613440, .negSucc 1943), (30804715511808, .negSucc 971),
     (30864712962048, .negSucc 3887), (30804583649280, .negSucc 1943), (30857211449344, 1944),
     (30797199347712, 1944), (30797082136576, 1944), (30857196797952, 972),
     (30797067485184, 1944), (30789683183616, .negSucc 971), (30789565972480, .negSucc 1943),
     (30857226100736, 0), (30797213999104, 0), (30789697835008, 0), (30789580623872, 0)]
  )

/-- The rows [44, 88) of entry (1, 8) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_34_1 :
    pairTablesW weightEight (sevenCols51.getD 8 []) sevenMid51_34_0
      (((sevenCols51.getD 1 []).drop 44).take 44) = sevenMid51_34_1 := by
  decide +kernel

/-- The tables of entry (1, 8) of block 51. -/
def sevenTab51_34 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855313563648, 3240), (30855196352512, .negSucc 2159), (30795184250880, .negSucc 1079),
     (30855181701120, .negSucc 4319), (30787668086784, .negSucc 2159), (30855064489984, 2160),
     (30795052388352, 2160), (30787550875648, 2160), (30855049838592, 1080),
     (30787536224256, 2160), (30794920525824, .negSucc 1079), (30787419013120, .negSucc 2159),
     (30855079141376, 0), (30795067039744, 0), (30794935177216, 0), (30787433664512, 0)]
   ,
    [(30872229126144, 3240), (30864727613440, .negSucc 2159), (30804715511808, .negSucc 1079),
     (30864712962048, .negSucc 4319), (30804583649280, .negSucc 2159), (30857211449344, 2160),
     (30797199347712, 2160), (30797082136576, 2160), (30857196797952, 1080),
     (30797067485184, 2160), (30789683183616, .negSucc 1079), (30789565972480, .negSucc 2159),
     (30857226100736, 0), (30797213999104, 0), (30789697835008, 0), (30789580623872, 0)]
  )

/-- The rows from 88 on of entry (1, 8) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_34_2 :
    pairTablesW weightEight (sevenCols51.getD 8 []) sevenMid51_34_1
      ((sevenCols51.getD 1 []).drop 88) = sevenTab51_34 := by
  decide +kernel

/-- The entries of block 51, part 34. -/
def sevenEntries51_34 : List SixEntry := [(1, 8, sevenTab51_34.1, sevenTab51_34.2)]

/-- The tables of entry (1, 8) of block 51, from its pieces of rows. -/
theorem sevenEntries51_34_ok :
    sevenEntries51_34.all (entryOkW weightEight sevenCols51) = true := by
  have h2 := sevenPiece51_34_2
  have h1 := (pairTablesW_drop_step 88 rfl sevenPiece51_34_1).trans h2
  have h0 := (pairTablesW_drop_step 44 rfl sevenPiece51_34_0).trans h1
  exact entries_single_ok h0

/-- The tables of entry (2, 8) of block 51 over the rows [0, 44). -/
def sevenMid51_35_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923898822656, 2178), (30923781611520, .negSucc 725), (30863769509888, .negSucc 1451),
     (30923766960128, .negSucc 1451), (30856253345792, .negSucc 2903), (30863637647360, 1452),
     (30856136134656, 1452), (30796124033024, 1452), (30856121483264, 1452),
     (30788607868928, 726), (30795992170496, .negSucc 1451), (30788490657792, .negSucc 725),
     (30863652298752, 0), (30796006821888, 0), (30803640197120, 0), (30803508334592, 0)]
   ,
    [(30932358668288, 2178), (30924857155584, .negSucc 725), (30864845053952, .negSucc 1451),
     (30924842504192, .negSucc 1451), (30864713191424, .negSucc 2903), (30857328889856, 1452),
     (30857211678720, 1452), (30797199577088, 1452), (30857197027328, 1452),
     (30797067714560, 726), (30789683412992, .negSucc 1451), (30789566201856, .negSucc 725),
     (30857343541248, 0), (30789698064384, 0), (30797331439616, 0), (30789815275520, 0)]
  )

/-- The rows [0, 44) of entry (2, 8) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_35_0 :
    pairTablesW weightEight (sevenCols51.getD 8 []) ([], [])
      (((sevenCols51.getD 2 []).drop 0).take 44) = sevenMid51_35_0 := by
  decide +kernel

/-- The tables of entry (2, 8) of block 51 over the rows [0, 88). -/
def sevenMid51_35_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923898822656, 2946), (30923781611520, .negSucc 981), (30863769509888, .negSucc 1963),
     (30923766960128, .negSucc 1963), (30856253345792, .negSucc 3927), (30863637647360, 1964),
     (30856136134656, 1964), (30796124033024, 1964), (30856121483264, 1964),
     (30788607868928, 982), (30795992170496, .negSucc 1963), (30788490657792, .negSucc 981),
     (30863652298752, 0), (30796006821888, 0), (30803640197120, 0), (30803508334592, 0)]
   ,
    [(30932358668288, 2946), (30924857155584, .negSucc 981), (30864845053952, .negSucc 1963),
     (30924842504192, .negSucc 1963), (30864713191424, .negSucc 3927), (30857328889856, 1964),
     (30857211678720, 1964), (30797199577088, 1964), (30857197027328, 1964),
     (30797067714560, 982), (30789683412992, .negSucc 1963), (30789566201856, .negSucc 981),
     (30857343541248, 0), (30789698064384, 0), (30797331439616, 0), (30789815275520, 0)]
  )

/-- The rows [44, 88) of entry (2, 8) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_35_1 :
    pairTablesW weightEight (sevenCols51.getD 8 []) sevenMid51_35_0
      (((sevenCols51.getD 2 []).drop 44).take 44) = sevenMid51_35_1 := by
  decide +kernel

/-- The tables of entry (2, 8) of block 51. -/
def sevenTab51_35 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923898822656, 3240), (30923781611520, .negSucc 1079), (30863769509888, .negSucc 2159),
     (30923766960128, .negSucc 2159), (30856253345792, .negSucc 4319), (30863637647360, 2160),
     (30856136134656, 2160), (30796124033024, 2160), (30856121483264, 2160),
     (30788607868928, 1080), (30795992170496, .negSucc 2159), (30788490657792, .negSucc 1079),
     (30863652298752, 0), (30796006821888, 0), (30803640197120, 0), (30803508334592, 0)]
   ,
    [(30932358668288, 3240), (30924857155584, .negSucc 1079), (30864845053952, .negSucc 2159),
     (30924842504192, .negSucc 2159), (30864713191424, .negSucc 4319), (30857328889856, 2160),
     (30857211678720, 2160), (30797199577088, 2160), (30857197027328, 2160),
     (30797067714560, 1080), (30789683412992, .negSucc 2159), (30789566201856, .negSucc 1079),
     (30857343541248, 0), (30789698064384, 0), (30797331439616, 0), (30789815275520, 0)]
  )

/-- The rows from 88 on of entry (2, 8) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_35_2 :
    pairTablesW weightEight (sevenCols51.getD 8 []) sevenMid51_35_1
      ((sevenCols51.getD 2 []).drop 88) = sevenTab51_35 := by
  decide +kernel

/-- The entries of block 51, part 35. -/
def sevenEntries51_35 : List SixEntry := [(2, 8, sevenTab51_35.1, sevenTab51_35.2)]

/-- The tables of entry (2, 8) of block 51, from its pieces of rows. -/
theorem sevenEntries51_35_ok :
    sevenEntries51_35.all (entryOkW weightEight sevenCols51) = true := by
  have h2 := sevenPiece51_35_2
  have h1 := (pairTablesW_drop_step 88 rfl sevenPiece51_35_1).trans h2
  have h0 := (pairTablesW_drop_step 44 rfl sevenPiece51_35_0).trans h1
  exact entries_single_ok h0

/-- The entries of block 51, part 36. -/
def sevenEntries51_36 : List SixEntry :=
  [
    (3, 8,
      [(30992484081664, 1080), (30932354768896, .negSucc 1079), (30924838604800, .negSucc 2159),
       (30864709292032, 2160), (30857193127936, 1080), (30797063815168, .negSucc 1079),
       (30872225456128, 0), (30804579979264, 0)]
     ,
      [(30992488210432, 1080), (30924974596096, .negSucc 1079), (30924842733568, .negSucc 2159),
       (30857329119232, 2160), (30857197256704, 1080), (30789683642368, .negSucc 1079),
       (30857460981760, 0), (30789815504896, 0)]
     )
  ]

/-- The tables of the entries of block 51, part 36; evaluated by the kernel. -/
theorem sevenEntries51_36_ok :
    sevenEntries51_36.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The tables of entry (4, 8) of block 51 over the rows [0, 44). -/
def sevenMid51_37_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855347052544, 271), (30795334950912, .negSucc 270), (30855332401152, 542),
     (30795320299520, 0), (30787818786816, .negSucc 541), (30855215190016, .negSucc 1083),
     (30795203088384, 542), (30787701575680, 542), (30855317749760, 0), (30787804135424, 0),
     (30855200538624, .negSucc 541), (30795188436992, 0), (30787686924288, 542),
     (30855083327488, 813), (30795071225856, .negSucc 270), (30787569713152, .negSucc 541)]
   ,
    [(30872258486272, 271), (30812246384640, .negSucc 270), (30872243834880, 542),
     (30812231733248, 0), (30812114522112, .negSucc 541), (30864742322176, .negSucc 1083),
     (30804730220544, 542), (30804613009408, 542), (30872229183488, 0), (30812099870720, 0),
     (30864727670784, .negSucc 541), (30804715569152, 0), (30804598358016, 542),
     (30857226158080, 813), (30797214056448, .negSucc 270), (30797096845312, .negSucc 541)]
  )

/-- The rows [0, 44) of entry (4, 8) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_37_0 :
    pairTablesW weightEight (sevenCols51.getD 8 []) ([], [])
      (((sevenCols51.getD 4 []).drop 0).take 44) = sevenMid51_37_0 := by
  decide +kernel

/-- The tables of entry (4, 8) of block 51 over the rows [0, 88). -/
def sevenMid51_37_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855347052544, 972), (30795334950912, .negSucc 971), (30855332401152, 1944),
     (30795320299520, 0), (30787818786816, .negSucc 1943), (30855215190016, .negSucc 3887),
     (30795203088384, 1944), (30787701575680, 1944), (30855317749760, 0), (30787804135424, 0),
     (30855200538624, .negSucc 1943), (30795188436992, 0), (30787686924288, 1944),
     (30855083327488, 2916), (30795071225856, .negSucc 971), (30787569713152, .negSucc 1943)]
   ,
    [(30872258486272, 972), (30812246384640, .negSucc 971), (30872243834880, 1944),
     (30812231733248, 0), (30812114522112, .negSucc 1943), (30864742322176, .negSucc 3887),
     (30804730220544, 1944), (30804613009408, 1944), (30872229183488, 0), (30812099870720, 0),
     (30864727670784, .negSucc 1943), (30804715569152, 0), (30804598358016, 1944),
     (30857226158080, 2916), (30797214056448, .negSucc 971), (30797096845312, .negSucc 1943)]
  )

/-- The rows [44, 88) of entry (4, 8) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_37_1 :
    pairTablesW weightEight (sevenCols51.getD 8 []) sevenMid51_37_0
      (((sevenCols51.getD 4 []).drop 44).take 44) = sevenMid51_37_1 := by
  decide +kernel

/-- The tables of entry (4, 8) of block 51. -/
def sevenTab51_37 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855347052544, 1080), (30795334950912, .negSucc 1079), (30855332401152, 2160),
     (30795320299520, 0), (30787818786816, .negSucc 2159), (30855215190016, .negSucc 4319),
     (30795203088384, 2160), (30787701575680, 2160), (30855317749760, 0), (30787804135424, 0),
     (30855200538624, .negSucc 2159), (30795188436992, 0), (30787686924288, 2160),
     (30855083327488, 3240), (30795071225856, .negSucc 1079), (30787569713152, .negSucc 2159)]
   ,
    [(30872258486272, 1080), (30812246384640, .negSucc 1079), (30872243834880, 2160),
     (30812231733248, 0), (30812114522112, .negSucc 2159), (30864742322176, .negSucc 4319),
     (30804730220544, 2160), (30804613009408, 2160), (30872229183488, 0), (30812099870720, 0),
     (30864727670784, .negSucc 2159), (30804715569152, 0), (30804598358016, 2160),
     (30857226158080, 3240), (30797214056448, .negSucc 1079), (30797096845312, .negSucc 2159)]
  )

/-- The rows from 88 on of entry (4, 8) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_37_2 :
    pairTablesW weightEight (sevenCols51.getD 8 []) sevenMid51_37_1
      ((sevenCols51.getD 4 []).drop 88) = sevenTab51_37 := by
  decide +kernel

/-- The entries of block 51, part 37. -/
def sevenEntries51_37 : List SixEntry := [(4, 8, sevenTab51_37.1, sevenTab51_37.2)]

/-- The tables of entry (4, 8) of block 51, from its pieces of rows. -/
theorem sevenEntries51_37_ok :
    sevenEntries51_37.all (entryOkW weightEight sevenCols51) = true := by
  have h2 := sevenPiece51_37_2
  have h1 := (pairTablesW_drop_step 88 rfl sevenPiece51_37_1).trans h2
  have h0 := (pairTablesW_drop_step 44 rfl sevenPiece51_37_0).trans h1
  exact entries_single_ok h0

end DepolarizingThreshold
