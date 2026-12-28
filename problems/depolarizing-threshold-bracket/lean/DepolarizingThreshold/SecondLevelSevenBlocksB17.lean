import DepolarizingThreshold.SecondLevelSevenBlocksB16
import DepolarizingThreshold.SecondLevelBaseSplit

/-! Blocks of the second-level law on 7 uses with their checks, evaluated by the kernel on the
fixed tables: the shape, the diagonally dominant remainders of both frames and the tables of the
entries (pairs of columns, keys in base 8). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The entries of block 49, part 102. -/
def sevenEntries49_102 : List SixEntry :=
  [
    (9, 15,
      [(30924049752064, 0), (30864037650432, 0), (30924035100672, 0), (30856521486336, 0),
       (30923917889536, 3000), (30863905787904, .negSucc 2999), (30856404275200, .negSucc 2999),
       (30796392173568, 3000), (30923903238144, 600), (30856389623808, .negSucc 1199),
       (30923786027008, 1800), (30863773925376, .negSucc 2399), (30856272412672, .negSucc 1199),
       (30796260311040, 2400), (30788876009472, 600), (30788758798336, .negSucc 599)]
     ,
      [(30940961185792, 0), (30880949084160, 0), (30940946534400, 0), (30880817221632, 0),
       (30933445021696, 3000), (30873432920064, .negSucc 2999), (30873315708928, .negSucc 2999),
       (30813303607296, 3000), (30933430370304, 600), (30873301057536, .negSucc 1199),
       (30925928857600, 1800), (30865916755968, .negSucc 2399), (30865799544832, .negSucc 1199),
       (30805787443200, 2400), (30813171744768, 600), (30805670232064, .negSucc 599)]
     )
  ]

/-- The tables of the entries of block 49, part 102; evaluated by the kernel. -/
theorem sevenEntries49_102_ok :
    sevenEntries49_102.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The tables of entry (10, 15) of block 49 over the rows [0, 80). -/
def sevenMid49_103_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30924049752064, 1765), (30864037650432, .negSucc 1764), (30924035100672, 2831),
     (30856521486336, .negSucc 2230), (30923917889536, 6722), (30863905787904, .negSucc 9552),
     (30856404275200, .negSucc 4257), (30796392173568, 6489), (30923903238144, 3742),
     (30856389623808, .negSucc 4320), (30923786027008, 1236), (30863773925376, .negSucc 4977),
     (30856272412672, .negSucc 5485), (30796260311040, 9807), (30788876009472, .negSucc 20),
     (30788758798336, 21)]
   ,
    [(30940961185792, 1765), (30880949084160, .negSucc 1764), (30940946534400, 2831),
     (30880817221632, .negSucc 2230), (30933445021696, 6722), (30873432920064, .negSucc 9552),
     (30873315708928, .negSucc 4257), (30813303607296, 6489), (30933430370304, 3742),
     (30873301057536, .negSucc 4320), (30925928857600, 1236), (30865916755968, .negSucc 4977),
     (30865799544832, .negSucc 5485), (30805787443200, 9807), (30813171744768, .negSucc 20),
     (30805670232064, 21)]
  )

/-- The rows [0, 80) of entry (10, 15) of block 49; evaluated by the kernel. -/
theorem sevenPiece49_103_0 :
    pairTablesW weightEight (sevenCols49.getD 15 []) ([], [])
      (((sevenCols49.getD 10 []).drop 0).take 80) = sevenMid49_103_0 := by
  decide +kernel

/-- The tables of entry (10, 15) of block 49 over the rows [0, 160). -/
def sevenMid49_103_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30924049752064, 2880), (30864037650432, .negSucc 2879), (30924035100672, 4320),
     (30856521486336, .negSucc 3839), (30923917889536, 8240), (30863905787904, .negSucc 12559),
     (30856404275200, .negSucc 3919), (30796392173568, 7760), (30923903238144, 5680),
     (30856389623808, .negSucc 5599), (30923786027008, 240), (30863773925376, .negSucc 5919),
     (30856272412672, .negSucc 7999), (30796260311040, 13600), (30788876009472, .negSucc 559),
     (30788758798336, 560)]
   ,
    [(30940961185792, 2880), (30880949084160, .negSucc 2879), (30940946534400, 4320),
     (30880817221632, .negSucc 3839), (30933445021696, 8240), (30873432920064, .negSucc 12559),
     (30873315708928, .negSucc 3919), (30813303607296, 7760), (30933430370304, 5680),
     (30873301057536, .negSucc 5599), (30925928857600, 240), (30865916755968, .negSucc 5919),
     (30865799544832, .negSucc 7999), (30805787443200, 13600), (30813171744768, .negSucc 559),
     (30805670232064, 560)]
  )

/-- The rows [80, 160) of entry (10, 15) of block 49; evaluated by the kernel. -/
theorem sevenPiece49_103_1 :
    pairTablesW weightEight (sevenCols49.getD 15 []) sevenMid49_103_0
      (((sevenCols49.getD 10 []).drop 80).take 80) = sevenMid49_103_1 := by
  decide +kernel

/-- The tables of entry (10, 15) of block 49. -/
def sevenTab49_103 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30924049752064, 3000), (30864037650432, .negSucc 2999), (30924035100672, 4200),
     (30856521486336, .negSucc 4199), (30923917889536, 8400), (30863905787904, .negSucc 12599),
     (30856404275200, .negSucc 3599), (30796392173568, 7800), (30923903238144, 6000),
     (30856389623808, .negSucc 5399), (30923786027008, 0), (30863773925376, .negSucc 5999),
     (30856272412672, .negSucc 8399), (30796260311040, 13800), (30788876009472, .negSucc 599),
     (30788758798336, 600)]
   ,
    [(30940961185792, 3000), (30880949084160, .negSucc 2999), (30940946534400, 4200),
     (30880817221632, .negSucc 4199), (30933445021696, 8400), (30873432920064, .negSucc 12599),
     (30873315708928, .negSucc 3599), (30813303607296, 7800), (30933430370304, 6000),
     (30873301057536, .negSucc 5399), (30925928857600, 0), (30865916755968, .negSucc 5999),
     (30865799544832, .negSucc 8399), (30805787443200, 13800), (30813171744768, .negSucc 599),
     (30805670232064, 600)]
  )

/-- The rows from 160 on of entry (10, 15) of block 49; evaluated by the kernel. -/
theorem sevenPiece49_103_2 :
    pairTablesW weightEight (sevenCols49.getD 15 []) sevenMid49_103_1
      ((sevenCols49.getD 10 []).drop 160) = sevenTab49_103 := by
  decide +kernel

/-- The entries of block 49, part 103. -/
def sevenEntries49_103 : List SixEntry := [(10, 15, sevenTab49_103.1, sevenTab49_103.2)]

/-- The tables of entry (10, 15) of block 49, from its pieces of rows. -/
theorem sevenEntries49_103_ok :
    sevenEntries49_103.all (entryOkW weightEight sevenCols49) = true := by
  have h2 := sevenPiece49_103_2
  have h1 := (pairTablesW_drop_step 160 rfl sevenPiece49_103_1).trans h2
  have h0 := (pairTablesW_drop_step 80 rfl sevenPiece49_103_0).trans h1
  exact entries_single_ok h0

/-- The entries of block 49, part 104. -/
def sevenEntries49_104 : List SixEntry :=
  [
    (11, 15,
      [(30924049752064, 600), (30864037650432, .negSucc 599), (30924035100672, 3000),
       (30856521486336, 600), (30923917889536, 0), (30863905787904, .negSucc 2999),
       (30856404275200, .negSucc 1199), (30796392173568, 600), (30923903238144, 0),
       (30856389623808, .negSucc 2999), (30923786027008, 0), (30863773925376, 0),
       (30856272412672, 0), (30796260311040, 3000), (30788876009472, .negSucc 599),
       (30788758798336, 600)]
     ,
      [(30940961185792, 600), (30880949084160, .negSucc 599), (30940946534400, 3000),
       (30880817221632, 600), (30933445021696, 0), (30873432920064, .negSucc 2999),
       (30873315708928, .negSucc 1199), (30813303607296, 600), (30933430370304, 0),
       (30873301057536, .negSucc 2999), (30925928857600, 0), (30865916755968, 0),
       (30865799544832, 0), (30805787443200, 3000), (30813171744768, .negSucc 599),
       (30805670232064, 600)]
     )
  ]

/-- The tables of the entries of block 49, part 104; evaluated by the kernel. -/
theorem sevenEntries49_104_ok :
    sevenEntries49_104.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 105. -/
def sevenEntries49_105 : List SixEntry :=
  [
    (12, 15,
      [(30992635011072, 0), (30932622909440, 0), (30992620359680, 0), (30925106745344, 0),
       (30992503148544, 3000), (30932491046912, .negSucc 2999), (30924989534208, .negSucc 2999),
       (30864977432576, 3000), (30992488497152, 600), (30924974882816, .negSucc 1199),
       (30857461268480, 600), (30932359184384, .negSucc 599), (30924857671680, 2400),
       (30864845570048, .negSucc 1199), (30857344057344, .negSucc 2399), (30797331955712, 1800)]
     ,
      [(31001090727936, 0), (30941078626304, 0), (31001076076544, 0), (30940946763776, 0),
       (30993574563840, 3000), (30933562462208, .negSucc 2999), (30933445251072, .negSucc 2999),
       (30873433149440, 3000), (30993559912448, 600), (30933430599680, .negSucc 1199),
       (30873301286912, 600), (30926046298112, .negSucc 599), (30925929086976, 2400),
       (30865916985344, .negSucc 1199), (30865799774208, .negSucc 2399), (30805787672576, 1800)]
     )
  ]

/-- The tables of the entries of block 49, part 105; evaluated by the kernel. -/
theorem sevenEntries49_105_ok :
    sevenEntries49_105.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The tables of entry (13, 15) of block 49 over the rows [0, 80). -/
def sevenMid49_106_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992635011072, 1270), (30932622909440, .negSucc 1269), (30992620359680, 1970),
     (30925106745344, .negSucc 1489), (30992503148544, 2370), (30932491046912, .negSucc 4339),
     (30924989534208, .negSucc 529), (30864977432576, 2020), (30992488497152, 1350),
     (30924974882816, .negSucc 289), (30857461268480, .negSucc 1539),
     (30932359184384, .negSucc 1349), (30924857671680, .negSucc 1169), (30864845570048, 1460),
     (30857344057344, .negSucc 1939), (30797331955712, 3480)]
   ,
    [(31001090727936, 1270), (30941078626304, .negSucc 1269), (31001076076544, 1970),
     (30940946763776, .negSucc 1489), (30993574563840, 2370), (30933562462208, .negSucc 4339),
     (30933445251072, .negSucc 529), (30873433149440, 2020), (30993559912448, 1350),
     (30933430599680, .negSucc 289), (30873301286912, .negSucc 1539),
     (30926046298112, .negSucc 1349), (30925929086976, .negSucc 1169), (30865916985344, 1460),
     (30865799774208, .negSucc 1939), (30805787672576, 3480)]
  )

/-- The rows [0, 80) of entry (13, 15) of block 49; evaluated by the kernel. -/
theorem sevenPiece49_106_0 :
    pairTablesW weightEight (sevenCols49.getD 15 []) ([], [])
      (((sevenCols49.getD 13 []).drop 0).take 80) = sevenMid49_106_0 := by
  decide +kernel

/-- The tables of entry (13, 15) of block 49 over the rows [0, 160). -/
def sevenMid49_106_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992635011072, 2448), (30932622909440, .negSucc 2447), (30992620359680, 3792),
     (30925106745344, .negSucc 2879), (30992503148544, 3872), (30932491046912, .negSucc 7663),
     (30924989534208, .negSucc 319), (30864977432576, 3200), (30992488497152, 2464),
     (30924974882816, .negSucc 271), (30857461268480, .negSucc 3103),
     (30932359184384, .negSucc 2463), (30924857671680, .negSucc 2815), (30864845570048, 3088),
     (30857344057344, .negSucc 3183), (30797331955712, 6288)]
   ,
    [(31001090727936, 2448), (30941078626304, .negSucc 2447), (31001076076544, 3792),
     (30940946763776, .negSucc 2879), (30993574563840, 3872), (30933562462208, .negSucc 7663),
     (30933445251072, .negSucc 319), (30873433149440, 3200), (30993559912448, 2464),
     (30933430599680, .negSucc 271), (30873301286912, .negSucc 3103),
     (30926046298112, .negSucc 2463), (30925929086976, .negSucc 2815), (30865916985344, 3088),
     (30865799774208, .negSucc 3183), (30805787672576, 6288)]
  )

/-- The rows [80, 160) of entry (13, 15) of block 49; evaluated by the kernel. -/
theorem sevenPiece49_106_1 :
    pairTablesW weightEight (sevenCols49.getD 15 []) sevenMid49_106_0
      (((sevenCols49.getD 13 []).drop 80).take 80) = sevenMid49_106_1 := by
  decide +kernel

/-- The tables of entry (13, 15) of block 49. -/
def sevenTab49_106 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992635011072, 3000), (30932622909440, .negSucc 2999), (30992620359680, 4200),
     (30925106745344, .negSucc 4199), (30992503148544, 4200), (30932491046912, .negSucc 8399),
     (30924989534208, 600), (30864977432576, 3600), (30992488497152, 3000),
     (30924974882816, 600), (30857461268480, .negSucc 3599), (30932359184384, .negSucc 2999),
     (30924857671680, .negSucc 4199), (30864845570048, 3600), (30857344057344, .negSucc 3599),
     (30797331955712, 7200)]
   ,
    [(31001090727936, 3000), (30941078626304, .negSucc 2999), (31001076076544, 4200),
     (30940946763776, .negSucc 4199), (30993574563840, 4200), (30933562462208, .negSucc 8399),
     (30933445251072, 600), (30873433149440, 3600), (30993559912448, 3000),
     (30933430599680, 600), (30873301286912, .negSucc 3599), (30926046298112, .negSucc 2999),
     (30925929086976, .negSucc 4199), (30865916985344, 3600), (30865799774208, .negSucc 3599),
     (30805787672576, 7200)]
  )

/-- The rows from 160 on of entry (13, 15) of block 49; evaluated by the kernel. -/
theorem sevenPiece49_106_2 :
    pairTablesW weightEight (sevenCols49.getD 15 []) sevenMid49_106_1
      ((sevenCols49.getD 13 []).drop 160) = sevenTab49_106 := by
  decide +kernel

/-- The entries of block 49, part 106. -/
def sevenEntries49_106 : List SixEntry := [(13, 15, sevenTab49_106.1, sevenTab49_106.2)]

/-- The tables of entry (13, 15) of block 49, from its pieces of rows. -/
theorem sevenEntries49_106_ok :
    sevenEntries49_106.all (entryOkW weightEight sevenCols49) = true := by
  have h2 := sevenPiece49_106_2
  have h1 := (pairTablesW_drop_step 160 rfl sevenPiece49_106_1).trans h2
  have h0 := (pairTablesW_drop_step 80 rfl sevenPiece49_106_0).trans h1
  exact entries_single_ok h0

/-- The entries of block 49, part 107. -/
def sevenEntries49_107 : List SixEntry :=
  [
    (14, 15,
      [(30992635011072, 600), (30932622909440, .negSucc 599), (30992620359680, 3000),
       (30925106745344, 2400), (30992503148544, 0), (30932491046912, .negSucc 2999),
       (30924989534208, .negSucc 1199), (30864977432576, .negSucc 1199), (30992488497152, 0),
       (30924974882816, .negSucc 2999), (30857461268480, .negSucc 2399), (30932359184384, 0),
       (30924857671680, 0), (30864845570048, 3000), (30857344057344, 600),
       (30797331955712, 1800)]
     ,
      [(31001090727936, 600), (30941078626304, .negSucc 599), (31001076076544, 3000),
       (30940946763776, 2400), (30993574563840, 0), (30933562462208, .negSucc 2999),
       (30933445251072, .negSucc 1199), (30873433149440, .negSucc 1199), (30993559912448, 0),
       (30933430599680, .negSucc 2999), (30873301286912, .negSucc 2399), (30926046298112, 0),
       (30925929086976, 0), (30865916985344, 3000), (30865799774208, 600),
       (30805787672576, 1800)]
     )
  ]

/-- The tables of the entries of block 49, part 107; evaluated by the kernel. -/
theorem sevenEntries49_107_ok :
    sevenEntries49_107.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 108. -/
def sevenEntries49_108 : List SixEntry :=
  [
    (15, 15,
      [(31061220270080, 3000), (31001208168448, .negSucc 2999), (31061205618688, 4200),
       (30993692004352, .negSucc 4199), (31001076305920, .negSucc 4199), (30993574793216, 4800),
       (30933562691584, .negSucc 599), (30993560141824, 6600), (30926046527488, .negSucc 6599),
       (30933430829056, .negSucc 6599), (30925929316352, .negSucc 7799), (30865917214720, 14400)]
     ,
      [(31061220270080, 3000), (31001208168448, .negSucc 2999), (31061205618688, 4200),
       (31001076305920, .negSucc 4199), (30993692004352, .negSucc 4199), (30993574793216, 4800),
       (30933562691584, .negSucc 599), (30993560141824, 6600), (30933430829056, .negSucc 6599),
       (30926046527488, .negSucc 6599), (30925929316352, .negSucc 7799), (30865917214720, 14400)]
     )
  ]

/-- The tables of the entries of block 49, part 108; evaluated by the kernel. -/
theorem sevenEntries49_108_ok :
    sevenEntries49_108.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 109. -/
def sevenEntries49_109 : List SixEntry :=
  [
    (0, 16,
      [(30786728534016, 600), (30786611322880, 300), (30786596671488, .negSucc 1199),
       (30786479460352, .negSucc 599), (30786464808960, 600), (30786347597824, 300)]
     ,
      [(30813171228672, 600), (30805669715968, 300), (30805655064576, .negSucc 1199),
       (30798153551872, .negSucc 599), (30798138900480, 600), (30790637387776, 300)]
     )
  ]

/-- The tables of the entries of block 49, part 109; evaluated by the kernel. -/
theorem sevenEntries49_109_ok :
    sevenEntries49_109.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 110. -/
def sevenEntries49_110 : List SixEntry :=
  [
    (1, 16,
      [(30855313793024, 0), (30855196581888, 600), (30855181930496, 3000),
       (30787668316160, .negSucc 2999), (30855064719360, .negSucc 599),
       (30787551105024, .negSucc 599), (30855050067968, .negSucc 2999), (30787536453632, 3000),
       (30787419242496, 600), (30795184480256, .negSucc 599), (30795052617728, 1200),
       (30794920755200, .negSucc 599)]
     ,
      [(30873300770816, 0), (30865799258112, 600), (30865784606720, 3000),
       (30805655293952, .negSucc 2999), (30858283094016, .negSucc 599),
       (30798153781248, .negSucc 599), (30858268442624, .negSucc 2999), (30798139129856, 3000),
       (30790637617152, 600), (30805787156480, .negSucc 599), (30798270992384, 1200),
       (30790754828288, .negSucc 599)]
     )
  ]

/-- The tables of the entries of block 49, part 110; evaluated by the kernel. -/
theorem sevenEntries49_110_ok :
    sevenEntries49_110.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 111. -/
def sevenEntries49_111 : List SixEntry :=
  [
    (2, 16,
      [(30855313793024, 1800), (30855196581888, 1200), (30855181930496, 600),
       (30787668316160, .negSucc 4199), (30855064719360, .negSucc 1199),
       (30787551105024, .negSucc 1199), (30855050067968, .negSucc 2399), (30787536453632, 4200),
       (30787419242496, 1200), (30795184480256, .negSucc 299), (30795052617728, 600),
       (30794920755200, .negSucc 299)]
     ,
      [(30873300770816, 1800), (30865799258112, 1200), (30865784606720, 600),
       (30805655293952, .negSucc 4199), (30858283094016, .negSucc 1199),
       (30798153781248, .negSucc 1199), (30858268442624, .negSucc 2399), (30798139129856, 4200),
       (30790637617152, 1200), (30805787156480, .negSucc 299), (30798270992384, 600),
       (30790754828288, .negSucc 299)]
     )
  ]

/-- The tables of the entries of block 49, part 111; evaluated by the kernel. -/
theorem sevenEntries49_111_ok :
    sevenEntries49_111.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 112. -/
def sevenEntries49_112 : List SixEntry :=
  [
    (3, 16,
      [(30923899052032, 0), (30923781840896, 600), (30923767189504, 3000),
       (30856253575168, .negSucc 2999), (30856136364032, .negSucc 1199),
       (30856121712640, .negSucc 2999), (30788608098304, 3000), (30788490887168, 600),
       (30863769739264, .negSucc 599), (30863637876736, 600), (30796124262400, 600),
       (30795992399872, .negSucc 599)]
     ,
      [(30933430312960, 0), (30925928800256, 600), (30925914148864, 3000),
       (30865784836096, .negSucc 2999), (30858283323392, .negSucc 1199),
       (30858268672000, .negSucc 2999), (30798139359232, 3000), (30790637846528, 600),
       (30865916698624, .negSucc 599), (30858400534528, 600), (30798271221760, 600),
       (30790755057664, .negSucc 599)]
     )
  ]

/-- The tables of the entries of block 49, part 112; evaluated by the kernel. -/
theorem sevenEntries49_112_ok :
    sevenEntries49_112.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 113. -/
def sevenEntries49_113 : List SixEntry :=
  [
    (4, 16,
      [(30923899052032, 3600), (30923781840896, 1200), (30923767189504, 600),
       (30856253575168, .negSucc 7799), (30856136364032, .negSucc 2399),
       (30856121712640, .negSucc 599), (30788608098304, 4200), (30788490887168, 1200),
       (30863769739264, 600), (30863637876736, .negSucc 599), (30796124262400, .negSucc 599),
       (30795992399872, 600)]
     ,
      [(30933430312960, 3600), (30925928800256, 1200), (30925914148864, 600),
       (30865784836096, .negSucc 7799), (30858283323392, .negSucc 2399),
       (30858268672000, .negSucc 599), (30798139359232, 4200), (30790637846528, 1200),
       (30865916698624, 600), (30858400534528, .negSucc 599), (30798271221760, .negSucc 599),
       (30790755057664, 600)]
     )
  ]

/-- The tables of the entries of block 49, part 113; evaluated by the kernel. -/
theorem sevenEntries49_113_ok :
    sevenEntries49_113.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 114. -/
def sevenEntries49_114 : List SixEntry :=
  [
    (5, 16,
      [(30992484311040, 600), (30932354998272, 300), (30924838834176, .negSucc 1199),
       (30864709521408, .negSucc 599), (30857193357312, 600), (30797064044544, 300)]
     ,
      [(30993559855104, 600), (30926046240768, 300), (30925914378240, .negSucc 1199),
       (30858400763904, .negSucc 599), (30858268901376, 600), (30790755287040, 300)]
     ),
    (6, 16,
      [(30786879234048, 900), (30786864582656, 0), (30786747371520, .negSucc 1799),
       (30786732720128, 0), (30786615508992, 900)]
     ,
      [(30820702101504, 900), (30820687450112, 0), (30813185937408, .negSucc 1799),
       (30813171286016, 0), (30805669773312, 900)]
     )
  ]

/-- The tables of the entries of block 49, part 114; evaluated by the kernel. -/
theorem sevenEntries49_114_ok :
    sevenEntries49_114.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 115. -/
def sevenEntries49_115 : List SixEntry :=
  [
    (7, 16,
      [(30855464493056, 600), (30855449841664, 3000), (30787936227328, .negSucc 2999),
       (30855332630528, 6600), (30787819016192, .negSucc 7799), (30855317979136, .negSucc 2999),
       (30787804364800, 3000), (30855200768000, .negSucc 7199), (30787687153664, 7800),
       (30795452391424, .negSucc 599), (30795320528896, 1200), (30795188666368, .negSucc 599)]
     ,
      [(30880831643648, 600), (30880816992256, 3000), (30820687679488, .negSucc 2999),
       (30873315479552, 6600), (30813186166784, .negSucc 7799), (30873300828160, .negSucc 2999),
       (30813171515392, 3000), (30865799315456, .negSucc 7199), (30805670002688, 7800),
       (30820819542016, .negSucc 599), (30813303377920, 1200), (30805787213824, .negSucc 599)]
     )
  ]

/-- The tables of the entries of block 49, part 115; evaluated by the kernel. -/
theorem sevenEntries49_115_ok :
    sevenEntries49_115.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

end DepolarizingThreshold
