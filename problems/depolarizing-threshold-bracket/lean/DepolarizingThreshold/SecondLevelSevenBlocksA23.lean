import DepolarizingThreshold.SecondLevelSevenBlocksA22
import DepolarizingThreshold.SecondLevelBaseSplit

/-! Blocks of the second-level law on 7 uses with their checks, evaluated by the kernel on the
fixed tables: the shape, the diagonally dominant remainders of both frames and the tables of the
entries (pairs of columns, keys in base 8). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The tables of entry (7, 9) of block 51 over the rows [0, 76). -/
def sevenMid51_49_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992635011072, 86), (30932622909440, .negSucc 85), (30992620359680, 172),
     (30925106745344, .negSucc 171), (30992503148544, 1132), (30932491046912, .negSucc 1303),
     (30924989534208, .negSucc 1303), (30864977432576, 1476), (30992488497152, 566),
     (30924974882816, .negSucc 1303), (30857461268480, 738), (30932359184384, .negSucc 565),
     (30924857671680, .negSucc 1131), (30864845570048, 2436), (30857344057344, 1218),
     (30797331955712, .negSucc 1955)]
   ,
    [(31001090727936, 86), (30941078626304, .negSucc 85), (31001076076544, 172),
     (30940946763776, .negSucc 171), (30993574563840, 1132), (30933562462208, .negSucc 1303),
     (30933445251072, .negSucc 1303), (30873433149440, 1476), (30993559912448, 566),
     (30933430599680, .negSucc 1303), (30873301286912, 738), (30926046298112, .negSucc 565),
     (30925929086976, .negSucc 1131), (30865916985344, 2436), (30865799774208, 1218),
     (30805787672576, .negSucc 1955)]
  )

/-- The rows [0, 76) of entry (7, 9) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_49_0 :
    pairTablesW weightEight (sevenCols51.getD 9 []) ([], [])
      (((sevenCols51.getD 7 []).drop 0).take 76) = sevenMid51_49_0 := by
  decide +kernel

/-- The tables of entry (7, 9) of block 51 over the rows [0, 152). -/
def sevenMid51_49_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992635011072, 110), (30932622909440, .negSucc 109), (30992620359680, 220),
     (30925106745344, .negSucc 219), (30992503148544, 1730), (30932491046912, .negSucc 1949),
     (30924989534208, .negSucc 1949), (30864977432576, 2170), (30992488497152, 865),
     (30924974882816, .negSucc 1949), (30857461268480, 1085), (30932359184384, .negSucc 864),
     (30924857671680, .negSucc 1729), (30864845570048, 3680), (30857344057344, 1840),
     (30797331955712, .negSucc 2924)]
   ,
    [(31001090727936, 110), (30941078626304, .negSucc 109), (31001076076544, 220),
     (30940946763776, .negSucc 219), (30993574563840, 1730), (30933562462208, .negSucc 1949),
     (30933445251072, .negSucc 1949), (30873433149440, 2170), (30993559912448, 865),
     (30933430599680, .negSucc 1949), (30873301286912, 1085), (30926046298112, .negSucc 864),
     (30925929086976, .negSucc 1729), (30865916985344, 3680), (30865799774208, 1840),
     (30805787672576, .negSucc 2924)]
  )

/-- The rows [76, 152) of entry (7, 9) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_49_1 :
    pairTablesW weightEight (sevenCols51.getD 9 []) sevenMid51_49_0
      (((sevenCols51.getD 7 []).drop 76).take 76) = sevenMid51_49_1 := by
  decide +kernel

/-- The tables of entry (7, 9) of block 51. -/
def sevenTab51_49 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992635011072, 0), (30932622909440, 0), (30992620359680, 0), (30925106745344, 0),
     (30992503148544, 2160), (30932491046912, .negSucc 2159), (30924989534208, .negSucc 2159),
     (30864977432576, 2160), (30992488497152, 1080), (30924974882816, .negSucc 2159),
     (30857461268480, 1080), (30932359184384, .negSucc 1079), (30924857671680, .negSucc 2159),
     (30864845570048, 4320), (30857344057344, 2160), (30797331955712, .negSucc 3239)]
   ,
    [(31001090727936, 0), (30941078626304, 0), (31001076076544, 0), (30940946763776, 0),
     (30993574563840, 2160), (30933562462208, .negSucc 2159), (30933445251072, .negSucc 2159),
     (30873433149440, 2160), (30993559912448, 1080), (30933430599680, .negSucc 2159),
     (30873301286912, 1080), (30926046298112, .negSucc 1079), (30925929086976, .negSucc 2159),
     (30865916985344, 4320), (30865799774208, 2160), (30805787672576, .negSucc 3239)]
  )

/-- The rows from 152 on of entry (7, 9) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_49_2 :
    pairTablesW weightEight (sevenCols51.getD 9 []) sevenMid51_49_1
      ((sevenCols51.getD 7 []).drop 152) = sevenTab51_49 := by
  decide +kernel

/-- The entries of block 51, part 49. -/
def sevenEntries51_49 : List SixEntry := [(7, 9, sevenTab51_49.1, sevenTab51_49.2)]

/-- The tables of entry (7, 9) of block 51, from its pieces of rows. -/
theorem sevenEntries51_49_ok :
    sevenEntries51_49.all (entryOkW weightEight sevenCols51) = true := by
  have h2 := sevenPiece51_49_2
  have h1 := (pairTablesW_drop_step 152 rfl sevenPiece51_49_1).trans h2
  have h0 := (pairTablesW_drop_step 76 rfl sevenPiece51_49_0).trans h1
  exact entries_single_ok h0

/-- The tables of entry (8, 9) of block 51 over the rows [0, 76). -/
def sevenMid51_50_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992635011072, 396), (30932622909440, .negSucc 395), (30992620359680, 792),
     (30925106745344, .negSucc 791), (30992503148544, 572), (30932491046912, .negSucc 1363),
     (30924989534208, .negSucc 1363), (30864977432576, 2156), (30992488497152, 286),
     (30924974882816, .negSucc 1363), (30857461268480, 1078), (30932359184384, .negSucc 285),
     (30924857671680, .negSucc 571), (30864845570048, 1936), (30857344057344, 968),
     (30797331955712, .negSucc 2045)]
   ,
    [(31001090727936, 396), (30941078626304, .negSucc 395), (31001076076544, 792),
     (30940946763776, .negSucc 791), (30993574563840, 572), (30933562462208, .negSucc 1363),
     (30933445251072, .negSucc 1363), (30873433149440, 2156), (30993559912448, 286),
     (30933430599680, .negSucc 1363), (30873301286912, 1078), (30926046298112, .negSucc 285),
     (30925929086976, .negSucc 571), (30865916985344, 1936), (30865799774208, 968),
     (30805787672576, .negSucc 2045)]
  )

/-- The rows [0, 76) of entry (8, 9) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_50_0 :
    pairTablesW weightEight (sevenCols51.getD 9 []) ([], [])
      (((sevenCols51.getD 8 []).drop 0).take 76) = sevenMid51_50_0 := by
  decide +kernel

/-- The tables of entry (8, 9) of block 51 over the rows [0, 152). -/
def sevenMid51_50_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992635011072, 752), (30932622909440, .negSucc 751), (30992620359680, 1504),
     (30925106745344, .negSucc 1503), (30992503148544, 394), (30932491046912, .negSucc 1897),
     (30924989534208, .negSucc 1897), (30864977432576, 3402), (30992488497152, 197),
     (30924974882816, .negSucc 1897), (30857461268480, 1701), (30932359184384, .negSucc 196),
     (30924857671680, .negSucc 393), (30864845570048, 2292), (30857344057344, 1146),
     (30797331955712, .negSucc 2846)]
   ,
    [(31001090727936, 752), (30941078626304, .negSucc 751), (31001076076544, 1504),
     (30940946763776, .negSucc 1503), (30993574563840, 394), (30933562462208, .negSucc 1897),
     (30933445251072, .negSucc 1897), (30873433149440, 3402), (30993559912448, 197),
     (30933430599680, .negSucc 1897), (30873301286912, 1701), (30926046298112, .negSucc 196),
     (30925929086976, .negSucc 393), (30865916985344, 2292), (30865799774208, 1146),
     (30805787672576, .negSucc 2846)]
  )

/-- The rows [76, 152) of entry (8, 9) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_50_1 :
    pairTablesW weightEight (sevenCols51.getD 9 []) sevenMid51_50_0
      (((sevenCols51.getD 8 []).drop 76).take 76) = sevenMid51_50_1 := by
  decide +kernel

/-- The tables of entry (8, 9) of block 51. -/
def sevenTab51_50 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992635011072, 1080), (30932622909440, .negSucc 1079), (30992620359680, 2160),
     (30925106745344, .negSucc 2159), (30992503148544, 0), (30932491046912, .negSucc 2159),
     (30924989534208, .negSucc 2159), (30864977432576, 4320), (30992488497152, 0),
     (30924974882816, .negSucc 2159), (30857461268480, 2160), (30932359184384, 0),
     (30924857671680, 0), (30864845570048, 2160), (30857344057344, 1080),
     (30797331955712, .negSucc 3239)]
   ,
    [(31001090727936, 1080), (30941078626304, .negSucc 1079), (31001076076544, 2160),
     (30940946763776, .negSucc 2159), (30993574563840, 0), (30933562462208, .negSucc 2159),
     (30933445251072, .negSucc 2159), (30873433149440, 4320), (30993559912448, 0),
     (30933430599680, .negSucc 2159), (30873301286912, 2160), (30926046298112, 0),
     (30925929086976, 0), (30865916985344, 2160), (30865799774208, 1080),
     (30805787672576, .negSucc 3239)]
  )

/-- The rows from 152 on of entry (8, 9) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_50_2 :
    pairTablesW weightEight (sevenCols51.getD 9 []) sevenMid51_50_1
      ((sevenCols51.getD 8 []).drop 152) = sevenTab51_50 := by
  decide +kernel

/-- The entries of block 51, part 50. -/
def sevenEntries51_50 : List SixEntry := [(8, 9, sevenTab51_50.1, sevenTab51_50.2)]

/-- The tables of entry (8, 9) of block 51, from its pieces of rows. -/
theorem sevenEntries51_50_ok :
    sevenEntries51_50.all (entryOkW weightEight sevenCols51) = true := by
  have h2 := sevenPiece51_50_2
  have h1 := (pairTablesW_drop_step 152 rfl sevenPiece51_50_1).trans h2
  have h0 := (pairTablesW_drop_step 76 rfl sevenPiece51_50_0).trans h1
  exact entries_single_ok h0

/-- The entries of block 51, part 51. -/
def sevenEntries51_51 : List SixEntry :=
  [
    (9, 9,
      [(31061220270080, 1080), (31001208168448, .negSucc 1079), (31061205618688, 2160),
       (30993692004352, .negSucc 2159), (31001076305920, .negSucc 2159),
       (30993574793216, .negSucc 2159), (30933562691584, 4320), (30993560141824, .negSucc 2159),
       (30926046527488, 2160), (30933430829056, 2160), (30925929316352, 1080),
       (30865917214720, .negSucc 3239)]
     ,
      [(31061220270080, 1080), (31001208168448, .negSucc 1079), (31061205618688, 2160),
       (31001076305920, .negSucc 2159), (30993692004352, .negSucc 2159),
       (30993574793216, .negSucc 2159), (30933562691584, 4320), (30993560141824, .negSucc 2159),
       (30933430829056, 2160), (30926046527488, 2160), (30925929316352, 1080),
       (30865917214720, .negSucc 3239)]
     )
  ]

/-- The tables of the entries of block 51, part 51; evaluated by the kernel. -/
theorem sevenEntries51_51_ok :
    sevenEntries51_51.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 52. -/
def sevenEntries51_52 : List SixEntry :=
  [
    (0, 10,
      [(30786728361984, 360), (30786611150848, .negSucc 1079), (30786493939712, 1080),
       (30786376728576, .negSucc 359)]
     ,
      [(30812103770112, 360), (30804602257408, .negSucc 1079), (30797100744704, 1080),
       (30789599232000, .negSucc 359)]
     ),
    (1, 10,
      [(30855313620992, 1080), (30855196409856, .negSucc 2159), (30795184308224, .negSucc 1079),
       (30855079198720, 1080), (30795067097088, 2160), (30794949885952, .negSucc 1079)]
     ,
      [(30872233312256, 1080), (30864731799552, .negSucc 2159), (30804719697920, .negSucc 1079),
       (30857230286848, 1080), (30797218185216, 2160), (30789716672512, .negSucc 1079)]
     )
  ]

/-- The tables of the entries of block 51, part 52; evaluated by the kernel. -/
theorem sevenEntries51_52_ok :
    sevenEntries51_52.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 53. -/
def sevenEntries51_53 : List SixEntry :=
  [
    (2, 10,
      [(30923898880000, 1080), (30923781668864, .negSucc 1079), (30863769567232, .negSucc 2159),
       (30863652356096, 2160), (30803640254464, 1080), (30803523043328, .negSucc 1079)]
     ,
      [(30932362854400, 1080), (30924861341696, .negSucc 1079), (30864849240064, .negSucc 2159),
       (30857347727360, 2160), (30797335625728, 1080), (30789834113024, .negSucc 1079)]
     ),
    (3, 10,
      [(30992484139008, 360), (30932354826240, .negSucc 1079), (30872225513472, 1080),
       (30812096200704, .negSucc 359)]
     ,
      [(30992492396544, 360), (30924978782208, .negSucc 1079), (30857465167872, 1080),
       (30789951553536, .negSucc 359)]
     )
  ]

/-- The tables of the entries of block 51, part 53; evaluated by the kernel. -/
theorem sevenEntries51_53_ok :
    sevenEntries51_53.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 54. -/
def sevenEntries51_54 : List SixEntry :=
  [
    (4, 10,
      [(30855347109888, 1080), (30795335008256, .negSucc 1079), (30855229898752, .negSucc 2159),
       (30795217797120, 2160), (30855112687616, 1080), (30795100585984, .negSucc 1079)]
     ,
      [(30872262672384, 1080), (30812250570752, .negSucc 1079), (30864761159680, .negSucc 2159),
       (30804749058048, 2160), (30857259646976, 1080), (30797247545344, .negSucc 1079)]
     )
  ]

/-- The tables of the entries of block 51, part 54; evaluated by the kernel. -/
theorem sevenEntries51_54_ok :
    sevenEntries51_54.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 55. -/
def sevenEntries51_55 : List SixEntry :=
  [
    (5, 10,
      [(30923932368896, 1080), (30863920267264, .negSucc 2159), (30803908165632, 1080),
       (30923815157760, .negSucc 1079), (30863803056128, 2160), (30803790954496, .negSucc 1079),
       (30863685844992, 0), (30803673743360, 0)]
     ,
      [(30932392214528, 1080), (30872380112896, .negSucc 2159), (30812368011264, 1080),
       (30924890701824, .negSucc 1079), (30864878600192, 2160), (30804866498560, .negSucc 1079),
       (30857377087488, 0), (30797364985856, 0)]
     )
  ]

/-- The tables of the entries of block 51, part 55; evaluated by the kernel. -/
theorem sevenEntries51_55_ok :
    sevenEntries51_55.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 56. -/
def sevenEntries51_56 : List SixEntry :=
  [
    (6, 10,
      [(30923932368896, 2160), (30863920267264, .negSucc 3239), (30803908165632, 1080),
       (30923815157760, .negSucc 2159), (30863803056128, 2160), (30803790954496, 0),
       (30863685844992, 1080), (30803673743360, .negSucc 1079)]
     ,
      [(30932392214528, 2160), (30872380112896, .negSucc 3239), (30812368011264, 1080),
       (30924890701824, .negSucc 2159), (30864878600192, 2160), (30804866498560, 0),
       (30857377087488, 1080), (30797364985856, .negSucc 1079)]
     )
  ]

/-- The tables of the entries of block 51, part 56; evaluated by the kernel. -/
theorem sevenEntries51_56_ok :
    sevenEntries51_56.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 57. -/
def sevenEntries51_57 : List SixEntry :=
  [
    (7, 10,
      [(30992517627904, 1080), (30932505526272, .negSucc 2159), (30872493424640, 1080),
       (30932388315136, .negSucc 1079), (30872376213504, 2160), (30812364111872, .negSucc 1079),
       (30872259002368, 0), (30812246900736, 0)]
     ,
      [(30992521756672, 1080), (30932509655040, .negSucc 2159), (30872497553408, 1080),
       (30925008142336, .negSucc 1079), (30864996040704, 2160), (30804983939072, .negSucc 1079),
       (30857494528000, 0), (30797482426368, 0)]
     )
  ]

/-- The tables of the entries of block 51, part 57; evaluated by the kernel. -/
theorem sevenEntries51_57_ok :
    sevenEntries51_57.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 58. -/
def sevenEntries51_58 : List SixEntry :=
  [
    (8, 10,
      [(30992517627904, 1080), (30932505526272, .negSucc 1079), (30872493424640, 0),
       (30932388315136, .negSucc 2159), (30872376213504, 2160), (30812364111872, 0),
       (30872259002368, 1080), (30812246900736, .negSucc 1079)]
     ,
      [(30992521756672, 1080), (30932509655040, .negSucc 1079), (30872497553408, 0),
       (30925008142336, .negSucc 2159), (30864996040704, 2160), (30804983939072, 0),
       (30857494528000, 1080), (30797482426368, .negSucc 1079)]
     )
  ]

/-- The tables of the entries of block 51, part 58; evaluated by the kernel. -/
theorem sevenEntries51_58_ok :
    sevenEntries51_58.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 59. -/
def sevenEntries51_59 : List SixEntry :=
  [
    (9, 10,
      [(31001090785280, 1080), (30941078683648, .negSucc 1079), (30940961472512, .negSucc 2159),
       (30880949370880, 2160), (30880832159744, 1080), (30820820058112, .negSucc 1079)]
     ,
      [(30992639197184, 1080), (30932627095552, .negSucc 1079), (30925125582848, .negSucc 2159),
       (30865113481216, 2160), (30857611968512, 1080), (30797599866880, .negSucc 1079)]
     ),
    (10, 10,
      [(30992551116800, 360), (30932539015168, .negSucc 1079), (30872526913536, 1080),
       (30812514811904, .negSucc 359)]
     ,
      [(30992551116800, 360), (30932539015168, .negSucc 1079), (30872526913536, 1080),
       (30812514811904, .negSucc 359)]
     ),
    (0, 11,
      [(30786728591360, 360), (30786611380224, .negSucc 1079), (30786494169088, 1080),
       (30786376957952, .negSucc 359)]
     ,
      [(30813175414784, 360), (30805673902080, .negSucc 1079), (30798172389376, 1080),
       (30790670876672, .negSucc 359)]
     )
  ]

/-- The tables of the entries of block 51, part 59; evaluated by the kernel. -/
theorem sevenEntries51_59_ok :
    sevenEntries51_59.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 60. -/
def sevenEntries51_60 : List SixEntry :=
  [
    (1, 11,
      [(30855313850368, 1080), (30855196639232, .negSucc 2159), (30795184537600, .negSucc 1079),
       (30855079428096, 1080), (30795067326464, 2160), (30794950115328, .negSucc 1079)]
     ,
      [(30873304956928, 1080), (30865803444224, .negSucc 2159), (30805791342592, .negSucc 1079),
       (30858301931520, 1080), (30798289829888, 2160), (30790788317184, .negSucc 1079)]
     ),
    (2, 11,
      [(30923899109376, 1080), (30923781898240, .negSucc 1079), (30863769796608, .negSucc 2159),
       (30863652585472, 2160), (30803640483840, 1080), (30803523272704, .negSucc 1079)]
     ,
      [(30933434499072, 1080), (30925932986368, .negSucc 1079), (30865920884736, .negSucc 2159),
       (30858419372032, 2160), (30798407270400, 1080), (30790905757696, .negSucc 1079)]
     )
  ]

/-- The tables of the entries of block 51, part 60; evaluated by the kernel. -/
theorem sevenEntries51_60_ok :
    sevenEntries51_60.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 61. -/
def sevenEntries51_61 : List SixEntry :=
  [
    (3, 11,
      [(30992484368384, 360), (30932355055616, .negSucc 1079), (30872225742848, 1080),
       (30812096430080, .negSucc 359)]
     ,
      [(30993564041216, 360), (30926050426880, .negSucc 1079), (30858536812544, 1080),
       (30791023198208, .negSucc 359)]
     ),
    (4, 11,
      [(30855464550400, 1080), (30795452448768, .negSucc 1079), (30855347339264, .negSucc 2159),
       (30795335237632, 2160), (30855230128128, 1080), (30795218026496, .negSucc 1079)]
     ,
      [(30880835829760, 1080), (30820823728128, .negSucc 1079), (30873334317056, .negSucc 2159),
       (30813322215424, 2160), (30865832804352, 1080), (30805820702720, .negSucc 1079)]
     )
  ]

/-- The tables of the entries of block 51, part 61; evaluated by the kernel. -/
theorem sevenEntries51_61_ok :
    sevenEntries51_61.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 62. -/
def sevenEntries51_62 : List SixEntry :=
  [
    (5, 11,
      [(30924049809408, 0), (30864037707776, 0), (30923932598272, 1080),
       (30863920496640, .negSucc 2159), (30803908395008, 1080), (30923815387136, .negSucc 1079),
       (30863803285504, 2160), (30803791183872, .negSucc 1079)]
     ,
      [(30940965371904, 0), (30880953270272, 0), (30933463859200, 1080),
       (30873451757568, .negSucc 2159), (30813439655936, 1080), (30925962346496, .negSucc 1079),
       (30865950244864, 2160), (30805938143232, .negSucc 1079)]
     )
  ]

/-- The tables of the entries of block 51, part 62; evaluated by the kernel. -/
theorem sevenEntries51_62_ok :
    sevenEntries51_62.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 63. -/
def sevenEntries51_63 : List SixEntry :=
  [
    (6, 11,
      [(30924049809408, 1080), (30864037707776, .negSucc 1079), (30923932598272, 0),
       (30863920496640, .negSucc 2159), (30803908395008, 2160), (30923815387136, .negSucc 1079),
       (30863803285504, 3240), (30803791183872, .negSucc 2159)]
     ,
      [(30940965371904, 1080), (30880953270272, .negSucc 1079), (30933463859200, 0),
       (30873451757568, .negSucc 2159), (30813439655936, 2160), (30925962346496, .negSucc 1079),
       (30865950244864, 3240), (30805938143232, .negSucc 2159)]
     )
  ]

/-- The tables of the entries of block 51, part 63; evaluated by the kernel. -/
theorem sevenEntries51_63_ok :
    sevenEntries51_63.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

end DepolarizingThreshold
