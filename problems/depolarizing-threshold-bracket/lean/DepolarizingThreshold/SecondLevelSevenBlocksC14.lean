import DepolarizingThreshold.SecondLevelSevenBlocksC13

/-! Blocks of the second-level law on 7 uses with their checks, evaluated by the kernel on the
fixed tables: the shape, the diagonally dominant remainders of both frames and the tables of the
entries (pairs of columns, keys in base 8). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The entries of block 48, part 75. -/
def sevenEntries48_75 : List SixEntry :=
  [
    (13, 15,
      [(30992635011072, 900), (30932622909440, .negSucc 899), (30992620359680, 360),
       (30925106745344, .negSucc 359), (30992503148544, 2160), (30932491046912, .negSucc 2519),
       (30924989534208, 4680), (30864977432576, .negSucc 4319), (30992488497152, 360),
       (30924974882816, 360), (30857461268480, .negSucc 719), (30932359184384, .negSucc 359),
       (30924857671680, 2880), (30864845570048, .negSucc 3239), (30857344057344, 1980),
       (30797331955712, .negSucc 1259)]
     ,
      [(31001090727936, 900), (30941078626304, .negSucc 899), (31001076076544, 360),
       (30940946763776, .negSucc 359), (30993574563840, 2160), (30933562462208, .negSucc 2519),
       (30933445251072, 4680), (30873433149440, .negSucc 4319), (30993559912448, 360),
       (30933430599680, 360), (30873301286912, .negSucc 719), (30926046298112, .negSucc 359),
       (30925929086976, 2880), (30865916985344, .negSucc 3239), (30865799774208, 1980),
       (30805787672576, .negSucc 1259)]
     )
  ]

/-- The tables of the entries of block 48, part 75; evaluated by the kernel. -/
theorem sevenEntries48_75_ok :
    sevenEntries48_75.all (entryOkW weightEight sevenCols48) = true := by
  decide +kernel

/-- The entries of block 48, part 76. -/
def sevenEntries48_76 : List SixEntry :=
  [
    (14, 15,
      [(30992635011072, 360), (30932622909440, .negSucc 359), (30992620359680, 2160),
       (30925106745344, 2880), (30992503148544, 360), (30932491046912, .negSucc 2519),
       (30924989534208, 360), (30864977432576, .negSucc 3239), (30992488497152, 900),
       (30924974882816, 4680), (30857461268480, 1980), (30932359184384, .negSucc 899),
       (30924857671680, .negSucc 359), (30864845570048, .negSucc 4319),
       (30857344057344, .negSucc 719), (30797331955712, .negSucc 1259)]
     ,
      [(31001090727936, 360), (30941078626304, .negSucc 359), (31001076076544, 2160),
       (30940946763776, 2880), (30993574563840, 360), (30933562462208, .negSucc 2519),
       (30933445251072, 360), (30873433149440, .negSucc 3239), (30993559912448, 900),
       (30933430599680, 4680), (30873301286912, 1980), (30926046298112, .negSucc 899),
       (30925929086976, .negSucc 359), (30865916985344, .negSucc 4319),
       (30865799774208, .negSucc 719), (30805787672576, .negSucc 1259)]
     )
  ]

/-- The tables of the entries of block 48, part 76; evaluated by the kernel. -/
theorem sevenEntries48_76_ok :
    sevenEntries48_76.all (entryOkW weightEight sevenCols48) = true := by
  decide +kernel

/-- The entries of block 48, part 77. -/
def sevenEntries48_77 : List SixEntry :=
  [
    (15, 15,
      [(31061220270080, 300), (31001208168448, .negSucc 299), (31061205618688, 120),
       (30993692004352, .negSucc 119), (31001076305920, .negSucc 119), (30993574793216, 2280),
       (30933562691584, .negSucc 2159), (30993560141824, 360), (30926046527488, .negSucc 359),
       (30933430829056, .negSucc 359), (30925929316352, 1620), (30865917214720, .negSucc 1259)]
     ,
      [(31061220270080, 300), (31001208168448, .negSucc 299), (31061205618688, 120),
       (31001076305920, .negSucc 119), (30993692004352, .negSucc 119), (30993574793216, 2280),
       (30933562691584, .negSucc 2159), (30993560141824, 360), (30933430829056, .negSucc 359),
       (30926046527488, .negSucc 359), (30925929316352, 1620), (30865917214720, .negSucc 1259)]
     ),
    (0, 16,
      [(30786460622848, .negSucc 419), (30786328760320, 420), (30786343411712, 0)]
     ,
      [(30798138843136, .negSucc 419), (30790622679040, 420), (30790637330432, 0)]
     ),
    (1, 16,
      [(30855045881856, .negSucc 419), (30787400404992, 420), (30794916569088, 0)]
     ,
      [(30858268385280, .negSucc 419), (30790622908416, 420), (30790754770944, 0)]
     )
  ]

/-- The tables of the entries of block 48, part 77; evaluated by the kernel. -/
theorem sevenEntries48_77_ok :
    sevenEntries48_77.all (entryOkW weightEight sevenCols48) = true := by
  decide +kernel

/-- The entries of block 48, part 78. -/
def sevenEntries48_78 : List SixEntry :=
  [
    (2, 16,
      [(30786728534016, 1260), (30786611322880, 1260), (30786596671488, 0),
       (30786479460352, .negSucc 839), (30786464808960, .negSucc 1259),
       (30786347597824, .negSucc 419)]
     ,
      [(30813171228672, 1260), (30805669715968, 1260), (30805655064576, 0),
       (30798153551872, .negSucc 839), (30798138900480, .negSucc 1259),
       (30790637387776, .negSucc 419)]
     ),
    (3, 16,
      [(30855313793024, 0), (30855196581888, 180), (30855181930496, 1080),
       (30787668316160, .negSucc 1079), (30855064719360, 480), (30787551105024, .negSucc 599),
       (30855050067968, 360), (30787536453632, .negSucc 359), (30787419242496, .negSucc 59),
       (30795184480256, .negSucc 179), (30795052617728, 120), (30794920755200, 60)]
     ,
      [(30873300770816, 0), (30865799258112, 180), (30865784606720, 1080),
       (30805655293952, .negSucc 1079), (30858283094016, 480), (30798153781248, .negSucc 599),
       (30858268442624, 360), (30798139129856, .negSucc 359), (30790637617152, .negSucc 59),
       (30805787156480, .negSucc 179), (30798270992384, 120), (30790754828288, 60)]
     )
  ]

/-- The tables of the entries of block 48, part 78; evaluated by the kernel. -/
theorem sevenEntries48_78_ok :
    sevenEntries48_78.all (entryOkW weightEight sevenCols48) = true := by
  decide +kernel

/-- The entries of block 48, part 79. -/
def sevenEntries48_79 : List SixEntry :=
  [
    (4, 16,
      [(30855313793024, 1260), (30855196581888, 1080), (30855181930496, 1440),
       (30787668316160, .negSucc 1439), (30855064719360, 360), (30787551105024, .negSucc 1079),
       (30855050067968, 60), (30787536453632, .negSucc 1319), (30787419242496, .negSucc 359),
       (30795184480256, 180), (30795052617728, .negSucc 119), (30794920755200, .negSucc 59)]
     ,
      [(30873300770816, 1260), (30865799258112, 1080), (30865784606720, 1440),
       (30805655293952, .negSucc 1439), (30858283094016, 360), (30798153781248, .negSucc 1079),
       (30858268442624, 60), (30798139129856, .negSucc 1319), (30790637617152, .negSucc 359),
       (30805787156480, 180), (30798270992384, .negSucc 119), (30790754828288, .negSucc 59)]
     )
  ]

/-- The tables of the entries of block 48, part 79; evaluated by the kernel. -/
theorem sevenEntries48_79_ok :
    sevenEntries48_79.all (entryOkW weightEight sevenCols48) = true := by
  decide +kernel

/-- The entries of block 48, part 80. -/
def sevenEntries48_80 : List SixEntry :=
  [
    (5, 16,
      [(30923899052032, 0), (30923781840896, 180), (30863769739264, .negSucc 179),
       (30923767189504, 1080), (30856253575168, .negSucc 1079), (30863637876736, 600),
       (30856136364032, .negSucc 119), (30796124262400, .negSucc 479), (30856121712640, 360),
       (30788608098304, .negSucc 359), (30795992399872, 60), (30788490887168, .negSucc 59)]
     ,
      [(30933430312960, 0), (30925928800256, 180), (30865916698624, .negSucc 179),
       (30925914148864, 1080), (30865784836096, .negSucc 1079), (30858400534528, 600),
       (30858283323392, .negSucc 119), (30798271221760, .negSucc 479), (30858268672000, 360),
       (30798139359232, .negSucc 359), (30790755057664, 60), (30790637846528, .negSucc 59)]
     )
  ]

/-- The tables of the entries of block 48, part 80; evaluated by the kernel. -/
theorem sevenEntries48_80_ok :
    sevenEntries48_80.all (entryOkW weightEight sevenCols48) = true := by
  decide +kernel

/-- The entries of block 48, part 81. -/
def sevenEntries48_81 : List SixEntry :=
  [
    (6, 16,
      [(30923899052032, 1260), (30923781840896, 540), (30863769739264, 720),
       (30923767189504, 720), (30856253575168, .negSucc 719), (30863637876736, 120),
       (30856136364032, .negSucc 359), (30796124262400, .negSucc 599),
       (30856121712640, .negSucc 599), (30788608098304, .negSucc 659),
       (30795992399872, .negSucc 239), (30788490887168, .negSucc 179)]
     ,
      [(30933430312960, 1260), (30925928800256, 540), (30865916698624, 720),
       (30925914148864, 720), (30865784836096, .negSucc 719), (30858400534528, 120),
       (30858283323392, .negSucc 359), (30798271221760, .negSucc 599),
       (30858268672000, .negSucc 599), (30798139359232, .negSucc 659),
       (30790755057664, .negSucc 239), (30790637846528, .negSucc 179)]
     )
  ]

/-- The tables of the entries of block 48, part 81; evaluated by the kernel. -/
theorem sevenEntries48_81_ok :
    sevenEntries48_81.all (entryOkW weightEight sevenCols48) = true := by
  decide +kernel

/-- The entries of block 48, part 82. -/
def sevenEntries48_82 : List SixEntry :=
  [
    (7, 16,
      [(30992484311040, 1260), (30932354998272, 1260), (30924838834176, 0),
       (30864709521408, .negSucc 839), (30857193357312, .negSucc 1259),
       (30797064044544, .negSucc 419)]
     ,
      [(30993559855104, 1260), (30926046240768, 1260), (30925914378240, 0),
       (30858400763904, .negSucc 839), (30858268901376, .negSucc 1259),
       (30790755287040, .negSucc 419)]
     ),
    (8, 16,
      [(30786879234048, 420), (30786864582656, 420), (30786747371520, 840),
       (30786732720128, .negSucc 419), (30786615508992, .negSucc 1259)]
     ,
      [(30820702101504, 420), (30820687450112, 420), (30813185937408, 840),
       (30813171286016, .negSucc 419), (30805669773312, .negSucc 1259)]
     )
  ]

/-- The tables of the entries of block 48, part 82; evaluated by the kernel. -/
theorem sevenEntries48_82_ok :
    sevenEntries48_82.all (entryOkW weightEight sevenCols48) = true := by
  decide +kernel

/-- The entries of block 48, part 83. -/
def sevenEntries48_83 : List SixEntry :=
  [
    (9, 16,
      [(30855464493056, 60), (30855449841664, 360), (30787936227328, .negSucc 359),
       (30855332630528, 1440), (30787819016192, .negSucc 1319), (30855317979136, 1080),
       (30787804364800, .negSucc 1079), (30855200768000, 1260), (30787687153664, .negSucc 1439),
       (30795452391424, .negSucc 59), (30795320528896, .negSucc 119), (30795188666368, 180)]
     ,
      [(30880831643648, 60), (30880816992256, 360), (30820687679488, .negSucc 359),
       (30873315479552, 1440), (30813186166784, .negSucc 1319), (30873300828160, 1080),
       (30813171515392, .negSucc 1079), (30865799315456, 1260), (30805670002688, .negSucc 1439),
       (30820819542016, .negSucc 59), (30813303377920, .negSucc 119), (30805787213824, 180)]
     )
  ]

/-- The tables of the entries of block 48, part 83; evaluated by the kernel. -/
theorem sevenEntries48_83_ok :
    sevenEntries48_83.all (entryOkW weightEight sevenCols48) = true := by
  decide +kernel

/-- The entries of block 48, part 84. -/
def sevenEntries48_84 : List SixEntry :=
  [
    (10, 16,
      [(30855464493056, 360), (30855449841664, 480), (30787936227328, .negSucc 59),
       (30855332630528, 1080), (30787819016192, .negSucc 359), (30855317979136, 180),
       (30787804364800, .negSucc 599), (30855200768000, 0), (30787687153664, .negSucc 1079),
       (30795320528896, 120), (30795452391424, 60), (30795188666368, .negSucc 179)]
     ,
      [(30880831643648, 360), (30880816992256, 480), (30820687679488, .negSucc 59),
       (30873315479552, 1080), (30813186166784, .negSucc 359), (30873300828160, 180),
       (30813171515392, .negSucc 599), (30865799315456, 0), (30805670002688, .negSucc 1079),
       (30813303377920, 120), (30820819542016, 60), (30805787213824, .negSucc 179)]
     )
  ]

/-- The tables of the entries of block 48, part 84; evaluated by the kernel. -/
theorem sevenEntries48_84_ok :
    sevenEntries48_84.all (entryOkW weightEight sevenCols48) = true := by
  decide +kernel

/-- The entries of block 48, part 85. -/
def sevenEntries48_85 : List SixEntry :=
  [
    (11, 16,
      [(30924049752064, 180), (30864037650432, .negSucc 179), (30924035100672, 1080),
       (30856521486336, .negSucc 1079), (30923917889536, 2880), (30863905787904, 1080),
       (30856404275200, .negSucc 2519), (30796392173568, .negSucc 1439), (30923903238144, 2160),
       (30856389623808, .negSucc 1079), (30788876009472, .negSucc 1079), (30923786027008, 1260),
       (30863773925376, 1620), (30856272412672, .negSucc 359), (30796260311040, .negSucc 1079),
       (30788758798336, .negSucc 1439)]
     ,
      [(30940961185792, 180), (30880949084160, .negSucc 179), (30940946534400, 1080),
       (30880817221632, .negSucc 1079), (30933445021696, 2880), (30873432920064, 1080),
       (30873315708928, .negSucc 2519), (30813303607296, .negSucc 1439), (30933430370304, 2160),
       (30873301057536, .negSucc 1079), (30813171744768, .negSucc 1079), (30925928857600, 1260),
       (30865916755968, 1620), (30865799544832, .negSucc 359), (30805787443200, .negSucc 1079),
       (30805670232064, .negSucc 1439)]
     )
  ]

/-- The tables of the entries of block 48, part 85; evaluated by the kernel. -/
theorem sevenEntries48_85_ok :
    sevenEntries48_85.all (entryOkW weightEight sevenCols48) = true := by
  decide +kernel

/-- The entries of block 48, part 86. -/
def sevenEntries48_86 : List SixEntry :=
  [
    (12, 16,
      [(30924049752064, 540), (30864037650432, 300), (30924035100672, 720),
       (30856521486336, 120), (30923917889536, 1080), (30863905787904, 720),
       (30856404275200, 0), (30796392173568, .negSucc 119), (30923903238144, 180),
       (30856389623808, .negSucc 719), (30788876009472, .negSucc 299), (30923786027008, 0),
       (30863773925376, .negSucc 179), (30856272412672, .negSucc 1079),
       (30796260311040, .negSucc 719), (30788758798336, .negSucc 539)]
     ,
      [(30940961185792, 540), (30880949084160, 300), (30940946534400, 720),
       (30880817221632, 120), (30933445021696, 1080), (30873432920064, 720),
       (30873315708928, 0), (30813303607296, .negSucc 119), (30933430370304, 180),
       (30873301057536, .negSucc 719), (30813171744768, .negSucc 299), (30925928857600, 0),
       (30865916755968, .negSucc 179), (30865799544832, .negSucc 1079),
       (30805787443200, .negSucc 719), (30805670232064, .negSucc 539)]
     )
  ]

/-- The tables of the entries of block 48, part 86; evaluated by the kernel. -/
theorem sevenEntries48_86_ok :
    sevenEntries48_86.all (entryOkW weightEight sevenCols48) = true := by
  decide +kernel

/-- The entries of block 48, part 87. -/
def sevenEntries48_87 : List SixEntry :=
  [
    (13, 16,
      [(30992635011072, 180), (30932622909440, .negSucc 179), (30992620359680, 1080),
       (30925106745344, .negSucc 1079), (30992503148544, 1440), (30932491046912, 2520),
       (30924989534208, .negSucc 1079), (30864977432576, .negSucc 2879), (30992488497152, 1080),
       (30924974882816, 1080), (30857461268480, .negSucc 2159), (30932359184384, 1440),
       (30924857671680, 1080), (30864845570048, 360), (30857344057344, .negSucc 1619),
       (30797331955712, .negSucc 1259)]
     ,
      [(31001090727936, 180), (30941078626304, .negSucc 179), (31001076076544, 1080),
       (30940946763776, .negSucc 1079), (30993574563840, 1440), (30933562462208, 2520),
       (30933445251072, .negSucc 1079), (30873433149440, .negSucc 2879), (30993559912448, 1080),
       (30933430599680, 1080), (30873301286912, .negSucc 2159), (30926046298112, 1440),
       (30925929086976, 1080), (30865916985344, 360), (30865799774208, .negSucc 1619),
       (30805787672576, .negSucc 1259)]
     )
  ]

/-- The tables of the entries of block 48, part 87; evaluated by the kernel. -/
theorem sevenEntries48_87_ok :
    sevenEntries48_87.all (entryOkW weightEight sevenCols48) = true := by
  decide +kernel

end DepolarizingThreshold
