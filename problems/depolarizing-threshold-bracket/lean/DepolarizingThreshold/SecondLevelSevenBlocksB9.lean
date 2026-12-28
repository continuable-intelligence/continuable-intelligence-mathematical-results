import DepolarizingThreshold.SecondLevelSevenBlocksB8

/-! Blocks of the second-level law on 7 uses with their checks, evaluated by the kernel on the
fixed tables: the shape, the diagonally dominant remainders of both frames and the tables of the
entries (pairs of columns, keys in base 8). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The entries of block 49, part 3. -/
def sevenEntries49_3 : List SixEntry :=
  [
    (2, 2,
      [(30855078625280, 750), (30795066523648, .negSucc 299), (30855063973888, 1200),
       (30795051872256, 3000), (30787550359552, .negSucc 2399), (30794934661120, .negSucc 2399),
       (30855049322496, .negSucc 1949), (30787535708160, .negSucc 299), (30787418497024, 1200),
       (30787403845632, 900), (30787433148416, 600), (30794920009728, .negSucc 299)]
     ,
      [(30855078625280, 750), (30795066523648, .negSucc 299), (30855063973888, 1200),
       (30795051872256, 3000), (30794934661120, .negSucc 2399), (30787550359552, .negSucc 2399),
       (30855049322496, .negSucc 1949), (30794920009728, .negSucc 299), (30787418497024, 1200),
       (30787403845632, 900), (30787433148416, 600), (30787535708160, .negSucc 299)]
     ),
    (0, 3,
      [(30786610806784, 0), (30786596155392, 600), (30786478944256, .negSucc 599),
       (30786464292864, .negSucc 599), (30786347081728, 600), (30786332430336, 0)]
     ,
      [(30803522240512, 0), (30803507589120, 600), (30796006076416, .negSucc 599),
       (30795991425024, .negSucc 599), (30788489912320, 600), (30788475260928, 0)]
     )
  ]

/-- The tables of the entries of block 49, part 3; evaluated by the kernel. -/
theorem sevenEntries49_3_ok :
    sevenEntries49_3.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 4. -/
def sevenEntries49_4 : List SixEntry :=
  [
    (1, 3,
      [(30855196065792, 600), (30795183964160, .negSucc 599), (30855181414400, 1800),
       (30787667800064, .negSucc 1799), (30855064203264, .negSucc 1799), (30795052101632, 0),
       (30787550588928, 1800), (30855049551872, .negSucc 599), (30787535937536, 600),
       (30794920239104, 600), (30787418726400, .negSucc 599), (30787404075008, 0)]
     ,
      [(30863651782656, 600), (30803639681024, .negSucc 599), (30863637131264, 1800),
       (30803507818496, .negSucc 1799), (30856135618560, .negSucc 1799), (30796123516928, 0),
       (30796006305792, 1800), (30856120967168, .negSucc 599), (30795991654400, 600),
       (30788607352832, 600), (30788490141696, .negSucc 599), (30788475490304, 0)]
     )
  ]

/-- The tables of the entries of block 49, part 4; evaluated by the kernel. -/
theorem sevenEntries49_4_ok :
    sevenEntries49_4.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 5. -/
def sevenEntries49_5 : List SixEntry :=
  [
    (2, 3,
      [(30855196065792, 600), (30795183964160, .negSucc 599), (30855181414400, 3000),
       (30787667800064, .negSucc 1199), (30855064203264, .negSucc 2399),
       (30795052101632, .negSucc 599), (30787550588928, 1200), (30855049551872, .negSucc 1199),
       (30787535937536, .negSucc 599), (30794920239104, 1200), (30787418726400, 600),
       (30787404075008, 0)]
     ,
      [(30863651782656, 600), (30803639681024, .negSucc 599), (30863637131264, 3000),
       (30803507818496, .negSucc 1199), (30856135618560, .negSucc 2399),
       (30796123516928, .negSucc 599), (30796006305792, 1200), (30856120967168, .negSucc 1199),
       (30795991654400, .negSucc 599), (30788607352832, 1200), (30788490141696, 600),
       (30788475490304, 0)]
     )
  ]

/-- The tables of the entries of block 49, part 5; evaluated by the kernel. -/
theorem sevenEntries49_5_ok :
    sevenEntries49_5.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 6. -/
def sevenEntries49_6 : List SixEntry :=
  [
    (3, 3,
      [(30923781324800, 600), (30863769223168, .negSucc 599), (30923766673408, 1800),
       (30856253059072, .negSucc 1799), (30863637360640, .negSucc 1799), (30856135847936, 0),
       (30796123746304, 1800), (30856121196544, .negSucc 599), (30795991883776, 600),
       (30788607582208, 600), (30788490371072, .negSucc 599), (30788475719680, 0)]
     ,
      [(30923781324800, 600), (30863769223168, .negSucc 599), (30923766673408, 1800),
       (30863637360640, .negSucc 1799), (30856253059072, .negSucc 1799), (30856135847936, 0),
       (30796123746304, 1800), (30856121196544, .negSucc 599), (30788607582208, 600),
       (30795991883776, 600), (30788490371072, .negSucc 599), (30788475719680, 0)]
     )
  ]

/-- The tables of the entries of block 49, part 6; evaluated by the kernel. -/
theorem sevenEntries49_6_ok :
    sevenEntries49_6.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 7. -/
def sevenEntries49_7 : List SixEntry :=
  [
    (0, 4,
      [(30786610806784, 300), (30786596155392, 600), (30786478944256, .negSucc 599),
       (30786464292864, .negSucc 1199), (30786347081728, 300), (30786332430336, 600)]
     ,
      [(30803522240512, 300), (30803507589120, 600), (30796006076416, .negSucc 599),
       (30795991425024, .negSucc 1199), (30788489912320, 300), (30788475260928, 600)]
     )
  ]

/-- The tables of the entries of block 49, part 7; evaluated by the kernel. -/
theorem sevenEntries49_7_ok :
    sevenEntries49_7.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 8. -/
def sevenEntries49_8 : List SixEntry :=
  [
    (1, 4,
      [(30855196065792, 600), (30855181414400, 3000), (30787667800064, .negSucc 2999),
       (30855064203264, .negSucc 599), (30787550588928, .negSucc 599),
       (30855049551872, .negSucc 2999), (30787535937536, 3000), (30787418726400, 600),
       (30787404075008, 0), (30795183964160, .negSucc 599), (30795052101632, 1200),
       (30794920239104, .negSucc 599)]
     ,
      [(30863651782656, 600), (30863637131264, 3000), (30803507818496, .negSucc 2999),
       (30856135618560, .negSucc 599), (30796006305792, .negSucc 599),
       (30856120967168, .negSucc 2999), (30795991654400, 3000), (30788490141696, 600),
       (30788475490304, 0), (30803639681024, .negSucc 599), (30796123516928, 1200),
       (30788607352832, .negSucc 599)]
     )
  ]

/-- The tables of the entries of block 49, part 8; evaluated by the kernel. -/
theorem sevenEntries49_8_ok :
    sevenEntries49_8.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 9. -/
def sevenEntries49_9 : List SixEntry :=
  [
    (2, 4,
      [(30855196065792, 1200), (30855181414400, 4200), (30787667800064, .negSucc 2399),
       (30855064203264, .negSucc 1199), (30787550588928, .negSucc 1199),
       (30855049551872, .negSucc 4199), (30787535937536, 600), (30787418726400, 1200),
       (30787404075008, 1800), (30795183964160, .negSucc 299), (30795052101632, 600),
       (30794920239104, .negSucc 299)]
     ,
      [(30863651782656, 1200), (30863637131264, 4200), (30803507818496, .negSucc 2399),
       (30856135618560, .negSucc 1199), (30796006305792, .negSucc 1199),
       (30856120967168, .negSucc 4199), (30795991654400, 600), (30788490141696, 1200),
       (30788475490304, 1800), (30803639681024, .negSucc 299), (30796123516928, 600),
       (30788607352832, .negSucc 299)]
     )
  ]

/-- The tables of the entries of block 49, part 9; evaluated by the kernel. -/
theorem sevenEntries49_9_ok :
    sevenEntries49_9.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 10. -/
def sevenEntries49_10 : List SixEntry :=
  [
    (3, 4,
      [(30923781324800, 600), (30923766673408, 3000), (30856253059072, .negSucc 2999),
       (30856135847936, .negSucc 1199), (30856121196544, .negSucc 2999), (30788607582208, 3000),
       (30788490371072, 600), (30788475719680, 0), (30863769223168, .negSucc 599),
       (30863637360640, 600), (30796123746304, 600), (30795991883776, .negSucc 599)]
     ,
      [(30923781324800, 600), (30923766673408, 3000), (30863637360640, .negSucc 2999),
       (30856135847936, .negSucc 1199), (30856121196544, .negSucc 2999), (30795991883776, 3000),
       (30788490371072, 600), (30788475719680, 0), (30863769223168, .negSucc 599),
       (30856253059072, 600), (30796123746304, 600), (30788607582208, .negSucc 599)]
     )
  ]

/-- The tables of the entries of block 49, part 10; evaluated by the kernel. -/
theorem sevenEntries49_10_ok :
    sevenEntries49_10.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 11. -/
def sevenEntries49_11 : List SixEntry :=
  [
    (4, 4,
      [(30923781324800, 1200), (30923766673408, 4200), (30856253059072, .negSucc 599),
       (30856135847936, .negSucc 2399), (30856121196544, .negSucc 7799), (30788607582208, 600),
       (30788490371072, 1200), (30788475719680, 3600), (30863637360640, .negSucc 599),
       (30863769223168, 600), (30796123746304, .negSucc 599), (30795991883776, 600)]
     ,
      [(30923781324800, 1200), (30923766673408, 4200), (30863637360640, .negSucc 599),
       (30856135847936, .negSucc 2399), (30856121196544, .negSucc 7799), (30795991883776, 600),
       (30788490371072, 1200), (30788475719680, 3600), (30856253059072, .negSucc 599),
       (30863769223168, 600), (30796123746304, .negSucc 599), (30788607582208, 600)]
     ),
    (0, 5,
      [(30786728247296, 50), (30786596384768, 0), (30786464522240, .negSucc 149),
       (30786332659712, 100)]
     ,
      [(30812095397888, 50), (30804579233792, 0), (30797063069696, .negSucc 149),
       (30789546905600, 100)]
     )
  ]

/-- The tables of the entries of block 49, part 11; evaluated by the kernel. -/
theorem sevenEntries49_11_ok :
    sevenEntries49_11.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 12. -/
def sevenEntries49_12 : List SixEntry :=
  [
    (1, 5,
      [(30855313506304, 0), (30855181643776, 600), (30787668029440, .negSucc 599),
       (30855049781248, .negSucc 599), (30787536166912, 600), (30787404304384, 0)]
     ,
      [(30872224940032, 0), (30864708775936, 600), (30804579463168, .negSucc 599),
       (30857192611840, .negSucc 599), (30797063299072, 600), (30789547134976, 0)]
     ),
    (2, 5,
      [(30855313506304, 150), (30855181643776, 600), (30787668029440, .negSucc 599),
       (30855049781248, .negSucc 749), (30787536166912, 300), (30787404304384, 300)]
     ,
      [(30872224940032, 150), (30864708775936, 600), (30804579463168, .negSucc 599),
       (30857192611840, .negSucc 749), (30797063299072, 300), (30789547134976, 300)]
     ),
    (3, 5,
      [(30923898765312, 0), (30923766902784, 600), (30856253288448, .negSucc 599),
       (30856121425920, .negSucc 599), (30788607811584, 600), (30788475949056, 0)]
     ,
      [(30932354482176, 0), (30924838318080, 600), (30864709005312, .negSucc 599),
       (30857192841216, .negSucc 599), (30797063528448, 600), (30789547364352, 0)]
     )
  ]

/-- The tables of the entries of block 49, part 12; evaluated by the kernel. -/
theorem sevenEntries49_12_ok :
    sevenEntries49_12.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 13. -/
def sevenEntries49_13 : List SixEntry :=
  [
    (4, 5,
      [(30923898765312, 300), (30923766902784, 600), (30856253288448, .negSucc 599),
       (30856121425920, .negSucc 1199), (30788607811584, 300), (30788475949056, 600)]
     ,
      [(30932354482176, 300), (30924838318080, 600), (30864709005312, .negSucc 599),
       (30857192841216, .negSucc 1199), (30797063528448, 300), (30789547364352, 600)]
     ),
    (5, 5,
      [(30992484024320, 50), (30924838547456, 0), (30857193070592, .negSucc 149),
       (30789547593728, 100)]
     ,
      [(30992484024320, 50), (30924838547456, 0), (30857193070592, .negSucc 149),
       (30789547593728, 100)]
     ),
    (0, 6,
      [(30786375983104, 150), (30786361331712, .negSucc 299), (30786346680320, 150)]
     ,
      [(30786380111872, 150), (30786365460480, .negSucc 299), (30786350809088, 150)]
     ),
    (1, 6,
      [(30794949140480, 0), (30794934489088, 600), (30787432976384, .negSucc 599),
       (30794919837696, .negSucc 599), (30787418324992, 600)]
     ,
      [(30786497552384, 0), (30786482900992, 600), (30786365689856, .negSucc 599),
       (30786468249600, .negSucc 599), (30786351038464, 600)]
     ),
    (2, 6,
      [(30794949140480, 450), (30794934489088, 0), (30787432976384, .negSucc 899),
       (30794919837696, .negSucc 449), (30787418324992, 900)]
     ,
      [(30786497552384, 450), (30786482900992, 0), (30786365689856, .negSucc 899),
       (30786468249600, .negSucc 449), (30786351038464, 900)]
     )
  ]

/-- The tables of the entries of block 49, part 13; evaluated by the kernel. -/
theorem sevenEntries49_13_ok :
    sevenEntries49_13.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 14. -/
def sevenEntries49_14 : List SixEntry :=
  [
    (3, 6,
      [(30803522297856, 0), (30803507646464, 600), (30796006133760, .negSucc 599),
       (30795991482368, .negSucc 599), (30788489969664, 600)]
     ,
      [(30786614992896, 0), (30786600341504, 600), (30786483130368, .negSucc 599),
       (30786468478976, .negSucc 599), (30786351267840, 600)]
     ),
    (4, 6,
      [(30803522297856, 900), (30803507646464, 0), (30796006133760, .negSucc 1799),
       (30795991482368, 0), (30788489969664, 900)]
     ,
      [(30786614992896, 900), (30786600341504, 0), (30786483130368, .negSucc 1799),
       (30786468478976, 0), (30786351267840, 900)]
     ),
    (5, 6,
      [(30812095455232, 150), (30804579291136, .negSucc 299), (30797063127040, 150)]
     ,
      [(30786732433408, 150), (30786600570880, .negSucc 299), (30786468708352, 150)]
     ),
    (6, 6,
      [(30786409472000, 150), (30786394820608, .negSucc 299), (30786380169216, 150)]
     ,
      [(30786409472000, 150), (30786394820608, .negSucc 299), (30786380169216, 150)]
     ),
    (0, 7,
      [(30786493423616, 1200), (30786376212480, .negSucc 1199), (30786478772224, .negSucc 599),
       (30786361561088, 600), (30786464120832, .negSucc 599), (30786346909696, 600)]
     ,
      [(30794953269248, 1200), (30787451756544, .negSucc 1199), (30794938617856, .negSucc 599),
       (30787437105152, 600), (30794923966464, .negSucc 599), (30787422453760, 600)]
     )
  ]

/-- The tables of the entries of block 49, part 14; evaluated by the kernel. -/
theorem sevenEntries49_14_ok :
    sevenEntries49_14.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 15. -/
def sevenEntries49_15 : List SixEntry :=
  [
    (1, 7,
      [(30855078682624, 3000), (30795066580992, .negSucc 2999), (30794949369856, 0),
       (30855064031232, .negSucc 2399), (30795051929600, 6600), (30787550416896, .negSucc 4199),
       (30794934718464, .negSucc 4199), (30787433205760, 4200), (30855049379840, .negSucc 599),
       (30787535765504, 600), (30794920067072, 600), (30787418554368, .negSucc 599)]
     ,
      [(30855082811392, 3000), (30795070709760, .negSucc 2999), (30787569197056, 0),
       (30855068160000, .negSucc 2399), (30795056058368, 6600), (30794938847232, .negSucc 4199),
       (30787554545664, .negSucc 4199), (30787437334528, 4200), (30855053508608, .negSucc 599),
       (30794924195840, 600), (30787539894272, 600), (30787422683136, .negSucc 599)]
     )
  ]

/-- The tables of the entries of block 49, part 15; evaluated by the kernel. -/
theorem sevenEntries49_15_ok :
    sevenEntries49_15.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 16. -/
def sevenEntries49_16 : List SixEntry :=
  [
    (2, 7,
      [(30855078682624, 4200), (30795066580992, .negSucc 599), (30794949369856, .negSucc 3599),
       (30855064031232, .negSucc 2999), (30795051929600, 6000), (30787550416896, .negSucc 4799),
       (30794934718464, .negSucc 2999), (30787433205760, 4800), (30855049379840, .negSucc 1199),
       (30787535765504, .negSucc 599), (30794920067072, 1200), (30787418554368, 600)]
     ,
      [(30855082811392, 4200), (30795070709760, .negSucc 599), (30787569197056, .negSucc 3599),
       (30855068160000, .negSucc 2999), (30795056058368, 6000), (30794938847232, .negSucc 4799),
       (30787554545664, .negSucc 2999), (30787437334528, 4800), (30855053508608, .negSucc 1199),
       (30794924195840, .negSucc 599), (30787539894272, 1200), (30787422683136, 600)]
     )
  ]

/-- The tables of the entries of block 49, part 16; evaluated by the kernel. -/
theorem sevenEntries49_16_ok :
    sevenEntries49_16.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 17. -/
def sevenEntries49_17 : List SixEntry :=
  [
    (3, 7,
      [(30863651840000, 3000), (30803639738368, .negSucc 2999), (30803522527232, 0),
       (30863637188608, 4200), (30856135675904, .negSucc 6599), (30796123574272, 2400),
       (30803507875840, .negSucc 4199), (30796006363136, 4200), (30856121024512, .negSucc 599),
       (30795991711744, 600), (30788607410176, 600), (30788490199040, .negSucc 599)]
     ,
      [(30855200251904, 3000), (30795188150272, .negSucc 2999), (30787686637568, 0),
       (30855185600512, 4200), (30855068389376, .negSucc 6599), (30795056287744, 2400),
       (30787671986176, .negSucc 4199), (30787554775040, 4200), (30855053737984, .negSucc 599),
       (30787540123648, 600), (30794924425216, 600), (30787422912512, .negSucc 599)]
     )
  ]

/-- The tables of the entries of block 49, part 17; evaluated by the kernel. -/
theorem sevenEntries49_17_ok :
    sevenEntries49_17.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 18. -/
def sevenEntries49_18 : List SixEntry :=
  [
    (4, 7,
      [(30863651840000, 7800), (30803639738368, .negSucc 599), (30803522527232, .negSucc 7199),
       (30863637188608, 3000), (30856135675904, .negSucc 7799), (30796123574272, 1200),
       (30803507875840, .negSucc 2999), (30796006363136, 6600), (30856121024512, .negSucc 2999),
       (30795991711744, 3000), (30788490199040, 600), (30788607410176, .negSucc 599)]
     ,
      [(30855200251904, 7800), (30795188150272, .negSucc 599), (30787686637568, .negSucc 7199),
       (30855185600512, 3000), (30855068389376, .negSucc 7799), (30795056287744, 1200),
       (30787671986176, .negSucc 2999), (30787554775040, 6600), (30855053737984, .negSucc 2999),
       (30787540123648, 3000), (30787422912512, 600), (30794924425216, .negSucc 599)]
     )
  ]

/-- The tables of the entries of block 49, part 18; evaluated by the kernel. -/
theorem sevenEntries49_18_ok :
    sevenEntries49_18.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 19. -/
def sevenEntries49_19 : List SixEntry :=
  [
    (5, 7,
      [(30872224997376, 1200), (30812095684608, .negSucc 1199), (30864708833280, .negSucc 599),
       (30804579520512, 600), (30857192669184, .negSucc 599), (30797063356416, 600)]
     ,
      [(30855317692416, 1200), (30787804078080, .negSucc 1199), (30855185829888, .negSucc 599),
       (30787672215552, 600), (30855053967360, .negSucc 599), (30787540353024, 600)]
     ),
    (6, 7,
      [(30786526912512, 0), (30786512261120, 1800), (30786395049984, .negSucc 1799),
       (30786497609728, .negSucc 1799), (30786380398592, 1800)]
     ,
      [(30794982629376, 0), (30794967977984, 1800), (30787466465280, .negSucc 1799),
       (30794953326592, .negSucc 1799), (30787451813888, 1800)]
     )
  ]

/-- The tables of the entries of block 49, part 19; evaluated by the kernel. -/
theorem sevenEntries49_19_ok :
    sevenEntries49_19.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

/-- The entries of block 49, part 20. -/
def sevenEntries49_20 : List SixEntry :=
  [
    (7, 7,
      [(30855112171520, 3000), (30795100069888, .negSucc 2999), (30855097520128, 4800),
       (30795085418496, .negSucc 599), (30787583905792, .negSucc 4199),
       (30794968207360, .negSucc 4199), (30787466694656, 4200), (30855082868736, .negSucc 7799),
       (30795070767104, 14400), (30787569254400, .negSucc 6599),
       (30794953555968, .negSucc 6599), (30787452043264, 6600)]
     ,
      [(30855112171520, 3000), (30795100069888, .negSucc 2999), (30855097520128, 4800),
       (30795085418496, .negSucc 599), (30794968207360, .negSucc 4199),
       (30787583905792, .negSucc 4199), (30787466694656, 4200), (30855082868736, .negSucc 7799),
       (30795070767104, 14400), (30794953555968, .negSucc 6599),
       (30787569254400, .negSucc 6599), (30787452043264, 6600)]
     )
  ]

/-- The tables of the entries of block 49, part 20; evaluated by the kernel. -/
theorem sevenEntries49_20_ok :
    sevenEntries49_20.all (entryOkW weightEight sevenCols49) = true := by
  decide +kernel

end DepolarizingThreshold
