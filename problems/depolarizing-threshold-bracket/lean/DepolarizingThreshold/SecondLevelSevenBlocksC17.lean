import DepolarizingThreshold.SecondLevelSevenBlocksC16
import DepolarizingThreshold.SecondLevelBaseSplit

/-! Blocks of the second-level law on 7 uses with their checks, evaluated by the kernel on the
fixed tables: the shape, the diagonally dominant remainders of both frames and the tables of the
entries (pairs of columns, keys in base 8). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The entries of block 52, part 1. -/
def sevenEntries52_1 : List SixEntry :=
  [
    (0, 1,
      [(30855196065792, 1728), (30795183964160, .negSucc 1727), (30855181414400, .negSucc 1727),
       (30787667800064, 1728), (30855064203264, .negSucc 1727), (30795052101632, 3456),
       (30787550588928, .negSucc 1727), (30855049551872, 1728), (30787535937536, .negSucc 1727),
       (30794920239104, .negSucc 1727), (30787418726400, 1728), (30787404075008, 0)]
     ,
      [(30863651782656, 1728), (30803639681024, .negSucc 1727), (30863637131264, .negSucc 1727),
       (30803507818496, 1728), (30856135618560, .negSucc 1727), (30796123516928, 3456),
       (30796006305792, .negSucc 1727), (30856120967168, 1728), (30795991654400, .negSucc 1727),
       (30788607352832, .negSucc 1727), (30788490141696, 1728), (30788475490304, 0)]
     )
  ]

/-- The tables of the entries of block 52, part 1; evaluated by the kernel. -/
theorem sevenEntries52_1_ok :
    sevenEntries52_1.all (entryOkW weightEight sevenCols52) = true := by
  decide +kernel

/-- The entries of block 52, part 2. -/
def sevenEntries52_2 : List SixEntry :=
  [
    (1, 1,
      [(30923781324800, 1728), (30863769223168, .negSucc 1727), (30923766673408, .negSucc 1727),
       (30856253059072, 1728), (30863637360640, 1728), (30856135847936, .negSucc 3455),
       (30796123746304, 1728), (30856121196544, 1728), (30788607582208, .negSucc 1727),
       (30795991883776, .negSucc 1727), (30788490371072, 1728), (30788475719680, 0)]
     ,
      [(30923781324800, 1728), (30863769223168, .negSucc 1727), (30923766673408, .negSucc 1727),
       (30863637360640, 1728), (30856253059072, 1728), (30856135847936, .negSucc 3455),
       (30796123746304, 1728), (30856121196544, 1728), (30795991883776, .negSucc 1727),
       (30788607582208, .negSucc 1727), (30788490371072, 1728), (30788475719680, 0)]
     )
  ]

/-- The tables of the entries of block 52, part 2; evaluated by the kernel. -/
theorem sevenEntries52_2_ok :
    sevenEntries52_2.all (entryOkW weightEight sevenCols52) = true := by
  decide +kernel

/-- The entries of block 52, part 3. -/
def sevenEntries52_3 : List SixEntry :=
  [
    (0, 2,
      [(30855078682624, 1728), (30795066580992, .negSucc 1727), (30855064031232, .negSucc 3455),
       (30795051929600, 1728), (30787550416896, 1728), (30794934718464, 1728),
       (30787433205760, .negSucc 1727), (30855049379840, 1728), (30787535765504, .negSucc 1727),
       (30794920067072, .negSucc 1727), (30787418554368, 1728), (30794949369856, 0)]
     ,
      [(30855082811392, 1728), (30795070709760, .negSucc 1727), (30855068160000, .negSucc 3455),
       (30795056058368, 1728), (30794938847232, 1728), (30787554545664, 1728),
       (30787437334528, .negSucc 1727), (30855053508608, 1728), (30794924195840, .negSucc 1727),
       (30787539894272, .negSucc 1727), (30787422683136, 1728), (30787569197056, 0)]
     )
  ]

/-- The tables of the entries of block 52, part 3; evaluated by the kernel. -/
theorem sevenEntries52_3_ok :
    sevenEntries52_3.all (entryOkW weightEight sevenCols52) = true := by
  decide +kernel

/-- The entries of block 52, part 4. -/
def sevenEntries52_4 : List SixEntry :=
  [
    (1, 2,
      [(30863651840000, 1728), (30803639738368, .negSucc 1727), (30863637188608, .negSucc 1727),
       (30856135675904, .negSucc 1727), (30796123574272, 3456), (30803507875840, 1728),
       (30796006363136, .negSucc 1727), (30856121024512, 1728), (30788607410176, .negSucc 1727),
       (30795991711744, .negSucc 1727), (30788490199040, 1728), (30803522527232, 0)]
     ,
      [(30855200251904, 1728), (30795188150272, .negSucc 1727), (30855185600512, .negSucc 1727),
       (30855068389376, .negSucc 1727), (30795056287744, 3456), (30787671986176, 1728),
       (30787554775040, .negSucc 1727), (30855053737984, 1728), (30794924425216, .negSucc 1727),
       (30787540123648, .negSucc 1727), (30787422912512, 1728), (30787686637568, 0)]
     )
  ]

/-- The tables of the entries of block 52, part 4; evaluated by the kernel. -/
theorem sevenEntries52_4_ok :
    sevenEntries52_4.all (entryOkW weightEight sevenCols52) = true := by
  decide +kernel

/-- The entries of block 52, part 5. -/
def sevenEntries52_5 : List SixEntry :=
  [
    (2, 2,
      [(30855112171520, 1728), (30795100069888, .negSucc 1727), (30855097520128, .negSucc 3455),
       (30795085418496, 1728), (30787583905792, 1728), (30794968207360, 1728),
       (30787466694656, .negSucc 1727), (30855082868736, 1728), (30795070767104, 0),
       (30787569254400, .negSucc 1727), (30794953555968, .negSucc 1727), (30787452043264, 1728)]
     ,
      [(30855112171520, 1728), (30795100069888, .negSucc 1727), (30855097520128, .negSucc 3455),
       (30795085418496, 1728), (30794968207360, 1728), (30787583905792, 1728),
       (30787466694656, .negSucc 1727), (30855082868736, 1728), (30795070767104, 0),
       (30794953555968, .negSucc 1727), (30787569254400, .negSucc 1727), (30787452043264, 1728)]
     )
  ]

/-- The tables of the entries of block 52, part 5; evaluated by the kernel. -/
theorem sevenEntries52_5_ok :
    sevenEntries52_5.all (entryOkW weightEight sevenCols52) = true := by
  decide +kernel

/-- The tables of entry (0, 3) of block 52 over the rows [0, 45). -/
def sevenMid52_6_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855196123136, 1386), (30795184021504, .negSucc 1385), (30855078912000, .negSucc 1385),
     (30795066810368, 1386), (30855181471744, .negSucc 1385), (30787667857408, 1386),
     (30855064260608, 1386), (30795052158976, 1386), (30787550646272, .negSucc 2771),
     (30794934947840, .negSucc 1385), (30787433435136, 1386), (30794949599232, 0),
     (30855049609216, 0), (30787535994880, 0), (30794920296448, 0), (30787418783744, 0)]
   ,
    [(30863655968768, 1386), (30803643867136, .negSucc 1385), (30856154456064, .negSucc 1385),
     (30796142354432, 1386), (30863641317376, .negSucc 1385), (30803512004608, 1386),
     (30856139804672, 1386), (30796127703040, 1386), (30796010491904, .negSucc 2771),
     (30788626190336, .negSucc 1385), (30788508979200, 1386), (30788640841728, 0),
     (30856125153280, 0), (30795995840512, 0), (30788611538944, 0), (30788494327808, 0)]
  )

/-- The rows [0, 45) of entry (0, 3) of block 52; evaluated by the kernel. -/
theorem sevenPiece52_6_0 :
    pairTablesW weightEight (sevenCols52.getD 3 []) ([], [])
      (((sevenCols52.getD 0 []).drop 0).take 45) = sevenMid52_6_0 := by
  decide +kernel

/-- The tables of entry (0, 3) of block 52 over the rows [0, 90). -/
def sevenMid52_6_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855196123136, 1722), (30795184021504, .negSucc 1721), (30855078912000, .negSucc 1721),
     (30795066810368, 1722), (30855181471744, .negSucc 1721), (30787667857408, 1722),
     (30855064260608, 1722), (30795052158976, 1722), (30787550646272, .negSucc 3443),
     (30794934947840, .negSucc 1721), (30787433435136, 1722), (30794949599232, 0),
     (30855049609216, 0), (30787535994880, 0), (30794920296448, 0), (30787418783744, 0)]
   ,
    [(30863655968768, 1722), (30803643867136, .negSucc 1721), (30856154456064, .negSucc 1721),
     (30796142354432, 1722), (30863641317376, .negSucc 1721), (30803512004608, 1722),
     (30856139804672, 1722), (30796127703040, 1722), (30796010491904, .negSucc 3443),
     (30788626190336, .negSucc 1721), (30788508979200, 1722), (30788640841728, 0),
     (30856125153280, 0), (30795995840512, 0), (30788611538944, 0), (30788494327808, 0)]
  )

/-- The rows [45, 90) of entry (0, 3) of block 52; evaluated by the kernel. -/
theorem sevenPiece52_6_1 :
    pairTablesW weightEight (sevenCols52.getD 3 []) sevenMid52_6_0
      (((sevenCols52.getD 0 []).drop 45).take 45) = sevenMid52_6_1 := by
  decide +kernel

/-- The tables of entry (0, 3) of block 52. -/
def sevenTab52_6 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855196123136, 1728), (30795184021504, .negSucc 1727), (30855078912000, .negSucc 1727),
     (30795066810368, 1728), (30855181471744, .negSucc 1727), (30787667857408, 1728),
     (30855064260608, 1728), (30795052158976, 1728), (30787550646272, .negSucc 3455),
     (30794934947840, .negSucc 1727), (30787433435136, 1728), (30794949599232, 0),
     (30855049609216, 0), (30787535994880, 0), (30794920296448, 0), (30787418783744, 0)]
   ,
    [(30863655968768, 1728), (30803643867136, .negSucc 1727), (30856154456064, .negSucc 1727),
     (30796142354432, 1728), (30863641317376, .negSucc 1727), (30803512004608, 1728),
     (30856139804672, 1728), (30796127703040, 1728), (30796010491904, .negSucc 3455),
     (30788626190336, .negSucc 1727), (30788508979200, 1728), (30788640841728, 0),
     (30856125153280, 0), (30795995840512, 0), (30788611538944, 0), (30788494327808, 0)]
  )

/-- The rows from 90 on of entry (0, 3) of block 52; evaluated by the kernel. -/
theorem sevenPiece52_6_2 :
    pairTablesW weightEight (sevenCols52.getD 3 []) sevenMid52_6_1
      ((sevenCols52.getD 0 []).drop 90) = sevenTab52_6 := by
  decide +kernel

/-- The entries of block 52, part 6. -/
def sevenEntries52_6 : List SixEntry := [(0, 3, sevenTab52_6.1, sevenTab52_6.2)]

/-- The tables of entry (0, 3) of block 52, from its pieces of rows. -/
theorem sevenEntries52_6_ok :
    sevenEntries52_6.all (entryOkW weightEight sevenCols52) = true := by
  have h2 := sevenPiece52_6_2
  have h1 := (pairTablesW_drop_step 90 rfl sevenPiece52_6_1).trans h2
  have h0 := (pairTablesW_drop_step 45 rfl sevenPiece52_6_0).trans h1
  exact entries_single_ok h0

/-- The tables of entry (1, 3) of block 52 over the rows [0, 45). -/
def sevenMid52_7_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923781382144, 1398), (30863769280512, .negSucc 1397), (30863652069376, .negSucc 1397),
     (30803639967744, 1398), (30923766730752, .negSucc 1397), (30856253116416, 1398),
     (30863637417984, 2796), (30856135905280, .negSucc 1397), (30796123803648, .negSucc 1397),
     (30803508105216, .negSucc 1397), (30796006592512, 1398), (30803522756608, 0),
     (30856121253888, 0), (30795991941120, 0), (30788607639552, 0), (30788490428416, 0)]
   ,
    [(30923785510912, 1398), (30863773409280, .negSucc 1397), (30856271896576, .negSucc 1397),
     (30796259794944, 1398), (30923770859520, .negSucc 1397), (30863641546752, 1398),
     (30856257245184, 2796), (30856140034048, .negSucc 1397), (30796127932416, .negSucc 1397),
     (30788743630848, .negSucc 1397), (30788626419712, 1398), (30788758282240, 0),
     (30856125382656, 0), (30788611768320, 0), (30795996069888, 0), (30788494557184, 0)]
  )

/-- The rows [0, 45) of entry (1, 3) of block 52; evaluated by the kernel. -/
theorem sevenPiece52_7_0 :
    pairTablesW weightEight (sevenCols52.getD 3 []) ([], [])
      (((sevenCols52.getD 1 []).drop 0).take 45) = sevenMid52_7_0 := by
  decide +kernel

/-- The tables of entry (1, 3) of block 52 over the rows [0, 90). -/
def sevenMid52_7_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923781382144, 1704), (30863769280512, .negSucc 1703), (30863652069376, .negSucc 1703),
     (30803639967744, 1704), (30923766730752, .negSucc 1703), (30856253116416, 1704),
     (30863637417984, 3408), (30856135905280, .negSucc 1703), (30796123803648, .negSucc 1703),
     (30803508105216, .negSucc 1703), (30796006592512, 1704), (30803522756608, 0),
     (30856121253888, 0), (30795991941120, 0), (30788607639552, 0), (30788490428416, 0)]
   ,
    [(30923785510912, 1704), (30863773409280, .negSucc 1703), (30856271896576, .negSucc 1703),
     (30796259794944, 1704), (30923770859520, .negSucc 1703), (30863641546752, 1704),
     (30856257245184, 3408), (30856140034048, .negSucc 1703), (30796127932416, .negSucc 1703),
     (30788743630848, .negSucc 1703), (30788626419712, 1704), (30788758282240, 0),
     (30856125382656, 0), (30788611768320, 0), (30795996069888, 0), (30788494557184, 0)]
  )

/-- The rows [45, 90) of entry (1, 3) of block 52; evaluated by the kernel. -/
theorem sevenPiece52_7_1 :
    pairTablesW weightEight (sevenCols52.getD 3 []) sevenMid52_7_0
      (((sevenCols52.getD 1 []).drop 45).take 45) = sevenMid52_7_1 := by
  decide +kernel

/-- The tables of entry (1, 3) of block 52. -/
def sevenTab52_7 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30923781382144, 1728), (30863769280512, .negSucc 1727), (30863652069376, .negSucc 1727),
     (30803639967744, 1728), (30923766730752, .negSucc 1727), (30856253116416, 1728),
     (30863637417984, 3456), (30856135905280, .negSucc 1727), (30796123803648, .negSucc 1727),
     (30803508105216, .negSucc 1727), (30796006592512, 1728), (30803522756608, 0),
     (30856121253888, 0), (30795991941120, 0), (30788607639552, 0), (30788490428416, 0)]
   ,
    [(30923785510912, 1728), (30863773409280, .negSucc 1727), (30856271896576, .negSucc 1727),
     (30796259794944, 1728), (30923770859520, .negSucc 1727), (30863641546752, 1728),
     (30856257245184, 3456), (30856140034048, .negSucc 1727), (30796127932416, .negSucc 1727),
     (30788743630848, .negSucc 1727), (30788626419712, 1728), (30788758282240, 0),
     (30856125382656, 0), (30788611768320, 0), (30795996069888, 0), (30788494557184, 0)]
  )

/-- The rows from 90 on of entry (1, 3) of block 52; evaluated by the kernel. -/
theorem sevenPiece52_7_2 :
    pairTablesW weightEight (sevenCols52.getD 3 []) sevenMid52_7_1
      ((sevenCols52.getD 1 []).drop 90) = sevenTab52_7 := by
  decide +kernel

/-- The entries of block 52, part 7. -/
def sevenEntries52_7 : List SixEntry := [(1, 3, sevenTab52_7.1, sevenTab52_7.2)]

/-- The tables of entry (1, 3) of block 52, from its pieces of rows. -/
theorem sevenEntries52_7_ok :
    sevenEntries52_7.all (entryOkW weightEight sevenCols52) = true := by
  have h2 := sevenPiece52_7_2
  have h1 := (pairTablesW_drop_step 90 rfl sevenPiece52_7_1).trans h2
  have h0 := (pairTablesW_drop_step 45 rfl sevenPiece52_7_0).trans h1
  exact entries_single_ok h0

/-- The tables of entry (2, 3) of block 52 over the rows [0, 45). -/
def sevenMid52_8_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855229612032, 0), (30795217510400, 0), (30855214960640, 390),
     (30795202859008, .negSucc 389), (30787701346304, 0), (30855097749504, .negSucc 389),
     (30795085647872, 390), (30787584135168, 0), (30855200309248, .negSucc 389),
     (30795188207616, 0), (30787686694912, 390), (30855083098112, 390), (30795070996480, 390),
     (30787569483776, .negSucc 779), (30794953785344, .negSucc 389), (30787452272640, 390)]
   ,
    [(30863685328896, 0), (30803673227264, 0), (30863670677504, 390),
     (30803658575872, .negSucc 389), (30803541364736, 0), (30856169164800, .negSucc 389),
     (30796157063168, 390), (30796039852032, 0), (30863656026112, .negSucc 389),
     (30803643924480, 0), (30803526713344, 390), (30856154513408, 390), (30796142411776, 390),
     (30796025200640, .negSucc 779), (30788640899072, .negSucc 389), (30788523687936, 390)]
  )

/-- The rows [0, 45) of entry (2, 3) of block 52; evaluated by the kernel. -/
theorem sevenPiece52_8_0 :
    pairTablesW weightEight (sevenCols52.getD 3 []) ([], [])
      (((sevenCols52.getD 2 []).drop 0).take 45) = sevenMid52_8_0 := by
  decide +kernel

/-- The tables of entry (2, 3) of block 52 over the rows [0, 90). -/
def sevenMid52_8_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855229612032, 0), (30795217510400, 0), (30855214960640, 1674),
     (30795202859008, .negSucc 1673), (30787701346304, 0), (30855097749504, .negSucc 1673),
     (30795085647872, 1674), (30787584135168, 0), (30855200309248, .negSucc 1673),
     (30795188207616, 0), (30787686694912, 1674), (30855083098112, 1674),
     (30795070996480, 1674), (30787569483776, .negSucc 3347), (30794953785344, .negSucc 1673),
     (30787452272640, 1674)]
   ,
    [(30863685328896, 0), (30803673227264, 0), (30863670677504, 1674),
     (30803658575872, .negSucc 1673), (30803541364736, 0), (30856169164800, .negSucc 1673),
     (30796157063168, 1674), (30796039852032, 0), (30863656026112, .negSucc 1673),
     (30803643924480, 0), (30803526713344, 1674), (30856154513408, 1674),
     (30796142411776, 1674), (30796025200640, .negSucc 3347), (30788640899072, .negSucc 1673),
     (30788523687936, 1674)]
  )

/-- The rows [45, 90) of entry (2, 3) of block 52; evaluated by the kernel. -/
theorem sevenPiece52_8_1 :
    pairTablesW weightEight (sevenCols52.getD 3 []) sevenMid52_8_0
      (((sevenCols52.getD 2 []).drop 45).take 45) = sevenMid52_8_1 := by
  decide +kernel

/-- The tables of entry (2, 3) of block 52. -/
def sevenTab52_8 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30855229612032, 0), (30795217510400, 0), (30855214960640, 1728),
     (30795202859008, .negSucc 1727), (30787701346304, 0), (30855097749504, .negSucc 1727),
     (30795085647872, 1728), (30787584135168, 0), (30855200309248, .negSucc 1727),
     (30795188207616, 0), (30787686694912, 1728), (30855083098112, 1728),
     (30795070996480, 1728), (30787569483776, .negSucc 3455), (30794953785344, .negSucc 1727),
     (30787452272640, 1728)]
   ,
    [(30863685328896, 0), (30803673227264, 0), (30863670677504, 1728),
     (30803658575872, .negSucc 1727), (30803541364736, 0), (30856169164800, .negSucc 1727),
     (30796157063168, 1728), (30796039852032, 0), (30863656026112, .negSucc 1727),
     (30803643924480, 0), (30803526713344, 1728), (30856154513408, 1728),
     (30796142411776, 1728), (30796025200640, .negSucc 3455), (30788640899072, .negSucc 1727),
     (30788523687936, 1728)]
  )

/-- The rows from 90 on of entry (2, 3) of block 52; evaluated by the kernel. -/
theorem sevenPiece52_8_2 :
    pairTablesW weightEight (sevenCols52.getD 3 []) sevenMid52_8_1
      ((sevenCols52.getD 2 []).drop 90) = sevenTab52_8 := by
  decide +kernel

/-- The entries of block 52, part 8. -/
def sevenEntries52_8 : List SixEntry := [(2, 3, sevenTab52_8.1, sevenTab52_8.2)]

/-- The tables of entry (2, 3) of block 52, from its pieces of rows. -/
theorem sevenEntries52_8_ok :
    sevenEntries52_8.all (entryOkW weightEight sevenCols52) = true := by
  have h2 := sevenPiece52_8_2
  have h1 := (pairTablesW_drop_step 90 rfl sevenPiece52_8_1).trans h2
  have h0 := (pairTablesW_drop_step 45 rfl sevenPiece52_8_0).trans h1
  exact entries_single_ok h0

end DepolarizingThreshold
