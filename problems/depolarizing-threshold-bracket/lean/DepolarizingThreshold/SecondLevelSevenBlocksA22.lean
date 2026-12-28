import DepolarizingThreshold.SecondLevelSevenBlocksA21
import DepolarizingThreshold.SecondLevelBaseSplit

/-! Blocks of the second-level law on 7 uses with their checks, evaluated by the kernel on the
fixed tables: the shape, the diagonally dominant remainders of both frames and the tables of the
entries (pairs of columns, keys in base 8). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The tables of entry (8, 8) of block 51 over the rows [0, 44). -/
def sevenMid51_41_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992517570560, 176), (30932505468928, .negSucc 175), (30992502919168, 704),
     (30932490817536, .negSucc 351), (30924989304832, .negSucc 703), (30864977203200, 352),
     (30932373606400, .negSucc 351), (30924872093696, .negSucc 351), (30864859992064, 704),
     (30992488267776, 176), (30924974653440, .negSucc 351), (30857461039104, 176),
     (30932358955008, .negSucc 175), (30924857442304, .negSucc 703), (30864845340672, 704),
     (30857343827968, 704), (30797331726336, .negSucc 527), (30864728129536, 352),
     (30857226616832, 176), (30797214515200, .negSucc 527), (30872493367296, 0),
     (30872361504768, 0), (30804847890432, 0), (30872229642240, 0), (30804716027904, 0)]
   ,
    [(30992517570560, 176), (30932505468928, .negSucc 175), (30992502919168, 704),
     (30932490817536, .negSucc 351), (30932373606400, .negSucc 703), (30872361504768, 352),
     (30924989304832, .negSucc 351), (30924872093696, .negSucc 351), (30864859992064, 704),
     (30992488267776, 176), (30932358955008, .negSucc 351), (30872229642240, 176),
     (30924974653440, .negSucc 175), (30924857442304, .negSucc 703), (30864845340672, 704),
     (30864728129536, 704), (30804716027904, .negSucc 527), (30857343827968, 352),
     (30857226616832, 176), (30797214515200, .negSucc 527), (30872493367296, 0),
     (30864977203200, 0), (30804847890432, 0), (30857461039104, 0), (30797331726336, 0)]
  )

/-- The rows [0, 44) of entry (8, 8) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_41_0 :
    pairTablesW weightEight (sevenCols51.getD 8 []) ([], [])
      (((sevenCols51.getD 8 []).drop 0).take 44) = sevenMid51_41_0 := by
  decide +kernel

/-- The tables of entry (8, 8) of block 51 over the rows [0, 88). -/
def sevenMid51_41_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992517570560, 379), (30932505468928, .negSucc 312), (30992502919168, 1450),
     (30932490817536, .negSucc 559), (30924989304832, .negSucc 1449), (30864977203200, 560),
     (30932373606400, .negSucc 889), (30924872093696, .negSucc 757), (30864859992064, 1516),
     (30992488267776, 346), (30924974653440, .negSucc 691), (30857461039104, 346),
     (30932358955008, .negSucc 411), (30924857442304, .negSucc 1449), (30864845340672, 1384),
     (30857343827968, 1450), (30797331726336, .negSucc 971), (30864728129536, 890),
     (30857226616832, 379), (30797214515200, .negSucc 1202), (30872493367296, .negSucc 65),
     (30872361504768, 0), (30804847890432, 132), (30872229642240, 66),
     (30804716027904, .negSucc 131)]
   ,
    [(30992517570560, 379), (30932505468928, .negSucc 312), (30992502919168, 1450),
     (30932490817536, .negSucc 559), (30932373606400, .negSucc 1449), (30872361504768, 560),
     (30924989304832, .negSucc 889), (30924872093696, .negSucc 757), (30864859992064, 1516),
     (30992488267776, 346), (30932358955008, .negSucc 691), (30872229642240, 346),
     (30924974653440, .negSucc 411), (30924857442304, .negSucc 1449), (30864845340672, 1384),
     (30864728129536, 1450), (30804716027904, .negSucc 971), (30857343827968, 890),
     (30857226616832, 379), (30797214515200, .negSucc 1202), (30872493367296, .negSucc 65),
     (30864977203200, 0), (30804847890432, 132), (30857461039104, 66),
     (30797331726336, .negSucc 131)]
  )

/-- The rows [44, 88) of entry (8, 8) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_41_1 :
    pairTablesW weightEight (sevenCols51.getD 8 []) sevenMid51_41_0
      (((sevenCols51.getD 8 []).drop 44).take 44) = sevenMid51_41_1 := by
  decide +kernel

/-- The tables of entry (8, 8) of block 51 over the rows [0, 132). -/
def sevenMid51_41_2 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992517570560, 483), (30932505468928, .negSucc 308), (30992502919168, 1758),
     (30932490817536, .negSucc 443), (30924989304832, .negSucc 1757), (30864977203200, 444),
     (30932373606400, .negSucc 1313), (30924872093696, .negSucc 965), (30864859992064, 1932),
     (30992488267776, 396), (30924974653440, .negSucc 791), (30857461039104, 396),
     (30932358955008, .negSucc 569), (30924857442304, .negSucc 1757), (30864845340672, 1584),
     (30857343827968, 1758), (30797331726336, .negSucc 1013), (30864728129536, 1314),
     (30857226616832, 483), (30797214515200, .negSucc 1622), (30872493367296, .negSucc 173),
     (30872361504768, 0), (30804847890432, 348), (30872229642240, 174),
     (30804716027904, .negSucc 347)]
   ,
    [(30992517570560, 483), (30932505468928, .negSucc 308), (30992502919168, 1758),
     (30932490817536, .negSucc 443), (30932373606400, .negSucc 1757), (30872361504768, 444),
     (30924989304832, .negSucc 1313), (30924872093696, .negSucc 965), (30864859992064, 1932),
     (30992488267776, 396), (30932358955008, .negSucc 791), (30872229642240, 396),
     (30924974653440, .negSucc 569), (30924857442304, .negSucc 1757), (30864845340672, 1584),
     (30864728129536, 1758), (30804716027904, .negSucc 1013), (30857343827968, 1314),
     (30857226616832, 483), (30797214515200, .negSucc 1622), (30872493367296, .negSucc 173),
     (30864977203200, 0), (30804847890432, 348), (30857461039104, 174),
     (30797331726336, .negSucc 347)]
  )

/-- The rows [88, 132) of entry (8, 8) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_41_2 :
    pairTablesW weightEight (sevenCols51.getD 8 []) sevenMid51_41_1
      (((sevenCols51.getD 8 []).drop 88).take 44) = sevenMid51_41_2 := by
  decide +kernel

/-- The tables of entry (8, 8) of block 51 over the rows [0, 176). -/
def sevenMid51_41_3 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992517570560, 612), (30932505468928, .negSucc 251), (30992502919168, 2088),
     (30932490817536, .negSucc 143), (30924989304832, .negSucc 2087), (30864977203200, 144),
     (30932373606400, .negSucc 1943), (30924872093696, .negSucc 1223), (30864859992064, 2448),
     (30992488267776, 432), (30924974653440, .negSucc 863), (30857461039104, 432),
     (30932358955008, .negSucc 791), (30924857442304, .negSucc 2087), (30864845340672, 1728),
     (30857343827968, 2088), (30797331726336, .negSucc 935), (30864728129536, 1944),
     (30857226616832, 612), (30797214515200, .negSucc 2195), (30872493367296, .negSucc 359),
     (30872361504768, 0), (30804847890432, 720), (30872229642240, 360),
     (30804716027904, .negSucc 719)]
   ,
    [(30992517570560, 612), (30932505468928, .negSucc 251), (30992502919168, 2088),
     (30932490817536, .negSucc 143), (30932373606400, .negSucc 2087), (30872361504768, 144),
     (30924989304832, .negSucc 1943), (30924872093696, .negSucc 1223), (30864859992064, 2448),
     (30992488267776, 432), (30932358955008, .negSucc 863), (30872229642240, 432),
     (30924974653440, .negSucc 791), (30924857442304, .negSucc 2087), (30864845340672, 1728),
     (30864728129536, 2088), (30804716027904, .negSucc 935), (30857343827968, 1944),
     (30857226616832, 612), (30797214515200, .negSucc 2195), (30872493367296, .negSucc 359),
     (30864977203200, 0), (30804847890432, 720), (30857461039104, 360),
     (30797331726336, .negSucc 719)]
  )

/-- The rows [132, 176) of entry (8, 8) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_41_3 :
    pairTablesW weightEight (sevenCols51.getD 8 []) sevenMid51_41_2
      (((sevenCols51.getD 8 []).drop 132).take 44) = sevenMid51_41_3 := by
  decide +kernel

/-- The tables of entry (8, 8) of block 51. -/
def sevenTab51_41 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30992517570560, 648), (30932505468928, .negSucc 215), (30992502919168, 2160),
     (30932490817536, 0), (30924989304832, .negSucc 2159), (30864977203200, 0),
     (30932373606400, .negSucc 2159), (30924872093696, .negSucc 1295), (30864859992064, 2592),
     (30992488267776, 432), (30924974653440, .negSucc 863), (30857461039104, 432),
     (30932358955008, .negSucc 863), (30924857442304, .negSucc 2159), (30864845340672, 1728),
     (30857343827968, 2160), (30797331726336, .negSucc 863), (30864728129536, 2160),
     (30857226616832, 648), (30797214515200, .negSucc 2375), (30872493367296, .negSucc 431),
     (30872361504768, 0), (30804847890432, 864), (30872229642240, 432),
     (30804716027904, .negSucc 863)]
   ,
    [(30992517570560, 648), (30932505468928, .negSucc 215), (30992502919168, 2160),
     (30932490817536, 0), (30932373606400, .negSucc 2159), (30872361504768, 0),
     (30924989304832, .negSucc 2159), (30924872093696, .negSucc 1295), (30864859992064, 2592),
     (30992488267776, 432), (30932358955008, .negSucc 863), (30872229642240, 432),
     (30924974653440, .negSucc 863), (30924857442304, .negSucc 2159), (30864845340672, 1728),
     (30864728129536, 2160), (30804716027904, .negSucc 863), (30857343827968, 2160),
     (30857226616832, 648), (30797214515200, .negSucc 2375), (30872493367296, .negSucc 431),
     (30864977203200, 0), (30804847890432, 864), (30857461039104, 432),
     (30797331726336, .negSucc 863)]
  )

/-- The rows from 176 on of entry (8, 8) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_41_4 :
    pairTablesW weightEight (sevenCols51.getD 8 []) sevenMid51_41_3
      ((sevenCols51.getD 8 []).drop 176) = sevenTab51_41 := by
  decide +kernel

/-- The entries of block 51, part 41. -/
def sevenEntries51_41 : List SixEntry := [(8, 8, sevenTab51_41.1, sevenTab51_41.2)]

/-- The tables of entry (8, 8) of block 51, from its pieces of rows. -/
theorem sevenEntries51_41_ok :
    sevenEntries51_41.all (entryOkW weightEight sevenCols51) = true := by
  have h4 := sevenPiece51_41_4
  have h3 := (pairTablesW_drop_step 176 rfl sevenPiece51_41_3).trans h4
  have h2 := (pairTablesW_drop_step 132 rfl sevenPiece51_41_2).trans h3
  have h1 := (pairTablesW_drop_step 88 rfl sevenPiece51_41_1).trans h2
  have h0 := (pairTablesW_drop_step 44 rfl sevenPiece51_41_0).trans h1
  exact entries_single_ok h0

/-- The entries of block 51, part 42. -/
def sevenEntries51_42 : List SixEntry :=
  [
    (0, 9,
      [(30786728534016, 1080), (30786611322880, .negSucc 1079), (30786596671488, .negSucc 2159),
       (30786479460352, 2160), (30786464808960, 1080), (30786347597824, .negSucc 1079)]
     ,
      [(30813171228672, 1080), (30805669715968, .negSucc 1079), (30805655064576, .negSucc 2159),
       (30798153551872, 2160), (30798138900480, 1080), (30790637387776, .negSucc 1079)]
     )
  ]

/-- The tables of the entries of block 51, part 42; evaluated by the kernel. -/
theorem sevenEntries51_42_ok :
    sevenEntries51_42.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 43. -/
def sevenEntries51_43 : List SixEntry :=
  [
    (1, 9,
      [(30855313793024, 3240), (30855196581888, .negSucc 2159), (30795184480256, .negSucc 1079),
       (30855181930496, .negSucc 4319), (30787668316160, .negSucc 2159), (30855064719360, 2160),
       (30795052617728, 2160), (30787551105024, 2160), (30855050067968, 1080),
       (30787536453632, 2160), (30794920755200, .negSucc 1079), (30787419242496, .negSucc 2159)]
     ,
      [(30873300770816, 3240), (30865799258112, .negSucc 2159), (30805787156480, .negSucc 1079),
       (30865784606720, .negSucc 4319), (30805655293952, .negSucc 2159), (30858283094016, 2160),
       (30798270992384, 2160), (30798153781248, 2160), (30858268442624, 1080),
       (30798139129856, 2160), (30790754828288, .negSucc 1079), (30790637617152, .negSucc 2159)]
     )
  ]

/-- The tables of the entries of block 51, part 43; evaluated by the kernel. -/
theorem sevenEntries51_43_ok :
    sevenEntries51_43.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 44. -/
def sevenEntries51_44 : List SixEntry :=
  [
    (2, 9,
      [(30923899052032, 3240), (30923781840896, .negSucc 1079), (30863769739264, .negSucc 2159),
       (30923767189504, .negSucc 2159), (30856253575168, .negSucc 4319), (30863637876736, 2160),
       (30856136364032, 2160), (30796124262400, 2160), (30856121712640, 2160),
       (30788608098304, 1080), (30795992399872, .negSucc 2159), (30788490887168, .negSucc 1079)]
     ,
      [(30933430312960, 3240), (30925928800256, .negSucc 1079), (30865916698624, .negSucc 2159),
       (30925914148864, .negSucc 2159), (30865784836096, .negSucc 4319), (30858400534528, 2160),
       (30858283323392, 2160), (30798271221760, 2160), (30858268672000, 2160),
       (30798139359232, 1080), (30790755057664, .negSucc 2159), (30790637846528, .negSucc 1079)]
     )
  ]

/-- The tables of the entries of block 51, part 44; evaluated by the kernel. -/
theorem sevenEntries51_44_ok :
    sevenEntries51_44.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 45. -/
def sevenEntries51_45 : List SixEntry :=
  [
    (3, 9,
      [(30992484311040, 1080), (30932354998272, .negSucc 1079), (30924838834176, .negSucc 2159),
       (30864709521408, 2160), (30857193357312, 1080), (30797064044544, .negSucc 1079)]
     ,
      [(30993559855104, 1080), (30926046240768, .negSucc 1079), (30925914378240, .negSucc 2159),
       (30858400763904, 2160), (30858268901376, 1080), (30790755287040, .negSucc 1079)]
     )
  ]

/-- The tables of the entries of block 51, part 45; evaluated by the kernel. -/
theorem sevenEntries51_45_ok :
    sevenEntries51_45.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The entries of block 51, part 46. -/
def sevenEntries51_46 : List SixEntry :=
  [
    (4, 9,
      [(30855464493056, 1080), (30795452391424, .negSucc 1079), (30855449841664, 2160),
       (30787936227328, .negSucc 2159), (30855332630528, .negSucc 4319), (30795320528896, 2160),
       (30787819016192, 2160), (30855317979136, .negSucc 2159), (30787804364800, 2160),
       (30855200768000, 3240), (30795188666368, .negSucc 1079), (30787687153664, .negSucc 2159)]
     ,
      [(30880831643648, 1080), (30820819542016, .negSucc 1079), (30880816992256, 2160),
       (30820687679488, .negSucc 2159), (30873315479552, .negSucc 4319), (30813303377920, 2160),
       (30813186166784, 2160), (30873300828160, .negSucc 2159), (30813171515392, 2160),
       (30865799315456, 3240), (30805787213824, .negSucc 1079), (30805670002688, .negSucc 2159)]
     )
  ]

/-- The tables of the entries of block 51, part 46; evaluated by the kernel. -/
theorem sevenEntries51_46_ok :
    sevenEntries51_46.all (entryOkW weightEight sevenCols51) = true := by
  decide +kernel

/-- The tables of entry (5, 9) of block 51 over the rows [0, 76). -/
def sevenMid51_47_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30924049752064, 104), (30864037650432, .negSucc 103), (30924035100672, 208),
     (30856521486336, .negSucc 207), (30923917889536, 846), (30863905787904, .negSucc 1053),
     (30856404275200, .negSucc 1053), (30796392173568, 1262), (30923903238144, 423),
     (30856389623808, .negSucc 1053), (30788876009472, 631), (30923786027008, .negSucc 1580),
     (30863773925376, 1158), (30856272412672, 2316), (30796260311040, .negSucc 1261),
     (30788758798336, .negSucc 630)]
   ,
    [(30940961185792, 104), (30880949084160, .negSucc 103), (30940946534400, 208),
     (30880817221632, .negSucc 207), (30933445021696, 846), (30873432920064, .negSucc 1053),
     (30873315708928, .negSucc 1053), (30813303607296, 1262), (30933430370304, 423),
     (30873301057536, .negSucc 1053), (30813171744768, 631), (30925928857600, .negSucc 1580),
     (30865916755968, 1158), (30865799544832, 2316), (30805787443200, .negSucc 1261),
     (30805670232064, .negSucc 630)]
  )

/-- The rows [0, 76) of entry (5, 9) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_47_0 :
    pairTablesW weightEight (sevenCols51.getD 9 []) ([], [])
      (((sevenCols51.getD 5 []).drop 0).take 76) = sevenMid51_47_0 := by
  decide +kernel

/-- The tables of entry (5, 9) of block 51 over the rows [0, 152). -/
def sevenMid51_47_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30924049752064, 90), (30864037650432, .negSucc 89), (30924035100672, 180),
     (30856521486336, .negSucc 179), (30923917889536, 1680), (30863905787904, .negSucc 1859),
     (30856404275200, .negSucc 1859), (30796392173568, 2040), (30923903238144, 840),
     (30856389623808, .negSucc 1859), (30788876009472, 1020), (30923786027008, .negSucc 2789),
     (30863773925376, 1950), (30856272412672, 3900), (30796260311040, .negSucc 2039),
     (30788758798336, .negSucc 1019)]
   ,
    [(30940961185792, 90), (30880949084160, .negSucc 89), (30940946534400, 180),
     (30880817221632, .negSucc 179), (30933445021696, 1680), (30873432920064, .negSucc 1859),
     (30873315708928, .negSucc 1859), (30813303607296, 2040), (30933430370304, 840),
     (30873301057536, .negSucc 1859), (30813171744768, 1020), (30925928857600, .negSucc 2789),
     (30865916755968, 1950), (30865799544832, 3900), (30805787443200, .negSucc 2039),
     (30805670232064, .negSucc 1019)]
  )

/-- The rows [76, 152) of entry (5, 9) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_47_1 :
    pairTablesW weightEight (sevenCols51.getD 9 []) sevenMid51_47_0
      (((sevenCols51.getD 5 []).drop 76).take 76) = sevenMid51_47_1 := by
  decide +kernel

/-- The tables of entry (5, 9) of block 51. -/
def sevenTab51_47 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30924049752064, 0), (30864037650432, 0), (30924035100672, 0), (30856521486336, 0),
     (30923917889536, 2160), (30863905787904, .negSucc 2159), (30856404275200, .negSucc 2159),
     (30796392173568, 2160), (30923903238144, 1080), (30856389623808, .negSucc 2159),
     (30788876009472, 1080), (30923786027008, .negSucc 3239), (30863773925376, 2160),
     (30856272412672, 4320), (30796260311040, .negSucc 2159), (30788758798336, .negSucc 1079)]
   ,
    [(30940961185792, 0), (30880949084160, 0), (30940946534400, 0), (30880817221632, 0),
     (30933445021696, 2160), (30873432920064, .negSucc 2159), (30873315708928, .negSucc 2159),
     (30813303607296, 2160), (30933430370304, 1080), (30873301057536, .negSucc 2159),
     (30813171744768, 1080), (30925928857600, .negSucc 3239), (30865916755968, 2160),
     (30865799544832, 4320), (30805787443200, .negSucc 2159), (30805670232064, .negSucc 1079)]
  )

/-- The rows from 152 on of entry (5, 9) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_47_2 :
    pairTablesW weightEight (sevenCols51.getD 9 []) sevenMid51_47_1
      ((sevenCols51.getD 5 []).drop 152) = sevenTab51_47 := by
  decide +kernel

/-- The entries of block 51, part 47. -/
def sevenEntries51_47 : List SixEntry := [(5, 9, sevenTab51_47.1, sevenTab51_47.2)]

/-- The tables of entry (5, 9) of block 51, from its pieces of rows. -/
theorem sevenEntries51_47_ok :
    sevenEntries51_47.all (entryOkW weightEight sevenCols51) = true := by
  have h2 := sevenPiece51_47_2
  have h1 := (pairTablesW_drop_step 152 rfl sevenPiece51_47_1).trans h2
  have h0 := (pairTablesW_drop_step 76 rfl sevenPiece51_47_0).trans h1
  exact entries_single_ok h0

/-- The tables of entry (6, 9) of block 51 over the rows [0, 76). -/
def sevenMid51_48_0 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30924049752064, 392), (30864037650432, .negSucc 391), (30924035100672, 784),
     (30856521486336, .negSucc 783), (30923917889536, 648), (30863905787904, .negSucc 1431),
     (30856404275200, .negSucc 1431), (30796392173568, 2216), (30923903238144, 324),
     (30856389623808, .negSucc 1431), (30788876009472, 1108), (30923786027008, .negSucc 2147),
     (30863773925376, 1824), (30856272412672, 3648), (30796260311040, .negSucc 2215),
     (30788758798336, .negSucc 1107)]
   ,
    [(30940961185792, 392), (30880949084160, .negSucc 391), (30940946534400, 784),
     (30880817221632, .negSucc 783), (30933445021696, 648), (30873432920064, .negSucc 1431),
     (30873315708928, .negSucc 1431), (30813303607296, 2216), (30933430370304, 324),
     (30873301057536, .negSucc 1431), (30813171744768, 1108), (30925928857600, .negSucc 2147),
     (30865916755968, 1824), (30865799544832, 3648), (30805787443200, .negSucc 2215),
     (30805670232064, .negSucc 1107)]
  )

/-- The rows [0, 76) of entry (6, 9) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_48_0 :
    pairTablesW weightEight (sevenCols51.getD 9 []) ([], [])
      (((sevenCols51.getD 6 []).drop 0).take 76) = sevenMid51_48_0 := by
  decide +kernel

/-- The tables of entry (6, 9) of block 51 over the rows [0, 152). -/
def sevenMid51_48_1 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30924049752064, 936), (30864037650432, .negSucc 935), (30924035100672, 1872),
     (30856521486336, .negSucc 1871), (30923917889536, 234), (30863905787904, .negSucc 2105),
     (30856404275200, .negSucc 2105), (30796392173568, 3978), (30923903238144, 117),
     (30856389623808, .negSucc 2105), (30788876009472, 1989), (30923786027008, .negSucc 3158),
     (30863773925376, 3042), (30856272412672, 6084), (30796260311040, .negSucc 3977),
     (30788758798336, .negSucc 1988)]
   ,
    [(30940961185792, 936), (30880949084160, .negSucc 935), (30940946534400, 1872),
     (30880817221632, .negSucc 1871), (30933445021696, 234), (30873432920064, .negSucc 2105),
     (30873315708928, .negSucc 2105), (30813303607296, 3978), (30933430370304, 117),
     (30873301057536, .negSucc 2105), (30813171744768, 1989), (30925928857600, .negSucc 3158),
     (30865916755968, 3042), (30865799544832, 6084), (30805787443200, .negSucc 3977),
     (30805670232064, .negSucc 1988)]
  )

/-- The rows [76, 152) of entry (6, 9) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_48_1 :
    pairTablesW weightEight (sevenCols51.getD 9 []) sevenMid51_48_0
      (((sevenCols51.getD 6 []).drop 76).take 76) = sevenMid51_48_1 := by
  decide +kernel

/-- The tables of entry (6, 9) of block 51. -/
def sevenTab51_48 : List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (
    [(30924049752064, 1080), (30864037650432, .negSucc 1079), (30924035100672, 2160),
     (30856521486336, .negSucc 2159), (30923917889536, 0), (30863905787904, .negSucc 2159),
     (30856404275200, .negSucc 2159), (30796392173568, 4320), (30923903238144, 0),
     (30856389623808, .negSucc 2159), (30788876009472, 2160), (30923786027008, .negSucc 3239),
     (30863773925376, 3240), (30856272412672, 6480), (30796260311040, .negSucc 4319),
     (30788758798336, .negSucc 2159)]
   ,
    [(30940961185792, 1080), (30880949084160, .negSucc 1079), (30940946534400, 2160),
     (30880817221632, .negSucc 2159), (30933445021696, 0), (30873432920064, .negSucc 2159),
     (30873315708928, .negSucc 2159), (30813303607296, 4320), (30933430370304, 0),
     (30873301057536, .negSucc 2159), (30813171744768, 2160), (30925928857600, .negSucc 3239),
     (30865916755968, 3240), (30865799544832, 6480), (30805787443200, .negSucc 4319),
     (30805670232064, .negSucc 2159)]
  )

/-- The rows from 152 on of entry (6, 9) of block 51; evaluated by the kernel. -/
theorem sevenPiece51_48_2 :
    pairTablesW weightEight (sevenCols51.getD 9 []) sevenMid51_48_1
      ((sevenCols51.getD 6 []).drop 152) = sevenTab51_48 := by
  decide +kernel

/-- The entries of block 51, part 48. -/
def sevenEntries51_48 : List SixEntry := [(6, 9, sevenTab51_48.1, sevenTab51_48.2)]

/-- The tables of entry (6, 9) of block 51, from its pieces of rows. -/
theorem sevenEntries51_48_ok :
    sevenEntries51_48.all (entryOkW weightEight sevenCols51) = true := by
  have h2 := sevenPiece51_48_2
  have h1 := (pairTablesW_drop_step 152 rfl sevenPiece51_48_1).trans h2
  have h0 := (pairTablesW_drop_step 76 rfl sevenPiece51_48_0).trans h1
  exact entries_single_ok h0

end DepolarizingThreshold
