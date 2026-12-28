import DepolarizingThreshold.DecomposableFaceDualSecondTermsSix

/-! Monomial expansion of the block terms 9, 2, 7, 14 of the second family of the six-site dual pair
in `x`.

Each lemma is one polynomial identity of degree six closed by `ring`. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The monomials of block term 9 of the second family. -/
theorem faceDualSecond_term_9 (x : Fin 5 → ℝ) :
    nodeBlockTerm faceDualSecondBlock9 0 5 1 x =
      287910875517193898419852800000 * siteMonomial x 0 0 0 5 1 + 738007304652519827142551040000 *
      siteMonomial x 0 0 1 4 1 + 800449245866601673169448960000 * siteMonomial x 0 0 2 3 1
      + 407439122960336275693301760000 * siteMonomial x 0 0 3 2 1 + 101412282196300940702807040000 *
      siteMonomial x 0 0 4 1 1 + 10677979806747753020474880000 * siteMonomial x 0 0 5 0 1
      + 738007304652519827142551040000 * siteMonomial x 0 1 0 4 1
      + 2996763001045707394810331136000 * siteMonomial x 0 1 1 3 1
      + 2861395279566662144585180160000 * siteMonomial x 0 1 2 2 1
      + 1048718126036455022880700416000 * siteMonomial x 0 1 3 1 1
      + 136384416741498403105041408000 * siteMonomial x 0 1 4 0 1 + 800449245866601673169448960000 *
      siteMonomial x 0 2 0 3 1 + 2861395279566662144585180160000 * siteMonomial x 0 2 1 2 1
      + 1875732971985238071851488512000 * siteMonomial x 0 2 2 1 1
      + 347706109863635518990008576000 * siteMonomial x 0 2 3 0 1 + 407439122960336275693301760000 *
      siteMonomial x 0 3 0 2 1 + 1048718126036455022880700416000 * siteMonomial x 0 3 1 1 1
      + 347706109863635518990008576000 * siteMonomial x 0 3 2 0 1 + 101412282196300940702807040000 *
      siteMonomial x 0 4 0 1 1 + 136384416741498403105041408000 * siteMonomial x 0 4 1 0 1
      + 10677979806747753020474880000 * siteMonomial x 0 5 0 0 1 + 749190750261426848702582784000 *
      siteMonomial x 1 0 0 4 1 + 1907596853044441429723453440000 * siteMonomial x 1 0 1 3 1
      + 1573077189054682534321050624000 * siteMonomial x 1 0 2 2 1
      + 545537666965993612420165632000 * siteMonomial x 1 0 3 1 1 + 71099424416902212013086720000 *
      siteMonomial x 1 0 4 0 1 + 1907596853044441429723453440000 * siteMonomial x 1 1 0 3 1
      + 3751465943970476143702977024000 * siteMonomial x 1 1 1 2 1
      + 2086236659181813113940051456000 * siteMonomial x 1 1 2 1 1
      + 363235760911740610467486720000 * siteMonomial x 1 1 3 0 1
      + 1573077189054682534321050624000 * siteMonomial x 1 2 0 2 1
      + 2086236659181813113940051456000 * siteMonomial x 1 2 1 1 1
      + 582682844621029280598966528000 * siteMonomial x 1 2 2 0 1 + 545537666965993612420165632000 *
      siteMonomial x 1 3 0 1 1 + 363235760911740610467486720000 * siteMonomial x 1 3 1 0 1
      + 71099424416902212013086720000 * siteMonomial x 1 4 0 0 1 + 625244323995079357283829504000 *
      siteMonomial x 2 0 0 3 1 + 1043118329590906556970025728000 * siteMonomial x 2 0 1 2 1
      + 544853641367610915701230080000 * siteMonomial x 2 0 2 1 1 + 94495434110989602836336640000 *
      siteMonomial x 2 0 3 0 1 + 1043118329590906556970025728000 * siteMonomial x 2 1 0 2 1
      + 1165365689242058561197933056000 * siteMonomial x 2 1 1 1 1
      + 304885489292919486866198016000 * siteMonomial x 2 1 2 0 1 + 544853641367610915701230080000 *
      siteMonomial x 2 2 0 1 1 + 304885489292919486866198016000 * siteMonomial x 2 2 1 0 1
      + 94495434110989602836336640000 * siteMonomial x 2 3 0 0 1 + 194227614873676426866322176000 *
      siteMonomial x 3 0 0 2 1 + 203256992861946324577465344000 * siteMonomial x 3 0 1 1 1
      + 52839369260920768276546560000 * siteMonomial x 3 0 2 0 1 + 203256992861946324577465344000 *
      siteMonomial x 3 1 0 1 1 + 106480273739469761958137856000 * siteMonomial x 3 1 1 0 1
      + 52839369260920768276546560000 * siteMonomial x 3 2 0 0 1 + 26620068434867440489534464000 *
      siteMonomial x 4 0 0 1 1 + 13838199680011217325672960000 * siteMonomial x 4 0 1 0 1
      + 13838199680011217325672960000 * siteMonomial x 4 1 0 0 1 + 1439146550564407349153280000 *
      siteMonomial x 5 0 0 0 1 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualSecondBlock9, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 2 of the second family. -/
theorem faceDualSecond_term_2 (x : Fin 5 → ℝ) :
    nodeBlockTerm faceDualSecondBlock2 0 2 4 x =
      4279991309397486801654151680000 * siteMonomial x 0 0 0 2 4 + 1666635267564330915718517760000 *
      siteMonomial x 0 0 1 1 4 + 170570557740747018763261440000 * siteMonomial x 0 0 2 0 4
      + 1666635267564330915718517760000 * siteMonomial x 0 1 0 1 4
      + 717357978223464044038003200000 * siteMonomial x 0 1 1 0 4 + 170570557740747018763261440000 *
      siteMonomial x 0 2 0 0 4 + 717357978223464044038003200000 * siteMonomial x 1 0 0 1 4
      + 198021549756816853564008960000 * siteMonomial x 1 0 1 0 4 + 198021549756816853564008960000 *
      siteMonomial x 1 1 0 0 4 + 170975240821777822635432960000 * siteMonomial x 2 0 0 0 4 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualSecondBlock2, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 7 of the second family. -/
theorem faceDualSecond_term_7 (x : Fin 5 → ℝ) :
    nodeBlockTerm faceDualSecondBlock7 1 2 2 x =
      -60965787275897974954704000000 * siteMonomial x 0 1 1 2 2 - 30627818007151432286419200000 *
      siteMonomial x 0 1 2 1 2 - 2388153423104859552796800000 * siteMonomial x 0 1 3 0 2
      - 30627818007151432286419200000 * siteMonomial x 0 2 1 1 2 - 7797952223845969924880640000 *
      siteMonomial x 0 2 2 0 2 - 2388153423104859552796800000 * siteMonomial x 0 3 1 0 2
      + 60965787275897974954704000000 * siteMonomial x 1 0 0 3 2 + 30627818007151432286419200000 *
      siteMonomial x 1 0 1 2 2 + 2388153423104859552796800000 * siteMonomial x 1 0 2 1 2
      + 30627818007151432286419200000 * siteMonomial x 1 1 0 2 2 - 1229553007873972452460800000 *
      siteMonomial x 1 1 2 0 2 + 2388153423104859552796800000 * siteMonomial x 1 2 0 1 2
      - 1229553007873972452460800000 * siteMonomial x 1 2 1 0 2 + 7797952223845969924880640000 *
      siteMonomial x 2 0 0 2 2 + 1229553007873972452460800000 * siteMonomial x 2 0 1 1 2
      + 1229553007873972452460800000 * siteMonomial x 2 1 0 1 2 - 103511066249827151988480000 *
      siteMonomial x 2 1 1 0 2 + 103511066249827151988480000 * siteMonomial x 3 0 0 1 2 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualSecondBlock7, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 14 of the second family. -/
theorem faceDualSecond_term_14 (x : Fin 5 → ℝ) :
    nodeBlockTerm faceDualSecondBlock14 2 2 0 x =
      25069847779831834490162688000 * siteMonomial x 0 2 2 2 0 + 18574555167901524196445184000 *
      siteMonomial x 0 2 3 1 0 + 3864089915057409120656640000 * siteMonomial x 0 2 4 0 0
      + 18574555167901524196445184000 * siteMonomial x 0 3 2 1 0 + 6882862323088303758529920000 *
      siteMonomial x 0 3 3 0 0 + 3864089915057409120656640000 * siteMonomial x 0 4 2 0 0
      - 50139695559663668980325376000 * siteMonomial x 1 1 1 3 0 - 37149110335803048392890368000 *
      siteMonomial x 1 1 2 2 0 - 7728179830114818241313280000 * siteMonomial x 1 1 3 1 0
      - 37149110335803048392890368000 * siteMonomial x 1 2 1 2 0 - 6882862323088303758529920000 *
      siteMonomial x 1 2 2 1 0 + 2864322063983551977089280000 * siteMonomial x 1 2 3 0 0
      - 7728179830114818241313280000 * siteMonomial x 1 3 1 1 0 + 2864322063983551977089280000 *
      siteMonomial x 1 3 2 0 0 + 25069847779831834490162688000 * siteMonomial x 2 0 0 4 0
      + 18574555167901524196445184000 * siteMonomial x 2 0 1 3 0 + 3864089915057409120656640000 *
      siteMonomial x 2 0 2 2 0 + 18574555167901524196445184000 * siteMonomial x 2 1 0 3 0
      - 6882862323088303758529920000 * siteMonomial x 2 1 1 2 0 - 5728644127967103954178560000 *
      siteMonomial x 2 1 2 1 0 + 3864089915057409120656640000 * siteMonomial x 2 2 0 2 0
      - 5728644127967103954178560000 * siteMonomial x 2 2 1 1 0 + 596205771143390144404992000 *
      siteMonomial x 2 2 2 0 0 + 6882862323088303758529920000 * siteMonomial x 3 0 0 3 0
      + 2864322063983551977089280000 * siteMonomial x 3 0 1 2 0 + 2864322063983551977089280000 *
      siteMonomial x 3 1 0 2 0 - 1192411542286780288809984000 * siteMonomial x 3 1 1 1 0
      + 596205771143390144404992000 * siteMonomial x 4 0 0 2 0 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualSecondBlock14, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

end DepolarizingThreshold
