import DepolarizingThreshold.DecomposableFaceDualImageTwo
import DepolarizingThreshold.DecomposableFaceDualFirstTermsThree
import DepolarizingThreshold.DecomposableFaceDualSecondTermsThree
import DepolarizingThreshold.DecomposableUpperSix

/-! The decomposable class is empty at p = 118303/500000 for six uses.

The first family of the dual pair, substituted by the transpose of `gammaNine`, is `9⁶` times
the second family (`faceDual_generating`), and its pairing with the target at p = 118303/500000
is negative (one integer evaluation). By `not_decomposableWith_of_blocks` the class is empty
there, hence for every smaller noise level and every number of uses at least six. With
`decomposableAt_upper_six` the threshold of the class at six uses lies in (118303/500000,
2367/10000].

Tactic marks: `decide +kernel` on one integer value and on the block sizes. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The second family in monomials. -/
noncomputable def faceDualSecondPoly (x : Fin 5 → ℝ) : ℝ :=
  1501270140976231083011688960000 * siteMonomial x 0 0 0 0 6 + 2943770579869274322923059200000 *
  siteMonomial x 0 0 0 1 5 + 4279991309397486801654151680000 * siteMonomial x 0 0 0 2 4
  + 5593051577529181362636541440000 * siteMonomial x 0 0 0 3 3 + 3477789526787408998043804160000 *
  siteMonomial x 0 0 0 4 2 + 287910875517193898419852800000 * siteMonomial x 0 0 0 5 1
  + 390080554533920392035783229278720000 * siteMonomial x 0 0 0 6 0
  + 345769864003212154666053120000 * siteMonomial x 0 0 1 0 5 + 1666635267564330915718517760000 *
  siteMonomial x 0 0 1 1 4 + 4375794928121486186342423040000 * siteMonomial x 0 0 1 2 3
  + 3327890984605551444067584000000 * siteMonomial x 0 0 1 3 2 + 738007304652519827142551040000 *
  siteMonomial x 0 0 1 4 1 + 1170241556439700670381356650393600000 * siteMonomial x 0 0 1 5 0
  + 170570557740747018763261440000 * siteMonomial x 0 0 2 0 4 + 1190051280715719345951674880000 *
  siteMonomial x 0 0 2 1 3 + 1081361031767854612276331520000 * siteMonomial x 0 0 2 2 2
  + 800449245866601673169448960000 * siteMonomial x 0 0 2 3 1
  + 1462801367256955108873741244160000000 * siteMonomial x 0 0 2 4 0
  + 96906962489241610644618240000 * siteMonomial x 0 0 3 0 3 + 102545601205947964131502080000 *
  siteMonomial x 0 0 3 1 2 + 407439122960336275693301760000 * siteMonomial x 0 0 3 2 1
  + 975200429726797728471957411840000000 * siteMonomial x 0 0 3 3 0 - 2215559123904999394229760000 *
  siteMonomial x 0 0 4 0 2 + 101412282196300940702807040000 * siteMonomial x 0 0 4 1 1
  + 365699977770323093153606773516800000 * siteMonomial x 0 0 4 2 0
  + 10677979806747753020474880000 * siteMonomial x 0 0 5 0 1 + 73139960365195967475300870036480000 *
  siteMonomial x 0 0 5 1 0 + 6094993669044659074743068160000000 * siteMonomial x 0 0 6 0 0
  + 345769864003212154666053120000 * siteMonomial x 0 1 0 0 5 + 1666635267564330915718517760000 *
  siteMonomial x 0 1 0 1 4 + 4375794928121486186342423040000 * siteMonomial x 0 1 0 2 3
  + 3327890984605551444067584000000 * siteMonomial x 0 1 0 3 2 + 738007304652519827142551040000 *
  siteMonomial x 0 1 0 4 1 + 1170241556439700670381356650393600000 * siteMonomial x 0 1 0 5 0
  + 670111565634614043217336320000 * siteMonomial x 0 1 1 0 4 + 2768260873441405961019248640000 *
  siteMonomial x 0 1 1 1 3 + 2482953163459658139850905600000 * siteMonomial x 0 1 1 2 2
  + 2995629203006529105384437760000 * siteMonomial x 0 1 1 3 1
  + 2925603662799193302989102044354560000 * siteMonomial x 0 1 1 4 0
  + 385428944350284662370332160000 * siteMonomial x 0 1 2 0 3 + 509998778799014827397928960000 *
  siteMonomial x 0 1 2 1 2 + 2864115409928828103091491840000 * siteMonomial x 0 1 2 2 1
  + 2925602526249258306195864996771840000 * siteMonomial x 0 1 2 3 0
  + 17565584230046896695383040000 * siteMonomial x 0 1 3 0 2 + 1049503433777161832568775680000 *
  siteMonomial x 0 1 3 1 1 + 1462800547595935560997031617013760000 * siteMonomial x 0 1 3 2 0
  + 136279352486425835863987200000 * siteMonomial x 0 1 4 0 1
  + 365699954807333180073405459763200000 * siteMonomial x 0 1 4 1 0
  + 36569978036876071209263149347840000 * siteMonomial x 0 1 5 0 0
  + 170570557740747018763261440000 * siteMonomial x 0 2 0 0 4 + 1190051280715719345951674880000 *
  siteMonomial x 0 2 0 1 3 + 1081361031767854612276331520000 * siteMonomial x 0 2 0 2 2
  + 800449245866601673169448960000 * siteMonomial x 0 2 0 3 1
  + 1462801367256955108873741244160000000 * siteMonomial x 0 2 0 4 0
  + 385428944350284662370332160000 * siteMonomial x 0 2 1 0 3 + 509998778799014827397928960000 *
  siteMonomial x 0 2 1 1 2 + 2864115409928828103091491840000 * siteMonomial x 0 2 1 2 1
  + 2925602526249258306195864996771840000 * siteMonomial x 0 2 1 3 0
  + 52175584313263532087700480000 * siteMonomial x 0 2 2 0 2 + 1872568731535770044552785920000 *
  siteMonomial x 0 2 2 1 1 + 2194201065227294022912259449384960000 * siteMonomial x 0 2 2 2 0
  + 345623855252267636794275840000 * siteMonomial x 0 2 3 0 1
  + 731400005683559081982780914503680000 * siteMonomial x 0 2 3 1 0
  + 91424956488453005549902376555520000 * siteMonomial x 0 2 4 0 0 + 96906962489241610644618240000 *
  siteMonomial x 0 3 0 0 3 + 102545601205947964131502080000 * siteMonomial x 0 3 0 1 2
  + 407439122960336275693301760000 * siteMonomial x 0 3 0 2 1
  + 975200429726797728471957411840000000 * siteMonomial x 0 3 0 3 0
  + 17565584230046896695383040000 * siteMonomial x 0 3 1 0 2 + 1049503433777161832568775680000 *
  siteMonomial x 0 3 1 1 1 + 1462800547595935560997031617013760000 * siteMonomial x 0 3 1 2 0
  + 345623855252267636794275840000 * siteMonomial x 0 3 2 0 1
  + 731400005683559081982780914503680000 * siteMonomial x 0 3 2 1 0
  + 121899944351107188796369710551040000 * siteMonomial x 0 3 3 0 0 - 2215559123904999394229760000 *
  siteMonomial x 0 4 0 0 2 + 101412282196300940702807040000 * siteMonomial x 0 4 0 1 1
  + 365699977770323093153606773516800000 * siteMonomial x 0 4 0 2 0
  + 136279352486425835863987200000 * siteMonomial x 0 4 1 0 1
  + 365699954807333180073405459763200000 * siteMonomial x 0 4 1 1 0
  + 91424956488453005549902376555520000 * siteMonomial x 0 4 2 0 0 + 10677979806747753020474880000 *
  siteMonomial x 0 5 0 0 1 + 73139960365195967475300870036480000 * siteMonomial x 0 5 0 1 0
  + 36569978036876071209263149347840000 * siteMonomial x 0 5 1 0 0
  + 6094993669044659074743068160000000 * siteMonomial x 0 6 0 0 0 + 491566537196575371366036480000 *
  siteMonomial x 1 0 0 0 5 + 764604390812314044858670080000 * siteMonomial x 1 0 0 1 4
  + 1409168841450799530857495040000 * siteMonomial x 1 0 0 2 3 + 908938770854416679889907200000 *
  siteMonomial x 1 0 0 3 2 + 750324548300605138128476160000 * siteMonomial x 1 0 0 4 1
  + 585120770175262416897059410705920000 * siteMonomial x 1 0 0 5 0
  + 198021549756816853564008960000 * siteMonomial x 1 0 1 0 4 + 758083073909145488641751040000 *
  siteMonomial x 1 0 1 1 3 + 571254414813317691970767360000 * siteMonomial x 1 0 1 2 2
  + 1904876722682275471217141760000 * siteMonomial x 1 0 1 3 1
  + 1462801292061237809823987274360320000 * siteMonomial x 1 0 1 4 0
  + 66929065306894836095339520000 * siteMonomial x 1 0 2 0 3 + 62249366382560128297336320000 *
  siteMonomial x 1 0 2 1 2 + 1572291881313975724632975360000 * siteMonomial x 1 0 2 2 1
  + 1462800548443340885803213503559680000 * siteMonomial x 1 0 2 3 0
  - 5376494390112921121735680000 * siteMonomial x 1 0 3 0 2 + 545642731221066179661219840000 *
  siteMonomial x 1 0 3 1 1 + 731399903853748470973651279011840000 * siteMonomial x 1 0 3 2 0
  + 71099424416902212013086720000 * siteMonomial x 1 0 4 0 1
  + 182849887891689195013125094333440000 * siteMonomial x 1 0 4 1 0
  + 18284979736462106582853701552640000 * siteMonomial x 1 0 5 0 0
  + 198021549756816853564008960000 * siteMonomial x 1 1 0 0 4 + 758083073909145488641751040000 *
  siteMonomial x 1 1 0 1 3 + 571254414813317691970767360000 * siteMonomial x 1 1 0 2 2
  + 1904876722682275471217141760000 * siteMonomial x 1 1 0 3 1
  + 1462801292061237809823987274360320000 * siteMonomial x 1 1 0 4 0
  + 232717033216103100352773120000 * siteMonomial x 1 1 1 0 3 + 239114484732316504273735680000 *
  siteMonomial x 1 1 1 1 2 + 3749879469324897214324531200000 * siteMonomial x 1 1 1 2 1
  + 2925601354570945508929151634032640000 * siteMonomial x 1 1 1 3 0
  + 11381015146323274236218880000 * siteMonomial x 1 1 2 0 2 + 2087459801331960703214545920000 *
  siteMonomial x 1 1 2 1 1 + 2194199924545836075662604161418240000 * siteMonomial x 1 1 2 2 0
  + 363622327917034254951121920000 * siteMonomial x 1 1 3 0 1
  + 731399611496995236387606491888640000 * siteMonomial x 1 1 3 1 0
  + 91424908485353571861826629135360000 * siteMonomial x 1 1 4 0 0 + 66929065306894836095339520000 *
  siteMonomial x 1 2 0 0 3 + 62249366382560128297336320000 * siteMonomial x 1 2 0 1 2
  + 1572291881313975724632975360000 * siteMonomial x 1 2 0 2 1
  + 1462800548443340885803213503559680000 * siteMonomial x 1 2 0 3 0
  + 11381015146323274236218880000 * siteMonomial x 1 2 1 0 2 + 2087459801331960703214545920000 *
  siteMonomial x 1 2 1 1 1 + 2194199924545836075662604161418240000 * siteMonomial x 1 2 1 2 0
  + 582312147014160780648053760000 * siteMonomial x 1 2 2 0 1
  + 1097099430364865364153599574097920000 * siteMonomial x 1 2 2 1 0
  + 182849816954084501386500708096000000 * siteMonomial x 1 2 3 0 0 - 5376494390112921121735680000 *
  siteMonomial x 1 3 0 0 2 + 545642731221066179661219840000 * siteMonomial x 1 3 0 1 1
  + 731399903853748470973651279011840000 * siteMonomial x 1 3 0 2 0
  + 363622327917034254951121920000 * siteMonomial x 1 3 1 0 1
  + 731399611496995236387606491888640000 * siteMonomial x 1 3 1 1 0
  + 182849816954084501386500708096000000 * siteMonomial x 1 3 2 0 0
  + 71099424416902212013086720000 * siteMonomial x 1 4 0 0 1
  + 182849887891689195013125094333440000 * siteMonomial x 1 4 0 1 0
  + 91424908485353571861826629135360000 * siteMonomial x 1 4 1 0 0
  + 18284979736462106582853701552640000 * siteMonomial x 1 5 0 0 0
  + 170975240821777822635432960000 * siteMonomial x 2 0 0 0 4 + 118238497295782280393871360000 *
  siteMonomial x 2 0 0 1 3 + 67771488760955471937461760000 * siteMonomial x 2 0 0 2 2
  + 629995039090126313960977920000 * siteMonomial x 2 0 0 3 1
  + 365700202887933673133302150548480000 * siteMonomial x 2 0 0 4 0 + 3209987934363021745559040000 *
  siteMonomial x 2 0 1 0 3 + 13840121162071219141140480000 * siteMonomial x 2 0 1 1 2
  + 1043977442052126849891264000000 * siteMonomial x 2 0 1 2 1
  + 731400005928848861464035847925760000 * siteMonomial x 2 0 1 3 0 - 1801170506238797310336000000 *
  siteMonomial x 2 0 2 0 2 + 544467074362317271217594880000 * siteMonomial x 2 0 2 1 1
  + 548549716955673971856086685066240000 * siteMonomial x 2 0 2 2 0
  + 94495434110989602836336640000 * siteMonomial x 2 0 3 0 1
  + 182849816265800119860841110097920000 * siteMonomial x 2 0 3 1 0
  + 22856215697588247457972481256960000 * siteMonomial x 2 0 4 0 0 + 3209987934363021745559040000 *
  siteMonomial x 2 1 0 0 3 + 13840121162071219141140480000 * siteMonomial x 2 1 0 1 2
  + 1043977442052126849891264000000 * siteMonomial x 2 1 0 2 1
  + 731400005928848861464035847925760000 * siteMonomial x 2 1 0 3 0 + 3832048627335562664217600000 *
  siteMonomial x 2 1 1 0 2 + 1164685914207075996970536960000 * siteMonomial x 2 1 1 1 1
  + 1097099430390985067476806137702400000 * siteMonomial x 2 1 1 2 0
  + 305070188820407054128995840000 * siteMonomial x 2 1 2 0 1
  + 548549436498269424195473628779520000 * siteMonomial x 2 1 2 1 0
  + 91424862972566342434135584184320000 * siteMonomial x 2 1 3 0 0 - 1801170506238797310336000000 *
  siteMonomial x 2 2 0 0 2 + 544467074362317271217594880000 * siteMonomial x 2 2 0 1 1
  + 548549716955673971856086685066240000 * siteMonomial x 2 2 0 2 0
  + 305070188820407054128995840000 * siteMonomial x 2 2 1 0 1
  + 548549436498269424195473628779520000 * siteMonomial x 2 2 1 1 0
  + 137137292018753480170930129904640000 * siteMonomial x 2 2 2 0 0
  + 94495434110989602836336640000 * siteMonomial x 2 3 0 0 1
  + 182849816265800119860841110097920000 * siteMonomial x 2 3 0 1 0
  + 91424862972566342434135584184320000 * siteMonomial x 2 3 1 0 0
  + 22856215697588247457972481256960000 * siteMonomial x 2 4 0 0 0 + 7771553294188880724111360000 *
  siteMonomial x 3 0 0 0 3 + 1415364297444957090723840000 * siteMonomial x 3 0 0 1 2
  + 195278087515527491044631040000 * siteMonomial x 3 0 0 2 1
  + 121899944361459132692128165271040000 * siteMonomial x 3 0 0 3 0 + 309849326320279898119680000 *
  siteMonomial x 3 0 1 0 2 + 203072293334458757314667520000 * siteMonomial x 3 0 1 1 1
  + 182849816925835328022321634721280000 * siteMonomial x 3 0 1 2 0
  + 52839369260920768276546560000 * siteMonomial x 3 0 2 0 1 + 91424862961387706526787282890240000 *
  siteMonomial x 3 0 2 1 0 + 15237469584761581498388723435520000 * siteMonomial x 3 0 3 0 0
  + 309849326320279898119680000 * siteMonomial x 3 1 0 0 2 + 203072293334458757314667520000 *
  siteMonomial x 3 1 0 1 1 + 182849816925835328022321634721280000 * siteMonomial x 3 1 0 2 0
  + 106455860790390734273418240000 * siteMonomial x 3 1 1 0 1
  + 182849720881837611631452471152640000 * siteMonomial x 3 1 1 1 0
  + 45712408441471768563481405969920000 * siteMonomial x 3 1 2 0 0 + 52839369260920768276546560000 *
  siteMonomial x 3 2 0 0 1 + 91424862961387706526787282890240000 * siteMonomial x 3 2 0 1 0
  + 45712408441471768563481405969920000 * siteMonomial x 3 2 1 0 0
  + 15237469584761581498388723435520000 * siteMonomial x 3 3 0 0 0 + 67079579099716240565760000 *
  siteMonomial x 4 0 0 0 2 + 26644481383946468174254080000 * siteMonomial x 4 0 0 1 1
  + 22856215877676774785025003479040000 * siteMonomial x 4 0 0 2 0 + 13838199680011217325672960000 *
  siteMonomial x 4 0 1 0 1 + 22856204255914395065246408893440000 * siteMonomial x 4 0 1 1 0
  + 5714048217216078858623402142720000 * siteMonomial x 4 0 2 0 0 + 13838199680011217325672960000 *
  siteMonomial x 4 1 0 0 1 + 22856204255914395065246408893440000 * siteMonomial x 4 1 0 1 0
  + 11428096604096031349313253703680000 * siteMonomial x 4 1 1 0 0
  + 5714048217216078858623402142720000 * siteMonomial x 4 2 0 0 0 + 1439146550564407349153280000 *
  siteMonomial x 5 0 0 0 1 + 2285619326453945681644058357760000 * siteMonomial x 5 0 0 1 0
  + 1142809092670760739181856171520000 * siteMonomial x 5 0 1 0 0
  + 1142809092670760739181856171520000 * siteMonomial x 5 1 0 0 0
  + 95234043709386895881543160320000 * siteMonomial x 6 0 0 0 0

/-- The first family as the sum of its seven groups. -/
theorem faceDualFirst_sum (y : Fin 5 → ℝ) :
    blockPoly faceDualGramFirst sixSinglets sixNodes sixProjectors y =
      faceDualFirstGroup0 y + faceDualFirstGroup1 y + faceDualFirstGroup2 y +
        faceDualFirstGroup3 y + faceDualFirstGroup4 y + faceDualFirstGroup5 y +
          faceDualFirstGroup6 y := by
  rw [blockPoly_eq_sum_nodeBlockTerm]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, faceDualGramFirst, sixSinglets, sixNodes,
    sixProjectors, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  rw [faceDualFirst_term_0, faceDualFirst_term_1, faceDualFirst_term_2, faceDualFirst_term_3,
    faceDualFirst_term_4, faceDualFirst_term_5, faceDualFirst_term_6, faceDualFirst_term_7,
    faceDualFirst_term_8, faceDualFirst_term_9, faceDualFirst_term_10, faceDualFirst_term_11,
    faceDualFirst_term_12, faceDualFirst_term_13, faceDualFirst_term_14, faceDualFirst_term_15]
  simp only [faceDualFirstGroup0, faceDualFirstGroup1, faceDualFirstGroup2, faceDualFirstGroup3,
    faceDualFirstGroup4, faceDualFirstGroup5, faceDualFirstGroup6, siteMonomial]
  ring

/-- The second family in monomials. -/
theorem faceDualSecond_sum (x : Fin 5 → ℝ) :
    blockPoly faceDualGramSecond sixSinglets sixNodes sixProjectors x = faceDualSecondPoly x := by
  rw [blockPoly_eq_sum_nodeBlockTerm]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, faceDualGramSecond, sixSinglets, sixNodes,
    sixProjectors, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  rw [faceDualSecond_term_0, faceDualSecond_term_1, faceDualSecond_term_2, faceDualSecond_term_3,
    faceDualSecond_term_4, faceDualSecond_term_5, faceDualSecond_term_6, faceDualSecond_term_7,
    faceDualSecond_term_8, faceDualSecond_term_9, faceDualSecond_term_10, faceDualSecond_term_11,
    faceDualSecond_term_12, faceDualSecond_term_13, faceDualSecond_term_14, faceDualSecond_term_15]
  simp only [faceDualSecondPoly]
  ring

/-- The dual identity: the first family at the transposed point is `9⁶` times the second. -/
theorem faceDual_generating (x : Fin 5 → ℝ) :
    blockPoly faceDualGramFirst sixSinglets sixNodes sixProjectors
        (fun c => ∑ a, (gammaNine a c : ℝ) * x a) =
      ((531441 : ℕ) : ℝ) *
        blockPoly faceDualGramSecond sixSinglets sixNodes sixProjectors x := by
  change blockPoly faceDualGramFirst sixSinglets sixNodes sixProjectors (gammaTransposePoint x) = _
  rw [faceDualFirst_sum, faceDualFirst_image_0, faceDualFirst_image_1, faceDualFirst_image_2,
    faceDualFirst_image_3, faceDualFirst_image_4, faceDualFirst_image_5, faceDualFirst_image_6,
    faceDualSecond_sum]
  simp only [faceDualFirstImage0, faceDualFirstImage1, faceDualFirstImage2, faceDualFirstImage3,
    faceDualFirstImage4, faceDualFirstImage5, faceDualFirstImage6, faceDualSecondPoly]
  push_cast
  ring

/-- The pairing of the first family of the dual pair with the target at `η = 1 - 4p/3`. -/
noncomputable def faceDualPairingAt (η : ℝ) : ℝ :=
  blockPoly faceDualGramFirst sixSinglets sixNodes sixProjectors (siteVecOne η) +
    blockPoly faceDualGramFirst sixSinglets sixNodes sixProjectors (siteVecTwo η) -
      2 * blockPoly faceDualGramFirst sixSinglets sixNodes sixProjectors (siteVecThree η)

/-- Where the pairing is negative the class is empty at six uses. -/
theorem not_decomposableAt_six_of_faceDualPairing {p : ℝ}
    (h : faceDualPairingAt (1 - 4 * p / 3) < 0) : ¬ DecomposableAt p 6 :=
  not_decomposableWith_of_blocks sixSinglets sixNodes sixProjectors (by decide) faceDualPivotFirst
    faceDualPivotSecond faceDualLowerFirst faceDualLowerSecond faceDualGramFirst faceDualGramSecond
    531441 faceDualPivotFirst_nonneg faceDualPivotSecond_nonneg faceDualFirst_ldl faceDualSecond_ldl
    faceDual_generating h

/-- The pairing at p = 118303/500000 is negative (one integer evaluation). -/
theorem faceDualPairingAt_neg : faceDualPairingAt (1 - 4 * (118303 / 500000) / 3) < 0 := by
  have h6 : ∀ b, 2 * sixSinglets b + sixNodes b + sixProjectors b = 6 := by decide
  have hS : (750000 : ℤ) ^ 6 *
      (blockPolyInt faceDualGramFirst sixSinglets sixNodes sixProjectors
          ![5330364, -354909, -354909, 709818, 118303] +
        blockPolyInt faceDualGramFirst sixSinglets sixNodes sixProjectors
          ![-830364, 2725455, 2725455, -830364, 631697]) -
      2 * blockPolyInt faceDualGramFirst sixSinglets sixNodes sixProjectors
          ![2372160593124, 546624453438, 546624453438, 125960398281, 0] < 0 := by
    decide +kernel
  have e1 : siteVecOne (1 - 4 * (118303 / 500000) / 3) = fun c => (750000 : ℝ)⁻¹ *
      (((![5330364, -354909, -354909, 709818, 118303] : Fin 5 → ℤ) c : ℤ) : ℝ) := by
    funext c
    fin_cases c <;> simp [siteVecOne] <;> norm_num
  have e2 : siteVecTwo (1 - 4 * (118303 / 500000) / 3) = fun c => (750000 : ℝ)⁻¹ *
      (((![-830364, 2725455, 2725455, -830364, 631697] : Fin 5 → ℤ) c : ℤ) : ℝ) := by
    funext c
    fin_cases c <;> simp [siteVecTwo] <;> norm_num
  have e3 : siteVecThree (1 - 4 * (118303 / 500000) / 3) = fun c => ((750000 : ℝ) ^ 2)⁻¹ *
      (((![2372160593124, 546624453438, 546624453438, 125960398281, 0] : Fin 5 → ℤ) c : ℤ) :
        ℝ) := by
    funext c
    fin_cases c <;> simp [siteVecThree] <;> norm_num
  rw [faceDualPairingAt, e1, e2, e3, blockPoly_smul _ _ _ _ h6, blockPoly_smul _ _ _ _ h6,
    blockPoly_smul _ _ _ _ h6, blockPoly_intCast, blockPoly_intCast, blockPoly_intCast]
  generalize blockPolyInt faceDualGramFirst sixSinglets sixNodes sixProjectors
    ![5330364, -354909, -354909, 709818, 118303] = B₁ at hS ⊢
  generalize blockPolyInt faceDualGramFirst sixSinglets sixNodes sixProjectors
    ![-830364, 2725455, 2725455, -830364, 631697] = B₂ at hS ⊢
  generalize blockPolyInt faceDualGramFirst sixSinglets sixNodes sixProjectors
    ![2372160593124, 546624453438, 546624453438, 125960398281, 0] = B₃ at hS ⊢
  have hR : (750000 : ℝ) ^ 6 * ((B₁ : ℝ) + B₂) - 2 * B₃ < 0 := by exact_mod_cast hS
  have key : (750000 : ℝ)⁻¹ ^ 6 * (B₁ : ℝ) + (750000 : ℝ)⁻¹ ^ 6 * (B₂ : ℝ) -
      2 * (((750000 : ℝ) ^ 2)⁻¹ ^ 6 * (B₃ : ℝ)) =
      ((750000 : ℝ) ^ 12)⁻¹ * ((750000 : ℝ) ^ 6 * ((B₁ : ℝ) + B₂) - 2 * B₃) := by
    ring
  rw [key]
  exact mul_neg_of_pos_of_neg (by positivity) hR

/-- The decomposable class is empty for every `p ≤ 118303/500000` and every `m ≥ 6`. -/
theorem not_decomposableAt_of_le_face {p : ℝ} (hp : p ≤ 118303 / 500000) {m : ℕ}
    (hm : 6 ≤ m) : ¬ DecomposableAt p m := fun hD =>
  not_decomposableAt_six_of_faceDualPairing faceDualPairingAt_neg
    (decomposableAt_of_le hm (decomposableAt_mono hp (by norm_num) hD))

/-- The decomposable class is empty at p = 2366/10000 for six uses. -/
theorem not_decomposableAt_six_face : ¬ DecomposableAt (2366 / 10000) 6 :=
  not_decomposableAt_of_le_face (by norm_num) le_rfl

/-- The bracket of the six-use threshold: empty at p = 118303/500000, nonempty at 2367/10000. -/
theorem decomposableAt_six_face_bracket :
    ¬ DecomposableAt (118303 / 500000) 6 ∧ DecomposableAt (2367 / 10000) 6 :=
  ⟨not_decomposableAt_of_le_face le_rfl le_rfl, decomposableAt_upper_six⟩

end DepolarizingThreshold
