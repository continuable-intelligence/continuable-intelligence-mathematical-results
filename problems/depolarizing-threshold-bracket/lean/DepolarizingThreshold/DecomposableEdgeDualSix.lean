import DepolarizingThreshold.DecomposableEdgeDualImageTwo
import DepolarizingThreshold.DecomposableEdgeDualFirstTermsThree
import DepolarizingThreshold.DecomposableEdgeDualSecondTermsThree
import DepolarizingThreshold.DecomposableEdgeUpperSix

/-! The decomposable class is empty at p = 47326782031/200000000000 for six uses.

The first family of the dual pair, substituted by the transpose of `gammaNine`, is `9⁶` times
the second family (`edgeDual_generating`), and its pairing with the target at p =
47326782031/200000000000 is negative (one integer evaluation). By
`not_decomposableWith_of_blocks` the class is empty there, hence for every smaller noise level
and every number of uses at least six. With `decomposableAt_edge_upper_six` the threshold of the
class at six uses lies in (47326782031/200000000000, 739481/3125000].

Tactic marks: `decide +kernel` on one integer value and on the block sizes. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The second family in monomials. -/
noncomputable def edgeDualSecondPoly (x : Fin 5 → ℝ) : ℝ :=
  128774226014542337222491601541120000 * siteMonomial x 0 0 0 0 6
  + 282007230938137934803239081177600000 * siteMonomial x 0 0 0 1 5
  + 423284129418529112704962619161600000 * siteMonomial x 0 0 0 2 4
  + 558975309729657908189876579704320000 * siteMonomial x 0 0 0 3 3
  + 347988757611400817399036300136960000 * siteMonomial x 0 0 0 4 2
  + 28840899542803323104674875502080000 * siteMonomial x 0 0 0 5 1
  + 1681096747000551779247643784947160760883200000 * siteMonomial x 0 0 0 6 0
  + 38732626314986398592378870131200000 * siteMonomial x 0 0 1 0 5
  + 166888862871026422077562194938880000 * siteMonomial x 0 0 1 1 4
  + 437826541312191982028095590635520000 * siteMonomial x 0 0 1 2 3
  + 332655467781516188597344656414720000 * siteMonomial x 0 0 1 3 2
  + 73722439801868808550486815336960000 * siteMonomial x 0 0 1 4 1
  + 5043290240990940375556608088818094690176000000 * siteMonomial x 0 0 1 5 0
  + 16791875721008940857414368688640000 * siteMonomial x 0 0 2 0 4
  + 119196694980021502839453704248320000 * siteMonomial x 0 0 2 1 3
  + 108243513417141039337815265320960000 * siteMonomial x 0 0 2 2 2
  + 80008491661268221179425849379840000 * siteMonomial x 0 0 2 3 1
  + 6304112801180833828277808180912802391769600000 * siteMonomial x 0 0 2 4 0
  + 9715112985374803199541441876480000 * siteMonomial x 0 0 3 0 3
  + 10336575954712789515095494686720000 * siteMonomial x 0 0 3 1 2
  + 40732173684499312313193968593920000 * siteMonomial x 0 0 3 2 1
  + 4202741867405702347806814923542769248870400000 * siteMonomial x 0 0 3 3 0
  - 202699098330550363633717969920000 * siteMonomial x 0 0 4 0 2
  + 10138638769139164071084947504640000 * siteMonomial x 0 0 4 1 1
  + 1576028200258803538006922698181355575577600000 * siteMonomial x 0 0 4 2 0
  + 1067869792555297248802963415040000 * siteMonomial x 0 0 5 0 1
  + 315205640048230116367209964054222775316480000 * siteMonomial x 0 0 5 1 0
  + 26267136670383004716074085854590536591360000 * siteMonomial x 0 0 6 0 0
  + 38732626314986398592378870131200000 * siteMonomial x 0 1 0 0 5
  + 166888862871026422077562194938880000 * siteMonomial x 0 1 0 1 4
  + 437826541312191982028095590635520000 * siteMonomial x 0 1 0 2 3
  + 332655467781516188597344656414720000 * siteMonomial x 0 1 0 3 2
  + 73722439801868808550486815336960000 * siteMonomial x 0 1 0 4 1
  + 5043290240990940375556608088818094690176000000 * siteMonomial x 0 1 0 5 0
  + 65115327634386483856609014497280000 * siteMonomial x 0 1 1 0 4
  + 276107480598082978180237706680320000 * siteMonomial x 0 1 1 1 3
  + 247564244141177937473085879444480000 * siteMonomial x 0 1 1 2 2
  + 299241511671474421844308829890560000 * siteMonomial x 0 1 1 3 1
  + 12608225602454559089673888295160333251077120000 * siteMonomial x 0 1 1 4 0
  + 38624550323908185684261273484800000 * siteMonomial x 0 1 2 0 3
  + 50942380830779119742105271091200000 * siteMonomial x 0 1 2 1 2
  + 286212232578105517273682447508480000 * siteMonomial x 0 1 2 2 1
  + 12608225602340877581297402122794120879544320000 * siteMonomial x 0 1 2 3 0
  + 1767384839384764930247640422400000 * siteMonomial x 0 1 3 0 2
  + 104890595811199310788950425932800000 * siteMonomial x 0 1 3 1 1
  + 6304112801098873723924968442317289223823360000 * siteMonomial x 0 1 3 2 0
  + 13621766370476168829003589762560000 * siteMonomial x 0 1 4 0 1
  + 1576028200256512240517701759552615872122880000 * siteMonomial x 0 1 4 1 0
  + 157602820023900913993422299407503992586240000 * siteMonomial x 0 1 5 0 0
  + 16791875721008940857414368688640000 * siteMonomial x 0 2 0 0 4
  + 119196694980021502839453704248320000 * siteMonomial x 0 2 0 1 3
  + 108243513417141039337815265320960000 * siteMonomial x 0 2 0 2 2
  + 80008491661268221179425849379840000 * siteMonomial x 0 2 0 3 1
  + 6304112801180833828277808180912802391769600000 * siteMonomial x 0 2 0 4 0
  + 38624550323908185684261273484800000 * siteMonomial x 0 2 1 0 3
  + 50942380830779119742105271091200000 * siteMonomial x 0 2 1 1 2
  + 286212232578105517273682447508480000 * siteMonomial x 0 2 1 2 1
  + 12608225602340877581297402122794120879544320000 * siteMonomial x 0 2 1 3 0
  + 5201786493598945423531295508480000 * siteMonomial x 0 2 2 0 2
  + 187115554777223600342637839769600000 * siteMonomial x 0 2 2 1 1
  + 9456169201672689701731099286224028085749760000 * siteMonomial x 0 2 2 2 0
  + 34540107626409246370390044441600000 * siteMonomial x 0 2 3 0 1
  + 3152056400522618958422869200577938089533440000 * siteMonomial x 0 2 3 1 0
  + 394007050060905660760964947810058392296960000 * siteMonomial x 0 2 4 0 0
  + 9715112985374803199541441876480000 * siteMonomial x 0 3 0 0 3
  + 10336575954712789515095494686720000 * siteMonomial x 0 3 0 1 2
  + 40732173684499312313193968593920000 * siteMonomial x 0 3 0 2 1
  + 4202741867405702347806814923542769248870400000 * siteMonomial x 0 3 0 3 0
  + 1767384839384764930247640422400000 * siteMonomial x 0 3 1 0 2
  + 104890595811199310788950425932800000 * siteMonomial x 0 3 1 1 1
  + 6304112801098873723924968442317289223823360000 * siteMonomial x 0 3 1 2 0
  + 34540107626409246370390044441600000 * siteMonomial x 0 3 2 0 1
  + 3152056400522618958422869200577938089533440000 * siteMonomial x 0 3 2 1 0
  + 525342733414775968742479440994047235799040000 * siteMonomial x 0 3 3 0 0
  - 202699098330550363633717969920000 * siteMonomial x 0 4 0 0 2
  + 10138638769139164071084947504640000 * siteMonomial x 0 4 0 1 1
  + 1576028200258803538006922698181355575577600000 * siteMonomial x 0 4 0 2 0
  + 13621766370476168829003589762560000 * siteMonomial x 0 4 1 0 1
  + 1576028200256512240517701759552615872122880000 * siteMonomial x 0 4 1 1 0
  + 394007050060905660760964947810058392296960000 * siteMonomial x 0 4 2 0 0
  + 1067869792555297248802963415040000 * siteMonomial x 0 5 0 0 1
  + 315205640048230116367209964054222775316480000 * siteMonomial x 0 5 0 1 0
  + 157602820023900913993422299407503992586240000 * siteMonomial x 0 5 1 0 0
  + 26267136670383004716074085854590536591360000 * siteMonomial x 0 6 0 0 0
  + 52661996917541663282959993666560000 * siteMonomial x 1 0 0 0 5
  + 74974207974434425204118785082880000 * siteMonomial x 1 0 0 1 4
  + 140401157515267855139164146447360000 * siteMonomial x 1 0 0 2 3
  + 90671295449746723580853812605440000 * siteMonomial x 1 0 0 3 2
  + 74945798463524499941469252917760000 * siteMonomial x 1 0 0 4 1
  + 2521645120494666216772078567159856353697280000 * siteMonomial x 1 0 0 5 0
  + 18943224948638529845757715192320000 * siteMonomial x 1 0 1 0 4
  + 76030052449873835690153601592320000 * siteMonomial x 1 0 1 1 3
  + 57167155796873133698211850721280000 * siteMonomial x 1 0 1 2 2
  + 190353802541120718563456364810240000 * siteMonomial x 1 0 1 3 1
  + 6304112801173325530487901712720527464670720000 * siteMonomial x 1 0 1 4 0
  + 6766889106726147872665919623680000 * siteMonomial x 1 0 2 0 3
  + 6292669938889280004586925706240000 * siteMonomial x 1 0 2 1 2
  + 157135927791613025242116032947200000 * siteMonomial x 1 0 2 2 1
  + 6304112801098959904809228209557229134924800000 * siteMonomial x 1 0 2 3 0
  - 514117049866085251757339112960000 * siteMonomial x 1 0 3 0 2
  + 54539837032237438349751031434240000 * siteMonomial x 1 0 3 1 1
  + 3152056400512450117322358561110457079219200000 * siteMonomial x 1 0 3 2 0
  + 7107355316367435683256911147520000 * siteMonomial x 1 0 4 0 1
  + 788014100119275700385620695744649543303680000 * siteMonomial x 1 0 4 1 0
  + 78801410011022121557890208700348864629760000 * siteMonomial x 1 0 5 0 0
  + 18943224948638529845757715192320000 * siteMonomial x 1 1 0 0 4
  + 76030052449873835690153601592320000 * siteMonomial x 1 1 0 1 3
  + 57167155796873133698211850721280000 * siteMonomial x 1 1 0 2 2
  + 190353802541120718563456364810240000 * siteMonomial x 1 1 0 3 1
  + 6304112801173325530487901712720527464670720000 * siteMonomial x 1 1 0 4 0
  + 23385010348343660710095839093760000 * siteMonomial x 1 1 1 0 3
  + 23976747328407370665952775270400000 * siteMonomial x 1 1 1 1 2
  + 374724051040621006576215058897920000 * siteMonomial x 1 1 1 2 1
  + 12608225602223665967272577585356754067855360000 * siteMonomial x 1 1 1 3 0
  + 1149127024555328390231095825920000 * siteMonomial x 1 1 2 0 2
  + 208604990921059241402751938949120000 * siteMonomial x 1 1 2 1 1
  + 9456169201558602485684367142108844411765760000 * siteMonomial x 1 1 2 2 0
  + 36344328724486143219151608007680000 * siteMonomial x 1 1 3 0 1
  + 3152056400483206917878410965819182869662720000 * siteMonomial x 1 1 3 1 0
  + 394007050056090801932569439587905409451520000 * siteMonomial x 1 1 4 0 0
  + 6766889106726147872665919623680000 * siteMonomial x 1 2 0 0 3
  + 6292669938889280004586925706240000 * siteMonomial x 1 2 0 1 2
  + 157135927791613025242116032947200000 * siteMonomial x 1 2 0 2 1
  + 6304112801098959904809228209557229134924800000 * siteMonomial x 1 2 0 3 0
  + 1149127024555328390231095825920000 * siteMonomial x 1 2 1 0 2
  + 208604990921059241402751938949120000 * siteMonomial x 1 2 1 1 1
  + 9456169201558602485684367142108844411765760000 * siteMonomial x 1 2 1 2 0
  + 58194661382679718046534797025280000 * siteMonomial x 1 2 2 0 1
  + 4728084600726104948540070857413674588334080000 * siteMonomial x 1 2 2 1 0
  + 788014100112207982742714068222420685460480000 * siteMonomial x 1 2 3 0 0
  - 514117049866085251757339112960000 * siteMonomial x 1 3 0 0 2
  + 54539837032237438349751031434240000 * siteMonomial x 1 3 0 1 1
  + 3152056400512450117322358561110457079219200000 * siteMonomial x 1 3 0 2 0
  + 36344328724486143219151608007680000 * siteMonomial x 1 3 1 0 1
  + 3152056400483206917878410965819182869662720000 * siteMonomial x 1 3 1 1 0
  + 788014100112207982742714068222420685460480000 * siteMonomial x 1 3 2 0 0
  + 7107355316367435683256911147520000 * siteMonomial x 1 4 0 0 1
  + 788014100119275700385620695744649543303680000 * siteMonomial x 1 4 0 1 0
  + 394007050056090801932569439587905409451520000 * siteMonomial x 1 4 1 0 0
  + 78801410011022121557890208700348864629760000 * siteMonomial x 1 5 0 0 0
  + 16397598931137414928900317150720000 * siteMonomial x 2 0 0 0 4
  + 11850773131049181983045437777920000 * siteMonomial x 2 0 0 1 3
  + 6786588182220310822841576309760000 * siteMonomial x 2 0 0 2 2
  + 62953718654993734661669863027200000 * siteMonomial x 2 0 0 3 1
  + 1576028200281317198541229909767518700656640000 * siteMonomial x 2 0 0 4 0
  + 372392090580363581088874206720000 * siteMonomial x 2 0 1 0 3
  + 1401308164212450797527507768320000 * siteMonomial x 2 0 1 1 2
  + 104333027301841000044172564869120000 * siteMonomial x 2 0 1 2 1
  + 3152056400522643911044334550085463723827200000 * siteMonomial x 2 0 1 3 0
  - 174432291371464807377277171200000 * siteMonomial x 2 0 2 0 2
  + 54419421983626832198810403824640000 * siteMonomial x 2 0 2 1 1
  + 2364042300363238396104478915610177669299200000 * siteMonomial x 2 0 2 2 0
  + 9444728783328723942857185190400000 * siteMonomial x 2 0 3 0 1
  + 788014100112111290532998916868059938903040000 * siteMonomial x 2 0 3 1 0
  + 98501762512880116724395686886189326051840000 * siteMonomial x 2 0 4 0 0
  + 372392090580363581088874206720000 * siteMonomial x 2 1 0 0 3
  + 1401308164212450797527507768320000 * siteMonomial x 2 1 0 1 2
  + 104333027301841000044172564869120000 * siteMonomial x 2 1 0 2 1
  + 3152056400522643911044334550085463723827200000 * siteMonomial x 2 1 0 3 0
  + 380438849243996057921861191680000 * siteMonomial x 2 1 1 0 2
  + 116400390558400359878495979432960000 * siteMonomial x 2 1 1 1 1
  + 4728084600726107352457550426640810705039360000 * siteMonomial x 2 1 1 2 0
  + 30492999877063545580610040537600000 * siteMonomial x 2 1 2 0 1
  + 2364042300335189662407501677980295365355520000 * siteMonomial x 2 1 2 1 0
  + 394007050051538985834223171336608678405120000 * siteMonomial x 2 1 3 0 0
  - 174432291371464807377277171200000 * siteMonomial x 2 2 0 0 2
  + 54419421983626832198810403824640000 * siteMonomial x 2 2 0 1 1
  + 2364042300363238396104478915610177669299200000 * siteMonomial x 2 2 0 2 0
  + 30492999877063545580610040537600000 * siteMonomial x 2 2 1 0 1
  + 2364042300335189662407501677980295365355520000 * siteMonomial x 2 2 1 1 0
  + 591010575077087673065006839436860220067840000 * siteMonomial x 2 2 2 0 0
  + 9444728783328723942857185190400000 * siteMonomial x 2 3 0 0 1
  + 788014100112111290532998916868059938903040000 * siteMonomial x 2 3 0 1 0
  + 394007050051538985834223171336608678405120000 * siteMonomial x 2 3 1 0 0
  + 98501762512880116724395686886189326051840000 * siteMonomial x 2 4 0 0 0
  + 757831563993244437843702105600000 * siteMonomial x 3 0 0 0 3
  + 140189054642833330251300234240000 * siteMonomial x 3 0 0 1 2
  + 19514905481106313189338247464960000 * siteMonomial x 3 0 0 2 1
  + 525342733414776770052145023831480249392640000 * siteMonomial x 3 0 0 3 0
  + 30435355846672878764923614720000 * siteMonomial x 3 0 1 0 2
  + 20297963759201283898938514314240000 * siteMonomial x 3 0 1 1 1
  + 788014100112205139244907964979129903144960000 * siteMonomial x 3 0 1 2 0
  + 5281343415925183093450867729920000 * siteMonomial x 3 0 2 0 1
  + 394007050051537874978475474392604207098880000 * siteMonomial x 3 0 2 1 0
  + 65667841674498620067541560055389758016000000 * siteMonomial x 3 0 3 0 0
  + 30435355846672878764923614720000 * siteMonomial x 3 1 0 0 2
  + 20297963759201283898938514314240000 * siteMonomial x 3 1 0 1 1
  + 788014100112205139244907964979129903144960000 * siteMonomial x 3 1 0 2 0
  + 10641825456015805023232606325760000 * siteMonomial x 3 1 1 0 1
  + 788014100102603052061101147064356935531520000 * siteMonomial x 3 1 1 1 0
  + 197003525023465411931513779228270166592000000 * siteMonomial x 3 1 2 0 0
  + 5281343415925183093450867729920000 * siteMonomial x 3 2 0 0 1
  + 394007050051537874978475474392604207098880000 * siteMonomial x 3 2 0 1 0
  + 197003525023465411931513779228270166592000000 * siteMonomial x 3 2 1 0 0
  + 65667841674498620067541560055389758016000000 * siteMonomial x 3 3 0 0 0
  + 6359747163407473360341634560000 * siteMonomial x 4 0 0 0 2
  + 2663439480228777330120895457280000 * siteMonomial x 4 0 0 1 1
  + 98501762512901878063722874921887071216640000 * siteMonomial x 4 0 0 2 0
  + 1383337393717945150871631267840000 * siteMonomial x 4 0 1 0 1
  + 98501762511736212456155364915353822023680000 * siteMonomial x 4 0 1 1 0
  + 24625440627649327737503150346111561338880000 * siteMonomial x 4 0 2 0 0
  + 1383337393717945150871631267840000 * siteMonomial x 4 1 0 0 1
  + 98501762511736212456155364915353822023680000 * siteMonomial x 4 1 0 1 0
  + 49250881255313845406298627866602830597120000 * siteMonomial x 4 1 1 0 0
  + 24625440627649327737503150346111561338880000 * siteMonomial x 4 2 0 0 0
  + 143849865424044800635875394560000 * siteMonomial x 5 0 0 0 1
  + 9850176251063327759575675853753191157760000 * siteMonomial x 5 0 0 1 0
  + 4925088125474603728272158789857195084800000 * siteMonomial x 5 0 1 0 0
  + 4925088125474603728272158789857195084800000 * siteMonomial x 5 1 0 0 0
  + 410424010451481439062508373947549048320000 * siteMonomial x 6 0 0 0 0

/-- The first family as the sum of its seven groups. -/
theorem edgeDualFirst_sum (y : Fin 5 → ℝ) :
    blockPoly edgeDualGramFirst sixSinglets sixNodes sixProjectors y =
      edgeDualFirstGroup0 y + edgeDualFirstGroup1 y + edgeDualFirstGroup2 y +
        edgeDualFirstGroup3 y + edgeDualFirstGroup4 y + edgeDualFirstGroup5 y +
          edgeDualFirstGroup6 y := by
  rw [blockPoly_eq_sum_nodeBlockTerm]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, edgeDualGramFirst, sixSinglets, sixNodes,
    sixProjectors, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  rw [edgeDualFirst_term_0, edgeDualFirst_term_1, edgeDualFirst_term_2, edgeDualFirst_term_3,
    edgeDualFirst_term_4, edgeDualFirst_term_5, edgeDualFirst_term_6, edgeDualFirst_term_7,
    edgeDualFirst_term_8, edgeDualFirst_term_9, edgeDualFirst_term_10, edgeDualFirst_term_11,
    edgeDualFirst_term_12, edgeDualFirst_term_13, edgeDualFirst_term_14, edgeDualFirst_term_15]
  simp only [edgeDualFirstGroup0, edgeDualFirstGroup1, edgeDualFirstGroup2, edgeDualFirstGroup3,
    edgeDualFirstGroup4, edgeDualFirstGroup5, edgeDualFirstGroup6, siteMonomial]
  ring

/-- The second family in monomials. -/
theorem edgeDualSecond_sum (x : Fin 5 → ℝ) :
    blockPoly edgeDualGramSecond sixSinglets sixNodes sixProjectors x = edgeDualSecondPoly x := by
  rw [blockPoly_eq_sum_nodeBlockTerm]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, edgeDualGramSecond, sixSinglets, sixNodes,
    sixProjectors, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  rw [edgeDualSecond_term_0, edgeDualSecond_term_1, edgeDualSecond_term_2, edgeDualSecond_term_3,
    edgeDualSecond_term_4, edgeDualSecond_term_5, edgeDualSecond_term_6, edgeDualSecond_term_7,
    edgeDualSecond_term_8, edgeDualSecond_term_9, edgeDualSecond_term_10, edgeDualSecond_term_11,
    edgeDualSecond_term_12, edgeDualSecond_term_13, edgeDualSecond_term_14, edgeDualSecond_term_15]
  simp only [edgeDualSecondPoly]
  ring

/-- The dual identity: the first family at the transposed point is `9⁶` times the second. -/
theorem edgeDual_generating (x : Fin 5 → ℝ) :
    blockPoly edgeDualGramFirst sixSinglets sixNodes sixProjectors
        (fun c => ∑ a, (gammaNine a c : ℝ) * x a) =
      ((531441 : ℕ) : ℝ) *
        blockPoly edgeDualGramSecond sixSinglets sixNodes sixProjectors x := by
  change blockPoly edgeDualGramFirst sixSinglets sixNodes sixProjectors (gammaTransposePoint x) = _
  rw [edgeDualFirst_sum, edgeDualFirst_image_0, edgeDualFirst_image_1, edgeDualFirst_image_2,
    edgeDualFirst_image_3, edgeDualFirst_image_4, edgeDualFirst_image_5, edgeDualFirst_image_6,
    edgeDualSecond_sum]
  simp only [edgeDualFirstImage0, edgeDualFirstImage1, edgeDualFirstImage2, edgeDualFirstImage3,
    edgeDualFirstImage4, edgeDualFirstImage5, edgeDualFirstImage6, edgeDualSecondPoly]
  push_cast
  ring

/-- The pairing of the first family of the dual pair with the target at `η = 1 - 4p/3`. -/
noncomputable def edgeDualPairingAt (η : ℝ) : ℝ :=
  blockPoly edgeDualGramFirst sixSinglets sixNodes sixProjectors (siteVecOne η) +
    blockPoly edgeDualGramFirst sixSinglets sixNodes sixProjectors (siteVecTwo η) -
      2 * blockPoly edgeDualGramFirst sixSinglets sixNodes sixProjectors (siteVecThree η)

/-- Where the pairing is negative the class is empty at six uses. -/
theorem not_decomposableAt_six_of_edgeDualPairing {p : ℝ}
    (h : edgeDualPairingAt (1 - 4 * p / 3) < 0) : ¬ DecomposableAt p 6 :=
  not_decomposableWith_of_blocks sixSinglets sixNodes sixProjectors (by decide) edgeDualPivotFirst
    edgeDualPivotSecond edgeDualLowerFirst edgeDualLowerSecond edgeDualGramFirst edgeDualGramSecond
    531441 edgeDualPivotFirst_nonneg edgeDualPivotSecond_nonneg edgeDualFirst_ldl edgeDualSecond_ldl
    edgeDual_generating h

set_option linter.style.longLine false in
/-- The pairing at p = 47326782031/200000000000 is negative (one integer evaluation). -/
theorem edgeDualPairingAt_neg : edgeDualPairingAt (1 - 4 * (47326782031 / 200000000000) / 3) < 0 := by
  have h6 : ∀ b, 2 * sixSinglets b + sixNodes b + sixProjectors b = 6 := by decide
  have hS : (300000000000 : ℤ) ^ 6 *
      (blockPolyInt edgeDualGramFirst sixSinglets sixNodes sixProjectors
          ![2132078615628, -141980346093, -141980346093, 283960692186, 47326782031] +
        blockPolyInt edgeDualGramFirst sixSinglets sixNodes sixProjectors
          ![-332078615628, 1090098269535, 1090098269535, -332078615628, 252673217969]) -
      2 * blockPolyInt edgeDualGramFirst sixSinglets sixNodes sixProjectors
          ![379504428771952241458596, 87465474130323879270702, 87465474130323879270702, 20158418676688060364649, 0] < 0 := by
    decide +kernel
  have e1 : siteVecOne (1 - 4 * (47326782031 / 200000000000) / 3) = fun c => (300000000000 : ℝ)⁻¹ *
      (((![2132078615628, -141980346093, -141980346093, 283960692186, 47326782031] : Fin 5 → ℤ) c : ℤ) : ℝ) := by
    funext c
    fin_cases c <;> simp [siteVecOne] <;> norm_num
  have e2 : siteVecTwo (1 - 4 * (47326782031 / 200000000000) / 3) = fun c => (300000000000 : ℝ)⁻¹ *
      (((![-332078615628, 1090098269535, 1090098269535, -332078615628, 252673217969] : Fin 5 → ℤ) c : ℤ) : ℝ) := by
    funext c
    fin_cases c <;> simp [siteVecTwo] <;> norm_num
  have e3 : siteVecThree (1 - 4 * (47326782031 / 200000000000) / 3) = fun c => ((300000000000 : ℝ) ^ 2)⁻¹ *
      (((![379504428771952241458596, 87465474130323879270702, 87465474130323879270702, 20158418676688060364649, 0] : Fin 5 → ℤ) c : ℤ) :
        ℝ) := by
    funext c
    fin_cases c <;> simp [siteVecThree] <;> norm_num
  rw [edgeDualPairingAt, e1, e2, e3, blockPoly_smul _ _ _ _ h6, blockPoly_smul _ _ _ _ h6,
    blockPoly_smul _ _ _ _ h6, blockPoly_intCast, blockPoly_intCast, blockPoly_intCast]
  generalize blockPolyInt edgeDualGramFirst sixSinglets sixNodes sixProjectors
    ![2132078615628, -141980346093, -141980346093, 283960692186, 47326782031] = B₁ at hS ⊢
  generalize blockPolyInt edgeDualGramFirst sixSinglets sixNodes sixProjectors
    ![-332078615628, 1090098269535, 1090098269535, -332078615628, 252673217969] = B₂ at hS ⊢
  generalize blockPolyInt edgeDualGramFirst sixSinglets sixNodes sixProjectors
    ![379504428771952241458596, 87465474130323879270702, 87465474130323879270702, 20158418676688060364649, 0] = B₃ at hS ⊢
  have hR : (300000000000 : ℝ) ^ 6 * ((B₁ : ℝ) + B₂) - 2 * B₃ < 0 := by exact_mod_cast hS
  have key : (300000000000 : ℝ)⁻¹ ^ 6 * (B₁ : ℝ) + (300000000000 : ℝ)⁻¹ ^ 6 * (B₂ : ℝ) -
      2 * (((300000000000 : ℝ) ^ 2)⁻¹ ^ 6 * (B₃ : ℝ)) =
      ((300000000000 : ℝ) ^ 12)⁻¹ * ((300000000000 : ℝ) ^ 6 * ((B₁ : ℝ) + B₂) - 2 * B₃) := by
    ring
  rw [key]
  exact mul_neg_of_pos_of_neg (by positivity) hR

/-- The decomposable class is empty for every `p ≤ 47326782031/200000000000` and every `m ≥ 6`. -/
theorem not_decomposableAt_of_le_edge {p : ℝ} (hp : p ≤ 47326782031 / 200000000000) {m : ℕ}
    (hm : 6 ≤ m) : ¬ DecomposableAt p m := fun hD =>
  not_decomposableAt_six_of_edgeDualPairing edgeDualPairingAt_neg
    (decomposableAt_of_le hm (decomposableAt_mono hp (by norm_num) hD))

set_option linter.style.longLine false in
/-- The bracket of the six-use threshold: empty at p = 47326782031/200000000000, nonempty at 739481/3125000. -/
theorem decomposableAt_six_edge_bracket :
    ¬ DecomposableAt (47326782031 / 200000000000) 6 ∧ DecomposableAt (739481 / 3125000) 6 :=
  ⟨not_decomposableAt_of_le_edge le_rfl le_rfl, decomposableAt_edge_upper_six⟩

end DepolarizingThreshold
