import DepolarizingThreshold.DualSixTree

/-! The keys of the search tree of the dual certificate: every key is the key of its label list
of length six and carries values only on even-even lists, and the value of the target at 23/100
against frame B is negative; evaluated by the kernel (decide) on the fixed tables, subtree by
subtree. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

theorem dualSixPartNodes0 : dualSixPart0.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue0 : dualValue dualSixPart0 =
    (.negSucc 16789137893662082456180907831731924150977748259401809919999999999) := by
  decide +kernel

theorem dualSixPartNodes1 : dualSixPart1.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue1 : dualValue dualSixPart1 =
    (.negSucc 20543114339681966836115274037019547090150301753550851276799999999) := by
  decide +kernel

theorem dualSixPartNodes2 : dualSixPart2.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue2 : dualValue dualSixPart2 =
    (.negSucc 25304212120429146020021588480263927369853000168965039718399999999) := by
  decide +kernel

theorem dualSixPartNodes3 : dualSixPart3.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue3 : dualValue dualSixPart3 =
    (.negSucc 36385142612170280531905593963315294203079889545469741498367999999) := by
  decide +kernel

theorem dualSixPartNodes4 : dualSixPart4.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue4 : dualValue dualSixPart4 =
    (.negSucc 15413659442356237778187205951698887243027193401137378099199999999) := by
  decide +kernel

theorem dualSixPartNodes5 : dualSixPart5.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue5 : dualValue dualSixPart5 =
    7052712023321617857677571844179235612981448878258965546270720000 := by
  decide +kernel

theorem dualSixPartNodes6 : dualSixPart6.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue6 : dualValue dualSixPart6 =
    (.negSucc 13778097873315771489619686630215958963485091748810063871999999999) := by
  decide +kernel

theorem dualSixPartNodes7 : dualSixPart7.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue7 : dualValue dualSixPart7 =
    (.negSucc 3592651738126961713033150729116180348822375159533318307839999999) := by
  decide +kernel

theorem dualSixPartNodes8 : dualSixPart8.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue8 : dualValue dualSixPart8 =
    (.negSucc 5142463751326806369700136637998107900441489357124070765703987199) := by
  decide +kernel

theorem dualSixPartNodes9 : dualSixPart9.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue9 : dualValue dualSixPart9 =
    (.negSucc 14255399326631968602332000580036940818618357984750216413183999999) := by
  decide +kernel

theorem dualSixPartNodes10 : dualSixPart10.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue10 : dualValue dualSixPart10 =
    4881620904492338046275064008704881903934431113633093754899005440 := by
  decide +kernel

theorem dualSixPartNodes11 : dualSixPart11.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue11 : dualValue dualSixPart11 =
    55403101364148463341935252572810879172269435200000000000000000000 := by
  decide +kernel

theorem dualSixPartNodes12 : dualSixPart12.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue12 : dualValue dualSixPart12 =
    19731364248351478467397512812342610278063310336000000000000000000 := by
  decide +kernel

theorem dualSixPartNodes13 : dualSixPart13.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue13 : dualValue dualSixPart13 =
    13250581907528504694070540407835899158798551219200000000000000000 := by
  decide +kernel

theorem dualSixPartNodes14 : dualSixPart14.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue14 : dualValue dualSixPart14 =
    33385309752632477818637057188949375147498586033100800000000000000 := by
  decide +kernel

theorem dualSixPartNodes15 : dualSixPart15.keyValues.all dualNodeOk = true := by
  decide +kernel

theorem dualSixPartValue15 : dualValue dualSixPart15 =
    15901268818667798696363189923021625797663660266240000000000000000 := by
  decide +kernel

theorem dualSixNodes_ok : dualSixTree.keyValues.all dualNodeOk = true := by
  simp only [dualSixTree, KeyTree.all_keyValues_node, dualSixPartNodes0, dualSixPartNodes1,
    dualSixPartNodes2, dualSixPartNodes3, dualSixPartNodes4, dualSixPartNodes5, dualSixPartNodes6,
    dualSixPartNodes7, dualSixPartNodes8, dualSixPartNodes9, dualSixPartNodes10, dualSixPartNodes11,
    dualSixPartNodes12, dualSixPartNodes13, dualSixPartNodes14, dualSixPartNodes15, Bool.true_and,
    Bool.and_true]
  decide +kernel

theorem dualSixValue_neg : dualValue dualSixTree < 0 := by
  simp only [dualSixTree, dualValue_node, dualSixPartValue0, dualSixPartValue1, dualSixPartValue2,
    dualSixPartValue3, dualSixPartValue4, dualSixPartValue5, dualSixPartValue6, dualSixPartValue7,
    dualSixPartValue8, dualSixPartValue9, dualSixPartValue10, dualSixPartValue11,
    dualSixPartValue12, dualSixPartValue13, dualSixPartValue14, dualSixPartValue15]
  decide +kernel

end DepolarizingThreshold
