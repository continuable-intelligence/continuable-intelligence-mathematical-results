import ExactUnbalanceFive.Ends

/-! # The base object on 9 variables: `R(9, 1/100, 5)` for `d = 5`

Exact rational data computed by a deterministic program (see the note); the Gram
blocks are written in LDL form. -/

set_option autoImplicit false

namespace ExactUnbalanceFive

variable {X ι : Type}

/-- Step 0 of the subroutine on 9 variables. -/
noncomputable def w9_0 : List Level := [
  [
((397545187 / 36000000), fun s => (1 / 10) * s,
fun _ => 0),
((22093317 / 4000000), fun _ => 0,
fun _ => (1 / 10))],
  [
((220741 / 4000000), fun _ => (1 / 10),
fun _ => 0)]]

/-- Step 1 of the subroutine on 9 variables. -/
noncomputable def w9_1 : List Level := [
  [
((22093317 / 400000000), fun _ => 1,
fun _ => 0),
((6528174713 / 276010000), fun s => (1 / 100) * s ^ 2,
fun s => (-452573597 / 19584524139) * s),
((2983822948428328121527 / 64866294091264680000), fun _ => 0,
fun s => (1 / 100) * s)],
  [
((361777208693 / 23184840000), fun s => (1 / 100) * s,
fun _ => (-586576452 / 361777208693)),
((14648217612473 / 18088860434650), fun _ => 0,
fun _ => (1 / 100))],
  [
((24563 / 200000), fun _ => (1 / 100),
fun _ => 0)]]

/-- Step 2 of the subroutine on 9 variables. -/
noncomputable def w9_2 : List Level := [
  [
((4075557092207 / 2235681000000), fun s => (-13481156430 / 4075557092207) * s ^ 3 + (1 / 10) * s,
fun s => (-1117840500 / 4075557092207) * s ^ 2 + (-51420663000 / 4075557092207)),
((575289505872520701434 / 45558227777312189835), fun s => (1 / 1000) * s ^ 3,
fun s => (-20486535956457199785261 / 11505790117450414028680000) * s ^ 2 +
        (-155622913865029249947 / 115057901174504140286800)),
((1770362725960439372959633 / 1150579011745041402868000), fun _ => 0,
fun s => (-5358468390830806057443321 / 1770362725960439372959633000) * s ^ 2 + (1 / 10)),
((4196035805227725059095367541 / 88518136298021968647981650), fun _ => 0,
fun s => (1 / 1000) * s ^ 2)],
  [
((18887717 / 252000000), fun s => (-105600 / 18887717) * s ^ 2 + (1 / 10),
fun s => (221760 / 18887717) * s),
((18283064098936408791737 / 135478003013805375000), fun s => (1 / 1000) * s ^ 2,
fun s => (-1085346216495751829038351 / 511925794770219446168636000) * s),
((5246362139346099323095997170662660479347 / 102814499087861495183071850050254000000), fun _ =>
      0,
fun s => (1 / 1000) * s)],
  [
((2773203234763 / 101433675000), fun s => (1 / 1000) * s,
fun _ => (-117663063 / 853293303004)),
((18239911664536 / 5333083143775), fun _ => 0,
fun _ => (1 / 1000))],
  [
((5561 / 10000), fun _ => (1 / 1000),
fun _ => 0)]]

/-- Step 3 of the subroutine on 9 variables. -/
noncomputable def w9_3 : List Level := [
  [
((3808915215997 / 905450805000), fun s => (-11668332077893 / 42659850419166400) * s ^ 4 + (1 /
      100) * s ^ 2 + (-28926381076155 / 1706394016766656),
fun s => (61389564579 / 152356608639880) * s ^ 3 + (-64649187477 / 3808915215997) * s),
((267321449763268942039983 / 16484363439871765289600), fun s => (1 / 10000) * s ^ 4 +
      (-652168304766665094211999 / 106928579905307576815993200),
fun s => (-312538294396912229893303 / 3007366309836775597949808750) * s ^ 3 +
        (-24517788778748337622508 / 6683036244081723550999575) * s),
((31146774499376634185584513 / 1069285799053075768159932), fun _ =>
      (-87020520005272247683327319475339 / 19256879554243396355501526410211200),
fun s => (-182899848875181491590201117493741 / 481421988856084908887538160255280000) * s ^ 3 + (1
        / 100) * s),
((142438503827095162249644647810241710908253641 / 5424582207077514256540465016354730614227200),
      fun _ => (-9 / 400),
fun s => (1 / 10000) * s ^ 3)],
  [
((377595051840071 / 39437412840000), fun s => (-1038929993653835953 / 1817176186980341687500) * s
      ^ 3 + (1 / 100) * s,
fun s => (2945974739148 / 9439876296001775) * s ^ 2 + (-473248954080 / 377595051840071)),
((134591192891936854186816707766376 / 1182738343760712264929137109375), fun s => (1 / 10000) * s
      ^ 3,
fun s => (-1816820515761381329978922176187 / 8613836345083958667956269297048064) * s ^ 2 +
        (-80460866805817584883171307625 / 538364771567747416747266831065504)),
((8728854464299202746989553197487163 / 3364779822298421354670417694159400), fun _ => 0,
fun s => (-99089179756609763998718657855112877 / 349154178571968109879582127899486520000) * s ^ 2
        + (1 / 100)),
((964288716247259442118811578400921518453 / 13966167142878724395183285115979460800), fun _ => 0,
fun s => (1 / 10000) * s ^ 2)],
  [
((15382397 / 88200000), fun s => (-542523 / 384559925) * s ^ 2 + (1 / 100),
fun s => (159642 / 76911985) * s),
((103803399953216582297009 / 115851759557908893750), fun s => (1 / 10000) * s ^ 2,
fun s => (-474084824319915866351641 / 3321708798502930633504288000) * s),
((1432751793832198153390715493434195901979 / 8005531185716805237651693107937984000), fun _ => 0,
fun s => (1 / 10000) * s)],
  [
((477467 / 10000), fun s => (1 / 10000) * s,
fun _ => (-47 / 9549340)),
((390619782 / 11936675), fun _ => 0,
fun _ => (1 / 10000))],
  [
((759 / 100), fun _ => (1 / 10000),
fun _ => 0)]]

/-- Step 4 of the subroutine on 9 variables. -/
noncomputable def w9_4 : List Level := [
  [
((43438823628289 / 2933660608200), fun s => (-91898014785179 / 6081435307960460000) * s ^ 5 + (1
      / 1000) * s ^ 3 + (-756796987666197 / 48651482463683680) * s,
fun s => (17616631952241 / 2171941181414450000) * s ^ 4 + (-7876878733017 / 21719411814144500) *
        s ^ 2 + (13890882979827 / 3475105890263120)),
((9585711746762170462148633 / 317243485317181480709400), fun s => (1 / 100000) * s ^ 5 + (-1 /
      160) * s,
fun s => (-5537707656298360865962227 / 479285587338108523107431650000) * s ^ 4 +
        (151809425131205563925679 / 958571174676217046214863300) * s ^ 2 +
        (2501519153674249587448647 / 766856939740973636971890640)),
((24766911095283716576795399939 / 479285587338108523107431650), fun _ => 0,
fun s => (-8954931455781675064133320177 / 381029401465903331950698460600000) * s ^ 4 + (1 / 1000)
        * s ^ 2 + (-6286244602854458213894618247 / 609647042345445331121117536960)),
((77029408671544255770794858163151 / 381029401465903331950698460600), fun _ => 0,
fun s => (1 / 100000) * s ^ 4 + (-1 / 160))],
  [
((404367705177302804731 / 12052586050270920000), fun s => (-220967494472894402861 /
      5054596314716285059137500) * s ^ 4 + (1 / 1000) * s ^ 2 + (-10455040090213452657 /
      16174708207092112189240),
fun s => (320598788937206472 / 50545963147162850591375) * s ^ 3 + (536942708539569486 /
        2021838525886514023655) * s),
((69427391434208365357616246305167179 / 174027160129610771018382811117500), fun s => (1 / 100000)
      * s ^ 4 + (79995373639334129237750310730293 / 11108382629473338457218599408826748640),
fun s => (-278871590173613339318981738743647 / 34713695717104182678808123152583589500) * s ^ 3 +
        (-1347264443953133812124775481156331 / 1943966960157834230013254896544681012) * s),
((48395441173498778856087309700263680380634025107 /
      1352116888096372841081415379668149463427742400), fun _ =>
      (-43896272654368368165534377106737307766903666529 /
      48395441173498778856087309700263680380634025107000),
fun s => (-2106227254000879170193405648536488963553817923 /
        60494301466873473570109137125329600475792531383750) * s ^ 3 + (1 / 1000) * s),
((412929906423576944281754671079604867813464039832219 /
      4839544117349877885608730970026368038063402510700), fun _ => (-7 / 4000),
fun s => (1 / 100000) * s ^ 3)],
  [
((1271124975360154339 / 26570956900950000), fun s => (-6863275520132486843 /
      63556248768007716950000) * s ^ 3 + (1 / 1000) * s,
fun s => (654176958901389 / 10168999802881234712) * s ^ 2 + (-605286398203641 /
        2542249950720308678)),
((1576540189946394630234526969989727 / 1914682932880713812103692501250), fun s => (1 / 100000) *
      s ^ 3,
fun s => (-20802250624759480497747705155577 / 2522464303914231408375243151983563200) * s ^ 2 +
        (-50198659910533120682340450914031 / 5044928607828462816750486303967126400)),
((168634246387265133934877350325133914479 / 20179714431313851267001945215868505600), fun _ => 0,
fun s => (-26143284654119710213824177070090810991 / 2107928079840814174185966879064173930987500)
        * s ^ 2 + (1 / 1000)),
((345823652086027163433634127815940791362552 / 843171231936325669674386751625669572395), fun _ =>
      0,
fun s => (1 / 100000) * s ^ 2)],
  [
((9892829 / 13230000), fun s => (-1794453 / 12366036250) * s ^ 2 + (1 / 1000),
fun s => (-480249 / 9892829000) * s),
((230995855641291431812787 / 44704410372018416250), fun s => (1 / 100000) * s ^ 2,
fun s => (2764350068284906245837 / 923983422565165727251148000) * s),
((19551681364627306059850283161 / 23099585564129143181278700), fun _ => 0,
fun s => (1 / 100000) * s)],
  [
((47543 / 50), fun s => (1 / 100000) * s,
fun _ => (4963 / 4754300000)),
((1779625481 / 2377150), fun _ => 0,
fun _ => (1 / 100000))]]

theorem nonneg_w9_0 : Nonneg w9_0 := by
  simp only [Nonneg, w9_0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w9_1 : Nonneg w9_1 := by
  simp only [Nonneg, w9_1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w9_2 : Nonneg w9_2 := by
  simp only [Nonneg, w9_2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w9_3 : Nonneg w9_3 := by
  simp only [Nonneg, w9_3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w9_4 : Nonneg w9_4 := by
  simp only [Nonneg, w9_4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem start9 : pre 9 (fun _ _ => 0) w9_0 =
    [fun s s' => s * s', fun _ _ => (1 / 100 : ℝ)] ++
      List.replicate 1 (fun _ _ => 0) := by
  simp only [w9_0, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link9_0 : pre 9 (fun _ _ => 0) w9_1 ++ List.replicate 0 (fun _ _ => 0) =
    pre 9 (fun _ _ => 0) (w9_0.map swap) ++ List.replicate 1 (fun _ _ => 0) := by
  simp only [w9_0, w9_1, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link9_1 : pre 9 (fun _ _ => 0) w9_2 ++ List.replicate 0 (fun _ _ => 0) =
    pre 9 (fun _ _ => 0) (w9_1.map swap) ++ List.replicate 1 (fun _ _ => 0) := by
  simp only [w9_1, w9_2, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link9_2 : pre 9 (fun _ _ => 0) w9_3 ++ List.replicate 0 (fun _ _ => 0) =
    pre 9 (fun _ _ => 0) (w9_2.map swap) ++ List.replicate 1 (fun _ _ => 0) := by
  simp only [w9_2, w9_3, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link9_3 : pre 9 (fun _ _ => 0) w9_4 ++ List.replicate 0 (fun _ _ => 0) =
    pre 9 (fun _ _ => 0) (w9_3.map swap) ++ List.replicate 0 (fun _ _ => 0) := by
  simp only [w9_3, w9_4, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem good9 : Good 5 9 (pre 9 (fun _ _ => 0) (w9_4.map swap)) := by
  simp only [w9_4, swap, pre, Good, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceSub, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact good_level (d := 5) (m := 9) _ fun k hk hk' => by
      interval_cases k <;> first | (exfalso; norm_num at hk'; done) | norm_num
  · exact good_level (d := 5) (m := 7) _ fun k hk hk' => by
      interval_cases k <;> first | (exfalso; norm_num at hk'; done) | norm_num
  · exact good_level (d := 5) (m := 5) _ fun k hk hk' => by
      interval_cases k <;> first | (exfalso; norm_num at hk'; done) | norm_num
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _

theorem R_9 [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 5) : R χ f 9 (1 / 100) 5 := by
  intro A h hA hh
  refine solv_start A h w9_0 _ 1 (by rw [hA, start9]) ?_
  refine solv_link' hχ A h w9_0 w9_1 nonneg_w9_0 0 1
    (by rw [hA, link9_0]) ?_
  refine solv_link' hχ A h w9_1 w9_2 nonneg_w9_1 0 1
    (by rw [hA, link9_1]) ?_
  refine solv_link' hχ A h w9_2 w9_3 nonneg_w9_2 0 1
    (by rw [hA, link9_2]) ?_
  refine solv_link' hχ A h w9_3 w9_4 nonneg_w9_3 0 0
    (by rw [hA, link9_3]) ?_
  refine solv_step hχ A h w9_4 nonneg_w9_4 ?_
  exact solv_end hχ hf A h hh _ (nonneg_swap nonneg_w9_4)
    (by rw [hA]; exact good9)

end ExactUnbalanceFive
