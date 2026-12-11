import ExactUnbalanceEight.Ends

/-! # The base object on 8 variables: `R(8, 0, 6)` for `d = 8`

Exact rational data computed by a deterministic program (see the note); the Gram blocks are
written in LDL form. -/

set_option autoImplicit false

namespace ExactUnbalanceEight

variable {X ι : Type}

/-- Step 0 of the subroutine on 8 variables. -/
noncomputable def w8_0 : List Level := [
  [
((25 / 2), fun s => (1 / 10) * s,
fun _ => 0)]]

/-- Step 1 of the subroutine on 8 variables. -/
noncomputable def w8_1 : List Level := [
  [
((35003198763 / 1132812500), fun s => (1 / 100) * s ^ 2,
fun s => (-26882973809 / 1166773292100) * s),
((1090446706738937660519 / 4405784566523437500), fun _ => 0,
fun s => (1 / 100) * s)],
  [
((5458747 / 312500), fun s => (1 / 100) * s,
fun _ => 0)]]

/-- Step 2 of the subroutine on 8 variables. -/
noncomputable def w8_2 : List Level := [
  [
((16075643 / 3906250), fun s => (-1751084882449 / 466193647000000) * s ^ 3 + (1 / 10) * s,
fun s => (51239542387 / 4018910750000) * s ^ 2),
((5187560879298922184887399 / 52810999074218750000000), fun s => (1 / 1000) * s ^ 3,
fun s => (-6307672407481393530799123 / 1296890219824730546221849750) * s ^ 2),
((1807758279654970199062352543411878 / 2026390968476141478471640234375), fun _ => 0,
fun s => (1 / 1000) * s ^ 2)],
  [
((6536842671 / 181250000), fun s => (1 / 1000) * s ^ 2,
fun s => (-23765500 / 6536842671) * s),
((31020489601559 / 32684213355), fun _ => 0,
fun s => (1 / 1000) * s)],
  [
((167187 / 12500), fun s => (1 / 1000) * s,
fun _ => 0)]]

/-- Step 3 of the subroutine on 8 variables. -/
noncomputable def w8_3 : List Level := [
  [
((7130009799 / 78125000), fun s => (-347495037713 / 1378468561140000) * s ^ 4 + (1 / 100) * s ^
      2,
fun s => (49834375 / 57040078392) * s ^ 3 + (-271016752 / 15004229375) * s),
((10164723281622497824631 / 208206188922187500000), fun s => (1 / 10000) * s ^ 4,
fun s => (-11365141488900006875 / 121976679379469973895572) * s ^ 3 + (-42422685631382377616592 /
        6352952051014061140394375) * s),
((21281839075233817088423976132094 / 99264875797094705318662109375), fun _ => 0,
fun s => (-481992387807805676656907266975 / 4086113102444892880977403417362048) * s ^ 3 + (1 /
        100) * s),
((74152322815095806820502448560401202561 / 76614620670841741518326314075538400), fun _ => 0,
fun s => (1 / 10000) * s ^ 3)],
  [
((1829419 / 156250), fun s => (-42109524679 / 1061063020000000) * s ^ 3 + (1 / 100) * s,
fun s => (-22155 / 29270704) * s ^ 2),
((362386211490189854946959 / 961588361875000000000), fun s => (1 / 10000) * s ^ 3,
fun s => (-55268241300742388125 / 362386211490189854946959) * s ^ 2),
((15095102575366012281440831051 / 36238621149018985494695900), fun _ => 0,
fun s => (1 / 10000) * s ^ 2)],
  [
((188641341 / 7250000), fun s => (1 / 10000) * s ^ 2,
fun s => (64235 / 188641341) * s),
((4743314263267 / 4716033525), fun _ => 0,
fun s => (1 / 10000) * s)],
  [
((469 / 125), fun s => (1 / 10000) * s,
fun _ => 0)]]

/-- Step 4 of the subroutine on 8 variables. -/
noncomputable def w8_4 : List Level := [
  [
((4171273 / 781250), fun s => (242645 / 2135691776) * s ^ 5 + (-70255753297 / 10428182500000) * s
      ^ 3 + (1 / 10) * s,
fun s => (-51165 / 266961472) * s ^ 4 + (-63125 / 33370184) * s ^ 2),
((5051118211462065036041 / 20367543945312500000), fun s => (-10915628011360738625 /
      646543131067144324613248) * s ^ 5 + (1 / 1000) * s ^ 3,
fun s => (2303820525255621875 / 80817891383393040576656) * s ^ 4 + (-18194520643065234375 /
        10102236422924130072082) * s ^ 2),
((1947160222091016997263152210239 / 23437188501183981767230240000), fun s => (1 / 100000) * s ^
      5,
fun s => (3977653820106978807337132907 / 486790055522754249315788052559750) * s ^ 4 +
        (-20862569188733691434285258678 / 9735801110455084986315761051195) * s ^ 2),
((1837844269940894992736796857196822069 / 2823382322031974646031570704846550), fun _ => 0,
fun s => (-760301887807657950387078157966632649 / 367568853988178998547359371439364413800000) * s
        ^ 4 + (1 / 1000) * s ^ 2),
((281099536916048244690038030766448590657307 / 367568853988178998547359371439364413800), fun _ =>
      0,
fun s => (1 / 100000) * s ^ 4)],
  [
((1027155029 / 6250000), fun s => (-7422582357 / 238299966728000) * s ^ 4 + (1 / 1000) * s ^ 2,
fun s => (-14375 / 4108620116) * s ^ 3 + (-80250 / 1027155029) * s),
((1551761682639281071 / 1382139807022400), fun s => (1 / 100000) * s ^ 4,
fun s => (-81525143416284012 / 4849255258247753346875) * s ^ 3 + (-1639522661321094 /
        7758808413196405355) * s),
((17602583485139219975662 / 38794042065982026775), fun _ => 0,
fun s => (-5953249347095350405093 / 704103339405568799026480000) * s ^ 3 + (1 / 1000) * s),
((202512261896517949093304559 / 352051669702784399513240), fun _ => 0,
fun s => (1 / 100000) * s ^ 3)],
  [
((510283 / 12500), fun s => (48151269 / 29596414000000) * s ^ 3 + (1 / 1000) * s,
fun s => (-116827217 / 25514150000000) * s ^ 2),
((2408497608786729639 / 2145740015000000), fun s => (1 / 100000) * s ^ 3,
fun s => (822789845276810911 / 128111574935464342500000) * s ^ 2),
((14884041215725993696777369 / 16013946866933042812500), fun _ => 0,
fun s => (1 / 100000) * s ^ 2)],
  [
((120661 / 1250), fun s => (1 / 100000) * s ^ 2,
fun s => (15541431 / 2799335200000) * s),
((2804364566888239 / 8118072080000), fun _ => 0,
fun s => (1 / 100000) * s)]]

/-- Step 5 of the subroutine on 8 variables. -/
noncomputable def w8_5 : List Level := [
  [
((114250009 / 4000000), fun s => (4180281041 / 327577625804800) * s ^ 6 + (-455004303469 /
      714062556250000) * s ^ 4 + (1 / 100) * s ^ 2,
fun s => (-6096 / 114250009) * s ^ 5 + (129740 / 114250009) * s ^ 3 + (-1621600 / 114250009) * s),
((170368846502880174878539 / 178515639062500000000), fun s => (-1875445685578343597385175 /
      637468431484440738822329862144) * s ^ 6 + (1 / 10000) * s ^ 4,
fun s => (2533778549316547500 / 170368846502880174878539) * s ^ 5 + (-41952340066138712500 /
        170368846502880174878539) * s ^ 3 + (-240572937940206500000 / 170368846502880174878539) *
        s),
((1173279131959737134787214752001033034434877 / 596303270052901493672139088966189056000000), fun
      s => (1 / 100000) * s ^ 6,
fun s => (-135202319139450993005909263582556007181344 /
        3666497287374178546210046100003228232608990625) * s ^ 5 +
        (1269350333749776013440126794834031542294784 /
        3666497287374178546210046100003228232608990625) * s ^ 3 +
        (4528178478865011826175898827994124262400 / 1173279131959737134787214752001033034434877)
        * s),
((8914787644933069770535607388848555420440418602 / 29331978298993428369680368800025825860871925),
      fun _ => 0,
fun s => (-28324875386557795779424212131248781186862582263 /
        14263660231892911632856971822157688672704669763200000) * s ^ 5 +
        (-5202691517510122819669843857097754560588721059 /
        127354109213329568150508676983550791720577408600000) * s ^ 3 + (1 / 100) * s),
((570451844137631851918798813724824934387293278138215137 /
      1989907956458274502351698077867981120634022009375000), fun _ => 0,
fun s => (-206324584271325960185427582430005470600705999549190597 /
        91272295062021096307007810195971989501966924502114421920000) * s ^ 5 + (1 / 10000) * s ^
        3),
(((196799852634931398 * 1000000000000000000000000000000000000000000000 +
      485969857377381877335269620035295959363503073) / (9264137948795141 *
      1000000000000000000000000000000000000000000000 +
      275161292734891156934449642836964613824880000)), fun _ => 0,
fun s => (1 / 100000) * s ^ 5)],
  [
((24717209 / 3000000), fun s => (962997 / 79095068800) * s ^ 5 + (-132102678469 /
      154482556250000) * s ^ 3 + (1 / 100) * s,
fun s => (5469 / 2471720900) * s ^ 4 + (-2193 / 24717209) * s ^ 2),
((20619660055163660066039 / 28965479296875000000), fun s => (-10011502689025163125 /
      5278632974121896976905984) * s ^ 5 + (1 / 10000) * s ^ 3,
fun s => (-27075746984232225 / 82478640220654640264156) * s ^ 4 + (-1021235926161729375 /
        20619660055163660066039) * s ^ 2),
((679525286015112340759899996547 / 1583589892236569093071795200), fun s => (1 / 1000000) * s ^ 5,
fun s => (-1975883473425207592090096551 / 2123516518797226064874687489209375) * s ^ 4 +
        (-88665875895545351397980405652 / 424703303759445212974937497841875) * s ^ 2),
((9958232377411375860493584100075741 / 13590505720302246815197999930940), fun _ => 0,
fun s => (-69624220610154186966611279605418529 / 49791161887056879302467920500378705000000) * s ^
        4 + (1 / 10000) * s ^ 2),
((5192177256378943003920369668595194775037 / 4979116188705687930246792050037870500), fun _ => 0,
fun s => (1 / 1000000) * s ^ 4)],
  [
((11275726983 / 12500000), fun s => (-169501 / 90205815864) * s ^ 4 + (1 / 10000) * s ^ 2,
fun s => (-22043 / 45102907932) * s ^ 3 + (-679100 / 11275726983) * s),
((14875081039384879 / 1127572698300), fun s => (1 / 1000000) * s ^ 4,
fun s => (2415455994639031 / 14875081039384879000000) * s ^ 3 + (-1593304027546277 /
        148750810393848790000) * s),
((4004202939614249140013 / 1487508103938487900), fun _ => 0,
fun s => (-169549769969089820379 / 4004202939614249140013000000) * s ^ 3 + (1 / 10000) * s),
((516288078466999446099678313 / 100105073490356228500325), fun _ => 0,
fun s => (1 / 1000000) * s ^ 3)],
  [
((11773 / 100), fun s => (161 / 235460000) * s ^ 3 + (1 / 10000) * s,
fun s => (7811 / 11773000000) * s ^ 2),
((11141927973 / 1177300), fun s => (1 / 1000000) * s ^ 3,
fun s => (192262349 / 484431651000000) * s ^ 2),
((39289027526791 / 4844316510), fun _ => 0,
fun s => (1 / 1000000) * s ^ 2)]]

theorem nonneg_w8_0 : Nonneg w8_0 := by
  simp only [Nonneg, w8_0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w8_1 : Nonneg w8_1 := by
  simp only [Nonneg, w8_1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w8_2 : Nonneg w8_2 := by
  simp only [Nonneg, w8_2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w8_3 : Nonneg w8_3 := by
  simp only [Nonneg, w8_3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w8_4 : Nonneg w8_4 := by
  simp only [Nonneg, w8_4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w8_5 : Nonneg w8_5 := by
  simp only [Nonneg, w8_5, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem start8 : pre 8 (fun _ _ => 0) w8_0 =
    [fun s s' => s * s', fun _ _ => (0 : ℝ)] ++
      List.replicate 0 (fun _ _ => 0) := by
  simp only [w8_0, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_⟩ <;> · funext s s'; ring

theorem link8_0 : pre 8 (fun _ _ => 0) w8_1 ++ List.replicate 0 (fun _ _ => 0) =
    pre 8 (fun _ _ => 0) (w8_0.map swap) ++ List.replicate 1 (fun _ _ => 0) := by
  simp only [w8_0, w8_1, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link8_1 : pre 8 (fun _ _ => 0) w8_2 ++ List.replicate 0 (fun _ _ => 0) =
    pre 8 (fun _ _ => 0) (w8_1.map swap) ++ List.replicate 1 (fun _ _ => 0) := by
  simp only [w8_1, w8_2, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link8_2 : pre 8 (fun _ _ => 0) w8_3 ++ List.replicate 0 (fun _ _ => 0) =
    pre 8 (fun _ _ => 0) (w8_2.map swap) ++ List.replicate 1 (fun _ _ => 0) := by
  simp only [w8_2, w8_3, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link8_3 : pre 8 (fun _ _ => 0) w8_4 ++ List.replicate 0 (fun _ _ => 0) =
    pre 8 (fun _ _ => 0) (w8_3.map swap) ++ List.replicate 0 (fun _ _ => 0) := by
  simp only [w8_3, w8_4, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link8_4 : pre 8 (fun _ _ => 0) w8_5 ++ List.replicate 0 (fun _ _ => 0) =
    pre 8 (fun _ _ => 0) (w8_4.map swap) ++ List.replicate 0 (fun _ _ => 0) := by
  simp only [w8_4, w8_5, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem good8 : Good 8 8 (pre 8 (fun _ _ => 0) (w8_5.map swap)) := by
  simp only [w8_5, swap, pre, Good, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceSub, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact good_level (d := 8) (m := 8) _ fun k hk hk' => by
      interval_cases k <;> first | (exfalso; norm_num at hk'; done) | norm_num
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _

theorem R_8 [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 8) : R χ f 8 0 6 := by
  intro A h hA hh
  refine solv_start A h w8_0 _ 0 (by rw [hA, start8]) ?_
  refine solv_link' hχ A h w8_0 w8_1 nonneg_w8_0 0 1
    (by rw [hA, link8_0]) ?_
  refine solv_link' hχ A h w8_1 w8_2 nonneg_w8_1 0 1
    (by rw [hA, link8_1]) ?_
  refine solv_link' hχ A h w8_2 w8_3 nonneg_w8_2 0 1
    (by rw [hA, link8_2]) ?_
  refine solv_link' hχ A h w8_3 w8_4 nonneg_w8_3 0 0
    (by rw [hA, link8_3]) ?_
  refine solv_link' hχ A h w8_4 w8_5 nonneg_w8_4 0 0
    (by rw [hA, link8_4]) ?_
  refine solv_step hχ A h w8_5 nonneg_w8_5 ?_
  exact solv_end hχ hf A h hh _ (nonneg_swap nonneg_w8_5)
    (by rw [hA]; exact good8)

end ExactUnbalanceEight
