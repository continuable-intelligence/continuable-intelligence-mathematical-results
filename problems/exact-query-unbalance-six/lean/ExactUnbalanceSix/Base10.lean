import ExactUnbalanceSix.Ends

/-! # The base object on 10 variables: `R(10, 0, 6)` for `d = 6`

Exact rational data computed by a deterministic program (see the note); the Gram blocks are
written in LDL form. -/

set_option autoImplicit false

namespace ExactUnbalanceSix

variable {X ι : Type}

/-- Step 0 of the subroutine on 10 variables. -/
noncomputable def w10_0 : List Level := [
  [
(10, fun s => (1 / 10) * s,
fun _ => 0)]]

/-- Step 1 of the subroutine on 10 variables. -/
noncomputable def w10_1 : List Level := [
  [
((715477443 / 48828125), fun s => (1 / 100) * s ^ 2,
fun s => (-17968750 / 715477443) * s),
((249133428779602004 / 1397416880859375), fun _ => 0,
fun s => (1 / 100) * s)],
  [
((356102443 / 39062500), fun s => (1 / 100) * s,
fun _ => 0)]]

/-- Step 2 of the subroutine on 10 variables. -/
noncomputable def w10_2 : List Level := [
  [
((132178807 / 48828125), fun s => (-13403125 / 8459443648) * s ^ 3 + (1 / 10) * s,
fun s => (9515625 / 4229721824) * s ^ 2),
((8072736089898553939 / 413058771875000000), fun s => (1 / 1000) * s ^ 3,
fun s => (-130693475099609375 / 32290944359594215756) * s ^ 2),
((54999153725052025381817 / 201818402247463848475), fun _ => 0,
fun s => (1 / 1000) * s ^ 2)],
  [
((24921918913 / 625000000), fun s => (1 / 1000) * s ^ 2,
fun s => (-46800000 / 24921918913) * s),
((64937465666473 / 623047972825), fun _ => 0,
fun s => (1 / 1000) * s)],
  [
((43410303 / 3125000), fun s => (1 / 1000) * s,
fun _ => 0)]]

/-- Step 3 of the subroutine on 10 variables. -/
noncomputable def w10_3 : List Level := [
  [
((10193532787 / 781250000), fun s => (-11970375 / 81548262296) * s ^ 4 + (1 / 100) * s ^ 2,
fun s => (4037500 / 10193532787) * s ^ 3 + (-191328125 / 10193532787) * s),
((195210917194375856381 / 7963697489843750000), fun s => (1 / 10000) * s ^ 4,
fun s => (-128039951071537500 / 195210917194375856381) * s ^ 3 + (1606390275929218750 /
        195210917194375856381) * s),
((236857792016950253790909 / 1952109171943758563810), fun _ => 0,
fun s => (-812837018860632734606539 / 3947629866949170896515150000) * s ^ 3 + (1 / 100) * s),
((6521517974224716430041629237 / 19738149334745854482575750), fun _ => 0,
fun s => (1 / 10000) * s ^ 3)],
  [
((1104196081 / 312500000), fun s => (-2816125 / 8833568648) * s ^ 3 + (1 / 100) * s,
fun s => (633125 / 1104196081) * s ^ 2),
((297303135476884049379937 / 2484441182250000000000), fun s => (1 / 10000) * s ^ 3,
fun s => (-62300638446869737586503 / 185814459673052530862460625) * s ^ 2),
((291359352264238345254343532426072309 / 653253959788075303813338134765625), fun _ => 0,
fun s => (1 / 10000) * s ^ 2)],
  [
((39205687213 / 300000000), fun s => (1 / 10000) * s ^ 2,
fun s => (-5520600 / 39205687213) * s),
((189793970563947 / 980142180325), fun _ => 0,
fun s => (1 / 10000) * s)],
  [
((9753851 / 250000), fun s => (1 / 10000) * s,
fun _ => 0)]]

/-- Step 4 of the subroutine on 10 variables. -/
noncomputable def w10_4 : List Level := [
  [
((31303446081 / 390625000), fun s => (-119986003573 / 9015392471328000) * s ^ 5 + (1 / 1000) * s
      ^ 3 + (-61400996602301 / 6260689216200000) * s,
fun s => (154058275534801 / 2253848117832000000) * s ^ 4 + (-420109375 / 125213784324) * s ^ 2),
((5560395183141150033671 / 101423165302440000000), fun s => (1 / 100000) * s ^ 5 +
      (-837591202733412170704473 / 139009879578528750841775000) * s,
fun s => (-598520182219812192036659 / 5560395183141150033671000000) * s ^ 4 +
        (35381638426991914305 / 11120790366282300067342) * s ^ 2),
((1553020038221020791168294931 / 4448316146512920026936800), fun s =>
      (-168027780920338287635524010731863991 / 60664845243008624655011520742187500000) * s,
fun s => (-48735630167749773212732355187779001 / 2426593809720344986200460829687500000000) * s ^
        4 + (1 / 1000) * s ^ 2),
((140738848267773667917759916097445649547891819769 /
      303324226215043123275057603710937500000000000), fun s => (-9 / 2500) * s,
fun s => (1 / 100000) * s ^ 4)],
  [
((138534133071 / 5000000000), fun s => (-2753000 / 138534133071) * s ^ 4 + (1 / 1000) * s ^ 2,
fun s => (2833000 / 138534133071) * s ^ 3 + (-52100000 / 46178044357) * s),
((3051701804819740395760424093 / 10720463887699335000000000), fun s => (1 / 100000) * s ^ 4,
fun s => (-146302515335682275955000 / 3051701804819740395760424093) * s ^ 3 +
        (736270807481073018000000 / 3051701804819740395760424093) * s),
((10510749261006603330505380360733 / 61034036096394807915208481860), fun _ => 0,
fun s => (-16577523842537487928714183090271 / 656921828812912708156586272545812500) * s ^ 3 + (1
        / 1000) * s),
((1041610029945742551579224107042776126437894632219 /
      1220061497344493998096738288822984807500000000), fun _ => 0,
fun s => (1 / 100000) * s ^ 3)],
  [
((1083179831 / 150000000), fun s => (-1270865 / 17330877296) * s ^ 3 + (1 / 1000) * s,
fun s => (144540 / 1083179831) * s ^ 2),
((4786509068283989814842153 / 5029312273316100000000), fun s => (1 / 100000) * s ^ 3,
fun s => (-134487164592481647870 / 4786509068283989814842153) * s ^ 2),
((432764574073207055352376713069 / 239325453414199490742107650), fun _ => 0,
fun s => (1 / 100000) * s ^ 2)],
  [
((42454194013 / 72000000), fun s => (1 / 100000) * s ^ 2,
fun s => (-2500776 / 212270970065) * s),
((3595476362470877 / 4245419401300), fun _ => 0,
fun s => (1 / 100000) * s)],
  [
((2795313 / 10000), fun s => (1 / 100000) * s,
fun _ => 0)]]

/-- Step 5 of the subroutine on 10 variables. -/
noncomputable def w10_5 : List Level := [
  [
((543676322051401 / 1406250000000), fun s => (-10901751648241 / 10873526441028020000) * s ^ 6 +
      (1 / 10000) * s ^ 4 + (-3127003131447567 / 1359190805128502500) * s ^ 2,
fun s => (190546875 / 49425120186491) * s ^ 5 + (-108632812500 / 543676322051401) * s ^ 3 +
        (1194345000000 / 543676322051401) * s),
((44180291918914154289730919 / 305817931153913062500000), fun s => (1 / 1000000) * s ^ 6 + (-81 /
      62500) * s ^ 2,
fun s => (-9144641174770011157731 / 706884670702626468635694704) * s ^ 5 +
        (21896403783992131809375 / 44180291918914154289730919) * s ^ 3 +
        (-47554601067345841361289 / 44180291918914154289730919) * s),
((2909095660843313785599034148931 / 1104507297972853857243272975), fun _ => 0,
fun s => (-735699739384492554592029098011 / 727273915210828446399758537232750000) * s ^ 5 + (1 /
        10000) * s ^ 3 + (-5138022322582345852740311799431 / 2244672577811198908641230053187500)
        * s),
((73797829054209437830401832534570408 / 72727391521082844639975853723275), fun _ => 0,
fun s => (1 / 1000000) * s ^ 5 + (-81 / 62500) * s)],
  [
((17202108638213124569 / 92862000000000000), fun s => (-14626462723841989431 /
      9633180837399349758640000) * s ^ 5 + (1 / 10000) * s ^ 3 + (-364897652497252551783 /
      602073802337459359915000) * s,
fun s => (56033859420000 / 17202108638213124569) * s ^ 4 + (-4223735208000000 /
        17202108638213124569) * s ^ 2),
((55513005107638043936274600097399588471 / 55661289532960434853402611200000000), fun s => (1 /
      1000000) * s ^ 5 + (-609021504283948945430061768084280735477 /
      10408688457682133238051487518262422838312500) * s,
fun s => (-246857589657773649393444143410230760031 /
        31226065373046399714154462554787268514937500) * s ^ 4 +
        (108176898702741746106859717117983337 / 832695076614570659044119001460993827065) * s ^ 2),
((22818230503225271419419700727379968917041713399 /
      11191421829699829657552959379635757035753600), fun s =>
      (-149965357033519742752977135808967819780684394169880324017 / (1437002577711659 *
      1000000000000000000000000000000000000000000000 +
      854159988233063394282751687004705090332031250)) * s,
fun s => (-41651529380658672523958893776739483600861050399757997567 / (17244030932539918 *
        1000000000000000000000000000000000000000000000 +
        249919858796760731393020244056461083984375000)) * s ^ 4 + (1 / 10000) * s ^ 2),
(((95305080973892268243565701248 * 1000000000000000000000000000000000000000000000 +
      40007746649555708673359436548814692040626933) / (56046032016013266098342027 *
      1000000000000000000000000000000000000000000000 +
      465467826351652606624988121333496093750000000)), fun s => (-9 / 31250) * s,
fun s => (1 / 1000000) * s ^ 4)],
  [
((123366344357 / 800000000), fun s => (-20394811168652412703 / 3007211935790930175000000) * s ^ 4
      + (1 / 10000) * s ^ 2,
fun s => (2218752 / 123366344357) * s ^ 3 + (-13632800 / 123366344357) * s),
((21178347493264377392903430850892722151 / 3665231256506102822579906250000000), fun s => (1 /
      1000000) * s ^ 4,
fun s => (-73418707798936636406182470507106773 / 16942677994611501914322744680714177720800) * s ^
        3 + (469658182329054474235254761765625 / 42356694986528754785806861701785444302) * s),
((12072735499170331654206602826870534600344750881 /
      31767521239896566089355146276339083226500000), fun _ => 0,
fun s => (-29221017732824474410171364542953863212911789 /
        9658188399336265323365282261496427680275800704800) * s ^ 3 + (1 / 10000) * s),
((13259170445682591497661057332526688012457768104958792537 /
      2173092389850659697757188508836696228062055158580000), fun _ => 0,
fun s => (1 / 1000000) * s ^ 3)],
  [
((201 / 10), fun s => (-10301 / 2010000000) * s ^ 3 + (1 / 10000) * s,
fun _ => 0),
((1071592619 / 201000), fun s => (1 / 1000000) * s ^ 3,
fun s => (-31996665285064523 / 11881818959472000000000) * s ^ 2),
((497001677318021173815286926782471 / 26480867333147732736000000000), fun _ => 0,
fun s => (1 / 1000000) * s ^ 2)],
  [
((81606973213 / 5760000), fun s => (1 / 1000000) * s ^ 2,
fun s => (-50313852 / 51004358258125) * s),
((115606646309488269 / 8160697321300), fun _ => 0,
fun s => (1 / 1000000) * s)]]

theorem nonneg_w10_0 : Nonneg w10_0 := by
  simp only [Nonneg, w10_0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w10_1 : Nonneg w10_1 := by
  simp only [Nonneg, w10_1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w10_2 : Nonneg w10_2 := by
  simp only [Nonneg, w10_2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w10_3 : Nonneg w10_3 := by
  simp only [Nonneg, w10_3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w10_4 : Nonneg w10_4 := by
  simp only [Nonneg, w10_4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w10_5 : Nonneg w10_5 := by
  simp only [Nonneg, w10_5, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem start10 : pre 10 (fun _ _ => 0) w10_0 =
    [fun s s' => s * s', fun _ _ => (0 : ℝ)] ++
      List.replicate 0 (fun _ _ => 0) := by
  simp only [w10_0, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_⟩ <;> · funext s s'; ring

theorem link10_0 : pre 10 (fun _ _ => 0) w10_1 ++ List.replicate 0 (fun _ _ => 0) =
    pre 10 (fun _ _ => 0) (w10_0.map swap) ++ List.replicate 1 (fun _ _ => 0) := by
  simp only [w10_0, w10_1, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link10_1 : pre 10 (fun _ _ => 0) w10_2 ++ List.replicate 0 (fun _ _ => 0) =
    pre 10 (fun _ _ => 0) (w10_1.map swap) ++ List.replicate 1 (fun _ _ => 0) := by
  simp only [w10_1, w10_2, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link10_2 : pre 10 (fun _ _ => 0) w10_3 ++ List.replicate 0 (fun _ _ => 0) =
    pre 10 (fun _ _ => 0) (w10_2.map swap) ++ List.replicate 1 (fun _ _ => 0) := by
  simp only [w10_2, w10_3, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link10_3 : pre 10 (fun _ _ => 0) w10_4 ++ List.replicate 0 (fun _ _ => 0) =
    pre 10 (fun _ _ => 0) (w10_3.map swap) ++ List.replicate 1 (fun _ _ => 0) := by
  simp only [w10_3, w10_4, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link10_4 : pre 10 (fun _ _ => 0) w10_5 ++ List.replicate 0 (fun _ _ => 0) =
    pre 10 (fun _ _ => 0) (w10_4.map swap) ++ List.replicate 0 (fun _ _ => 0) := by
  simp only [w10_4, w10_5, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem good10 : Good 6 10 (pre 10 (fun _ _ => 0) (w10_5.map swap)) := by
  simp only [w10_5, swap, pre, Good, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceSub, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact good_level (d := 6) (m := 10) _ fun k hk hk' => by
      interval_cases k <;> first | (exfalso; norm_num at hk'; done) | norm_num
  · exact good_level (d := 6) (m := 8) _ fun k hk hk' => by
      interval_cases k <;> first | (exfalso; norm_num at hk'; done) | norm_num
  · exact good_level (d := 6) (m := 6) _ fun k hk hk' => by
      interval_cases k <;> first | (exfalso; norm_num at hk'; done) | norm_num
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _

theorem R_10 [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 6) : R χ f 10 0 6 := by
  intro A h hA hh
  refine solv_start A h w10_0 _ 0 (by rw [hA, start10]) ?_
  refine solv_link' hχ A h w10_0 w10_1 nonneg_w10_0 0 1
    (by rw [hA, link10_0]) ?_
  refine solv_link' hχ A h w10_1 w10_2 nonneg_w10_1 0 1
    (by rw [hA, link10_1]) ?_
  refine solv_link' hχ A h w10_2 w10_3 nonneg_w10_2 0 1
    (by rw [hA, link10_2]) ?_
  refine solv_link' hχ A h w10_3 w10_4 nonneg_w10_3 0 1
    (by rw [hA, link10_3]) ?_
  refine solv_link' hχ A h w10_4 w10_5 nonneg_w10_4 0 0
    (by rw [hA, link10_4]) ?_
  refine solv_step hχ A h w10_5 nonneg_w10_5 ?_
  exact solv_end hχ hf A h hh _ (nonneg_swap nonneg_w10_5)
    (by rw [hA]; exact good10)

end ExactUnbalanceSix
