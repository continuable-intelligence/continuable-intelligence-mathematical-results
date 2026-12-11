import ExactUnbalanceSix.Ends

/-! # The base object on 8 variables: `R(8, 0, 5)` for `d = 6`

Exact rational data computed by a deterministic program (see the note); the Gram blocks are
written in LDL form. -/

set_option autoImplicit false

namespace ExactUnbalanceSix

variable {X ι : Type}

/-- Step 0 of the subroutine on 8 variables. -/
noncomputable def w8_0 : List Level := [
  [
((25 / 2), fun s => (1 / 10) * s,
fun _ => 0)]]

/-- Step 1 of the subroutine on 8 variables. -/
noncomputable def w8_1 : List Level := [
  [
((60567911 / 2000000), fun s => (1 / 100) * s ^ 2,
fun s => (-1327400 / 60567911) * s),
((432097250818579 / 1892747218750), fun _ => 0,
fun s => (1 / 100) * s)],
  [
((9127637 / 500000), fun s => (1 / 100) * s,
fun _ => 0)]]

/-- Step 2 of the subroutine on 8 variables. -/
noncomputable def w8_2 : List Level := [
  [
((11679589 / 3125000), fun s => (-1009125 / 373746848) * s ^ 3 + (1 / 10) * s,
fun s => (44875 / 11679589) * s ^ 2),
((1070862469120179 / 14949873920000), fun s => (1 / 1000) * s ^ 3,
fun s => (-1389230354432 / 356954156373393) * s ^ 2),
((1906525471947135037 / 2974617969778275), fun _ => 0,
fun s => (1 / 1000) * s ^ 2)],
  [
((14549677 / 115200), fun s => (1 / 1000) * s ^ 2,
fun s => (-2848896 / 1818709625) * s),
((101271532388 / 363741925), fun _ => 0,
fun s => (1 / 1000) * s)],
  [
((6186037 / 120000), fun s => (1 / 1000) * s,
fun _ => 0)]]

/-- Step 3 of the subroutine on 8 variables. -/
noncomputable def w8_3 : List Level := [
  [
((4068629 / 125000), fun s => (-908861 / 4166276096) * s ^ 4 + (1 / 100) * s ^ 2,
fun s => (10853 / 32549032) * s ^ 3 + (-47975 / 4068629) * s),
((621433474507727136113 / 3868887308267520000), fun s => (1 / 10000) * s ^ 4,
fun s => (-8724679068391807752 / 15535836862693178402825) * s ^ 3 + (1904852371087334592 /
        621433474507727136113) * s),
((6649108796726782076820421 / 31071673725386356805650), fun _ => 0,
fun s => (-16550970956500494029848441 / 66491087967267820768204210000) * s ^ 3 + (1 / 100) * s),
((114763880895379100458655552296817559413 / 98791926573062789954831669584320000), fun _ => 0,
fun s => (1 / 10000) * s ^ 3)],
  [
((124284 / 15625), fun s => (-460045 / 763600896) * s ^ 3 + (1 / 100) * s,
fun s => (8069 / 7954176) * s ^ 2),
((136554184738320180571 / 177273766010880000), fun s => (1 / 10000) * s ^ 3,
fun s => (-1059582442415484834 / 3413854618458004514275) * s ^ 2),
((92967388509170377683418589 / 40966255421496054171300), fun _ => 0,
fun s => (1 / 10000) * s ^ 2)],
  [
((96110549 / 138240), fun s => (1 / 10000) * s ^ 2,
fun s => (-36250848 / 300345465625) * s),
((55056532015843 / 48055274500), fun _ => 0,
fun s => (1 / 10000) * s)],
  [
((143833 / 384), fun s => (1 / 10000) * s,
fun _ => 0)]]

/-- Step 4 of the subroutine on 8 variables. -/
noncomputable def w8_4 : List Level := [
  [
((311815995726353 / 1485792000000), fun s => (-292326696506367 / 17461695760675768000) * s ^ 5 +
      (1 / 1000) * s ^ 3 + (-7218362101784751 / 1091355985042235500) * s,
fun s => (13372128000 / 311815995726353) * s ^ 4 + (-781110570240 / 311815995726353) * s ^ 2),
((8745710932508220543500292551 / 16143212006535270650470400), fun s => (1 / 100000) * s ^ 5 +
      (-856895857575640651446834613679 / 491946239953587405571891455993750) * s,
fun s => (-43197524857226829199079047687 / 491946239953587405571891455993750) * s ^ 4 +
        (432634984166154667785617942366 / 245973119976793702785945727996875) * s ^ 2),
((5068630603455441905216004713581478069999 / 2479409049366080524082332938208500000), fun s =>
      (-13097804928371369520826811461416903790954753 /
      13074532641613312394504684158683422681562420500) * s,
fun s => (-10166495133837236626134517978672275295727179 /
        418385044531625996624149893077869525809997456000) * s ^ 4 + (1 / 1000) * s ^ 2),
((190934167656980231727707832629947165568574578302802746729 /
      108785801614828389235833060638791935736150354525401600), fun s => (-9 / 3125) * s,
fun s => (1 / 100000) * s ^ 4)],
  [
((15109 / 100), fun s => (-799945091686541 / 14142763736640000000) * s ^ 4 + (1 / 1000) * s ^ 2,
fun s => (41433 / 302180000) * s ^ 3 + (-16133 / 15109000) * s),
((633077907857158113696747295319 / 132383192872075858944000000), fun s => (1 / 100000) * s ^ 4,
fun s => (-713788747180367680838950164 / 15826947696428952842418682382975) * s ^ 3 +
        (387619628469132233443910256 / 3165389539285790568483736476595) * s),
((14648337008487536866203275112225303 / 31653895392857905684837364765950), fun _ => 0,
fun s => (-83701243313288564695787042818394233 / 2604148801508895442880582242173387200000) * s ^
        3 + (1 / 1000) * s),
((1455830089753112102989787670610599416166553 / 187498713708640471887401921436483878400), fun _
      => 0,
fun s => (1 / 100000) * s ^ 3)],
  [
((632 / 25), fun s => (-14527 / 252800000) * s ^ 3 + (1 / 1000) * s,
fun _ => 0),
((1687835551 / 252800), fun s => (1 / 100000) * s ^ 3,
fun s => (-91532281959056731 / 3385492954638379200000) * s ^ 2),
((50855727219251810945612105853737 / 2173019766361084817997004800), fun _ => 0,
fun s => (1 / 100000) * s ^ 2)],
  [
((919473 / 50), fun s => (1 / 100000) * s ^ 2,
fun s => (-5177046067 / 508431790080000) * s),
((25851268177215012311 / 1405712213213184), fun _ => 0,
fun s => (1 / 100000) * s)]]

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

theorem good8 : Good 6 8 (pre 8 (fun _ _ => 0) (w8_4.map swap)) := by
  simp only [w8_4, swap, pre, Good, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceSub, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact good_level (d := 6) (m := 8) _ fun k hk hk' => by
      interval_cases k <;> first | (exfalso; norm_num at hk'; done) | norm_num
  · exact good_level (d := 6) (m := 6) _ fun k hk hk' => by
      interval_cases k <;> first | (exfalso; norm_num at hk'; done) | norm_num
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _

theorem R_8 [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 6) : R χ f 8 0 5 := by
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
  refine solv_step hχ A h w8_4 nonneg_w8_4 ?_
  exact solv_end hχ hf A h hh _ (nonneg_swap nonneg_w8_4)
    (by rw [hA]; exact good8)

end ExactUnbalanceSix
