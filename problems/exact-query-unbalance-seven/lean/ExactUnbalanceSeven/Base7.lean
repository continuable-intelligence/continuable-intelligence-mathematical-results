import ExactUnbalanceSeven.Ends

/-! # The base object on 7 variables: `R(7, 1/400, 5)` for `d = 7`

Exact rational data computed by a deterministic program (see the note); the Gram blocks are
written in LDL form. -/

set_option autoImplicit false

namespace ExactUnbalanceSeven

variable {X ι : Type}

/-- Step 0 of the subroutine on 7 variables. -/
noncomputable def w7_0 : List Level := [
  [
((998153 / 70000), fun s => (1 / 10) * s,
fun _ => 0),
((12929 / 10000), fun _ => 0,
fun _ => (1 / 10))],
  [
((653 / 50000), fun _ => (1 / 10),
fun _ => 0)]]

/-- Step 1 of the subroutine on 7 variables. -/
noncomputable def w7_1 : List Level := [
  [
((12929 / 1000000), fun _ => 1,
fun _ => 0),
((53926217 / 3600000), fun s => (1 / 100) * s ^ 2,
fun s => (-286881779 / 10785243400) * s),
((6217305932065264433 / 5435762673600000), fun _ => 0,
fun s => (1 / 100) * s)],
  [
((499287 / 100000), fun s => (1 / 100) * s,
fun _ => (40 / 166429)),
((4648012 / 4160725), fun _ => 0,
fun _ => (1 / 100))],
  [
((31 / 2500), fun _ => (1 / 100),
fun _ => 0)]]

/-- Step 2 of the subroutine on 7 variables. -/
noncomputable def w7_2 : List Level := [
  [
((175214243 / 14000000), fun s => (-275001779 / 630771274800) * s ^ 3 + (1 / 10) * s,
fun s => (-24780 / 175214243) * s ^ 2 + (-82320 / 175214243)),
((1831549498414099943 / 31790872249920000), fun s => (1 / 1000) * s ^ 3,
fun s => (-523682611292187648 / 228943687301762492875) * s ^ 2 + (-81497327210208 /
        1831549498414099943)),
((91558231647666213886743 / 73261979936563997720000), fun _ => 0,
fun s => (67422470861419390424 / 108997894818650254627075) * s ^ 2 + (1 / 10)),
((246213854316668115680958087 / 2724947370466256365676875), fun _ => 0,
fun s => (1 / 1000) * s ^ 2)],
  [
((497 / 40000), fun _ => (1 / 10),
fun _ => 0),
((10012327 / 900000), fun s => (1 / 1000) * s ^ 2,
fun s => (49941 / 10012327) * s),
((89649664811 / 500616350), fun _ => 0,
fun s => (1 / 1000) * s)],
  [
((44627 / 15000), fun s => (1 / 1000) * s,
fun _ => 0),
((13 / 25), fun _ => 0,
fun _ => (1 / 1000))],
  [
((6 / 25), fun _ => (1 / 1000),
fun _ => 0)]]

/-- Step 3 of the subroutine on 7 variables. -/
noncomputable def w7_3 : List Level := [
  [
((50001 / 4000000), fun _ => 1,
fun _ => 0),
((32021503 / 1372000), fun s => (-37340009 / 400268787500) * s ^ 4 + (1 / 100) * s ^ 2,
fun s => (-185563 / 800537575) * s ^ 3 + (88494 / 160107515) * s),
((280621979702407 / 80053757500000), fun s => (1 / 1000) * s ^ 4,
fun s => (-1906163900929523 / 505119563464332600) * s ^ 3 + (2553987578470 / 280621979702407) *
        s),
((356986400400546709 / 1403109898512035), fun _ => 0,
fun s => (-146375213004902319341 / 3427069443845248406400000) * s ^ 3 + (1 / 100) * s),
((247008016124466427511724802571 / 51817289990940155904768000000), fun _ => 0,
fun s => (1 / 1000) * s ^ 3)],
  [
((161384553 / 4900000), fun s => (1372 / 268974255) * s ^ 3 + (1 / 100) * s,
fun s => (10339 / 1613845530) * s ^ 2 + (2450 / 53794851)),
((27002462436 / 448290425), fun s => (1 / 10000) * s ^ 3,
fun s => (-81035563351 / 1620147746160000) * s ^ 2 + (5748539 / 180016416240)),
((7663872904 / 18751710025), fun _ => 0,
fun s => (-4592915377 / 5517988490880000) * s ^ 2 + (1 / 100)),
((48223602572603749 / 331079309452800), fun _ => 0,
fun s => (1 / 10000) * s ^ 2)],
  [
((607 / 10000), fun s => (7 / 455250) * s ^ 2 + (1 / 100),
fun s => (-1 / 60700) * s),
((620726953 / 27315000), fun s => (1 / 10000) * s ^ 2,
fun s => (8396841 / 31036347650) * s),
((7990674024671 / 62072695300), fun _ => 0,
fun s => (1 / 10000) * s)],
  [
((269 / 100), fun s => (1 / 10000) * s,
fun _ => (-211 / 6052500)),
((12895316 / 544725), fun _ => 0,
fun _ => (1 / 10000))]]

/-- Step 4 of the subroutine on 7 variables. -/
noncomputable def w7_4 : List Level := [
  [
((5169441 / 1960000), fun s => (2044845 / 33098207576) * s ^ 5 + (-182629009 / 186099876000) * s
      ^ 3 + (1 / 10) * s,
fun s => (-39592 / 129236025) * s ^ 4 + (26558 / 25847205) * s ^ 2 + (-33320 / 5169441)),
((10453891805391425372129 / 112600102173552000000), fun s => (-4207004985224396251143 /
      128060174616044960808580250) * s ^ 5 + (1 / 1000) * s ^ 3,
fun s => (554338145924021088 / 10453891805391425372129) * s ^ 4 + (-3515436333854043480 /
        10453891805391425372129) * s ^ 2 + (3976704511415748000 / 10453891805391425372129)),
((458484762943039588420412659614643201 / 44294485361205036366855854026815000), fun s => (1 /
      10000) * s ^ 5,
fun s => (-1063752423997961606780675905062581389 / 2292423814715197942102063298073216005000) * s
        ^ 4 + (93458672394632966876015103216747801 / 73357562070886334147266025538342912160) * s
        ^ 2 + (-7270037567484025546132570596817815 / 3667878103544316707363301276917145608)),
((738905153135982189179472096306217933589 / 1467151241417726682945320510766858243200), fun _ =>
      0,
fun s => (-12315956974318838865277472331953056959 / 131947348774282533782048588626110345283750) *
        s ^ 4 + (973795289286427780792797992347563717871 /
        5172336071951875324256304674143525535123000) * s ^ 2 + (1 / 10)),
((200797134493053729763490582378847300647247367 / 1810317625183156363489706635950233937293050),
      fun _ => 0,
fun s => (-91753611971870667957037890712092659687806267 /
        4015942689861074595269811647576946012944947340000) * s ^ 4 + (1 / 1000) * s ^ 2),
((36579161263236046017305076636915973592488583896807 /
      3011957017395805946452358735682709509708710505000), fun _ => 0,
fun s => (1 / 10000) * s ^ 4)],
  [
((34941 / 1400000), fun s => (-7 / 58235) * s ^ 4 + (939 / 582350) * s ^ 2 + (1 / 10),
fun s => (14 / 34941) * s),
((129561478312759 / 699111175000), fun s => (-206351544 / 129561478312759) * s ^ 4 + (1 / 1000) *
      s ^ 2,
fun s => (1985475737 / 5182459132510360) * s ^ 3 + (50095162691 / 518245913251036) * s),
((97779126255361117 / 12956147831275900), fun s => (1 / 10000) * s ^ 4,
fun s => (-100855136807519261 / 488895631276805585000) * s ^ 3 + (-5126316429280173 /
        24444781563840279250) * s),
((1542551047319206381043 / 14666868938304167550), fun _ => 0,
fun s => (100217487314413350267 / 30851020946384127620860000) * s ^ 3 + (1 / 1000) * s),
((7617791337504216902819171 / 154255104731920638104300), fun _ => 0,
fun s => (1 / 10000) * s ^ 3)],
  [
((63054823 / 294000), fun s => (3187891 / 2837467035000) * s ^ 3 + (1 / 1000) * s,
fun s => (17052 / 39409264375) * s ^ 2 + (26313 / 3152741150)),
((36441394582249 / 383058049725), fun s => (1 / 100000) * s ^ 3,
fun s => (-445345950447 / 3644139458224900000) * s ^ 2 + (166850437599 / 145765578328996000)),
((48903417006915463 / 14576557832899600), fun _ => 0,
fun s => (-131629077747167 / 1222585425172886575000) * s ^ 2 + (1 / 1000)),
((140186372073685781903 / 1222585425172886575), fun _ => 0,
fun s => (1 / 100000) * s ^ 2)],
  [
((57 / 50), fun s => (-11 / 3800000) * s ^ 2 + (1 / 1000),
fun s => (-31 / 11400000) * s),
((1207581 / 3800), fun s => (1 / 100000) * s ^ 2,
fun s => (254043 / 40252700000) * s),
((4297117481 / 30189525), fun _ => 0,
fun s => (1 / 100000) * s)]]

theorem nonneg_w7_0 : Nonneg w7_0 := by
  simp only [Nonneg, w7_0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w7_1 : Nonneg w7_1 := by
  simp only [Nonneg, w7_1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w7_2 : Nonneg w7_2 := by
  simp only [Nonneg, w7_2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w7_3 : Nonneg w7_3 := by
  simp only [Nonneg, w7_3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w7_4 : Nonneg w7_4 := by
  simp only [Nonneg, w7_4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem start7 : pre 7 (fun _ _ => 0) w7_0 =
    [fun s s' => s * s', fun _ _ => ((1 / 400) : ℝ)] ++
      List.replicate 1 (fun _ _ => 0) := by
  simp only [w7_0, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link7_0 : pre 7 (fun _ _ => 0) w7_1 ++ List.replicate 0 (fun _ _ => 0) =
    pre 7 (fun _ _ => 0) (w7_0.map swap) ++ List.replicate 1 (fun _ _ => 0) := by
  simp only [w7_0, w7_1, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link7_1 : pre 7 (fun _ _ => 0) w7_2 ++ List.replicate 0 (fun _ _ => 0) =
    pre 7 (fun _ _ => 0) (w7_1.map swap) ++ List.replicate 1 (fun _ _ => 0) := by
  simp only [w7_1, w7_2, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link7_2 : pre 7 (fun _ _ => 0) w7_3 ++ List.replicate 0 (fun _ _ => 0) =
    pre 7 (fun _ _ => 0) (w7_2.map swap) ++ List.replicate 0 (fun _ _ => 0) := by
  simp only [w7_2, w7_3, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link7_3 : pre 7 (fun _ _ => 0) w7_4 ++ List.replicate 0 (fun _ _ => 0) =
    pre 7 (fun _ _ => 0) (w7_3.map swap) ++ List.replicate 0 (fun _ _ => 0) := by
  simp only [w7_3, w7_4, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem good7 : Good 7 7 (pre 7 (fun _ _ => 0) (w7_4.map swap)) := by
  simp only [w7_4, swap, pre, Good, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceSub, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact good_level (d := 7) (m := 7) _ fun k hk hk' => by
      interval_cases k <;> first | (exfalso; norm_num at hk'; done) | norm_num
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _

theorem R_7 [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 7) : R χ f 7 (1 / 400) 5 := by
  intro A h hA hh
  refine solv_start A h w7_0 _ 1 (by rw [hA, start7]) ?_
  refine solv_link' hχ A h w7_0 w7_1 nonneg_w7_0 0 1
    (by rw [hA, link7_0]) ?_
  refine solv_link' hχ A h w7_1 w7_2 nonneg_w7_1 0 1
    (by rw [hA, link7_1]) ?_
  refine solv_link' hχ A h w7_2 w7_3 nonneg_w7_2 0 0
    (by rw [hA, link7_2]) ?_
  refine solv_link' hχ A h w7_3 w7_4 nonneg_w7_3 0 0
    (by rw [hA, link7_3]) ?_
  refine solv_step hχ A h w7_4 nonneg_w7_4 ?_
  exact solv_end hχ hf A h hh _ (nonneg_swap nonneg_w7_4)
    (by rw [hA]; exact good7)

end ExactUnbalanceSeven
