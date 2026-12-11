import ExactUnbalanceFive.Ends

/-! # The base object on 7 variables: `R(7, 1/1000, 4)` for `d = 5`

Exact rational data computed by a deterministic program (see the note); the Gram
blocks are written in LDL form. -/

set_option autoImplicit false

namespace ExactUnbalanceFive

variable {X ι : Type}

/-- Step 0 of the subroutine on 7 variables. -/
noncomputable def w7_0 : List Level := [
  [
((3997027 / 280000), fun s => (1 / 10) * s,
fun _ => 0),
((20811 / 40000), fun _ => 0,
fun _ => (1 / 10))],
  [
((1027 / 200000), fun _ => (1 / 10),
fun _ => 0)]]

/-- Step 1 of the subroutine on 7 variables. -/
noncomputable def w7_1 : List Level := [
  [
((20811 / 4000000), fun _ => 1,
fun _ => 0),
((1640992393 / 27750000), fun s => (1 / 100) * s ^ 2,
fun s => (-185421196337 / 8040862725700) * s),
((13617321919633522032431 / 109335630912705750000), fun _ => 0,
fun s => (1 / 100) * s)],
  [
((34980699 / 1225000), fun s => (1 / 100) * s,
fun _ => (-6125 / 23320466)),
((21023591 / 116602330), fun _ => 0,
fun _ => (1 / 100))],
  [
((209 / 10000), fun _ => (1 / 100),
fun _ => 0)]]

/-- Step 2 of the subroutine on 7 variables. -/
noncomputable def w7_2 : List Level := [
  [
((3103 / 700), fun s => (-194469361337 / 42193042500000) * s ^ 3 + (1 / 10) * s,
fun s => (1883 / 1551500) * s ^ 2 + (-91 / 31030)),
((22062420226115752572431 / 401603926775625000000), fun s => (1 / 1000) * s ^ 3,
fun s => (-38495090733302212905 / 22062420226115752572431) * s ^ 2 + (25334179012305171750 /
        22062420226115752572431)),
((202284881820016050271634341 / 882496809044630102897240000), fun _ => 0,
fun s => (6920788649584963495895722 / 1011424409100080251358171705) * s ^ 2 + (1 / 10)),
((2265199431519068372892118699909 / 20228488182001605027163434100), fun _ => 0,
fun s => (1 / 1000) * s ^ 2)],
  [
((1 / 100), fun s => (-99 / 3500) * s ^ 2 + (1 / 10),
fun s => (31 / 500) * s),
((3938588947 / 6475000), fun s => (1 / 1000) * s ^ 2,
fun s => (-28324596101 / 16542073577400) * s),
((5166247392926177959 / 22493084546869650), fun _ => 0,
fun s => (1 / 1000) * s)],
  [
((272049 / 5000), fun s => (1 / 1000) * s,
fun _ => (-119 / 5440980)),
((52885603 / 27204900), fun _ => 0,
fun _ => (1 / 1000))],
  [
((1 / 25), fun _ => (1 / 1000),
fun _ => 0)]]

/-- Step 3 of the subroutine on 7 variables. -/
noncomputable def w7_3 : List Level := [
  [
((65180907 / 3430000), fun s => (-219371606387 / 434104840620000) * s ^ 4 + (1 / 100) * s ^ 2 +
      (-1167737509 / 694567744992),
fun s => (372841 / 325904535) * s ^ 3 + (-1235486 / 65180907) * s),
((19252839801607130720231 / 9916604158155156000000), fun s => (1 / 1000) * s ^ 4 +
      (1894388731486766232485 / 154022718412857045761848),
fun s => (-415372676748310463679 / 96264199008035653601155) * s ^ 3 + (324031459821509107080 /
        19252839801607130720231) * s),
((314275027595085020685682931 / 1925283980160713072023100), fun _ =>
      (1467229336731342478237723531667 / 16409682000860807304090522832406400),
fun s => (-230028993879397570752914864360023 / 574338870030128255643168299134224000) * s ^ 3 + (1
        / 100) * s),
((7039761413619892308853107134797441564729 / 104960658233553950770091263934099089689600), fun _
      => (-7 / 40),
fun s => (1 / 1000) * s ^ 3)],
  [
((5538759 / 196000), fun s => (-610715083 / 623110387500) * s ^ 3 + (1 / 100) * s,
fun s => (369509 / 692344875) * s ^ 2 + (-13132 / 9231265)),
((3870708195281473793 / 5083646096418750), fun s => (1 / 10000) * s ^ 3,
fun s => (-164511274473178731 / 1548283278112589517200) * s ^ 2 + (295244228070630531 /
        1238626622490071613760)),
((34934605779280858345373 / 247725324498014322752000), fun _ => 0,
fun s => (45594917894956142432901 / 30567780056870751052201375) * s ^ 2 + (1 / 100)),
((27468334862138942453135890031 / 85589784159238102946163850), fun _ => 0,
fun s => (1 / 10000) * s ^ 2)],
  [
((1 / 100), fun s => (13 / 5000) * s ^ 2 + (1 / 100),
fun s => (1 / 1000) * s),
((49450934893 / 13597500), fun s => (1 / 10000) * s ^ 2,
fun s => (40395453 / 1236273372325) * s),
((4356352021065839 / 4945093489300), fun _ => 0,
fun s => (1 / 10000) * s)],
  [
((136091 / 100), fun s => (1 / 10000) * s,
fun _ => (1467 / 1360910000)),
((52284311 / 13609100), fun _ => 0,
fun _ => (1 / 10000))]]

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

theorem start7 : pre 7 (fun _ _ => 0) w7_0 =
    [fun s s' => s * s', fun _ _ => (1 / 1000 : ℝ)] ++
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

theorem good7 : Good 5 7 (pre 7 (fun _ _ => 0) (w7_3.map swap)) := by
  simp only [w7_3, swap, pre, Good, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceSub, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact good_level (d := 5) (m := 7) _ fun k hk hk' => by
      interval_cases k <;> first | (exfalso; norm_num at hk'; done) | norm_num
  · exact good_level (d := 5) (m := 5) _ fun k hk hk' => by
      interval_cases k <;> first | (exfalso; norm_num at hk'; done) | norm_num
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _

theorem R_7 [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 5) : R χ f 7 (1 / 1000) 4 := by
  intro A h hA hh
  refine solv_start A h w7_0 _ 1 (by rw [hA, start7]) ?_
  refine solv_link' hχ A h w7_0 w7_1 nonneg_w7_0 0 1
    (by rw [hA, link7_0]) ?_
  refine solv_link' hχ A h w7_1 w7_2 nonneg_w7_1 0 1
    (by rw [hA, link7_1]) ?_
  refine solv_link' hχ A h w7_2 w7_3 nonneg_w7_2 0 0
    (by rw [hA, link7_2]) ?_
  refine solv_step hχ A h w7_3 nonneg_w7_3 ?_
  exact solv_end hχ hf A h hh _ (nonneg_swap nonneg_w7_3)
    (by rw [hA]; exact good7)

end ExactUnbalanceFive
