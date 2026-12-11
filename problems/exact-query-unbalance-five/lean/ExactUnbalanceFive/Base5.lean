import ExactUnbalanceFive.Ends

/-! # The base object on 5 variables: `R(5, 1/1000, 3)` for `d = 5`

Exact rational data computed by a deterministic program (see the note); the Gram
blocks are written in LDL form. -/

set_option autoImplicit false

namespace ExactUnbalanceFive

variable {X ι : Type}

/-- Step 0 of the subroutine on 5 variables. -/
noncomputable def w5_0 : List Level := [
  [
((499563 / 25000), fun s => (1 / 10) * s,
fun _ => 0),
((437 / 1000), fun _ => 0,
fun _ => (1 / 10))],
  [
((21 / 5000), fun _ => (1 / 10),
fun _ => 0)]]

/-- Step 1 of the subroutine on 5 variables. -/
noncomputable def w5_1 : List Level := [
  [
((437 / 100000), fun _ => 1,
fun _ => 0),
((32367811 / 15000000), fun s => (1 / 10) * s ^ 2,
fun s => (-15452261 / 64735622) * s),
((25484606648933 / 4855171650000), fun _ => 0,
fun s => (1 / 10) * s)],
  [
((162021 / 10000), fun s => (1 / 100) * s,
fun _ => (11 / 162021)),
((4362467 / 16202100), fun _ => 0,
fun _ => (1 / 100))],
  [
((1 / 20), fun _ => (1 / 100),
fun _ => 0)]]

/-- Step 2 of the subroutine on 5 variables. -/
noncomputable def w5_2 : List Level := [
  [
((3594417 / 200000), fun s => (-16551851 / 2695812750) * s ^ 3 + (1 / 10) * s,
fun s => (4660 / 3594417) * s ^ 2 + (-21200 / 3594417)),
((2050353494467 / 505464890625), fun s => (1 / 100) * s ^ 3,
fun s => (-26432871810 / 2050353494467) * s ^ 2 + (1429013577795 / 65611311822944)),
((190429163423851 / 2624452472917760), fun _ => 0,
fun s => (923121087407416 / 23803645427981375) * s ^ 2 + (1 / 10)),
((82479176791299702 / 23803645427981375), fun _ => 0,
fun s => (1 / 100) * s ^ 2)],
  [
((1 / 100), fun s => (3 / 50) * s ^ 2 + (1 / 10),
fun s => (3 / 100) * s),
((6968959 / 562500), fun s => (1 / 100) * s ^ 2,
fun s => (13275 / 13937918) * s),
((2719220262 / 174223975), fun _ => 0,
fun s => (1 / 100) * s)],
  [
((1287 / 100), fun s => (1 / 1000) * s,
fun _ => (1 / 128700)),
((6434 / 1287), fun _ => 0,
fun _ => (1 / 1000))]]

theorem nonneg_w5_0 : Nonneg w5_0 := by
  simp only [Nonneg, w5_0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w5_1 : Nonneg w5_1 := by
  simp only [Nonneg, w5_1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w5_2 : Nonneg w5_2 := by
  simp only [Nonneg, w5_2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem start5 : pre 5 (fun _ _ => 0) w5_0 =
    [fun s s' => s * s', fun _ _ => (1 / 1000 : ℝ)] ++
      List.replicate 1 (fun _ _ => 0) := by
  simp only [w5_0, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link5_0 : pre 5 (fun _ _ => 0) w5_1 ++ List.replicate 0 (fun _ _ => 0) =
    pre 5 (fun _ _ => 0) (w5_0.map swap) ++ List.replicate 1 (fun _ _ => 0) := by
  simp only [w5_0, w5_1, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link5_1 : pre 5 (fun _ _ => 0) w5_2 ++ List.replicate 0 (fun _ _ => 0) =
    pre 5 (fun _ _ => 0) (w5_1.map swap) ++ List.replicate 0 (fun _ _ => 0) := by
  simp only [w5_1, w5_2, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem good5 : Good 5 5 (pre 5 (fun _ _ => 0) (w5_2.map swap)) := by
  simp only [w5_2, swap, pre, Good, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceSub, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · exact good_level (d := 5) (m := 5) _ fun k hk hk' => by
      interval_cases k <;> first | (exfalso; norm_num at hk'; done) | norm_num
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _

theorem R_5 [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 5) : R χ f 5 (1 / 1000) 3 := by
  intro A h hA hh
  refine solv_start A h w5_0 _ 1 (by rw [hA, start5]) ?_
  refine solv_link' hχ A h w5_0 w5_1 nonneg_w5_0 0 1
    (by rw [hA, link5_0]) ?_
  refine solv_link' hχ A h w5_1 w5_2 nonneg_w5_1 0 0
    (by rw [hA, link5_1]) ?_
  refine solv_step hχ A h w5_2 nonneg_w5_2 ?_
  exact solv_end hχ hf A h hh _ (nonneg_swap nonneg_w5_2)
    (by rw [hA]; exact good5)

end ExactUnbalanceFive
