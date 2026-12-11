import ExactUnbalanceSix.Ends

/-! # The base object on 6 variables: `R(6, 0, 4)` for `d = 6`

Exact rational data computed by a deterministic program (see the note); the Gram blocks are
written in LDL form. -/

set_option autoImplicit false

namespace ExactUnbalanceSix

variable {X ι : Type}

/-- Step 0 of the subroutine on 6 variables. -/
noncomputable def w6_0 : List Level := [
  [
((50 / 3), fun s => (1 / 10) * s,
fun _ => 0)]]

/-- Step 1 of the subroutine on 6 variables. -/
noncomputable def w6_1 : List Level := [
  [
((8293441 / 135000), fun s => (1 / 100) * s ^ 2,
fun s => (-244269 / 16586882) * s),
((2112186562674 / 5183400625), fun _ => 0,
fun s => (1 / 100) * s)],
  [
((4222291 / 90000), fun s => (1 / 100) * s,
fun _ => 0)]]

/-- Step 2 of the subroutine on 6 variables. -/
noncomputable def w6_2 : List Level := [
  [
((675903 / 125000), fun s => (-57835 / 16221672) * s ^ 3 + (1 / 10) * s,
fun s => (1050 / 225301) * s ^ 2),
((846535980379 / 273740715000), fun s => (1 / 100) * s ^ 3,
fun s => (-55358838693 / 1693071960758) * s ^ 2),
((983825930770671 / 42326799018950), fun _ => 0,
fun s => (1 / 100) * s ^ 2)],
  [
((36329687 / 64800), fun s => (1 / 1000) * s ^ 2,
fun s => (-1219014 / 908242175) * s),
((3613125646263 / 3632968700), fun _ => 0,
fun s => (1 / 1000) * s)],
  [
((48365 / 144), fun s => (1 / 1000) * s,
fun _ => 0)]]

/-- Step 3 of the subroutine on 6 variables. -/
noncomputable def w6_3 : List Level := [
  [
((483117 / 5000), fun s => (-3604391 / 9391794480) * s ^ 4 + (1 / 100) * s ^ 2,
fun s => (594 / 805195) * s ^ 3 + (-4489 / 483117) * s),
((261485401044673 / 11411030293200), fun s => (1 / 1000) * s ^ 4,
fun s => (-1245776479237233 / 261485401044673000) * s ^ 3 + (190708004352339 / 13074270052233650)
        * s),
((9914035885143276399 / 26148540104467300), fun _ => 0,
fun s => (-4013688951686621113 / 11896843062171931678800) * s ^ 3 + (1 / 100) * s),
((281893672016285911659073 / 4461316148314474379550), fun _ => 0,
fun s => (1 / 1000) * s ^ 3)],
  [
((2127 / 100), fun s => (-101 / 177250) * s ^ 3 + (1 / 100) * s,
fun _ => 0),
((191479 / 3545), fun s => (1 / 1000) * s ^ 3,
fun s => (-509203120069 / 178672884480000) * s ^ 2),
((148373587932229976891 / 833616209829888000), fun _ => 0,
fun s => (1 / 1000) * s ^ 2)],
  [
((1609379 / 100), fun s => (1 / 10000) * s ^ 2,
fun s => (-2176550809 / 20857551840000) * s),
((4341606028515845519 / 270313871846400), fun _ => 0,
fun s => (1 / 10000) * s)]]

theorem nonneg_w6_0 : Nonneg w6_0 := by
  simp only [Nonneg, w6_0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w6_1 : Nonneg w6_1 := by
  simp only [Nonneg, w6_1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w6_2 : Nonneg w6_2 := by
  simp only [Nonneg, w6_2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem nonneg_w6_3 : Nonneg w6_3 := by
  simp only [Nonneg, w6_3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem start6 : pre 6 (fun _ _ => 0) w6_0 =
    [fun s s' => s * s', fun _ _ => (0 : ℝ)] ++
      List.replicate 0 (fun _ _ => 0) := by
  simp only [w6_0, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_⟩ <;> · funext s s'; ring

theorem link6_0 : pre 6 (fun _ _ => 0) w6_1 ++ List.replicate 0 (fun _ _ => 0) =
    pre 6 (fun _ _ => 0) (w6_0.map swap) ++ List.replicate 1 (fun _ _ => 0) := by
  simp only [w6_0, w6_1, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link6_1 : pre 6 (fun _ _ => 0) w6_2 ++ List.replicate 0 (fun _ _ => 0) =
    pre 6 (fun _ _ => 0) (w6_1.map swap) ++ List.replicate 1 (fun _ _ => 0) := by
  simp only [w6_1, w6_2, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem link6_2 : pre 6 (fun _ _ => 0) w6_3 ++ List.replicate 0 (fun _ _ => 0) =
    pre 6 (fun _ _ => 0) (w6_2.map swap) ++ List.replicate 0 (fun _ _ => 0) := by
  simp only [w6_2, w6_3, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.replicate, Nat.reduceSub,
    Nat.cast_ofNat, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · funext s s'; ring

theorem good6 : Good 6 6 (pre 6 (fun _ _ => 0) (w6_3.map swap)) := by
  simp only [w6_3, swap, pre, Good, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceSub, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · exact good_level (d := 6) (m := 6) _ fun k hk hk' => by
      interval_cases k <;> first | (exfalso; norm_num at hk'; done) | norm_num
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _
  · exact good_lt (by norm_num) _

theorem R_6 [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 6) : R χ f 6 0 4 := by
  intro A h hA hh
  refine solv_start A h w6_0 _ 0 (by rw [hA, start6]) ?_
  refine solv_link' hχ A h w6_0 w6_1 nonneg_w6_0 0 1
    (by rw [hA, link6_0]) ?_
  refine solv_link' hχ A h w6_1 w6_2 nonneg_w6_1 0 1
    (by rw [hA, link6_1]) ?_
  refine solv_link' hχ A h w6_2 w6_3 nonneg_w6_2 0 0
    (by rw [hA, link6_2]) ?_
  refine solv_step hχ A h w6_3 nonneg_w6_3 ?_
  exact solv_end hχ hf A h hh _ (nonneg_swap nonneg_w6_3)
    (by rw [hA]; exact good6)

end ExactUnbalanceSix
