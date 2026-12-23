import HadwigerAndPlane.CapGraph

set_option autoImplicit false

/-!
# The direction law of caps: touching subfamilies of one direction

For a cap-graph `capGraph S` over a ZMod 2-module and an outer direction `d` (`d ≠ 0`, `d ∉ S`), the
pairs `{x, x + d}` are edges. Two of them, `{x, x + d}` and `{y, y + d}`, are disjoint iff
`x + y ∉ {0, d}`, and they touch iff `x + y ∉ S ∩ (S + d)` (the four cross sums are `x + y` and
`x + y + d`, twice each). Hence:

* `card_le_cm_of_sumAvoid`: every `X` whose sums of distinct elements avoid `d` and
  `S ∩ (S + d)` has `|X| ≤ cm(capGraph S)`.

In quotient form: `cm(capGraph S) ≥ α(Cay(V/⟨d⟩, T_d/⟨d⟩))` with `T_d = S ∩ (S + d)`, a union of
`⟨d⟩`-cosets whose image is again a cap.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Direction law: for `d ≠ 0` with `d ∉ S`, a set `X` whose sums of distinct elements avoid
`d` and `S ∩ (S + d)` indexes a touching matching `{x, x + d}` of `capGraph S`. -/
theorem card_le_cm_of_sumAvoid [Finite V] {S X : Finset V} {d : V} (hd0 : d ≠ 0) (hdS : d ∉ S)
    (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y ≠ d ∧ ¬ (x + y ∈ S ∧ x + y + d ∈ S)) :
    X.card ≤ connectedMatchingNumber (capGraph S) := by
  classical
  refine card_le_connectedMatchingNumber_of_family X (fun x => ({x, x + d} : Finset V))
    (fun x _ => card_pair (ne_add_of_ne_zero hd0 x)) (fun x _ => ?_) (fun x hx y hy hxy => ?_)
    (fun x hx y hy hxy => ?_)
  · rw [coe_pair]
    exact SimpleGraph.isClique_pair.2 fun h => ⟨h, by rw [add_add_self_left]; exact hdS⟩
  · refine disjoint_left.2 fun z hzx hzy => ?_
    have hxy' : ({x, x + d} : Finset V) = {y, y + d} :=
      (pair_eq_of_mem hzx).symm.trans (pair_eq_of_mem hzy)
    have hy' : y ∈ ({x, x + d} : Finset V) := hxy' ▸ mem_insert_self y {y + d}
    rcases mem_insert.1 hy' with h | h
    · exact hxy h.symm
    · rw [mem_singleton] at h
      exact (hX x hx y hy hxy).1 (by rw [h, add_add_self_left])
  · rcases not_and_or.1 (hX x hx y hy hxy).2 with h | h
    · exact ⟨x, mem_insert_self _ _, y, mem_insert_self _ _, hxy, h⟩
    · refine ⟨x, mem_insert_self _ _, y + d, mem_insert_of_mem (mem_singleton_self _), ?_, ?_⟩
      · intro hx'
        exact (hX x hx y hy hxy).1 (by rw [hx', add_right_comm, add_self_zmod_two, zero_add])
      · rw [← add_assoc]
        exact h

end HadwigerAndPlane
