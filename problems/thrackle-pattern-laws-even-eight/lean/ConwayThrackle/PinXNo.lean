import ConwayThrackle.GenMalNo
import ConwayThrackle.GenCutSide

set_option autoImplicit false

/-!
Signs, rotation (`ρ₀`), the self data `P6` on both cycles and every other order are those of
`MalNo.T`.

Outcome of the one evaluation (kernel, `decide` on this one table):

* `nk_S1`: every hub-path right side `R_{B_t}(B_4, B_5, A_0)`, `t = 1, 2`, is `0`;
* `nk_hub`: the adjacent-pair law now holds at the two hub-switch instances `(A_4, A_5, B_0; A_1)`,
  `(B_4, B_5, A_0; B_1)` where `MalNo.T` fails (both sides `0`);
* `nk_fail`, `nk_not_condK2`: the adjacent-pair law fails at the self paths through the hub `(A_5,
  A_0, A_1; B_1)` and `(B_5, B_0, B_1; A_1)` (left side `1`, right side `0`): with the cross block
  last on `X_1` the edge `X_5` is crossed before it along `X_1`, which opens the window of `(X_5,
  X_1)` at the cuts of the other cycle while their right sides stay `0`.
-/

namespace ConwayThrackle.PinXNo

open ConwayThrackle.RankParity (nxt prv)
open ConwayThrackle.MalNo

/-- The place of a crossing along an edge in `TNK`: as `MalNo.key`, except that on the edges of
index 1 the self block comes first and the cross block last. -/
def keyNK : Fin 6 ⊕ Fin 6 → Fin 6 ⊕ Fin 6 → ℕ
  | .inl k, .inl l => if k.val % 2 = 0 ∨ k.val = 1 then srk k l else 10 + srk k l
  | .inl k, .inr t => if k.val % 2 = 0 ∨ k.val = 1 then 10 + t.val else t.val
  | .inr k, .inr l => if k.val % 2 = 0 ∨ k.val = 1 then srk k l else 10 + srk k l
  | .inr k, .inl x => if k.val % 2 = 0 ∨ k.val = 1 then 10 + x.val else x.val

/-- The orders of `TNK`. -/
def tltNK (e f g : Fin 6 ⊕ Fin 6) : Bool :=
  decide (G8.Indep e f) && decide (G8.Indep e g) && decide (keyNK e f < keyNK e g)

/-- **The table.** -/
def TNK : Gen.Pattern G8 :=
  { Glue.glue (m := 6) (n := 6) (by norm_num) (by norm_num) P6 P6 with
    sgn := tsgn
    lt := tltNK
    sgn_unit := by decide
    sgn_anti := by decide
    lt_dom := by
      intro e f g hh
      simp only [tltNK, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact ⟨hh.1.1, hh.1.2⟩
    lt_irrefl := by intro e f; simp [tltNK]
    lt_trans := by
      intro e f g k h1 h2
      simp only [tltNK, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
      exact ⟨⟨h1.1.1, h2.1.2⟩, lt_trans h1.2 h2.2⟩
    lt_total := by
      intro e f g hf hg hfg
      have key_ne : keyNK e f ≠ keyNK e g := by
        revert e f g
        decide
      simp only [tltNK, Bool.and_eq_true, decide_eq_true_eq]
      rcases Nat.lt_or_gt_of_ne key_ne with hh | hh
      · exact Or.inl ⟨⟨hf, hg⟩, hh⟩
      · exact Or.inr ⟨⟨hg, hf⟩, hh⟩ }

/-- **Hub-path values**: on `TNK` every hub-path right side vanishes. -/
theorem nk_S1 :
    Gen.aplVal TNK (.inr 1) (.inr 4) (.inr 5) (.inl 0) = 0 ∧
      Gen.aplVal TNK (.inr 2) (.inr 4) (.inr 5) (.inl 0) = 0 := by
  decide

/-- **The hub-switch instances**: the adjacent-pair law holds on `TNK` at the two instances where
 `MalNo.T` fails; both sides are `0`. -/
theorem nk_hub :
    Gen.aplWin TNK (.inl 1) (.inl 4) (.inr 0) = 0 ∧
      Gen.aplVal TNK (.inl 1) (.inl 4) (.inl 5) (.inr 0) = 0 ∧
      Gen.aplWin TNK (.inr 1) (.inr 4) (.inl 0) = 0 ∧
      Gen.aplVal TNK (.inr 1) (.inr 4) (.inr 5) (.inl 0) = 0 := by
  decide

/-- **The failure**: at the self paths through the hub `(A_5, A_0, A_1; B_1)` and `(B_5, B_0, B_1;
 A_1)` the left side of the adjacent-pair law is `1` and the right side `0`. -/
theorem nk_fail :
    Gen.aplWin TNK (.inr 1) (.inl 5) (.inl 1) = 1 ∧
      Gen.aplVal TNK (.inr 1) (.inl 5) (.inl 0) (.inl 1) = 0 ∧
      Gen.aplWin TNK (.inl 1) (.inr 5) (.inr 1) = 1 ∧
      Gen.aplVal TNK (.inl 1) (.inr 5) (.inr 0) (.inr 1) = 0 := by
  decide

/-- `TNK` is not a (K)-pattern: the adjacent-pair law (`aplVal_eq`) fails at `(A_5, A_0, A_1; B_1)`. -/
theorem nk_not_condK2 : ¬ Gen.CondK2 TNK := by
  intro hK
  have k := Gen.aplVal_eq TNK hK (a := .inl 5) (b := .inl 0) (c := .inl 1) (r := .inr 1)
    (u := .inl 0) (v := .inl 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [nk_fail.2.1, nk_fail.1] at k
  exact absurd k (by decide)

end ConwayThrackle.PinXNo
