import ConwayThrackle.PinXNo
import ConwayThrackle.GenHubRead

set_option autoImplicit false

/-!
Signs `tsgn`, rotation (`ρ₀`), the self data `P6` on both cycles and every other order are those of
`TNK` (on `A_1` the B-block last).

What the kernel checks on this one table (`decide`):

* `nl_F2`: the adjacent-pair law (`aplWin = aplVal`) at every directed path `a → b → c` with `a, b,
  c` independent of the cut and `a ≠ c` (E1);
* `nl_block`: `TNL` is a block table of the two cycles (E3);
* `nl_mal`, `nl_mal'`, `nl_rho0`: the alternating sum along B, the alternating sum along A at every
  cut off the hub and `ρ₀` (E4);
* `nl_not_condK2`: `TNL` is not a (K2)-pattern: (K2) fails at the non-adjacent pair of vertices
  `a_2`, `b_1` cut along `A_0`.
-/

namespace ConwayThrackle.PinXNonEntail

open ConwayThrackle.RankParity (nxt prv)
open ConwayThrackle.MalNo

/-- The place of a crossing along an edge in `TNL`: as `PinXNo.keyNK`, except on `B_1` (`B_4, B_3`, the
 A-block, `B_5`) and on `A_5` (`A_2, A_1`, the B-block, `A_3`). -/
def keyNL : Fin 6 ⊕ Fin 6 → Fin 6 ⊕ Fin 6 → ℕ
  | .inl k, .inl l =>
      if k.val = 5 then (if srk k l < 2 then srk k l else 20)
      else if k.val % 2 = 0 ∨ k.val = 1 then srk k l else 10 + srk k l
  | .inl k, .inr t =>
      if k.val = 5 then 10 + t.val else if k.val % 2 = 0 ∨ k.val = 1 then 10 + t.val else t.val
  | .inr k, .inr l =>
      if k.val = 1 then (if srk k l < 2 then srk k l else 20)
      else if k.val % 2 = 0 then srk k l else 10 + srk k l
  | .inr k, .inl x =>
      if k.val = 1 then 10 + x.val else if k.val % 2 = 0 then 10 + x.val else x.val

/-- The orders of `TNL`. -/
def tltNL (e f g : Fin 6 ⊕ Fin 6) : Bool :=
  decide (G8.Indep e f) && decide (G8.Indep e g) && decide (keyNL e f < keyNL e g)

/-- **The table.** -/
def TNL : Gen.Pattern G8 :=
  { Glue.glue (m := 6) (n := 6) (by norm_num) (by norm_num) P6 P6 with
    sgn := tsgn
    lt := tltNL
    sgn_unit := by decide
    sgn_anti := by decide
    lt_dom := by
      intro e f g hh
      simp only [tltNL, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact ⟨hh.1.1, hh.1.2⟩
    lt_irrefl := by intro e f; simp [tltNL]
    lt_trans := by
      intro e f g k h1 h2
      simp only [tltNL, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
      exact ⟨⟨h1.1.1, h2.1.2⟩, lt_trans h1.2 h2.2⟩
    lt_total := by
      intro e f g hf hg hfg
      have key_ne : keyNL e f ≠ keyNL e g := by
        revert e f g
        decide
      simp only [tltNL, Bool.and_eq_true, decide_eq_true_eq]
      rcases Nat.lt_or_gt_of_ne key_ne with hh | hh
      · exact Or.inl ⟨⟨hf, hg⟩, hh⟩
      · exact Or.inr ⟨⟨hg, hf⟩, hh⟩ }

/-- **(E1)**: the adjacent-pair law holds on `TNL` at every directed path with all three edges
 independent of the cut. -/
theorem nl_F2 : ∀ a b c r : Fin 6 ⊕ Fin 6, G8.hd a = G8.tl b → G8.hd b = G8.tl c →
    G8.Indep a r → G8.Indep b r → G8.Indep c r → a ≠ c →
    Gen.aplWin TNL r a c = Gen.aplVal TNL r a b c := by
  decide

/-- **(E2)**: both hub-path right side vanish on `TNL`. -/
theorem nl_S1 :
    Gen.aplVal TNL (cB.a 1) (cB.a 4) (cB.a 5) (cA.a 0) = 0 ∧
      Gen.aplVal TNL (cB.a 2) (cB.a 4) (cB.a 5) (cA.a 0) = 0 := by
  decide

/-- **(E3)**: `TNL` is a block table of the two cycles. -/
theorem nl_block :
    Gen.BlockTable TNL (fun e => ∃ t, cB.a t = e) (fun e => ∃ k, cA.a k = e) := by
  have hb : ∀ e : Fin 6 ⊕ Fin 6, (∃ t, cB.a t = e) → e.isRight = true := by
    rintro e ⟨t, rfl⟩
    rfl
  have ha : ∀ e : Fin 6 ⊕ Fin 6, (∃ k, cA.a k = e) → e.isLeft = true := by
    rintro e ⟨k, rfl⟩
    rfl
  have h1 : ∀ e f g k : Fin 6 ⊕ Fin 6, e.isRight = true → f.isLeft = true → g.isLeft = true →
      k.isRight = true → TNL.lt e f k = true → TNL.lt e k g = true → False := by
    decide
  have h2 : ∀ e f g k : Fin 6 ⊕ Fin 6, e.isLeft = true → f.isRight = true → g.isRight = true →
      k.isLeft = true → TNL.lt e f k = true → TNL.lt e k g = true → False := by
    decide
  exact ⟨fun e f g k he hf hg hk => h1 e f g k (hb e he) (ha f hf) (ha g hg) (hb k hk),
    fun e f g k he hf hg hk => h2 e f g k (ha e he) (hb f hf) (hb g hg) (ha k hk)⟩

/-- The hub hypothesis of `mal_eight` for `TNL` (`ρ₀` at `a₀ = b₀`). -/
theorem nl_rho0 :
    TNL.rot (cB.v 0) (cA.a (prv 0)) (cA.a 0) (cB.a (prv 0)) = true ∧
      TNL.rot (cB.v 0) (cA.a (prv 0)) (cB.a (prv 0)) (cB.a 0) = true := by
  decide

/-- **(E4)**: the alternating sum along B on `TNL` for every cut `B_j` off the hub. -/
theorem nl_mal : ∀ j : Fin 6, j ≠ 0 → nxt j ≠ 0 →
    ∑ t : Fin 6, (if t = j then 0 else Gen.lamB TNL (cB.a j) cA.a (cB.a t)) =
      ∑ t : Fin 6, (if nxt t = j ∨ t = j ∨ t = nxt j then 0 else
        2 * TNL.sgn (cB.a t) (cB.a j) * Gen.altRank TNL (cB.a j) cA.a (cB.a t)) := by
  decide

/-- **(E4)**: the alternating sum along A on `TNL` for every cut `A_i` off the hub. -/
theorem nl_mal' : ∀ i : Fin 6, i ≠ 0 → nxt i ≠ 0 →
    ∑ t : Fin 6, (if t = i then 0 else Gen.lamB TNL (cA.a i) cB.a (cA.a t)) =
      ∑ t : Fin 6, (if nxt t = i ∨ t = i ∨ t = nxt i then 0 else
        2 * TNL.sgn (cA.a t) (cA.a i) * Gen.altRank TNL (cA.a i) cB.a (cA.a t)) := by
  decide

/-- `TNL` is not a (K2)-pattern: (K2) fails at the vertices `a_2`, `b_1` cut along `A_0`,
with `e₁ = A_1`, `e₂ = A_2`, `f₁ = B_0`, `f₂ = B_1`. -/
theorem nl_not_condK2 : ¬ Gen.CondK2 TNL := by
  intro hK
  have k := hK (.inl 0) (.inl 2) (.inr 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (.inl 1) (.inl 2) (.inr 0) (.inr 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert k
  decide

end ConwayThrackle.PinXNonEntail
