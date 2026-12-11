import BCMPK3.Main

/-!
# Consequences of the main theorem

This module derives from `main` the forms in which the note states the result; `Statement` is
not changed.

* `LemmaY1Loses`, `lemmaY1_iff_loses`, `lemmaY1_loses`: Lemma Y.1 in the direct form (Corollary 6
  of the note:
  "`π` loses ⇒ `π` is a phantom-drift play"), equivalent to the contrapositive `LemmaY1`.
* `phantomDrift_not_won`: with `W 1 = ∅` (priority 2), Eve loses every phantom-drift play.
* `sigmaT_winning_iff`: for a winning `σ` and every transducer `T`, the strategy `σ_T` is winning
  iff no play consistent with it is a phantom-drift play.
* `InGalt`, `NoPhantomDrift`, `theoremR_galt`: the class `G_alt(n)` (binary tree, at most `n`
  states, three priorities, Borel sets, `W1 = 2^ω`, `W2 = ∅`) and Theorem R on it.
* `QuestionO1` (stated and not asserted) and `questionO1_iff`: the question of a computable memory
  bound `c(n)` for Eve on `G_alt(n)`, and its form given by Theorem R.
-/

set_option autoImplicit false

namespace BCMPK3

open BCMP

/-! ## Lemma Y.1 in the direct form -/

/-- Lemma Y.1 in the direct form (Corollary 6 of the note): every play of `σ_T` that Eve loses is a
phantom-drift play. Same quantifier prefix as `LemmaY1`. -/
def LemmaY1Loses : Prop :=
  ∀ (D Q : Type) [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q]
    (G : PrioritizedGame D Q 3), G.W 0 = Set.univ → G.W 1 = ∅ →
    ∀ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ →
    ∀ (M : Type) (T : Transducer G.toGame.arena M) (π : ℕ → G.toGame.arena.Edge),
      G.toGame.arena.IsPlay π → (sigmaT σ T).toStrategy.Consistent π →
      ¬ G.toGame.WonBy .eve π → IsPhantomDrift σ T π

/-- The contrapositive form `LemmaY1` and the direct form `LemmaY1Loses` are equivalent. -/
theorem lemmaY1_iff_loses : LemmaY1 ↔ LemmaY1Loses := by
  constructor
  · intro h D Q _ _ _ _ G h0 h1 σ hσ M T π hπ hc hl
    by_contra hd
    exact hl (h D Q G h0 h1 σ hσ M T π hπ hc hd)
  · intro h D Q _ _ _ _ G h0 h1 σ hσ M T π hπ hc hd
    by_contra hl
    exact hd (h D Q G h0 h1 σ hσ M T π hπ hc hl)

/-- **Lemma Y.1, direct form.** Every play of `σ_T` that Eve loses is a phantom-drift play. -/
theorem lemmaY1_loses : LemmaY1Loses := lemmaY1_iff_loses.1 main.1

/-! ## Phantom-drift plays are lost -/

/-- With `W 1 = ∅` (the set `W2` of priority 2), Eve loses every phantom-drift play: on it the
largest label seen infinitely often is `1`. No other hypothesis on `σ`, `T` or the play is used. -/
theorem phantomDrift_not_won {D Q : Type} (G : PrioritizedGame D Q 3) (hW1 : G.W 1 = ∅)
    (σ : Strategy G.toGame.arena .eve) {M : Type} (T : Transducer G.toGame.arena M)
    (π : ℕ → G.toGame.arena.Edge) (hd : IsPhantomDrift σ T π) : ¬ G.toGame.WonBy .eve π := by
  rintro ⟨i, ⟨hi, hmax⟩, hb⟩
  obtain ⟨h1, h2, -⟩ := hd
  have hle : (1 : Fin 3) ≤ i := hmax 1 h1
  fin_cases i
  · exact absurd hle (by decide)
  · simp [hW1] at hb
  · exact h2 hi

/-- For a winning `σ` and every transducer `T` (any memory type), `σ_T` is a winning strategy iff
no play consistent with it is a phantom-drift play. -/
theorem sigmaT_winning_iff {D Q : Type} [Finite D] [Finite Q]
    (G : PrioritizedGame D Q 3) (hW0 : G.W 0 = Set.univ) (hW1 : G.W 1 = ∅)
    (σ : Strategy G.toGame.arena .eve) (hσ : G.toGame.IsWinning σ) {M : Type}
    (T : Transducer G.toGame.arena M) :
    G.toGame.IsWinning (sigmaT σ T).toStrategy ↔
      ∀ π : ℕ → G.toGame.arena.Edge, G.toGame.arena.IsPlay π →
        (sigmaT σ T).toStrategy.Consistent π → ¬ IsPhantomDrift σ T π := by
  constructor
  · intro hw π hπ hc hd
    exact phantomDrift_not_won G hW1 σ T π hd (hw π hπ hc)
  · intro h π hπ hc
    classical
    have := Fintype.ofFinite D
    have := Fintype.ofFinite Q
    exact main.1 D Q G hW0 hW1 σ hσ M T π hπ hc (h π hπ hc)

/-! ## The class `G_alt(n)` and the next question -/

/-- The class `G_alt(n)`: prioritized games on the binary tree (`D = Bool`) with three priorities,
at most `n` states, Borel sets `W`, `W1 = 2^ω` (`W 0 = univ`) and `W2 = ∅` (`W 1 = ∅`). -/
def InGalt {Q : Type} [Fintype Q] (n : ℕ) (G : PrioritizedGame Bool Q 3) : Prop :=
  Fintype.card Q ≤ n ∧ G.IsBorel ∧ G.W 0 = Set.univ ∧ G.W 1 = ∅

/-- "`σ_T` has no phantom-drift play": no play consistent with `σ_T` is a phantom-drift play. -/
def NoPhantomDrift {D Q : Type} {A : Arena D Q (Fin 3)} (σ : Strategy A .eve) {M : Type}
    (T : Transducer A M) : Prop :=
  ∀ π : ℕ → A.Edge, A.IsPlay π → (sigmaT σ T).toStrategy.Consistent π → ¬ IsPhantomDrift σ T π

/-- Theorem R on the class `G_alt(n)`. -/
theorem theoremR_galt {Q : Type} [Fintype Q] (n : ℕ)
    (G : PrioritizedGame Bool Q 3) (hG : InGalt n G) (c : ℕ) :
    WinsWithMemoryBound G.toGame .eve c ↔
      ∃ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ ∧
        ∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ c ∧
          ∃ T : Transducer G.toGame.arena M, NoPhantomDrift σ T := by
  classical
  exact main.2 Bool Q G hG.2.2.1 hG.2.2.2 c

/-- **Question O1**, stated and not asserted: is there a computable `c : ℕ → ℕ` such that, for
every `n`, in every game of `G_alt(n)` that Eve wins she wins with at most `c n` memory states? -/
def QuestionO1 : Prop :=
  ∃ c : ℕ → ℕ, Computable c ∧
    ∀ (n : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame Bool Q 3), InGalt n G →
      G.toGame.Wins .eve → WinsWithMemoryBound G.toGame .eve (c n)

/-- Question O1 in the form given by Theorem R: a computable `c` such that, in every game of
`G_alt(n)` that Eve wins, some winning `σ` and some transducer `T` with at most `c n` memory states
give a strategy `σ_T` with no phantom-drift play. -/
theorem questionO1_iff : QuestionO1 ↔
    ∃ c : ℕ → ℕ, Computable c ∧
      ∀ (n : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame Bool Q 3), InGalt n G →
        G.toGame.Wins .eve →
          ∃ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ ∧
            ∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ c n ∧
              ∃ T : Transducer G.toGame.arena M, NoPhantomDrift σ T := by
  classical
  refine exists_congr fun c => and_congr Iff.rfl ?_
  refine forall_congr' fun n => forall_congr' fun Q => forall_congr' fun _ =>
    forall_congr' fun G => forall_congr' fun hG => imp_congr_right fun _ => ?_
  exact theoremR_galt n G hG (c n)

end BCMPK3
