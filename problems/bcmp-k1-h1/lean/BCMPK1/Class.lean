import BCMPK1.Basic
import BCMPK1.Sanity

/-!
# The class `G_alt(n)`, the set `W_3` of `H_1`, and the set `W_1` of Proposition 40

* `InGalt n G`: the class `G_alt(n)` of the note, prioritized Borel games on the binary tree with
  at most `n` states, three priorities, `W_1 = 2^ω` and `W_2 = ∅`; `H_1` lies in `G_alt(2)`.
* `h1_W2_eq_iInter`: the set `W_3` of `H_1` (label `2`) is the countable intersection of
  countable unions of cylinders `⋂ a, ⋃ m ≥ a, {b | b m = c2}`; for two directions it is the
  condition of `G_s` that the highest child direction occurring infinitely often is even.
* `prop40W`: the sets of the game of Proposition 40 of arXiv:2611.10136v1, read from p. 28:
  "W_i is the set of branches where the i-th child is taken infinitely often, but for all j>i,
  the j-th child is taken only finitely often". For `k ≥ 2` directions the set `W_1` does not
  contain the branch that takes the second child at every step, so `W_1 ≠ D^ω`.
-/

set_option autoImplicit false

namespace BCMPK1

open BCMP

/-- The class `G_alt(n)`: a prioritized game on the binary tree with three priorities is in
`G_alt(n)` when it has at most `n` states, its sets are Borel, `W_1 = 2^ω` and `W_2 = ∅`. -/
def InGalt {Q : Type} [Fintype Q] (n : ℕ) (G : PrioritizedGame Bool Q 3) : Prop :=
  Fintype.card Q ≤ n ∧ G.IsBorel ∧ G.W 0 = Set.univ ∧ G.W 1 = ∅

/-- `H_1` lies in `G_alt(2)`. -/
theorem h1_inGalt : InGalt 2 H1 :=
  ⟨card_h1State.le, h1_isBorel, h1_W0, h1_W1⟩

/-- The set `W_3` of `H_1` (label `2`) is `⋂ a, ⋃ m ≥ a, {b | b m = c2}`. -/
theorem h1_W2_eq_iInter :
    H1.W 2 = ⋂ a : ℕ, ⋃ m : ℕ, ⋃ (_ : a ≤ m), {b : Branch Bool | b m = true} := by
  rw [h1_W2]
  ext b
  simp [InfOften, ← Nat.frequently_atTop_iff_infinite, Filter.frequently_atTop]

/-- Each set `{b | b m = c2}` in `h1_W2_eq_iInter` is a Borel cylinder. -/
theorem h1_W2_cylinder_isBorel (m : ℕ) : IsBorelBranchSet {b : Branch Bool | b m = true} :=
  isBorelBranchSet_cylinder m true

/-- For two directions, with the child indices `c1 ↦ 1`, `c2 ↦ 2` and the order `c1 < c2`, the set
`W_3` of `H_1` is the condition of `G_s` (p. 30) that "the highest child direction that occurs
infinitely often is even". -/
theorem h1_W2_iff_highest_even (b : Branch Bool) :
    b ∈ H1.W 2 ↔ ∃ d : Bool, IsMaxInfOften b d ∧ Even (cond d 2 1) := by
  rw [h1_W2]
  change InfOften b true ↔ _
  constructor
  · intro h
    exact ⟨true, isMaxInfOften_top (α := Bool) (show InfOften b ⊤ from h), ⟨1, rfl⟩⟩
  · rintro ⟨d, hd, he⟩
    cases d
    · exact absurd he Nat.not_even_one
    · exact hd.1

end BCMPK1

namespace BCMP

/-- The sets of the game of Proposition 40 (p. 28), for directions `Fin k`: the branches in which
child `i` is taken infinitely often and every child `j > i` only finitely often. -/
def prop40W (k : ℕ) (i : Fin k) : Set (Branch (Fin k)) :=
  {b | InfOften b i ∧ ∀ j : Fin k, i < j → ¬ InfOften b j}

/-- For `k ≥ 2` the set `W_1` of Proposition 40 does not contain the branch that takes the second
child at every step. -/
theorem prop40W_zero_not_mem_const (k : ℕ) (hk : 2 ≤ k) :
    (fun _ => (⟨1, by omega⟩ : Fin k)) ∉ prop40W k ⟨0, by omega⟩ := by
  rintro ⟨h, -⟩
  apply h
  have he : {n : ℕ | (fun _ => (⟨1, by omega⟩ : Fin k)) n = (⟨0, by omega⟩ : Fin k)} = ∅ := by
    ext n
    simp
  rw [he]
  exact Set.finite_empty

/-- For `k ≥ 2` the set `W_1` of Proposition 40 is not the set of all branches. -/
theorem prop40W_zero_ne_univ (k : ℕ) (hk : 2 ≤ k) : prop40W k ⟨0, by omega⟩ ≠ Set.univ := by
  intro h
  exact prop40W_zero_not_mem_const k hk (h ▸ Set.mem_univ _)

end BCMP
