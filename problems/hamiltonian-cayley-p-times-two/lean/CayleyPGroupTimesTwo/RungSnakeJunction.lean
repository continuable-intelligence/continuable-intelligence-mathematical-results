import CayleyPGroupTimesTwo.RungSnake

set_option autoImplicit false

/-!
# The snake with all three case values of its U-turn

`hasHamiltonianCycle_of_snake_rows` (file `RungSnake.lean`) keeps two of the three conjugates of
`x` that `hasHamiltonianCycle_of_uturn` provides at the last junction of the snake. Here the
third one is kept as well: the conjugate by the end of the row before the last,
`u (F (α - 2)).1⁻¹`, where `u` is the entry of the last row and `F (α - 2)` the last junction
label (`hasHamiltonianCycle_of_snake_junction`). This is the form needed when the row label
commutes with `x` (E2): then the first two values coincide and the third one is
the value at the vertex of `P / M` before the last. Uniform in `p`, `P`, `N`, `M`, `α`,
`β` and the words; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph
open scoped commutatorElement

/-- **The snake with three case values.** Hypotheses of `hasHamiltonianCycle_of_snake_rows`;
if for every `u` over the last vertex of the path of `P / M` the element `x` and its
conjugates by `u (R (α - 1)).1 ^ (β - 1)`, by `u (F (α - 2)).1⁻¹` and by `u` generate a
subgroup containing `N`, then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_snake_junction {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (N M : Subgroup P) [hNn : N.Normal] [hMn : M.Normal]
    (hNc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hxN : x ∈ N) (hNM : N ≤ M)
    (hP'N : commutator P ≤ N) (R F : ℕ → P × C2) {α β : ℕ} (hα : 2 ≤ α) (hβ : 2 ≤ β)
    (hcard : Nat.card P = (α * β) * Nat.card N)
    (hRS : ∀ q, R q ∈ S ∨ (R q)⁻¹ ∈ S) (hRM : ∀ q, (R q).1 ∈ M)
    (hR : ∀ q r r', r < β → r' < β → (R q).1 ^ r * ((R q).1 ^ r')⁻¹ ∈ N → r = r')
    (hturn : R (α - 1) = (R (α - 2))⁻¹)
    (hF : ∀ j, j + 1 < α → F j ∈ S ∨ (F j)⁻¹ ∈ S)
    (hFd : ∀ i j, i < α → j < α → (walkProd F i).1 * ((walkProd F j).1)⁻¹ ∈ M → i = j)
    (hgen : ∀ u : P, u * ((walkProd F (α - 1)).1)⁻¹ ∈ M →
      N ≤ Subgroup.closure {x,
        (u * (R (α - 1)).1 ^ (β - 1)) * x * (u * (R (α - 1)).1 ^ (β - 1))⁻¹,
        (u * ((F (α - 2)).1)⁻¹) * x * (u * ((F (α - 2)).1)⁻¹)⁻¹, u * x * u⁻¹}) :
    HasHamiltonianCycle (mulCayley S) := by
  obtain ⟨a, rfl⟩ : ∃ a, α = a + 2 := ⟨α - 2, by omega⟩
  have e1 : a + 2 - 1 = a + 1 := by omega
  have e2 : a + 2 - 2 = a := by omega
  rw [e1, e2] at hturn
  rw [e1, e2] at hgen
  have hβ1 : 1 ≤ β := by omega
  have hm : (a + 1) * β = a * β + β := by ring
  have hn : (a + 2) * β = a * β + β + β := by ring
  have hcomm : ∀ A B : P × C2, (A * B * A⁻¹ * B⁻¹).1 ∈ N := by
    intro A B
    apply hP'N
    have h : (A * B * A⁻¹ * B⁻¹).1 = ⁅A.1, B.1⁆ := by
      simp only [Prod.fst_mul, Prod.fst_inv, commutatorElement_def]
    rw [h, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hlast : (a + 2) * β - 1 = (a + 1) * β + (β - 1) := by rw [hn, hm]; omega
  have hturn2 : a * β + (β - 2) + 2 = (a + 1) * β + 0 := by rw [hm]; omega
  have hW1 : walkProd (rowSnakeWord R F β) (a * β + (β - 2) + 1) =
      walkProd (rowSnakeWord R F β) ((a + 1) * β) * (F a)⁻¹ := by
    rw [show a * β + (β - 2) + 1 = a * β + (β - 1) by omega,
      rowSnake_walkProd_row R F a (β - 1) (by omega), rowSnake_walkProd_next R F hβ1 a,
      mul_inv_cancel_right]
  refine hasHamiltonianCycle_of_uturn hp2 hP S x hx N hNn hNc hxN hcard (rowSnakeWord R F β)
    ?_ ?_ (i := a * β + (β - 2)) (by rw [hn]; omega) ?_ (hcomm _ _) ?_
  · intro j hj
    have hβ0 : 0 < β := by omega
    obtain ⟨q, r, rfl, hr⟩ : ∃ q r, j = q * β + r ∧ r < β :=
      ⟨j / β, j % β, (Nat.div_add_mod' j β).symm, Nat.mod_lt _ hβ0⟩
    by_cases hrr : r + 1 < β
    · rw [rowSnakeWord_row R F hrr]
      exact hRS q
    · have hr1 : r = β - 1 := by omega
      subst hr1
      rw [rowSnakeWord_join R F hβ1]
      apply hF
      have h1 : (q + 1) * β < (a + 2) * β := by
        have : (q + 1) * β = q * β + (β - 1) + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      exact Nat.lt_of_mul_lt_mul_right h1
  · intro i j hi hj hmem
    exact rowSnake_dist N M hNM R F hβ1 hRM hR hFd i j hi hj hmem
  · rw [hturn2, rowSnakeWord_row R F (q := a + 1) (show 0 + 1 < β by omega),
      rowSnakeWord_row R F (q := a) (show β - 2 + 1 < β by omega), hturn]
  · have hu := rowSnake_mem_coset M R F hβ1 hRM (a + 1)
    refine (hgen _ hu).trans (Subgroup.closure_mono ?_)
    rw [hlast, hW1, hturn2, Nat.add_zero, rowSnake_walkProd_row R F (a + 1) (β - 1) (by omega)]
    simp only [Prod.fst_mul, Prod.pow_fst, Prod.fst_inv]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

end CayleyPGroupTimesTwo
