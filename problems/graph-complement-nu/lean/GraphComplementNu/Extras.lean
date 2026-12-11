import GraphComplementNu.Bipartite

/-!
# Consequences

The bound from a greedy order of a part of the vertices, near-regular graphs, the form with minimum
ranks and the constraints on a graph that would violate `GCC_ν`.
-/

set_option autoImplicit false

namespace GraphComplementNu

open GraphNullity

variable {V : Type} [Fintype V]

/-- A greedy order of a part of the vertices with `kap < d` bounds `ν` of the whole graph. -/
theorem card_le_nu_of_greedy_part {O : Type} [Fintype O] {n d : ℕ} (G : SimpleGraph (O ⊕ Fin n))
    [DecidableRel G.Adj] (hG : Greedy (G.comap Sum.inr)) (hd : ∀ u, kap (G.comap Sum.inr) u < d) :
    n ≤ nu G + d := by
  obtain ⟨A, h1, h2, h3, h4⟩ := exists_strongArnold_sum G hG hd
  have h5 := le_nu h1 h2 h3
  omega

/-- `GCC_ν` for the graphs whose degrees differ by at most one, in particular for the regular
graphs. -/
theorem gcc_of_degrees (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (h : ∀ v, d ≤ G.degree v ∧ G.degree v ≤ d + 1) : Fintype.card V ≤ nu G + nu Gᶜ + 2 :=
  main_class V G (class_of_degrees G h)

/-- A graph that violates `GCC_ν` has `l(G) + l(Gᶜ) ≤ n - 3`, at least seven vertices, both
degeneracies at least two, `ν(G) ≤ 2 l(G) - 2` and `ν(Gᶜ) ≤ 2 l(Gᶜ) - 2`. -/
theorem exception_bounds (G : SimpleGraph V) (h : nu G + nu Gᶜ + 2 < Fintype.card V) :
    degeneracy G + degeneracy Gᶜ + 3 ≤ Fintype.card V ∧ 7 ≤ Fintype.card V ∧
      2 ≤ degeneracy G ∧ 2 ≤ degeneracy Gᶜ ∧
      nu G + 2 ≤ 2 * degeneracy G ∧ nu Gᶜ + 2 ≤ 2 * degeneracy Gᶜ := by
  have h1 := degeneracy_le_nu G
  have h2 := degeneracy_le_nu Gᶜ
  have h3 := card_le_nu_add G
  have h4 := card_le_nu_add Gᶜ
  have h5 := main_weak V G
  rw [compl_compl] at h4
  omega

/-- `StatementWeak` with minimum ranks `mr_ν = n - ν`: `mr_ν(G) + mr_ν(Gᶜ) ≤ (4/3) n + 2/3`. -/
theorem rank_sum_le (G : SimpleGraph V) :
    ((Fintype.card V : ℝ) - nu G) + ((Fintype.card V : ℝ) - nu Gᶜ) ≤
      4 / 3 * (Fintype.card V : ℝ) + 2 / 3 := by
  have h : ((2 * Fintype.card V : ℕ) : ℝ) ≤ ((3 * (nu G + nu Gᶜ) + 2 : ℕ) : ℝ) :=
    Nat.cast_le.2 (main_weak V G)
  push_cast at h
  linarith

/-- The bound of Proposition 3.11 of arXiv:2505.24577v1, without its assumption. -/
theorem sqrt_bound (G : SimpleGraph V) :
    (2 - Real.sqrt 2) * (Fintype.card V : ℝ) - 1 ≤ (nu G : ℝ) + nu Gᶜ := by
  have h := rank_sum_le G
  have h2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  linarith

end GraphComplementNu
