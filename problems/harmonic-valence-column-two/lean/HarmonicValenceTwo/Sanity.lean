import HarmonicValenceTwo.Statement

set_option autoImplicit false

/-!
# Sanity of the statement

* `wilmshurst_two`, `wilmshurst_one`, `wilmshurst_pred`: Wilmshurst's value `3n − 2 + m(m − 1)` is
  `3n` in the column `m = 2`, the proved value `3n − 2` at `m = 1`, and Wilmshurst's sharp bound
  `n²` at `m = n − 1` (the read source: both known columns agree with the formula).
* `hyp_witness_first`: the hypothesis `3 ≤ n` is satisfiable; the statement starts at `n = 3`,
  where `3n = 9 = n²` is Wilmshurst's sharp bound for `(n, m) = (3, 2)`.
* `valenceAtLeast_one_zero_one`, `not_valenceAtLeast_one_zero_two`: the predicate counts points
  honestly: a polynomial of degree one plus a constant has one zero, never two.
* `zeroSet_X_neg_X_infinite`: the degenerate object `z + conj(−z)` (equal degrees) vanishes on the
  whole real line, so the finiteness clause of `ValenceAtLeast` is not void; for `n > m` the
  source (Wilmshurst's theorem) gives finiteness, and the predicate asks for it explicitly.
-/

namespace HarmonicValenceTwo

open Polynomial ComplexConjugate

theorem wilmshurst_two (n : ℕ) (hn : 1 ≤ n) : wilmshurst n 2 = 3 * n := by
  unfold wilmshurst; omega

theorem wilmshurst_one (n : ℕ) : wilmshurst n 1 = 3 * n - 2 := by
  unfold wilmshurst; simp

theorem wilmshurst_pred (n : ℕ) (hn : 2 ≤ n) : wilmshurst n (n - 1) = n ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  unfold wilmshurst
  have h1 : k + 2 - 1 = k + 1 := by omega
  have h2 : k + 1 - 1 = k := by omega
  have h3 : 3 * (k + 2) - 2 = 3 * k + 4 := by omega
  rw [h1, h2, h3]
  ring

theorem hyp_witness_first : (3 : ℕ) ≤ 3 ∧ wilmshurst 3 2 = 3 ^ 2 := by
  refine ⟨le_rfl, ?_⟩
  unfold wilmshurst; norm_num

theorem zeroSet_X_zero : zeroSet X 0 = {0} := by
  ext z; simp [zeroSet]

theorem valenceAtLeast_one_zero_one : ValenceAtLeast 1 0 1 := by
  refine ⟨X, 0, natDegree_X, natDegree_zero, ?_, ?_⟩
  · rw [zeroSet_X_zero]; exact Set.finite_singleton 0
  · rw [zeroSet_X_zero, Set.ncard_singleton]

theorem not_valenceAtLeast_one_zero_two : ¬ ValenceAtLeast 1 0 2 := by
  rintro ⟨p, q, hp, hq, -, hk⟩
  set r : ℂ[X] := p + C (conj (q.coeff 0)) with hr
  have hrdeg : r.natDegree = 1 := by
    rw [hr, natDegree_add_C, hp]
  have hr0 : r ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hrdeg; exact absurd hrdeg (by norm_num)
  have hsub : zeroSet p q ⊆ (r.roots.toFinset : Set ℂ) := by
    intro z hz
    have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hq
    simp only [zeroSet, Set.mem_ofPred_eq] at hz
    rw [hqC, eval_C] at hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [mem_roots hr0, IsRoot, hr, eval_add, eval_C]
    exact hz
  have hle : (zeroSet p q).ncard ≤ 1 := by
    calc (zeroSet p q).ncard ≤ (r.roots.toFinset : Set ℂ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = r.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ Multiset.card r.roots := Multiset.toFinset_card_le _
      _ ≤ r.natDegree := card_roots' r
      _ = 1 := hrdeg
  omega

theorem zeroSet_X_neg_X_infinite : (zeroSet X (-X)).Infinite := by
  have hsub : Set.range ((↑) : ℝ → ℂ) ⊆ zeroSet X (-X) := by
    rintro _ ⟨x, rfl⟩
    simp [zeroSet, Complex.conj_ofReal]
  exact Set.infinite_of_injective_forall_mem Complex.ofReal_injective
    (fun x => hsub ⟨x, rfl⟩)

end HarmonicValenceTwo
