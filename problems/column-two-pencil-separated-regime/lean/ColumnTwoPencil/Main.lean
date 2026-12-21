import ColumnTwoPencil.Asymptote
import ColumnTwoPencil.Finite

set_option autoImplicit false

/-!
# Assembly

Put `ε = σ^N`, `N = (n − 1)(n − 2)`. For small `σ > 0` the member has
* `n + (n − 1) + 2⌊(n − 1)/2⌋` zeros in a fixed disc `‖z‖ < R` (`near_piece`);
* for even `n`, one zero with `R < ‖z‖ < B/σ^(n−2)` (`asym_piece`, scale `1/σ^(n−2)`);
* `n − 2 + n % 2` zeros with `‖z‖ > R` and `‖z‖ > B/σ^(n−2)` (`far_piece`, scale `1/σ^(n−1)`).
The three bands are disjoint (`ncard_bands`), the zero set is finite
(`zeroSet_C_mul_X_sq_finite`), and the sizes add up to `3n − 2 + 2⌊(n − 1)/2⌋`. Back from `σ` to
`ε` by `ε^(1/N)` (`eventually_of_pow`), and an interval `(0, ε₀)` (`exists_Ioo_of_eventually`).
-/

open Polynomial Filter Topology

namespace ColumnTwoPencil

/-- Finiteness for the member: its zero set is finite for `ε ≠ 0`. -/
theorem memberZeros_finite {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : ε ≠ 0) :
    (memberZeros n ε).Finite :=
  zeroSet_C_mul_X_sq_finite (C (ε : ℂ) * Tn n + qY) I_div_two_ne_zero
    (by rw [natDegree_member n hn _ (Complex.ofReal_ne_zero.mpr hε)]; exact hn)

/-- The asymptote piece for both parities: one zero for even `n`, none for odd `n`. -/
theorem asym_piece_parity {n : ℕ} (hn : 3 ≤ n) :
    ∃ B : ℝ, ∀ R : ℝ, ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ A : Set ℂ, A.Finite ∧ A.ncard = 1 - n % 2 ∧
      ∀ z ∈ A, z ∈ memberZeros n (σ ^ ((n - 1) * (n - 2))) ∧ R < ‖z‖ ∧
        σ ^ (n - 2) * ‖z‖ < B := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨B, hB⟩ := asym_piece hn he
    refine ⟨B, fun R => ?_⟩
    filter_upwards [hB R] with σ ⟨z, hz⟩
    refine ⟨{z}, Set.finite_singleton z, ?_, fun w hw => ?_⟩
    · rw [Set.ncard_singleton, Nat.even_iff.mp he]
    · rw [Set.mem_singleton_iff.mp hw]
      exact hz
  · refine ⟨0, fun R => Eventually.of_forall fun σ => ⟨∅, Set.finite_empty, ?_, fun z hz => ?_⟩⟩
    · rw [Set.ncard_empty, Nat.odd_iff.mp ho]
    · exact absurd hz (Set.notMem_empty z)

/-- For small `ε > 0` the member has at least `3n − 2 + 2⌊(n − 1)/2⌋` zeros. -/
theorem eventually_count {n : ℕ} (hn : 3 ≤ n) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 3 * n - 2 + 2 * ((n - 1) / 2) ≤ (memberZeros n ε).ncard := by
  obtain ⟨R, hR⟩ := near_piece hn
  obtain ⟨B, hB⟩ := asym_piece_parity hn
  have hN : (n - 1) * (n - 2) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  refine eventually_of_pow hN ?_
  filter_upwards [(tendsto_pow_nhdsGT hN).eventually hR, hB R, far_piece hn R B,
    self_mem_nhdsWithin] with σ ⟨A, _, hAc, hA⟩ ⟨C', _, hCc, hC⟩ ⟨F, _, hFc, hF⟩ hσ
  have hσ0 : 0 < σ := hσ
  have ht : 0 < σ ^ (n - 2) := pow_pos hσ0 _
  have hZ := memberZeros_finite hn (pow_pos hσ0 ((n - 1) * (n - 2))).ne'
  have h := ncard_bands hZ (fun z hz => (hA z hz).1) (fun z hz => (hF z hz).1)
    (fun z hz => (hC z hz).1) (R := R) (M := B / σ ^ (n - 2)) (fun z hz => (hA z hz).2)
    (fun z hz => ⟨(hC z hz).2.1, by rw [lt_div_iff₀ ht, mul_comm]; exact (hC z hz).2.2⟩)
    (fun z hz => ⟨(hF z hz).2.1, by rw [div_lt_iff₀ ht, mul_comm]; exact (hF z hz).2.2⟩)
  rw [hAc, hCc, hFc] at h
  have h2 : n % 2 < 2 := Nat.mod_lt n two_pos
  omega

/-- The explicit member satisfies `ExplicitStatement`. -/
theorem main_explicit : ExplicitStatement := by
  intro n hn
  obtain ⟨ε₀, h0, h⟩ := exists_Ioo_of_eventually (eventually_count hn)
  exact ⟨ε₀, h0, fun ε hε hε₀ => ⟨memberZeros_finite hn hε.ne', h ε hε hε₀⟩⟩

/-- The construction branch: `q = (i/2) z²` and, for every `n ≥ 3`, a `p` of degree `n` with at
least `3n − 2 + 2⌊(n − 1)/2⌋` zeros of `p + conj q`. -/
theorem main : Statement :=
  statement_of_explicitStatement main_explicit

end ColumnTwoPencil
