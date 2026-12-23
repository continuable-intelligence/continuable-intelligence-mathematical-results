import CayleyPGroupTimesTwo.FactorGroup

set_option autoImplicit false

/-!
# Symmetry death for periodic words

An identity,
not a refutation: it says that a periodic chord law cannot change the voltage.

* **`walkProd_periodic_conj_eq`**: `N` central of exponent dividing `p`, `u` an `s`-periodic
  word, `v` an `L`-periodic word, the period products `U = walkProd u s`, `V = walkProd v L`
  with `U ∈ (x⁻¹ V x) N` and `V ^ (p ^ k)` central, `k ≥ 1`. Then the `p ^ k`-fold repetitions
  have the same product: `walkProd u (s p^k) = walkProd v (L p^k)`.

Reading: with `v` the orbit word of a Hamiltonian cycle `H0` of the
quotient which is invariant under a left translation `t` of order `p ^ k` (`v` is `L`-periodic,
`L = |Q| / p ^ k`) and `u` the word of the closed `2m`-gon of a `t`-periodic ladder, both period
products are lifts of conjugate elements of the quotient (`w₀⁻¹ t w₀` and `t`), so they differ by
`x⁻¹ (·) x` and an element of `N`; the lemma gives `Z = ν(H0)`, hence `Π c_i = 1`: every
`t`-periodic chord law keeps the voltage.

Uniform in the group, the words, the periods and `k`; no enumeration.
-/

namespace CayleyPGroupTimesTwo

/-- **Periodic words over conjugate period products have equal `p ^ k`-fold products.** -/
theorem walkProd_periodic_conj_eq {G : Type} [Group G] (N : Subgroup G)
    (hN : N ≤ Subgroup.center G) {p k : ℕ} (hNp : ∀ n ∈ N, n ^ p = 1) (hk : 1 ≤ k)
    (u v : ℕ → G) (s L : ℕ) (hu : ∀ i, u (i + s) = u i) (hv : ∀ i, v (i + L) = v i) (x : G)
    (hconj : (x⁻¹ * walkProd v L * x)⁻¹ * walkProd u s ∈ N)
    (hcen : walkProd v L ^ p ^ k ∈ Subgroup.center G) :
    walkProd u (s * p ^ k) = walkProd v (L * p ^ k) := by
  have hU : walkProd u (s * p ^ k) = walkProd u s ^ p ^ k := by
    have h := walkProd_mul_add u s hu (p ^ k) 0
    rwa [walkProd_zero, mul_one, add_zero, mul_comm] at h
  have hV : walkProd v (L * p ^ k) = walkProd v L ^ p ^ k := by
    have h := walkProd_mul_add v L hv (p ^ k) 0
    rwa [walkProd_zero, mul_one, add_zero, mul_comm] at h
  set n := (x⁻¹ * walkProd v L * x)⁻¹ * walkProd u s with hn
  have hUn : walkProd u s = x⁻¹ * walkProd v L * x * n := by rw [hn]; group
  have hcomm : Commute (x⁻¹ * walkProd v L * x) n :=
    Subgroup.mem_center_iff.1 (hN hconj) _
  have hnp : n ^ p ^ k = 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, pow_mul]
    exact hNp _ (N.pow_mem hconj _)
  have hconjpow : (x⁻¹ * walkProd v L * x) ^ p ^ k = walkProd v L ^ p ^ k := by
    have h := conj_pow (a := x⁻¹) (b := walkProd v L) (i := p ^ k)
    rw [inv_inv] at h
    rw [h, Subgroup.mem_center_iff.1 hcen x⁻¹, inv_mul_cancel_right]
  rw [hU, hV, hUn, hcomm.mul_pow, hnp, mul_one, hconjpow]

end CayleyPGroupTimesTwo
