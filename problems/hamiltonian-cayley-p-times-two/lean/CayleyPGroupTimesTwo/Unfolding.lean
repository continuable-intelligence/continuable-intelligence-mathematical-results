import CayleyPGroupTimesTwo.Witte

set_option autoImplicit false

/-!
# Layer transfer: layered Hamiltonian words of a `p`-subgroup give Hamiltonian cycles

The cyclic-layer lemma `layer_hamiltonian` lives
on a `p`-group `A`. This file transfers it to any finite group `G` containing `A` as a subgroup of
index `m` (no normality is used):

* `R 0, ..., R (m - 1)` are representatives of the `m` right cosets `A R i` (`R` is `m`-periodic,
  `R 0 = 1`);
* `L j ⊆ S ∪ S⁻¹` are label sets (`m`-periodic, nonempty) with `R j * s * (R (j + 1))⁻¹ ∈ A` for
  `s ∈ L j`, so a label of `L j` moves the coset `A R j` to `A R (j + 1)`;
* the layer sets of `A` are `T j = {R j * s * (R (j + 1))⁻¹ : s ∈ L j}`.

`layer_transfer`: if every element of `A` is reachable in the layered digraph `D(A; m; T)`
(`LayerReach`), then `mulCayley S` has a Hamiltonian label word on `G`; the word is
`s j = (R j)⁻¹ * t j * R (j + 1)` for the layered Hamiltonian word `t` of `A`, and its prefix
products are `walkProd t j * R j`.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- The layer sets of `A` read off the label sets `L j` through the coset representatives. -/
def layerSets {G : Type} [Group G] (A : Subgroup G) (R : ℕ → G) (L : ℕ → Set G) (j : ℕ) :
    Set A :=
  {a | ∃ s ∈ L j, (a : G) = R j * s * (R (j + 1))⁻¹}

/-- **Layer transfer.** Let `A` be a `p`-subgroup of index `m` of the finite group `G`, `R` an
`m`-periodic choice of representatives of the right cosets of `A` with `R 0 = 1`, and `L` an
`m`-periodic family of nonempty label sets in `S ∪ S⁻¹` such that `L j` moves `A R j` to
`A R (j + 1)`. If every element of `A` is reachable in the layered digraph `D(A; m; T)` with
`T = layerSets A R L`, then `mulCayley S` has a Hamiltonian label word on `G`. -/
theorem layer_transfer {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] (S : Set G)
    (A : Subgroup G) (hA : IsPGroup p A) {m : ℕ} (hm : 0 < m)
    (hcard : Fintype.card G = m * Nat.card A) (R : ℕ → G) (hRper : ∀ j, R (j + m) = R j)
    (hR0 : R 0 = 1) (hRdist : ∀ i j, i < m → j < m → R i * (R j)⁻¹ ∈ A → i = j)
    (L : ℕ → Set G) (hLper : ∀ j, L (j + m) = L j) (hLne : ∀ j, (L j).Nonempty)
    (hLS : ∀ j, ∀ s ∈ L j, s ∈ S ∨ s⁻¹ ∈ S)
    (hLA : ∀ j, ∀ s ∈ L j, R j * s * (R (j + 1))⁻¹ ∈ A)
    (hreach : ∀ g, LayerReach (layerSets A R L) m g) : ∃ s : ℕ → G, IsHamWord S s := by
  set T := layerSets A R L with hTdef
  have hTper : ∀ j, T (j + m) = T j := by
    intro j
    ext a
    simp only [hTdef, layerSets, Set.mem_ofPred_eq, hLper,
      show j + m + 1 = (j + 1) + m by ring, hRper]
  have hTne : ∀ j, (T j).Nonempty := by
    intro j
    obtain ⟨s, hs⟩ := hLne j
    exact ⟨⟨_, hLA j s hs⟩, s, hs, rfl⟩
  obtain ⟨t, ht, hclose, hinj⟩ := layer_hamiltonian hA hm hTper hTne hreach
  have hlab : ∀ j, ∃ s ∈ L j, ((t j : A) : G) = R j * s * (R (j + 1))⁻¹ := fun j => ht j
  choose s hsL hst using hlab
  have hRmod : ∀ j, R j = R (j % m) := by
    intro j
    have h := periodic_add_mul R m hRper (j % m) (j / m)
    rw [Nat.mod_add_div' j m] at h
    exact h
  have hW : ∀ j, walkProd s j = ((walkProd t j : A) : G) * R j := by
    intro j
    induction j with
    | zero => simp [hR0]
    | succ j ih =>
      rw [walkProd_succ, ih, walkProd_succ, Subgroup.coe_mul, hst j]
      group
  refine ⟨s, fun i _ => hLS i _ (hsL i), ?_, ?_⟩
  · rw [hW, hcard, hclose, Subgroup.coe_one, one_mul, hRmod, Nat.mul_mod_right, hR0]
  · intro i j hi hj hij
    rw [hW, hW] at hij
    have hcoset : R (i % m) * (R (j % m))⁻¹ ∈ A := by
      rw [← hRmod, ← hRmod]
      have h1 : R i * (R j)⁻¹ = ((walkProd t i : A) : G)⁻¹ * (walkProd t j : A) := by
        rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hij, mul_inv_cancel_right]
      rw [h1]
      exact A.mul_mem (A.inv_mem (walkProd t i).2) (walkProd t j).2
    have hmod := hRdist _ _ (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) hcoset
    rw [hRmod i, hRmod j, hmod] at hij
    have hWeq : walkProd t i = walkProd t j := Subtype.ext (mul_right_cancel hij)
    rw [hcard] at hi hj
    exact hinj i j hi hj hmod hWeq

end CayleyPGroupTimesTwo
