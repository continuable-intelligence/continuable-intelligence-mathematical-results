import CayleyPGroupTimesTwo.Words

set_option autoImplicit false

/-!
# The Factor Group Lemma

Source (read): K. Kutnar, D. Marušič, D. W. Morris, J. Morris, P. Šparl, arXiv:1009.5795v3,
Corollary 2.8 ("Factor Group Lemma"); E. Ghaderpour, D. W. Morris, arXiv:1111.6216v1, Lemma 2.4.
The source's form: `N` a cyclic normal subgroup of `G`, `(s_1 N, ..., s_k N)` a Hamiltonian cycle
of `Cay(G/N; S)`, the product `s_1 ⋯ s_k` generates `N`; then `(s_1, ..., s_k)^{|N|}` is a
Hamiltonian cycle of `Cay(G; S)`.

Our form replaces the quotient by a surjective homomorphism `φ : G →* Q` with kernel `N = ker φ`
(`Q ≅ G/N`), and the word by a `k`-periodic label sequence `s : ℕ → G`, `k = |Q|`:

* the images `φ (walkProd s i)`, `i < k`, are distinct and `φ (walkProd s k) = 1` (a Hamiltonian
  cycle of the quotient Cayley graph, read through `φ`);
* `w = walkProd s k` has order `|ker φ|` (it generates the kernel; `w ∈ ker φ`, so `⟨w⟩ = ker φ`
  is equivalent to `orderOf w = |ker φ|`).

Conclusion (`factor_group_lemma`): `s` itself is a Hamiltonian label word of `mulCayley S` on `G`
(of length `|G| = k · |ker φ|`), i.e. the `|ker φ|`-fold repetition of the quotient cycle is a
Hamiltonian cycle (`factor_group_lemma_hasHamiltonianCycle`). Proved for every finite group.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- A `k`-periodic label sequence is constant along residues: `s (r + q k) = s r`. -/
theorem periodic_add_mul {M : Type} (s : ℕ → M) (k : ℕ) (hper : ∀ i, s (i + k) = s i)
    (r q : ℕ) : s (r + q * k) = s r := by
  induction q with
  | zero => simp
  | succ q ih => rw [add_mul, one_mul, ← add_assoc, hper, ih]

/-- Prefix products of a `k`-periodic word: `walkProd s (k + a) = walkProd s k * walkProd s a`. -/
theorem walkProd_add_period {M : Type} [Monoid M] (s : ℕ → M) (k : ℕ)
    (hper : ∀ i, s (i + k) = s i) (a : ℕ) :
    walkProd s (k + a) = walkProd s k * walkProd s a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← add_assoc, walkProd_succ, ih, walkProd_succ, mul_assoc, add_comm k a, hper]

/-- Prefix products of a `k`-periodic word:
`walkProd s (q k + r) = (walkProd s k)^q * walkProd s r`. -/
theorem walkProd_mul_add {M : Type} [Monoid M] (s : ℕ → M) (k : ℕ)
    (hper : ∀ i, s (i + k) = s i) (q r : ℕ) :
    walkProd s (q * k + r) = walkProd s k ^ q * walkProd s r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * k + r = k + (q * k + r) by ring, walkProd_add_period s k hper, ih,
      pow_succ', mul_assoc]

/-- `|G| = |Q| · |ker φ|` for a surjective homomorphism of finite groups. -/
theorem card_eq_card_mul_card_ker {G Q : Type} [Group G] [Group Q] [Fintype G] [Fintype Q]
    (φ : G →* Q) (hφ : Function.Surjective φ) :
    Fintype.card G = Fintype.card Q * Nat.card φ.ker := by
  have h1 := φ.ker.card_mul_index
  rw [Subgroup.index_ker, φ.range_eq_top_of_surjective hφ, Subgroup.card_top] at h1
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← h1, mul_comm]

/-- **Factor Group Lemma** (KMMMS arXiv:1009.5795v3 Cor. 2.8; Ghaderpour-Morris arXiv:1111.6216v1
Lemma 2.4), with the quotient `G/N` read through a surjective homomorphism `φ` with kernel `N`:
a `|Q|`-periodic word whose image is a Hamiltonian cycle of the quotient and whose period product
has order `|ker φ|` is a Hamiltonian label word of `mulCayley S` on `G`. -/
theorem factor_group_lemma {G Q : Type} [Group G] [Group Q] [Fintype G] [Fintype Q]
    (φ : G →* Q) (hφ : Function.Surjective φ) (S : Set G) (s : ℕ → G)
    (hS : ∀ i, i < Fintype.card Q → s i ∈ S ∨ (s i)⁻¹ ∈ S)
    (hper : ∀ i, s (i + Fintype.card Q) = s i)
    (hinj : ∀ i j, i < Fintype.card Q → j < Fintype.card Q →
      φ (walkProd s i) = φ (walkProd s j) → i = j)
    (hclose : φ (walkProd s (Fintype.card Q)) = 1)
    (hord : orderOf (walkProd s (Fintype.card Q)) = Nat.card φ.ker) :
    IsHamWord S s := by
  set k := Fintype.card Q with hk
  set w := walkProd s k with hw
  have hk0 : 0 < k := Fintype.card_pos
  have hm0 : 0 < orderOf w := orderOf_pos w
  have hcard : Fintype.card G = orderOf w * k := by
    rw [card_eq_card_mul_card_ker φ hφ, hord, mul_comm]
  have hdecomp : ∀ i, walkProd s i = w ^ (i / k) * walkProd s (i % k) := by
    intro i
    conv_lhs => rw [← Nat.div_add_mod' i k]
    exact walkProd_mul_add s k hper _ _
  have himage : ∀ i, φ (walkProd s i) = φ (walkProd s (i % k)) := by
    intro i
    rw [hdecomp, map_mul, map_pow, hclose, one_pow, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    have h := periodic_add_mul s k hper (i % k) (i / k)
    rw [Nat.mod_add_div' i k] at h
    rw [h]
    exact hS _ (Nat.mod_lt _ hk0)
  · rw [hcard, show orderOf w * k = orderOf w * k + 0 by rfl, walkProd_mul_add s k hper,
      pow_orderOf_eq_one, one_mul, walkProd_zero]
  · intro i j hi hj hij
    have hr : i % k = j % k :=
      hinj _ _ (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0) (by rw [← himage, ← himage, hij])
    rw [hdecomp i, hdecomp j, hr] at hij
    have hq := (pow_inj_mod).1 (mul_right_cancel hij)
    rw [hcard] at hi hj
    have hi' : i / k < orderOf w := (Nat.div_lt_iff_lt_mul hk0).2 hi
    have hj' : j / k < orderOf w := (Nat.div_lt_iff_lt_mul hk0).2 hj
    rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hq
    rw [← Nat.div_add_mod' i k, ← Nat.div_add_mod' j k, hq, hr]

/-- The Factor Group Lemma, conclusion as a Hamiltonian cycle of `mulCayley S` on `G`. -/
theorem factor_group_lemma_hasHamiltonianCycle {G Q : Type} [Group G] [Group Q] [Fintype G]
    [Fintype Q] [DecidableEq G] (φ : G →* Q) (hφ : Function.Surjective φ) (S : Set G)
    (s : ℕ → G) (hS : ∀ i, i < Fintype.card Q → s i ∈ S ∨ (s i)⁻¹ ∈ S)
    (hper : ∀ i, s (i + Fintype.card Q) = s i)
    (hinj : ∀ i j, i < Fintype.card Q → j < Fintype.card Q →
      φ (walkProd s i) = φ (walkProd s j) → i = j)
    (hclose : φ (walkProd s (Fintype.card Q)) = 1)
    (hord : orderOf (walkProd s (Fintype.card Q)) = Nat.card φ.ker)
    (h3 : 3 ≤ Fintype.card G) : HasHamiltonianCycle (mulCayley S) :=
  hasHamiltonianCycle_of_isHamWord (factor_group_lemma φ hφ S s hS hper hinj hclose hord) h3

end CayleyPGroupTimesTwo
