import CayleyPGroupTimesTwo.FactorGroup
import CayleyPGroupTimesTwo.Sanity

set_option autoImplicit false

/-!
# Lifting Hamiltonian cycles from `P` to `P × ℤ₂`

`G = P × ℤ₂`, `π = Prod.fst : G → P`, `z = (1, ζ)` the central involution. For every finite group
`P` (no `p`-group hypothesis is used in this file):

* **R2** `parity_lift`: a Hamiltonian label word `t` of `Cay(P; ·)` with lifts `(t i, c i)` in
  `S ∪ S⁻¹` whose second coordinates multiply to `ζ` (an odd number of odd lifts) gives a
  Hamiltonian label word of `mulCayley S` on `P × ℤ₂`: the doubled lift `(s_1, ..., s_n)^2`
  (through the Factor Group Lemma with `φ = π`, `ker π = 1 × ℤ₂`).
* `exists_lift_word`: a Hamiltonian cycle of `Cay(P; π(S))` gives a Hamiltonian label word of `P`
  together with lifts in `S ∪ S⁻¹`.
* **R2a** `hasHamiltonianCycle_of_all_odd`: if `|P|` is odd, every element of `S` has second
  coordinate `ζ`, and `Cay(P; π(S))` has a Hamiltonian cycle, then `mulCayley S` has one.
* **R2b** `hasHamiltonianCycle_of_mem_z`: if `z ∈ S`, `|P × ℤ₂| ≥ 3` and `Cay(P; π(S))` has a
  Hamiltonian cycle, then `mulCayley S` has one (the twisted prism: a lifted Hamiltonian path of
  `P`, the edge `z`, the reversed lift on the other sheet, the edge `z`). Only a Hamiltonian path
  of `Cay(P; π(S))` is used (`hasHamiltonianCycle_of_path_of_mem_z`).
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- The generator `ζ` of `ℤ₂ = Multiplicative (ZMod 2)`. -/
def zeta : C2 := Multiplicative.ofAdd 1

/-- `ζ ≠ 1`. Checked by `decide` on the fixed two-element group `C2` (a fixed object, not a
family). -/
theorem zeta_ne_one : zeta ≠ 1 := by decide

/-- `ζ² = 1`. Checked by `decide` on the fixed two-element group `C2`. -/
theorem zeta_mul_zeta : zeta * zeta = 1 := by decide

/-- Every element of `ℤ₂` is `1` or `ζ`. Checked by `decide` on the fixed two-element group
`C2`. -/
theorem C2_eq_one_or_zeta : ∀ x : C2, x = 1 ∨ x = zeta := by decide

/-- An element of `ℤ₂` other than `1` has order two. -/
theorem orderOf_C2_of_ne_one {x : C2} (hx : x ≠ 1) : orderOf x = 2 := by
  have hz : x = zeta := (C2_eq_one_or_zeta x).resolve_left hx
  subst hz
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by rw [pow_two, zeta_mul_zeta]) zeta_ne_one

/-- `ζ^n = ζ` for odd `n`. -/
theorem zeta_pow_odd {n : ℕ} (hn : Odd n) : zeta ^ n = zeta := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_succ, pow_mul, pow_two, zeta_mul_zeta, one_pow, one_mul]

/-- Prefix products depend only on the labels before the index. -/
theorem walkProd_congr {M : Type} [Monoid M] {s s' : ℕ → M} {i : ℕ}
    (h : ∀ j, j < i → s j = s' j) : walkProd s i = walkProd s' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walkProd_succ, walkProd_succ, ih (fun j hj => h j (by omega)), h i (by omega)]

/-- Prefix products of a pair word are pairs of prefix products. -/
theorem walkProd_pair {A B : Type} [Monoid A] [Monoid B] (a : ℕ → A) (b : ℕ → B) (i : ℕ) :
    walkProd (fun j => (a j, b j)) i = (walkProd a i, walkProd b i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [walkProd_succ, ih, walkProd_succ, walkProd_succ, Prod.mk_mul_mk]

/-- Prefix products of a constant word. -/
theorem walkProd_const {M : Type} [Monoid M] (x : M) (i : ℕ) :
    walkProd (fun _ => x) i = x ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [walkProd_succ, ih, pow_succ]

/-- `|ker π| = 2` for the projection `π : P × ℤ₂ → P`. -/
theorem card_ker_fst (P : Type) [Group P] [Finite P] :
    Nat.card (MonoidHom.fst P C2).ker = 2 := by
  have := Fintype.ofFinite P
  have h := card_eq_card_mul_card_ker (MonoidHom.fst P C2) Prod.fst_surjective
  rw [card_prod_C2, mul_comm] at h
  exact (Nat.eq_of_mul_eq_mul_left Fintype.card_pos h).symm

/-- **R2 (parity reduction).** A Hamiltonian label word `t` of a Cayley graph on `P` with lifts
`(t i, c i) ∈ S ∪ S⁻¹` whose parities multiply to `ζ` gives a Hamiltonian label word of
`mulCayley S` on `P × ℤ₂` (the lifted word repeated twice). -/
theorem parity_lift {P : Type} [Group P] [Fintype P] (S : Set (P × C2)) (t : ℕ → P)
    (c : ℕ → C2) (hclose : walkProd t (Fintype.card P) = 1)
    (hinj : ∀ i j, i < Fintype.card P → j < Fintype.card P →
      walkProd t i = walkProd t j → i = j)
    (hS : ∀ i, i < Fintype.card P → (t i, c i) ∈ S ∨ (t i, c i)⁻¹ ∈ S)
    (hodd : walkProd c (Fintype.card P) ≠ 1) :
    ∃ s : ℕ → P × C2, IsHamWord S s := by
  set n := Fintype.card P with hn
  have hn0 : 0 < n := Fintype.card_pos
  let s : ℕ → P × C2 := fun i => (t (i % n), c (i % n))
  have hlow : ∀ i, i ≤ n → walkProd s i = (walkProd t i, walkProd c i) := by
    intro i hi
    rw [← walkProd_pair]
    refine walkProd_congr (fun j hj => ?_)
    simp only [s, Nat.mod_eq_of_lt (show j < n by omega)]
  have hcardQ : Fintype.card P = n := rfl
  refine ⟨s, factor_group_lemma (MonoidHom.fst P C2) Prod.fst_surjective S s ?_ ?_ ?_ ?_ ?_⟩
  · intro i hi
    have hi' : i < n := hi
    simp only [s]
    rw [Nat.mod_eq_of_lt hi']
    exact hS i hi
  · intro i
    change (t ((i + n) % n), c ((i + n) % n)) = (t (i % n), c (i % n))
    rw [Nat.add_mod_right]
  · intro i j hi hj hij
    rw [hlow i hi.le, hlow j hj.le] at hij
    exact hinj i j hi hj hij
  · rw [hlow n le_rfl]
    exact hclose
  · rw [hlow n le_rfl, hclose, card_ker_fst, Prod.orderOf_mk, orderOf_one,
      orderOf_C2_of_ne_one hodd]
    rfl

/-- A Hamiltonian cycle of `Cay(P; π(S))` gives a Hamiltonian label word of `P` with lifts of
its labels in `S ∪ S⁻¹`. -/
theorem exists_lift_word {P : Type} [Group P] [Fintype P] [DecidableEq P]
    (S : Set (P × C2)) (h : HasHamiltonianCycle (mulCayley (Prod.fst '' S))) :
    ∃ t : ℕ → P, ∃ c : ℕ → C2, IsHamWord (Prod.fst '' S) t ∧
      ∀ i, i < Fintype.card P → (t i, c i) ∈ S ∨ (t i, c i)⁻¹ ∈ S := by
  obtain ⟨t, ht⟩ := exists_isHamWord_of_hasHamiltonianCycle h
  have hlift : ∀ i, ∃ e : C2, i < Fintype.card P → (t i, e) ∈ S ∨ (t i, e)⁻¹ ∈ S := by
    intro i
    by_cases hi : i < Fintype.card P
    · rcases ht.mem i hi with ⟨x, hx, hxt⟩ | ⟨x, hx, hxt⟩
      · exact ⟨x.2, fun _ => Or.inl (by rw [← hxt]; exact hx)⟩
      · refine ⟨x.2⁻¹, fun _ => Or.inr ?_⟩
        have : ((t i, x.2⁻¹) : P × C2)⁻¹ = x := by
          rw [Prod.inv_mk, inv_inv, ← hxt]
        rw [this]
        exact hx
    · exact ⟨1, fun h => absurd h hi⟩
  choose c hc using hlift
  exact ⟨t, c, ht, fun i hi => hc i hi⟩

/-- **R2a (all generators odd).** If `|P|` is odd, every element of `S` has second coordinate
`ζ`, and `Cay(P; π(S))` has a Hamiltonian cycle, then `mulCayley S` on `P × ℤ₂` has one. -/
theorem hasHamiltonianCycle_of_all_odd {P : Type} [Group P] [Fintype P] [DecidableEq P]
    (S : Set (P × C2)) (hodd : Odd (Fintype.card P)) (hS : ∀ x ∈ S, x.2 = zeta)
    (h : HasHamiltonianCycle (mulCayley (Prod.fst '' S))) :
    HasHamiltonianCycle (mulCayley S) := by
  obtain ⟨t, c, ht, hc⟩ := exists_lift_word S h
  have hcz : ∀ i, i < Fintype.card P → c i = zeta := by
    intro i hi
    rcases hc i hi with h1 | h1
    · exact hS _ h1
    · have := hS _ h1
      rw [Prod.snd_inv] at this
      rw [← inv_inv (c i), this]
      rfl
  have hprod : walkProd c (Fintype.card P) = zeta := by
    rw [walkProd_congr (s' := fun _ => zeta) hcz, walkProd_const, zeta_pow_odd hodd]
  obtain ⟨s, hs⟩ := parity_lift S t c ht.close ht.inj hc (by rw [hprod]; exact zeta_ne_one)
  refine hasHamiltonianCycle_of_isHamWord hs ?_
  rw [card_prod_C2]
  obtain ⟨k, hk⟩ := hodd
  have h2 : Fintype.card P ≠ 1 := by
    intro h1
    -- `|P| = 1` with a Hamiltonian cycle on `P` is impossible
    obtain ⟨a, p, hp⟩ := h
    have := hp.length_eq
    have := hp.isCycle.three_le_length
    omega
  omega

/-- A label `ℓ ≠ 1` with `ℓ ∈ S ∪ S⁻¹` joins `u` and `u * ℓ` in `mulCayley S`. -/
theorem adj_mul_label {M : Type} [Group M] {S : Set M} (u ℓ : M) (hℓ : ℓ ∈ S ∨ ℓ⁻¹ ∈ S)
    (h1 : ℓ ≠ 1) : (mulCayley S).Adj u (u * ℓ) := by
  rw [mulCayley_adj]
  refine ⟨fun h => h1 ?_, ?_⟩
  · exact (mul_eq_left.1 h.symm)
  · simpa [mul_assoc] using hℓ

/-- **R2b, path form (twisted prism).** If `z = (1, ζ) ∈ S`, `|P| ≥ 2`, and `t` is the label word
of a Hamiltonian path of `P` (prefix products distinct for `i < |P|`) whose labels lift to
`(t j, c j) ∈ S ∪ S⁻¹`, then `mulCayley S` on `P × ℤ₂` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_path_of_mem_z {P : Type} [Group P] [Fintype P] [DecidableEq P]
    (S : Set (P × C2)) (hz : ((1 : P), zeta) ∈ S) (h2 : 2 ≤ Fintype.card P) (t : ℕ → P)
    (c : ℕ → C2)
    (hinj : ∀ i j, i < Fintype.card P → j < Fintype.card P →
      walkProd t i = walkProd t j → i = j)
    (hS : ∀ j, j + 1 < Fintype.card P → (t j, c j) ∈ S ∨ (t j, c j)⁻¹ ∈ S) :
    HasHamiltonianCycle (mulCayley S) := by
  set n := Fintype.card P with hn
  have hcard : Fintype.card (P × C2) = 2 * n := card_prod_C2 P
  let f : ℕ → P × C2 := fun i =>
    if i < n then (walkProd t i, walkProd c i)
    else if i < 2 * n then (walkProd t (2 * n - 1 - i), walkProd c (2 * n - 1 - i) * zeta)
    else (1, 1)
  have hf1 : ∀ i, i < n → f i = (walkProd t i, walkProd c i) := fun i hi => if_pos hi
  have hf2 : ∀ i, n ≤ i → i < 2 * n →
      f i = (walkProd t (2 * n - 1 - i), walkProd c (2 * n - 1 - i) * zeta) := by
    intro i hi1 hi2
    simp only [f, if_neg (show ¬ i < n by omega), if_pos hi2]
  have hf3 : f (2 * n) = (1, 1) := by
    simp only [f, if_neg (show ¬ 2 * n < n by omega), if_neg (lt_irrefl _)]
  have hlab : ∀ j, j + 1 < n → (t j, c j) ≠ 1 := by
    intro j hj h
    have ht1 : t j = 1 := congrArg Prod.fst h
    have := hinj j (j + 1) (by omega) hj (by rw [walkProd_succ, ht1, mul_one])
    omega
  have hz1 : ((1 : P), zeta) ≠ 1 := fun h => zeta_ne_one (congrArg Prod.snd h)
  have hzS : ((1 : P), zeta) ∈ S ∨ ((1 : P), zeta)⁻¹ ∈ S := Or.inl hz
  refine hasHamiltonianCycle_of_cyclic _ f (by omega) ?_ ?_ ?_
  · rw [hcard, hf3, hf1 0 (by omega)]
    rfl
  · intro i j hi hj hij
    rw [hcard] at hi hj
    rcases lt_or_ge i n with hi' | hi' <;> rcases lt_or_ge j n with hj' | hj'
    · rw [hf1 i hi', hf1 j hj'] at hij
      exact hinj i j hi' hj' (congrArg Prod.fst hij)
    · rw [hf1 i hi', hf2 j hj' hj] at hij
      have he := hinj i (2 * n - 1 - j) hi' (by omega) (congrArg Prod.fst hij)
      have h2' := congrArg Prod.snd hij
      simp only at h2'
      rw [he] at h2'
      exact absurd (mul_eq_left.1 h2'.symm) zeta_ne_one
    · rw [hf2 i hi' hi, hf1 j hj'] at hij
      have he := hinj (2 * n - 1 - i) j (by omega) hj' (congrArg Prod.fst hij)
      have h2' := congrArg Prod.snd hij
      simp only at h2'
      rw [he] at h2'
      exact absurd (mul_eq_left.1 h2') zeta_ne_one
    · rw [hf2 i hi' hi, hf2 j hj' hj] at hij
      have := hinj (2 * n - 1 - i) (2 * n - 1 - j) (by omega) (by omega)
        (congrArg Prod.fst hij)
      omega
  · intro i hi
    rw [hcard] at hi
    rcases lt_or_ge (i + 1) n with h1 | h1
    · rw [hf1 i (by omega), hf1 (i + 1) h1]
      have := adj_mul_label (walkProd t i, walkProd c i) (t i, c i) (hS i h1) (hlab i h1)
      simpa using this
    · rcases eq_or_lt_of_le h1 with h1 | h1
      · rw [hf1 i (by omega), hf2 (i + 1) (by omega) (by omega),
          show 2 * n - 1 - (i + 1) = i by omega]
        have := adj_mul_label (walkProd t i, walkProd c i) _ hzS hz1
        simpa using this
      · rcases lt_or_ge (i + 1) (2 * n) with h3 | h3
        · set j := 2 * n - 2 - i with hj
          rw [hf2 i (by omega) hi, hf2 (i + 1) (by omega) h3,
            show 2 * n - 1 - i = j + 1 by omega, show 2 * n - 1 - (i + 1) = j by omega]
          have := adj_mul_label (walkProd t j, walkProd c j * zeta) (t j, c j)
            (hS j (by omega)) (hlab j (by omega))
          have he : (walkProd t j, walkProd c j * zeta) * (t j, c j) =
              (walkProd t (j + 1), walkProd c (j + 1) * zeta) := by
            rw [Prod.mk_mul_mk, walkProd_succ, walkProd_succ, mul_right_comm (walkProd c j)]
          rw [he] at this
          exact this.symm
        · have hi2 : i = 2 * n - 1 := by omega
          rw [hf2 i (by omega) hi, show i + 1 = 2 * n by omega, hf3,
            show 2 * n - 1 - i = 0 by omega]
          have := adj_mul_label ((1 : P), zeta) _ hzS hz1
          simpa [zeta_mul_zeta] using this

/-- **R2b (`z ∈ S`).** If `z = (1, ζ) ∈ S`, `|P × ℤ₂| ≥ 3` and `Cay(P; π(S))` has a Hamiltonian
cycle, then `mulCayley S` on `P × ℤ₂` has one. -/
theorem hasHamiltonianCycle_of_mem_z {P : Type} [Group P] [Fintype P] [DecidableEq P]
    (S : Set (P × C2)) (hz : ((1 : P), zeta) ∈ S) (h3 : 3 ≤ Fintype.card (P × C2))
    (h : HasHamiltonianCycle (mulCayley (Prod.fst '' S))) :
    HasHamiltonianCycle (mulCayley S) := by
  obtain ⟨t, c, ht, hc⟩ := exists_lift_word S h
  rw [card_prod_C2] at h3
  exact hasHamiltonianCycle_of_path_of_mem_z S hz (by omega) t c ht.inj
    (fun j hj => hc j (by omega))

end CayleyPGroupTimesTwo
