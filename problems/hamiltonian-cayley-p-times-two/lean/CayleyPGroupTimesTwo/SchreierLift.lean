import CayleyPGroupTimesTwo.SchreierWord

set_option autoImplicit false

/-!
# Schreier lift: one cover step by repetition

 climbs the chain `⟨x⟩ = H₀ ≤ H₁ ≤ ⋯ ≤ H_k = P` through the Schreier coset
graphs of `H_i × 1` in `G = P × ℤ₂`. This file proves the level step by repetition, with no
normality of `H` in `K` or in `P`: let `H ≤ K`, `|K| = n |H|`, and let `s` be an `m`-periodic
word whose prefix products `g_r = walkProd s r` (`r < m`) lie in pairwise distinct right cosets of
`K` and whose period product `w = walkProd s m` lies in `K`. If `w ^ d ∉ H` for `0 < d < n`,
then the prefix products `walkProd s (q m + r) = w ^ q g_r` (`q < n`, `r < m`) lie in pairwise
distinct right cosets of `H` (`schreier_lift_dist`): reduced modulo `K` they give `r = r'`, and
then `w ^ q (w ^ q')⁻¹ ∈ H` gives `q = q'`.

`schreier_lift_word` reads this in the coordinates of `hasHamiltonianCycle_of_schreier_word`,
and `hasHamiltonianCycle_of_schreier_lift` composes the two:
a Hamiltonian word of the Schreier graph of `K × 1` whose voltage has exact order `n` modulo
`H` (the hypotheses `w ^ d ∉ H`, `w ^ n ∈ H`), with the reach condition of `SchreierWord.lean` at
the level
`H`, gives a Hamiltonian cycle of `mulCayley S`. So the cover step by repetition needs exactly a
voltage condition over the (general non-central, non-normal) kernel `K / H`: the Factor Group
Lemma form, one level at a time. Uniform in `p`, `P`, `H`, `K` and the word.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- **Distinctness.** In any group, for subgroups `H ≤ K` and an `m`-periodic word `s`
whose prefix products `walkProd s r` (`r < m`) lie in distinct right cosets of `K` and whose
period product `w` lies in `K` with `w ^ d ∉ H` for `0 < d < n`, the prefix products
`walkProd s a` (`a < n m`) lie in distinct right cosets of `H`. No normality is assumed. -/
theorem schreier_lift_dist {M : Type} [Group M] (H K : Subgroup M) (hHK : H ≤ K)
    (s : ℕ → M) {m n : ℕ} (hper : ∀ i, s (i + m) = s i)
    (hdistK : ∀ i j, i < m → j < m → walkProd s i * (walkProd s j)⁻¹ ∈ K → i = j)
    (hwK : walkProd s m ∈ K)
    (hw : ∀ d, 0 < d → d < n → walkProd s m ^ d ∉ H) :
    ∀ a b, a < n * m → b < n * m → walkProd s a * (walkProd s b)⁻¹ ∈ H → a = b := by
  intro a b ha hb hab
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h] at ha
    · exact h
  have hdec : ∀ c, walkProd s c = walkProd s m ^ (c / m) * walkProd s (c % m) := by
    intro c
    conv_lhs => rw [← Nat.div_add_mod' c m]
    exact walkProd_mul_add s m hper _ _
  rw [hdec a, hdec b] at hab
  have hra : a % m < m := Nat.mod_lt _ hm
  have hrb : b % m < m := Nat.mod_lt _ hm
  have hqa : a / m < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ha)
  have hqb : b / m < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hb)
  have hwpow : ∀ q : ℕ, walkProd s m ^ q ∈ K := fun q => K.pow_mem hwK q
  have hK : walkProd s (a % m) * (walkProd s (b % m))⁻¹ ∈ K := by
    have := K.mul_mem (K.mul_mem (K.inv_mem (hwpow (a / m))) (hHK hab)) (hwpow (b / m))
    convert this using 1
    group
  have hr : a % m = b % m := hdistK _ _ hra hrb hK
  rw [hr] at hab
  have hq : walkProd s m ^ (a / m) * (walkProd s m ^ (b / m))⁻¹ ∈ H := by
    convert hab using 1
    group
  have hqq : a / m = b / m := by
    rcases lt_trichotomy (a / m) (b / m) with h | h | h
    · exfalso
      apply hw (b / m - a / m) (Nat.sub_pos_of_lt h) (lt_of_le_of_lt (Nat.sub_le _ _) hqb)
      rw [pow_sub _ h.le]
      have := H.inv_mem hq
      rwa [mul_inv_rev, inv_inv] at this
    · exact h
    · exfalso
      apply hw (a / m - b / m) (Nat.sub_pos_of_lt h) (lt_of_le_of_lt (Nat.sub_le _ _) hqa)
      rw [pow_sub _ h.le]
      exact hq
  calc a = a / m * m + a % m := (Nat.div_add_mod' a m).symm
    _ = b / m * m + b % m := by rw [hqq, hr]
    _ = b := Nat.div_add_mod' b m

/-- **In the coordinates of the Schreier word.** For subgroups `H ≤ K` of `P` and an
`m`-periodic word `s` of `P × ℤ₂` that runs once through the right cosets of `K × 1` with period
product `w` in `K × 1`, if `w.1 ^ d ∉ H` for `0 < d < n`, then `s` read with period `n m` runs
once through the right cosets of `H × 1`, and its product is `w ^ n`. -/
theorem schreier_lift_word {P : Type} [Group P] (H K : Subgroup P) (hHK : H ≤ K)
    (s : ℕ → P × C2) {m n : ℕ} (hper : ∀ i, s (i + m) = s i)
    (hdistK : ∀ i j, i < m → j < m →
      (walkProd s i * (walkProd s j)⁻¹).1 ∈ K → (walkProd s i * (walkProd s j)⁻¹).2 = 1 →
        i = j)
    (hcloseK1 : (walkProd s m).1 ∈ K) (hcloseK2 : (walkProd s m).2 = 1)
    (hw : ∀ d, 0 < d → d < n → (walkProd s m).1 ^ d ∉ H) :
    (∀ i j, i < n * m → j < n * m →
      (walkProd s i * (walkProd s j)⁻¹).1 ∈ H → (walkProd s i * (walkProd s j)⁻¹).2 = 1 →
        i = j) ∧
    walkProd s (n * m) = walkProd s m ^ n := by
  have hmemH : ∀ g : P × C2, g ∈ H.prod (⊥ : Subgroup C2) ↔ g.1 ∈ H ∧ g.2 = 1 := by
    intro g
    rw [Subgroup.mem_prod, Subgroup.mem_bot]
  have hmemK : ∀ g : P × C2, g ∈ K.prod (⊥ : Subgroup C2) ↔ g.1 ∈ K ∧ g.2 = 1 := by
    intro g
    rw [Subgroup.mem_prod, Subgroup.mem_bot]
  have hHK' : H.prod (⊥ : Subgroup C2) ≤ K.prod ⊥ := fun g hg =>
    (hmemK g).2 ⟨hHK ((hmemH g).1 hg).1, ((hmemH g).1 hg).2⟩
  refine ⟨?_, ?_⟩
  · intro i j hi hj h1 h2
    refine schreier_lift_dist (H.prod ⊥) (K.prod ⊥) hHK' s hper ?_ ?_ ?_ i j hi hj
      ((hmemH _).2 ⟨h1, h2⟩)
    · intro i' j' hi' hj' h
      exact hdistK i' j' hi' hj' ((hmemK _).1 h).1 ((hmemK _).1 h).2
    · exact (hmemK _).2 ⟨hcloseK1, hcloseK2⟩
    · intro d hd0 hdn h
      apply hw d hd0 hdn
      have := ((hmemH _).1 h).1
      rwa [Prod.pow_fst] at this
  · have := walkProd_mul_add s m hper n 0
    simpa using this

/-- **The level step by repetition.** Let `p` be an odd prime, `P` a finite `p`-group,
`(x, ζ) ∈ S`, `H ≤ K ≤ P` with `|K| = n |H|` and `2 |P| = m |K|`, and `s` an `m`-periodic word with
labels in `S ∪ S⁻¹` that runs once through the right cosets of `K × 1` and closes in `K × 1` with
voltage `w`. If `w.1` has exact order `n` modulo `H` (`w.1 ^ d ∉ H` for `0 < d < n`,
`w.1 ^ n ∈ H`) and the reach condition holds at the level `H` for the period `n m`,
then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_schreier_lift {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (H K : Subgroup P) (hHK : H ≤ K)
    (h3 : 3 ≤ 2 * Nat.card P) {m n : ℕ} (hm0 : 0 < m) (hn0 : 0 < n)
    (hcardK : 2 * Nat.card P = m * Nat.card K) (hcardHK : Nat.card K = n * Nat.card H)
    (s : ℕ → P × C2) (hper : ∀ i, s (i + m) = s i)
    (hs : ∀ j, j < m → s j ∈ S ∨ (s j)⁻¹ ∈ S)
    (hdistK : ∀ i j, i < m → j < m →
      (walkProd s i * (walkProd s j)⁻¹).1 ∈ K → (walkProd s i * (walkProd s j)⁻¹).2 = 1 →
        i = j)
    (hcloseK1 : (walkProd s m).1 ∈ K) (hcloseK2 : (walkProd s m).2 = 1)
    (hw : ∀ d, 0 < d → d < n → (walkProd s m).1 ^ d ∉ H) (hwn : (walkProd s m).1 ^ n ∈ H)
    (hgen : H ≤ Subgroup.closure
      {g | g = (walkProd s (n * m)).1 ∨ ∃ i, i < n * m ∧
        (s i = ((x, zeta) : P × C2) ∨ s i = ((x, zeta) : P × C2)⁻¹) ∧
          (walkProd s i).1 * x * ((walkProd s i).1)⁻¹ ∈ H ∧
          g = (walkProd s i).1 * x * ((walkProd s i).1)⁻¹}) :
    HasHamiltonianCycle (mulCayley S) := by
  obtain ⟨hdist, hprod⟩ := schreier_lift_word H K hHK s hper hdistK hcloseK1 hcloseK2 hw
  refine hasHamiltonianCycle_of_schreier_word hp2 hP S x hx H h3 (Nat.mul_pos hn0 hm0) ?_ s ?_
    hdist ?_ ?_ hgen
  · rw [hcardK, hcardHK]
    ring
  · intro j _
    have h := periodic_add_mul s m hper (j % m) (j / m)
    rw [Nat.mod_add_div' j m] at h
    rw [h]
    exact hs _ (Nat.mod_lt _ hm0)
  · rw [hprod, Prod.pow_fst]
    exact hwn
  · rw [hprod, Prod.pow_snd, hcloseK2, one_pow]

end CayleyPGroupTimesTwo
