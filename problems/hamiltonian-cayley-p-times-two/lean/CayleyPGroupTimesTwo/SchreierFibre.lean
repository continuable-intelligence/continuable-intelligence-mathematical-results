import CayleyPGroupTimesTwo.SchreierSwitch

set_option autoImplicit false

/-!
# Schreier fibre: the cover step for every walk of the base

`SchreierSwitch.lean` treats lifts written against a periodic base word, step by step. A
Hamiltonian cycle of the cover `Sch(H \ M)` may instead project to any closed walk of the base
`Sch(K \ M)`: it may stay on a base vertex for a run of loop labels, or leave the base word.
This file records such a word `t` by its base track `ρ` (the base vertex of every prefix) and
a transversal `g` of the base vertices, and reads the lift through the transitions
`fibreTrans g ρ t a = g (ρ a) * t a * (g (ρ (a + 1)))⁻¹`.

* `walkProd_eq_fibreTrans_mul`: with `g (ρ 0) = 1`,
  `walkProd t a = walkProd (fibreTrans g ρ t) a * g (ρ a)`; the potential of a prefix over its
  base vertex is the product of the transitions (a loop run of values `δ` adds `δ` per letter).
* `schreier_fibre_dist_iff`: when every potential lies in `K`,
  the prefixes run once through the right cosets of `H` iff on every base vertex the
  potentials are distinct modulo `H`. With `H` normal of index `p` in `K` and `p` visits per
  vertex this says that the potentials (the loop runs) partition `K / H` on every fibre.
* `not_dist_of_fibreTrans_mem`: if every transition lies
  in `H` and some base vertex is visited twice, the prefixes are not distinct modulo `H`.
* `hasHamiltonianCycle_of_schreier_fibre`: the same in `G = P × ℤ₂` composed
  (`hasHamiltonianCycle_of_schreier_word`).

Uniform in the group, the subgroups, the transversal, the track and the word; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- The transition of a word `t` along its base track `ρ` with transversal `g` at position `a`:
`g (ρ a) * t a * (g (ρ (a + 1)))⁻¹`. For a loop at the base vertex `r` it is
`g r * t a * (g r)⁻¹`; for a step of the base word it is the switch element against that step. -/
def fibreTrans {M : Type} [Group M] (g : ℕ → M) (ρ : ℕ → ℕ) (t : ℕ → M) (a : ℕ) : M :=
  g (ρ a) * t a * (g (ρ (a + 1)))⁻¹

/-- With `g (ρ 0) = 1`, the prefix products of `t` are the prefix products of the
transitions times the transversal element of the current base vertex. -/
theorem walkProd_eq_fibreTrans_mul {M : Type} [Group M] (g : ℕ → M) (ρ : ℕ → ℕ) (t : ℕ → M)
    (hg0 : g (ρ 0) = 1) (a : ℕ) :
    walkProd t a = walkProd (fibreTrans g ρ t) a * g (ρ a) := by
  induction a with
  | zero => simp [hg0]
  | succ a ih =>
    rw [walkProd_succ, walkProd_succ (fibreTrans g ρ t), ih, fibreTrans]
    group

/-- **The fibre criterion.** In any group, let `H ≤ K`, `g i` (`i < m`) in distinct right
cosets of `K`, and `t` a word whose prefixes below `N` lie in `K * g (ρ a)` with `ρ a < m`. Then
the prefixes below `N` lie in distinct right cosets of `H` iff, on every base vertex, the
potentials `walkProd t a * (g (ρ a))⁻¹` are distinct modulo `H`. -/
theorem schreier_fibre_dist_iff {M : Type} [Group M] (H K : Subgroup M) (hHK : H ≤ K)
    (g : ℕ → M) (ρ : ℕ → ℕ) (t : ℕ → M) {m N : ℕ}
    (hdistK : ∀ i j, i < m → j < m → g i * (g j)⁻¹ ∈ K → i = j)
    (hρ : ∀ a, a < N → ρ a < m)
    (hK : ∀ a, a < N → walkProd t a * (g (ρ a))⁻¹ ∈ K) :
    (∀ a b, a < N → b < N → walkProd t a * (walkProd t b)⁻¹ ∈ H → a = b) ↔
      (∀ a b, a < N → b < N → ρ a = ρ b →
        walkProd t a * (g (ρ a))⁻¹ * (walkProd t b * (g (ρ b))⁻¹)⁻¹ ∈ H → a = b) := by
  constructor
  · intro h a b ha hb hr hab
    apply h a b ha hb
    have hX : walkProd t a * (walkProd t b)⁻¹ =
        walkProd t a * (g (ρ a))⁻¹ * (walkProd t b * (g (ρ b))⁻¹)⁻¹ := by
      rw [hr]
      group
    rw [hX]
    exact hab
  · intro h a b ha hb hab
    have hr : ρ a = ρ b := by
      apply hdistK _ _ (hρ a ha) (hρ b hb)
      have hX : g (ρ a) * (g (ρ b))⁻¹ =
          (walkProd t a * (g (ρ a))⁻¹)⁻¹ * (walkProd t a * (walkProd t b)⁻¹) *
            (walkProd t b * (g (ρ b))⁻¹) := by
        group
      rw [hX]
      exact K.mul_mem (K.mul_mem (K.inv_mem (hK a ha)) (hHK hab)) (hK b hb)
    apply h a b ha hb hr
    have hX : walkProd t a * (g (ρ a))⁻¹ * (walkProd t b * (g (ρ b))⁻¹)⁻¹ =
        walkProd t a * (walkProd t b)⁻¹ := by
      rw [hr]
      group
    rw [hX]
    exact hab

/-- **The obstruction law with loops.** If `g (ρ 0) = 1`, every transition below `N` lies
in `H`, and two distinct indices below `N` have the same base vertex, then the prefixes of `t`
below `N` are not in distinct right cosets of `H`. -/
theorem not_dist_of_fibreTrans_mem {M : Type} [Group M] (H : Subgroup M) (g : ℕ → M)
    (ρ : ℕ → ℕ) (t : ℕ → M) {N a b : ℕ} (hg0 : g (ρ 0) = 1)
    (hτ : ∀ i, i < N → fibreTrans g ρ t i ∈ H) (ha : a < N) (hb : b < N) (hab : a ≠ b)
    (hr : ρ a = ρ b) :
    ¬ ∀ a b, a < N → b < N → walkProd t a * (walkProd t b)⁻¹ ∈ H → a = b := by
  intro h
  apply hab
  apply h a b ha hb
  rw [walkProd_eq_fibreTrans_mul g ρ t hg0 a, walkProd_eq_fibreTrans_mul g ρ t hg0 b, hr]
  have hX : walkProd (fibreTrans g ρ t) a * g (ρ b) *
      (walkProd (fibreTrans g ρ t) b * g (ρ b))⁻¹ =
      walkProd (fibreTrans g ρ t) a * (walkProd (fibreTrans g ρ t) b)⁻¹ := by
    group
  rw [hX]
  exact H.mul_mem (walkProd_mem_of_lt H _ hτ a ha.le)
    (H.inv_mem (walkProd_mem_of_lt H _ hτ b hb.le))

/-- **The cover step for every walk of the base.** Let `p` be an odd prime, `P` a
finite `p`-group, `(x, ζ) ∈ S`, `H ≤ K ≤ P`, `|K| = n |H|`, `2 |P| = m |K|`, `g i` (`i < m`) in
distinct right cosets of `K × 1` with `g (ρ 0) = 1`, and `t` a word of length `n m` with labels in
`S ∪ S⁻¹` and base track `ρ` (`ρ a < m`, `ρ (n m) = ρ 0`) whose transitions lie in `K × 1`. If
the transition products separate the visits of every base vertex modulo `H × 1`, the full
transition product lies in `H × 1`, and the reach condition holds for `t` at the
level `H`, then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_schreier_fibre {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (H K : Subgroup P) (hHK : H ≤ K)
    (h3 : 3 ≤ 2 * Nat.card P) {m n : ℕ} (hm0 : 0 < m) (hn0 : 0 < n)
    (hcardK : 2 * Nat.card P = m * Nat.card K) (hcardHK : Nat.card K = n * Nat.card H)
    (g : ℕ → P × C2) (ρ : ℕ → ℕ) (t : ℕ → P × C2)
    (hdistK : ∀ i j, i < m → j < m → (g i * (g j)⁻¹).1 ∈ K → (g i * (g j)⁻¹).2 = 1 → i = j)
    (hg0 : g (ρ 0) = 1) (hρ : ∀ a, a < n * m → ρ a < m) (hρN : ρ (n * m) = ρ 0)
    (ht : ∀ j, j < n * m → t j ∈ S ∨ (t j)⁻¹ ∈ S)
    (hτK : ∀ a, a < n * m → (fibreTrans g ρ t a).1 ∈ K ∧ (fibreTrans g ρ t a).2 = 1)
    (hfib : ∀ a b, a < n * m → b < n * m → ρ a = ρ b →
      (walkProd (fibreTrans g ρ t) a * (walkProd (fibreTrans g ρ t) b)⁻¹).1 ∈ H →
        (walkProd (fibreTrans g ρ t) a * (walkProd (fibreTrans g ρ t) b)⁻¹).2 = 1 → a = b)
    (hclose1 : (walkProd (fibreTrans g ρ t) (n * m)).1 ∈ H)
    (hclose2 : (walkProd (fibreTrans g ρ t) (n * m)).2 = 1)
    (hgen : H ≤ Subgroup.closure
      {y | y = (walkProd t (n * m)).1 ∨ ∃ i, i < n * m ∧
        (t i = ((x, zeta) : P × C2) ∨ t i = ((x, zeta) : P × C2)⁻¹) ∧
          (walkProd t i).1 * x * ((walkProd t i).1)⁻¹ ∈ H ∧
          y = (walkProd t i).1 * x * ((walkProd t i).1)⁻¹}) :
    HasHamiltonianCycle (mulCayley S) := by
  have hmemH : ∀ y : P × C2, y ∈ H.prod (⊥ : Subgroup C2) ↔ y.1 ∈ H ∧ y.2 = 1 := by
    intro y
    rw [Subgroup.mem_prod, Subgroup.mem_bot]
  have hmemK : ∀ y : P × C2, y ∈ K.prod (⊥ : Subgroup C2) ↔ y.1 ∈ K ∧ y.2 = 1 := by
    intro y
    rw [Subgroup.mem_prod, Subgroup.mem_bot]
  have hHK' : H.prod (⊥ : Subgroup C2) ≤ K.prod ⊥ := fun y hy =>
    (hmemK y).2 ⟨hHK ((hmemH y).1 hy).1, ((hmemH y).1 hy).2⟩
  have hk : ∀ a, walkProd t a * (g (ρ a))⁻¹ = walkProd (fibreTrans g ρ t) a := by
    intro a
    rw [walkProd_eq_fibreTrans_mul g ρ t hg0 a]
    group
  have hK' : ∀ a, a < n * m → walkProd t a * (g (ρ a))⁻¹ ∈ K.prod (⊥ : Subgroup C2) := by
    intro a ha
    rw [hk a]
    exact walkProd_mem_of_lt (K.prod ⊥) _ (fun i hi => (hmemK _).2 (hτK i hi)) a ha.le
  have hdist := (schreier_fibre_dist_iff (H.prod ⊥) (K.prod ⊥) hHK' g ρ t
    (fun i j hi hj h => hdistK i j hi hj ((hmemK _).1 h).1 ((hmemK _).1 h).2) hρ hK').2
    (fun a b ha hb hr h => by
      rw [hk a, hk b] at h
      exact hfib a b ha hb hr ((hmemH _).1 h).1 ((hmemH _).1 h).2)
  have hcloseT : walkProd t (n * m) ∈ H.prod (⊥ : Subgroup C2) := by
    rw [walkProd_eq_fibreTrans_mul g ρ t hg0 (n * m), hρN, hg0, mul_one]
    exact (hmemH _).2 ⟨hclose1, hclose2⟩
  refine hasHamiltonianCycle_of_schreier_word hp2 hP S x hx H h3 (Nat.mul_pos hn0 hm0) ?_ t ht
    (fun i j hi hj h1 h2 => hdist i j hi hj ((hmemH _).2 ⟨h1, h2⟩))
    ((hmemH _).1 hcloseT).1 ((hmemH _).1 hcloseT).2 hgen
  rw [hcardK, hcardHK]
  ring

end CayleyPGroupTimesTwo
