import CayleyPGroupTimesTwo.SchreierLift

set_option autoImplicit false

/-!
# Schreier switch: the cover step by switches

The lift step (file `SchreierLift.lean`) lifts an `m`-periodic Hamiltonian word of the
Schreier coset graph of `K × 1` to the cover `H × 1` by repetition; it is void when the voltage
`w = walkProd s m` already lies in `H`. This file treats every lift `t` of length `n m` at once,
written against the periodic base word `s` by its switch elements
`c i = walkProd s i * t i * (walkProd s (i + 1))⁻¹` (`switchElt`).

* `walkProd_eq_switch_mul` (any group): `walkProd t a = walkProd c a * walkProd s a`.
* `schreier_switch_dist` (any group): if `H ≤ K`, `H` is normal in `K`, the base prefixes
  `r < m` lie in distinct right cosets of `K`, `w ∈ H`, every switch element lies in `K`
  (endpoint-preserving switches) and the switch potentials `walkProd c a` separate the copies
  `a ≡ b (mod m)` modulo `H`, then the prefixes of `t` lie in distinct right cosets of `H`.
* `hasHamiltonianCycle_of_schreier_switch`: the same in `G = P × ℤ₂` composed
  (`hasHamiltonianCycle_of_schreier_word`); the lift closes in `H × 1` iff the switch product does.
* `not_dist_of_switch_mem` (obstruction law): if every switch element of the first period lies in
  `H` (the `K / H`-valued functional of the switches vanishes) and `w ∈ H`, the prefixes at `0` and
  `m` share a right coset of `H`, so no such lift runs once through the cosets of `H` (`n ≥ 2`).

Uniform in the group, the subgroups and the words; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- The switch element of a word `t` against a base word `s` at position `i`:
`walkProd s i * t i * (walkProd s (i + 1))⁻¹`. It lies in a subgroup `K` exactly when the step
`t i` from any point of `K * walkProd s i` ends in the same right coset of `K` as `s i`. -/
def switchElt {M : Type} [Group M] (s t : ℕ → M) (i : ℕ) : M :=
  walkProd s i * t i * (walkProd s (i + 1))⁻¹

/-- The prefix products of `t` are those of `s` multiplied on the left by the
prefix products of the switch elements. -/
theorem walkProd_eq_switch_mul {M : Type} [Group M] (s t : ℕ → M) (a : ℕ) :
    walkProd t a = walkProd (switchElt s t) a * walkProd s a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [walkProd_succ, walkProd_succ (switchElt s t), ih, switchElt]
    group

/-- Prefix products of a word whose first `L` letters lie in a subgroup stay in it up to `L`. -/
theorem walkProd_mem_of_lt {M : Type} [Group M] (K : Subgroup M) (c : ℕ → M) {L : ℕ}
    (hc : ∀ i, i < L → c i ∈ K) : ∀ a, a ≤ L → walkProd c a ∈ K := by
  intro a
  induction a with
  | zero => intro _; simp [K.one_mem]
  | succ a ih =>
    intro ha
    rw [walkProd_succ]
    exact K.mul_mem (ih (by omega)) (hc a (by omega))

/-- **Distinctness.** In any group, let `H ≤ K` with `H` normal in `K`, `s` an
`m`-periodic word whose prefixes `r < m` lie in distinct right cosets of `K` and whose period
product lies in `H`, and `t` a word whose switch elements against `s` lie in `K` for
`i < n m`. If the switch potentials `walkProd c a` of indices `a ≡ b (mod m)` below `n m` are
distinct modulo `H`, then the prefixes of `t` below `n m` lie in distinct right cosets of `H`. -/
theorem schreier_switch_dist {M : Type} [Group M] (H K : Subgroup M) (hHK : H ≤ K)
    (hnorm : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H)
    (s t : ℕ → M) {m n : ℕ} (hper : ∀ i, s (i + m) = s i)
    (hdistK : ∀ i j, i < m → j < m → walkProd s i * (walkProd s j)⁻¹ ∈ K → i = j)
    (hwH : walkProd s m ∈ H)
    (hcK : ∀ i, i < n * m → switchElt s t i ∈ K)
    (hfib : ∀ a b, a < n * m → b < n * m → a % m = b % m →
      walkProd (switchElt s t) a * (walkProd (switchElt s t) b)⁻¹ ∈ H → a = b) :
    ∀ a b, a < n * m → b < n * m → walkProd t a * (walkProd t b)⁻¹ ∈ H → a = b := by
  intro a b ha hb hab
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h] at ha
    · exact h
  set C := walkProd (switchElt s t) with hC
  set w := walkProd s m with hw
  have hdec : ∀ c, walkProd s c = w ^ (c / m) * walkProd s (c % m) := by
    intro c
    conv_lhs => rw [← Nat.div_add_mod' c m]
    exact walkProd_mul_add s m hper _ _
  have hCa : C a ∈ K := walkProd_mem_of_lt K _ hcK a ha.le
  have hCb : C b ∈ K := walkProd_mem_of_lt K _ hcK b hb.le
  have hwK : ∀ q : ℕ, w ^ q ∈ K := fun q => K.pow_mem (hHK hwH) q
  have hwH' : ∀ q : ℕ, w ^ q ∈ H := fun q => H.pow_mem hwH q
  rw [walkProd_eq_switch_mul s t a, walkProd_eq_switch_mul s t b, hdec a, hdec b] at hab
  -- the residues agree: reduce modulo `K`
  have hr : a % m = b % m := by
    apply hdistK _ _ (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
    have hE := hHK hab
    have hX : walkProd s (a % m) * (walkProd s (b % m))⁻¹ =
        (C a * w ^ (a / m))⁻¹ *
          (C a * (w ^ (a / m) * walkProd s (a % m)) *
            (C b * (w ^ (b / m) * walkProd s (b % m)))⁻¹) * (C b * w ^ (b / m)) := by
      group
    rw [hX]
    exact K.mul_mem (K.mul_mem (K.inv_mem (K.mul_mem hCa (hwK _))) hE)
      (K.mul_mem hCb (hwK _))
  -- on one fibre the voltage cancels modulo `H`
  apply hfib a b ha hb hr
  rw [hr] at hab
  have hY : (w ^ (a / m) * (w ^ (b / m))⁻¹)⁻¹ ∈ H :=
    H.inv_mem (H.mul_mem (hwH' _) (H.inv_mem (hwH' _)))
  have hX : C a * (C b)⁻¹ =
      (C a * (w ^ (a / m) * walkProd s (b % m)) * (C b * (w ^ (b / m) * walkProd s (b % m)))⁻¹) *
        (C b * (w ^ (a / m) * (w ^ (b / m))⁻¹)⁻¹ * (C b)⁻¹) := by
    group
  rw [hX]
  exact H.mul_mem hab (hnorm _ hCb _ hY)

/-- **The obstruction law.** If the period product of `s` and every switch element of the first
period lie in `H`, then the prefixes of `t` at `0` and `m` share a right coset of `H`, so for
`n ≥ 2` the prefixes below `n m` are not in distinct right cosets of `H`. -/
theorem not_dist_of_switch_mem {M : Type} [Group M] (H : Subgroup M) (s t : ℕ → M) {m n : ℕ}
    (hm0 : 0 < m) (hn2 : 2 ≤ n) (hwH : walkProd s m ∈ H)
    (hcH : ∀ i, i < m → switchElt s t i ∈ H) :
    ¬ ∀ a b, a < n * m → b < n * m → walkProd t a * (walkProd t b)⁻¹ ∈ H → a = b := by
  intro h
  have hlt : m < n * m := by nlinarith
  have hmem : walkProd t m * (walkProd t 0)⁻¹ ∈ H := by
    rw [walkProd_zero, inv_one, mul_one, walkProd_eq_switch_mul s t m]
    exact H.mul_mem (walkProd_mem_of_lt H _ hcH m le_rfl) hwH
  have := h m 0 hlt (by omega) hmem
  omega

/-- **The cover step by switches.** Let `p` be an odd prime, `P` a finite `p`-group,
`(x, ζ) ∈ S`, `H ≤ K ≤ P` with `H` normal in `K`, `|K| = n |H|` and `2 |P| = m |K|`, `s` an
`m`-periodic word running once through the right cosets of `K × 1` with voltage in `H × 1`,
and `t` a word with labels in `S ∪ S⁻¹` whose switch elements against `s` lie in `K × 1`
(`i < n m`). If the switch potentials separate the `n` copies of every position modulo
`H × 1`, the switch product of length `n m` lies in `H × 1`, and the reach condition
holds for `t` at the level `H`, then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_schreier_switch {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (H K : Subgroup P) (hHK : H ≤ K)
    (hnorm : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H)
    (h3 : 3 ≤ 2 * Nat.card P) {m n : ℕ} (hm0 : 0 < m) (hn0 : 0 < n)
    (hcardK : 2 * Nat.card P = m * Nat.card K) (hcardHK : Nat.card K = n * Nat.card H)
    (s t : ℕ → P × C2) (hper : ∀ i, s (i + m) = s i)
    (hdistK : ∀ i j, i < m → j < m →
      (walkProd s i * (walkProd s j)⁻¹).1 ∈ K → (walkProd s i * (walkProd s j)⁻¹).2 = 1 →
        i = j)
    (hwH1 : (walkProd s m).1 ∈ H) (hwH2 : (walkProd s m).2 = 1)
    (ht : ∀ j, j < n * m → t j ∈ S ∨ (t j)⁻¹ ∈ S)
    (hcK : ∀ i, i < n * m → (switchElt s t i).1 ∈ K ∧ (switchElt s t i).2 = 1)
    (hfib : ∀ a b, a < n * m → b < n * m → a % m = b % m →
      (walkProd (switchElt s t) a * (walkProd (switchElt s t) b)⁻¹).1 ∈ H →
        (walkProd (switchElt s t) a * (walkProd (switchElt s t) b)⁻¹).2 = 1 → a = b)
    (hclose1 : (walkProd (switchElt s t) (n * m)).1 ∈ H)
    (hclose2 : (walkProd (switchElt s t) (n * m)).2 = 1)
    (hgen : H ≤ Subgroup.closure
      {g | g = (walkProd t (n * m)).1 ∨ ∃ i, i < n * m ∧
        (t i = ((x, zeta) : P × C2) ∨ t i = ((x, zeta) : P × C2)⁻¹) ∧
          (walkProd t i).1 * x * ((walkProd t i).1)⁻¹ ∈ H ∧
          g = (walkProd t i).1 * x * ((walkProd t i).1)⁻¹}) :
    HasHamiltonianCycle (mulCayley S) := by
  have hmemH : ∀ g : P × C2, g ∈ H.prod (⊥ : Subgroup C2) ↔ g.1 ∈ H ∧ g.2 = 1 := by
    intro g
    rw [Subgroup.mem_prod, Subgroup.mem_bot]
  have hmemK : ∀ g : P × C2, g ∈ K.prod (⊥ : Subgroup C2) ↔ g.1 ∈ K ∧ g.2 = 1 := by
    intro g
    rw [Subgroup.mem_prod, Subgroup.mem_bot]
  have hHK' : H.prod (⊥ : Subgroup C2) ≤ K.prod ⊥ := fun g hg =>
    (hmemK g).2 ⟨hHK ((hmemH g).1 hg).1, ((hmemH g).1 hg).2⟩
  have hnorm' : ∀ k ∈ K.prod (⊥ : Subgroup C2), ∀ h ∈ H.prod (⊥ : Subgroup C2),
      k * h * k⁻¹ ∈ H.prod (⊥ : Subgroup C2) := by
    intro k hk h hh
    rw [hmemK] at hk
    rw [hmemH] at hh ⊢
    refine ⟨?_, ?_⟩
    · simpa using hnorm k.1 hk.1 h.1 hh.1
    · simp [hk.2, hh.2]
  have hwn : walkProd s (n * m) = walkProd s m ^ n := by
    have := walkProd_mul_add s m hper n 0
    simpa using this
  have hdist := schreier_switch_dist (H.prod ⊥) (K.prod ⊥) hHK' hnorm' s t hper
    (fun i j hi hj h => hdistK i j hi hj ((hmemK _).1 h).1 ((hmemK _).1 h).2)
    ((hmemH _).2 ⟨hwH1, hwH2⟩) (fun i hi => (hmemK _).2 (hcK i hi))
    (fun a b ha hb hr h => hfib a b ha hb hr ((hmemH _).1 h).1 ((hmemH _).1 h).2)
  have hcloseT : walkProd t (n * m) ∈ H.prod (⊥ : Subgroup C2) := by
    rw [walkProd_eq_switch_mul s t, hwn]
    exact Subgroup.mul_mem _ ((hmemH _).2 ⟨hclose1, hclose2⟩)
      (Subgroup.pow_mem _ ((hmemH _).2 ⟨hwH1, hwH2⟩) n)
  refine hasHamiltonianCycle_of_schreier_word hp2 hP S x hx H h3 (Nat.mul_pos hn0 hm0) ?_ t ht
    (fun i j hi hj h1 h2 => hdist i j hi hj ((hmemH _).2 ⟨h1, h2⟩))
    ((hmemH _).1 hcloseT).1 ((hmemH _).1 hcloseT).2 hgen
  rw [hcardK, hcardHK]
  ring

end CayleyPGroupTimesTwo
