import CayleyPGroupTimesTwo.MixedRotation

set_option autoImplicit false

/-!
# A cycle of `K` with a mixed parity class (the prism over `K'`)

Setting (any finite group `G`, any quotient `φ : G →* Q` with central kernel): `t` is a
Hamiltonian cycle word of a subgroup `K' ≤ Q` (`|K'| = 2k`), `b` a further label with `φ b`
commuting with `φ (t j)` and `φ b ^ e ∉ K'` for `0 < e < r + 2`. The prism word
`prismWord t b r k` (`Prism.lean`) is then a Hamiltonian cycle word of the grid
`{φ (walkProd t j) * φ b ^ e}` (`prism_closes`, `prism_inj`).

For a further label `c` with `φ c` commuting with `φ b` and every `φ (t j)`, the twists
`c⁻¹ x⁻¹ c x` of the labels lie in the central kernel. The theorem of this file:

* `exists_twist_not_mem`: if some `b'` with `φ b' ∈ K'` has its twist outside a central
  subgroup `L`, then some label `t q` of the path part (`q + 1 < 2k`) has its twist outside `L`
  (the elements with twist in `L` form a subgroup, `twistSubgroup`, containing the kernel; the
  path visits all of `K'`).
* `prismWord_zero`, `prismWord_down`, `prismWord_top`: the labels of the prism at the positions
  `0` (`b`), `(r + 1) (2k)` (`b⁻¹`) and `(r + 1) (q + 1)` (`t q`, `q + 2 ≤ 2k`); for odd `r`
  all three positions are even.
* **`exists_mixed_prism`**: with `twist b ≠ 1`, a `b'` as
  above outside the line `⟨twist b⟩`, exponent `p` on the kernel and `r` odd, the prism word has
  three positions `j₁ = (r + 1) (q + 1)`, `j₀ = 0`, `j₂ = (r + 1) (2k)`, all even, with
  `twist j₁ ≠ 1` and the twists at `j₀, j₂` outside `⟨twist j₁⟩`: the hypotheses of
  `hasHamiltonianCycle_of_mixed_class_pair` on positions.

Uniform in `p, k, r`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section Twist

variable {G : Type} [Group G]

/-- The elements whose twist with `c` lies in a central subgroup `L` form a subgroup. -/
def twistSubgroup (c : G) (L : Subgroup G) (hL : ∀ y ∈ L, ∀ g : G, g * y = y * g) :
    Subgroup G where
  carrier := {x | c⁻¹ * x⁻¹ * c * x ∈ L}
  one_mem' := by
    change c⁻¹ * (1 : G)⁻¹ * c * 1 ∈ L
    rw [inv_one, mul_one, mul_one, inv_mul_cancel]
    exact L.one_mem
  mul_mem' := by
    intro x y hx hy
    change c⁻¹ * (x * y)⁻¹ * c * (x * y) ∈ L
    have hx' : c⁻¹ * x⁻¹ * c * x ∈ L := hx
    have hy' : c⁻¹ * y⁻¹ * c * y ∈ L := hy
    have ha := hL _ hx' y
    have h : c⁻¹ * (x * y)⁻¹ * c * (x * y) = (c⁻¹ * y⁻¹ * c * y) * (c⁻¹ * x⁻¹ * c * x) := by
      calc c⁻¹ * (x * y)⁻¹ * c * (x * y)
          = c⁻¹ * y⁻¹ * c * ((c⁻¹ * x⁻¹ * c * x) * y) := by group
        _ = c⁻¹ * y⁻¹ * c * (y * (c⁻¹ * x⁻¹ * c * x)) := by rw [ha]
        _ = (c⁻¹ * y⁻¹ * c * y) * (c⁻¹ * x⁻¹ * c * x) := by group
    rw [h]
    exact L.mul_mem hy' hx'
  inv_mem' := by
    intro x hx
    change c⁻¹ * x⁻¹⁻¹ * c * x⁻¹ ∈ L
    have hx' : c⁻¹ * x⁻¹ * c * x ∈ L := hx
    have ha : x * (c⁻¹ * x⁻¹ * c * x)⁻¹ = (c⁻¹ * x⁻¹ * c * x)⁻¹ * x :=
      (Commute.inv_right (hL _ hx' x)).eq
    have h : c⁻¹ * x⁻¹⁻¹ * c * x⁻¹ = (c⁻¹ * x⁻¹ * c * x)⁻¹ := by
      calc c⁻¹ * x⁻¹⁻¹ * c * x⁻¹ = x * (c⁻¹ * x⁻¹ * c * x)⁻¹ * x⁻¹ := by group
        _ = (c⁻¹ * x⁻¹ * c * x)⁻¹ * x * x⁻¹ := by rw [ha]
        _ = (c⁻¹ * x⁻¹ * c * x)⁻¹ := by group
    rw [h]
    exact L.inv_mem hx'

theorem mem_twistSubgroup {c : G} {L : Subgroup G} {hL : ∀ y ∈ L, ∀ g : G, g * y = y * g}
    {x : G} : x ∈ twistSubgroup c L hL ↔ c⁻¹ * x⁻¹ * c * x ∈ L := Iff.rfl

/-- The twist of `x⁻¹` is the inverse of the twist of `x` when the latter is central. -/
theorem twist_inv_eq {c x : G} (hx : ∀ g : G, g * (c⁻¹ * x⁻¹ * c * x) = (c⁻¹ * x⁻¹ * c * x) * g) :
    c⁻¹ * x⁻¹⁻¹ * c * x⁻¹ = (c⁻¹ * x⁻¹ * c * x)⁻¹ := by
  have ha : x * (c⁻¹ * x⁻¹ * c * x)⁻¹ = (c⁻¹ * x⁻¹ * c * x)⁻¹ * x :=
    (Commute.inv_right (hx x)).eq
  calc c⁻¹ * x⁻¹⁻¹ * c * x⁻¹ = x * (c⁻¹ * x⁻¹ * c * x)⁻¹ * x⁻¹ := by group
    _ = (c⁻¹ * x⁻¹ * c * x)⁻¹ * x * x⁻¹ := by rw [ha]
    _ = (c⁻¹ * x⁻¹ * c * x)⁻¹ := by group

/-- The twist of an element whose image commutes with `φ c` lies in `ker φ`. -/
theorem twist_mem_ker' {Q : Type} [Group Q] (φ : G →* Q) {c x : G}
    (h : φ c * φ x = φ x * φ c) : φ (c⁻¹ * x⁻¹ * c * x) = 1 := by
  simp only [map_mul, map_inv]
  calc (φ c)⁻¹ * (φ x)⁻¹ * φ c * φ x = (φ c)⁻¹ * ((φ x)⁻¹ * (φ c * φ x)) := by
        simp only [mul_assoc]
    _ = 1 := by rw [h, inv_mul_cancel_left, inv_mul_cancel]

/-- **Lines of an exponent-`p` group.** If `x ≠ 1` lies in the cyclic group of `y` and both
have exponent `p`, then `y` lies in the cyclic group of `x`. -/
theorem mem_zpowers_symm {M : Type} [Group M] {p : ℕ} (hp : p.Prime) {x y : M}
    (hx : x ^ p = 1) (hy : y ^ p = 1) (hx1 : x ≠ 1) (h : x ∈ Subgroup.zpowers y) :
    y ∈ Subgroup.zpowers x := by
  have : Fact p.Prime := ⟨hp⟩
  have hy1 : y ≠ 1 := by
    rintro rfl
    rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at h
    exact hx1 h
  have hle : Subgroup.zpowers x ≤ Subgroup.zpowers y := (Subgroup.zpowers_le).2 h
  have : Finite (Subgroup.zpowers y) := Nat.finite_of_card_ne_zero (by
    rw [Nat.card_zpowers, orderOf_eq_prime hy hy1]; exact hp.ne_zero)
  have heq : Subgroup.zpowers x = Subgroup.zpowers y := by
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_eq_prime hx hx1, orderOf_eq_prime hy hy1]
  rw [heq]
  exact Subgroup.mem_zpowers y

/-- **Some label of the path has its twist outside `L`.** Let `φ : G →* Q` have central kernel,
`L` a central subgroup, `t` a word whose prefix products `φ (walkProd t j)`, `j < n`, are
distinct points of `K'` (`|K'| = n`). If some `b'` with `φ b' ∈ K'` has its twist with `c`
outside `L`, then so does some label `t q` with `q + 1 < n`. -/
theorem exists_twist_not_mem {Q : Type} [Group Q] (φ : G →* Q)
    (hcen : ∀ x, φ x = 1 → ∀ g : G, g * x = x * g) (c : G) (L : Subgroup G)
    (hL : ∀ y ∈ L, ∀ g : G, g * y = y * g) (K' : Subgroup Q) [Finite K'] {n : ℕ}
    (hn : Nat.card K' = n) (t : ℕ → G) (htK : ∀ j, φ (t j) ∈ K')
    (htinj : ∀ j j', j < n → j' < n → φ (walkProd t j) = φ (walkProd t j') → j = j')
    {b' : G} (hb'K : φ b' ∈ K') (hb' : c⁻¹ * b'⁻¹ * c * b' ∉ L) :
    ∃ q, q + 1 < n ∧ c⁻¹ * (t q)⁻¹ * c * t q ∉ L := by
  by_contra hall
  push Not at hall
  set H := twistSubgroup c L hL
  have hpref : ∀ j, j < n → walkProd t j ∈ H := by
    intro j
    induction j with
    | zero => intro _; exact H.one_mem
    | succ j ih =>
      intro hj
      rw [walkProd_succ]
      exact H.mul_mem (ih (by omega)) (hall j hj)
  have hmemK : ∀ j, φ (walkProd t j) ∈ K' := fun j => by
    rw [map_walkProd]
    exact walkProd_mem htK j
  let f : Fin n → K' := fun j => ⟨φ (walkProd t j), hmemK j⟩
  have hfinj : Function.Injective f := fun j j' h =>
    Fin.ext (htinj _ _ j.2 j'.2 (congrArg Subtype.val h))
  have hfsurj : Function.Surjective f :=
    (hfinj.bijective_of_nat_card_le (by rw [hn, Nat.card_eq_fintype_card, Fintype.card_fin])).2
  obtain ⟨j, hj⟩ := hfsurj ⟨φ b', hb'K⟩
  have hφj : φ (walkProd t j) = φ b' := congrArg Subtype.val hj
  have hker : (walkProd t j)⁻¹ * b' ∈ H := by
    rw [mem_twistSubgroup]
    have h1 : φ ((walkProd t j)⁻¹ * b') = 1 := by rw [map_mul, map_inv, hφj, inv_mul_cancel]
    have h2 := hcen _ h1 c
    have h3 : c⁻¹ * ((walkProd t j)⁻¹ * b')⁻¹ * c * ((walkProd t j)⁻¹ * b') = 1 := by
      rw [mul_assoc, h2]
      group
    rw [h3]
    exact L.one_mem
  have hb'H : b' ∈ H := by
    have := H.mul_mem (hpref j j.2) hker
    rwa [mul_inv_cancel_left] at this
  exact hb' hb'H

end Twist

section Labels

variable {G : Type} [Group G]

/-- The first label of the prism is `b` (up the first column). -/
theorem prismWord_zero (t : ℕ → G) (b : G) (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    prismWord t b r k 0 = b := by
  have htot := snake_total (r := r) hk
  rw [prismWord_of_lt t b (by omega), snakeCoord_p1 (by omega),
    snakeCoord_p1_le (by omega)]
  exact prismLabel_up t b rfl rfl

/-- The label at the position `(r + 1) (2k)` is `b⁻¹` (the step down to the row `0` in the
last column). -/
theorem prismWord_down (t : ℕ → G) (b : G) (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    prismWord t b r k ((r + 1) * (2 * k)) = b⁻¹ := by
  have htot := snake_total (r := r) hk
  have hidx : (r + 1) * (2 * k) = snakeT3 r k + (r + 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [snakeT3, show k' + 1 - 1 = k' by omega]
    ring
  rw [hidx, prismWord_of_lt t b (by omega), snakeCoord_p3_le (by omega) (by omega),
    show snakeT3 r k + (r + 1) + 1 = snakeT3 r k + (r + 2) by omega,
    snakeCoord_p3_le (by omega) le_rfl]
  exact prismLabel_down t b rfl (by simp)

/-- The label at the position `(r + 1) (q + 1)`, `q + 2 ≤ 2k`, is `t q` (the column step
`q → q + 1` of the zigzag). -/
theorem prismWord_top (t : ℕ → G) (b : G) (r : ℕ) {k q : ℕ} (hk : 1 ≤ k) (hq : q + 2 ≤ 2 * k) :
    prismWord t b r k ((r + 1) * (q + 1)) = t q := by
  have htot := snake_total (r := r) hk
  have hlt : (r + 1) * (q + 1) < 2 * k * (r + 2) := by
    have h1 : (r + 1) * (q + 1) ≤ (r + 1) * (2 * k) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (r + 1) * (2 * k) < 2 * k * (r + 2) := by nlinarith
    omega
  rw [prismWord_of_lt t b hlt]
  rcases Nat.even_or_odd q with ⟨q', hq'⟩ | ⟨q', hq'⟩
  · -- `q = 2 q'`: the step from `(2 q', r + 1)` to `(2 q' + 1, r + 1)`
    have hidx : (r + 1) * (q + 1) = r + 1 + (2 * r + 2) * q' := by rw [hq']; ring
    have hq'k : q' ≤ k - 1 := by omega
    rw [hidx, snakeCoord_start hq'k]
    rcases lt_or_eq_of_le hq'k with hlt' | heq
    · rw [snakeCoord_blk hlt' (ρ := 1) (by omega), snakeBlock, if_neg (by omega),
        if_pos (by omega)]
      rw [prismLabel_right t b (by simp)]
      simp only [hq']
      ring_nf
    · have h3 : r + 1 + (2 * r + 2) * q' + 1 = snakeT3 r k + 1 := by
        rw [snakeT3, heq]
      rw [h3, snakeCoord_p3_le (by omega) (by omega), prismLabel_right t b (by simp; omega)]
      simp only [hq']
      ring_nf
  · -- `q = 2 q' + 1`: the step from `(2 q' + 1, 1)` to `(2 q' + 2, 1)`
    have hq'k : q' < k - 1 := by omega
    have hidx : (r + 1) * (q + 1) = r + 1 + (2 * r + 2) * q' + (r + 1) := by rw [hq']; ring
    rw [hidx, snakeCoord_blk_le hq'k (by omega), show r + 1 + (2 * r + 2) * q' + (r + 1) + 1 =
      r + 1 + (2 * r + 2) * q' + (r + 2) by omega, snakeCoord_blk_le hq'k (by omega),
      snakeBlock, snakeBlock, if_neg (by omega), if_pos le_rfl, if_neg (by omega),
      if_neg (by omega), prismLabel_right t b (by simp)]
    simp only [hq']

end Labels

section Cycle

variable {G : Type} [Group G]

/-- **The prism over a cycle of `K'` closes.** -/
theorem prism_closes {Q : Type} [Group Q] (φ : G →* Q) (t : ℕ → G) (b : G) {r k : ℕ}
    (hk : 1 ≤ k) (hbt : ∀ j, φ b * φ (t j) = φ (t j) * φ b) :
    φ (walkProd (prismWord t b r k) (2 * k * (r + 2))) = 1 := by
  have htot := snake_total (r := r) hk
  rw [prism_image_comm φ t b hbt hk _ le_rfl, snakeCoord_p4 (by omega),
    show 2 * k - 1 - (2 * k * (r + 2) - snakeT3 r k - (r + 2)) = 0 by omega]
  simp

/-- **The prism over a cycle of `K'` is injective on one period.** The grid
`φ (walkProd t j) * φ b ^ e` (`j < 2k`, `e < r + 2`) is injective when the prefix products of `t`
are distinct points of `K'` and `φ b ^ e ∉ K'` for `0 < e < r + 2`. -/
theorem prism_inj {Q : Type} [Group Q] (φ : G →* Q) (t : ℕ → G) (b : G) {r k : ℕ}
    (hk : 1 ≤ k) (hbt : ∀ j, φ b * φ (t j) = φ (t j) * φ b) (K' : Subgroup Q)
    (htK : ∀ j, φ (t j) ∈ K')
    (htinj : ∀ j j', j < 2 * k → j' < 2 * k → φ (walkProd t j) = φ (walkProd t j') → j = j')
    (hbK : ∀ e, 0 < e → e < r + 2 → φ b ^ e ∉ K') :
    ∀ n n', n < 2 * k * (r + 2) → n' < 2 * k * (r + 2) →
      φ (walkProd (prismWord t b r k) n) = φ (walkProd (prismWord t b r k) n') → n = n' := by
  have hprefK : ∀ n, φ (walkProd t n) ∈ K' := fun n => by
    rw [map_walkProd]
    exact walkProd_mem htK n
  have key : ∀ j j' e e', e' ≤ e → e < r + 2 →
      φ (walkProd t j) * φ b ^ e = φ (walkProd t j') * φ b ^ e' → e = e' := by
    intro j j' e e' hle he h
    by_contra hne
    apply hbK (e - e') (by omega) (by omega)
    have h3 : φ (walkProd t j) * φ b ^ (e - e') * φ b ^ e' = φ (walkProd t j') * φ b ^ e' := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, h]
    rw [← inv_mul_cancel_left (φ (walkProd t j)) (φ b ^ (e - e')), mul_right_cancel h3]
    exact K'.mul_mem (K'.inv_mem (hprefK _)) (hprefK _)
  intro n n' hn hn' h
  rw [prism_image_comm φ t b hbt hk n hn.le, prism_image_comm φ t b hbt hk n' hn'.le] at h
  obtain ⟨a1, b1⟩ := snakeCoord_lt (r := r) hk hn
  obtain ⟨a2, b2⟩ := snakeCoord_lt (r := r) hk hn'
  have hee : (snakeCoord r k n).2 = (snakeCoord r k n').2 := by
    rcases le_total (snakeCoord r k n').2 (snakeCoord r k n).2 with hle | hle
    · exact key _ _ _ _ hle b1 h
    · exact (key _ _ _ _ hle b2 h.symm).symm
  rw [hee] at h
  have hjj := htinj _ _ a1 a2 (mul_right_cancel h)
  rw [← snakeIndex_coord (r := r) (k := k) hk hn, ← snakeIndex_coord (r := r) (k := k) hk hn',
    Prod.ext hjj hee]

/-- **Missing 2a: the prism over `K'` with a mixed parity class.** Let `φ : G →* Q` have central
kernel of exponent `p`, `t` a Hamiltonian cycle word of `K'` (`|K'| = 2k`, injective prefix
products), `b` a label with `φ b` commuting with every `φ (t j)`, `φ c` commuting with `φ b` and
every `φ (t j)`, `twist b ≠ 1`, and `b'` with `φ b' ∈ K'` whose twist lies outside the line
`⟨twist b⟩`. Then for odd `r` there is `q + 2 ≤ 2k` such that the three even positions
`j₁ = (r + 1) (q + 1)`, `j₀ = 0`, `j₂ = (r + 1) (2k)` of the prism word `w = prismWord t b r k`
carry `w j₁ = t q`, `w j₀ = b`, `w j₂ = b⁻¹`, with `twist j₁ ≠ 1` and the twists at `j₀`, `j₂`
outside `⟨twist j₁⟩`. -/
theorem exists_mixed_prism {Q : Type} [Group Q] (φ : G →* Q)
    (hcen : ∀ x, φ x = 1 → ∀ g : G, g * x = x * g) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x, φ x = 1 → x ^ p = 1) {c b b' : G} (K' : Subgroup Q) [Finite K'] {k r : ℕ}
    (hk : 1 ≤ k) (hK' : Nat.card K' = 2 * k) (t : ℕ → G) (htK : ∀ j, φ (t j) ∈ K')
    (hct : ∀ j, φ c * φ (t j) = φ (t j) * φ c) (hcb : φ c * φ b = φ b * φ c)
    (htinj : ∀ j j', j < 2 * k → j' < 2 * k → φ (walkProd t j) = φ (walkProd t j') → j = j')
    (hr : r % 2 = 1) (hb1 : c⁻¹ * b⁻¹ * c * b ≠ 1) (hb'K : φ b' ∈ K')
    (hb' : c⁻¹ * b'⁻¹ * c * b' ∉ Subgroup.zpowers (c⁻¹ * b⁻¹ * c * b)) :
    ∃ q, q + 2 ≤ 2 * k ∧
      ((r + 1) * (q + 1)) % 2 = 0 ∧ ((r + 1) * (2 * k)) % 2 = 0 ∧
      (r + 1) * (q + 1) < 2 * k * (r + 2) ∧ (r + 1) * (2 * k) < 2 * k * (r + 2) ∧
      prismWord t b r k ((r + 1) * (q + 1)) = t q ∧ prismWord t b r k 0 = b ∧
      prismWord t b r k ((r + 1) * (2 * k)) = b⁻¹ ∧
      c⁻¹ * (t q)⁻¹ * c * t q ≠ 1 ∧
      c⁻¹ * b⁻¹ * c * b ∉ Subgroup.zpowers (c⁻¹ * (t q)⁻¹ * c * t q) ∧
      c⁻¹ * b⁻¹⁻¹ * c * b⁻¹ ∉ Subgroup.zpowers (c⁻¹ * (t q)⁻¹ * c * t q) := by
  set L := Subgroup.zpowers (c⁻¹ * b⁻¹ * c * b) with hLdef
  have hbker := twist_mem_ker' φ hcb
  have hbcen := hcen _ hbker
  have hL : ∀ y ∈ L, ∀ g : G, g * y = y * g := by
    intro y hy g
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    exact ((Commute.zpow_right (hbcen g) m)).eq
  obtain ⟨q, hq, hqL⟩ := exists_twist_not_mem φ hcen c L hL K' hK' t htK htinj hb'K hb'
  have hq1 : c⁻¹ * (t q)⁻¹ * c * t q ≠ 1 := fun h => hqL (by rw [h]; exact L.one_mem)
  have hqker := twist_mem_ker' φ (hct q)
  have hnot : c⁻¹ * b⁻¹ * c * b ∉ Subgroup.zpowers (c⁻¹ * (t q)⁻¹ * c * t q) := fun h =>
    hqL (mem_zpowers_symm hp (hexp _ hbker) (hexp _ hqker) hb1 h)
  have hr1 : (r + 1) % 2 = 0 := by omega
  refine ⟨q, by omega, ?_, ?_, ?_, ?_, prismWord_top t b r hk (by omega), prismWord_zero t b r hk,
    prismWord_down t b r hk, hq1, hnot, ?_⟩
  · rw [Nat.mul_mod, hr1, zero_mul, Nat.zero_mod]
  · rw [Nat.mul_mod, hr1, zero_mul, Nat.zero_mod]
  · have h1 : (r + 1) * (q + 1) ≤ (r + 1) * (2 * k) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (r + 1) * (2 * k) < 2 * k * (r + 2) := by nlinarith
    omega
  · nlinarith
  · rw [twist_inv_eq hbcen]
    intro h
    exact hnot (by simpa using (Subgroup.zpowers _).inv_mem h)

end Cycle

end CayleyPGroupTimesTwo
