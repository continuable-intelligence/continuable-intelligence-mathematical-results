import CayleyPGroupTimesTwo.OddLayer

set_option autoImplicit false

/-!
# The fiber snake

`hasHamiltonianCycle_of_odd_layer` (file `OddLayer.lean`) turns a Hamiltonian cycle of the
Schreier graph of the right cosets of `X = ⟨(x, 1)⟩` through the doubled edge `X (1, ζ) — X`
into a Hamiltonian cycle of `mulCayley S`. This file

* restates it in path form (`hasHamiltonianCycle_of_odd_path`): a word whose prefix products of
  lengths `0, ..., m - 1` lie in the `m` distinct right cosets of `X`, the last one in
  `X (1, ζ)`, gives a Hamiltonian cycle (the closing step `X (1, ζ) → X` is the doubled edge);
* builds the fiber snake (`hasHamiltonianCycle_of_fiber_snake`): if the right cosets of `X`
  carry coordinates `κ = (row, u, v) ∈ (ZMod p)³` together with the `ℤ₂`-coordinate, constant on
  the cosets and separating them, such that the even label `b = (y, 1)` adds `1` to the row and
  the odd label `a = (x, ζ)` fixes the coordinates at row `0`, adds `(0, 1, 1)` at row `1` and
  `(0, 1, 0)` at row `-1`, then `mulCayley S` has a Hamiltonian cycle.

The snake runs through the `2 p²` fibers (the `b`-orbits, `p` rows each) in `p²` blocks. Block
`t` runs the fiber `(t, ⌊t / p⌋)` with `ℤ₂`-coordinate `1` from row `0` to row `s_t`, steps with
`a`, runs the fiber `(t + 1, ⌊(t + 1) / p⌋)` with `ℤ₂`-coordinate `ζ` from row `s_t` to row `0`,
and steps with `a` (at row `0`, the doubled edge). The sign `s_t` is `1` when `t ≡ -1 (mod p)` and
`-1` otherwise, so the number of plus signs before block `t` is `⌊t / p⌋`, and the fibers are
distinct because `(t mod p, ⌊t / p⌋ mod p)` determines `t mod p²`. Uniform in `p`; no `decide`,
no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-! ### The odd-label layer in path form -/

/-- **Odd-label layer, path form.** Let `p` be an odd prime, `P` a finite `p`-group, `(x, ζ) ∈ S`,
and `X = ⟨(x, 1)⟩` of index `m ≥ 2` in `P × ℤ₂`. A word `w` in `S ∪ S⁻¹` whose prefix products of
lengths `0, ..., m - 1` lie in distinct right cosets of `X`, the last one in `X (1, ζ)`, gives a
Hamiltonian cycle of `mulCayley S`. -/
theorem hasHamiltonianCycle_of_odd_path {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (h3 : 3 ≤ Fintype.card (P × C2)) {m : ℕ} (hm : 2 ≤ m)
    (hcard : Fintype.card (P × C2) = m * Nat.card (Subgroup.zpowers ((x, 1) : P × C2)))
    (w : ℕ → P × C2) (hwS : ∀ j, j + 1 < m → w j ∈ S ∨ (w j)⁻¹ ∈ S)
    (hdist : ∀ i j, i < m → j < m →
      walkProd w i * (walkProd w j)⁻¹ ∈ Subgroup.zpowers ((x, 1) : P × C2) → i = j)
    (hend : walkProd w (m - 1) * ((1 : P), zeta)⁻¹ ∈ Subgroup.zpowers ((x, 1) : P × C2)) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  set X := Subgroup.zpowers ((x, 1) : P × C2) with hXdef
  have hm0 : 0 < m := by omega
  let R : ℕ → P × C2 := fun j =>
    if j % m = m - 1 then ((1 : P), zeta) else walkProd w (j % m)
  let L : ℕ → Set (P × C2) := fun j =>
    if j % m = m - 1 then {((x, zeta) : P × C2), ((x, zeta) : P × C2)⁻¹} else {w (j % m)}
  have hRW : ∀ i, i < m → R i * (walkProd w i)⁻¹ ∈ X := by
    intro i hi
    simp only [R, Nat.mod_eq_of_lt hi]
    split_ifs with h
    · rw [h]
      have h' := X.inv_mem hend
      rwa [mul_inv_rev, inv_inv] at h'
    · rw [mul_inv_cancel]
      exact X.one_mem
  have hRper : ∀ j, R (j + m) = R j := by
    intro j
    simp only [R, Nat.add_mod_right]
  have hR0 : R 0 = 1 := by
    simp only [R]
    rw [if_neg (by rw [Nat.zero_mod]; omega), Nat.zero_mod, walkProd_zero]
  have hRlast : R (m - 1) = ((1 : P), zeta) := by
    simp [R, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
  have hRdist : ∀ i j, i < m → j < m → R i * (R j)⁻¹ ∈ X → i = j := by
    intro i j hi hj h
    apply hdist i j hi hj
    have key : walkProd w i * (walkProd w j)⁻¹ =
        (R i * (walkProd w i)⁻¹)⁻¹ * (R i * (R j)⁻¹) * (R j * (walkProd w j)⁻¹) := by group
    rw [key]
    exact X.mul_mem (X.mul_mem (X.inv_mem (hRW i hi)) h) (hRW j hj)
  have hLper : ∀ j, L (j + m) = L j := by
    intro j
    simp only [L, Nat.add_mod_right]
  have hLne : ∀ j, (L j).Nonempty := by
    intro j
    simp only [L]
    split_ifs
    · exact ⟨_, Set.mem_insert _ _⟩
    · exact ⟨_, rfl⟩
  have hLS : ∀ j, ∀ s ∈ L j, s ∈ S ∨ s⁻¹ ∈ S := by
    intro j s hs
    simp only [L] at hs
    split_ifs at hs with h
    · rcases hs with rfl | hs
      · exact Or.inl hx
      · rw [Set.mem_singleton_iff] at hs
        subst hs
        right
        rwa [inv_inv]
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact hwS _ (by have := Nat.mod_lt j hm0; omega)
  have hj1 : ∀ j, (j + 1) % m = if j % m = m - 1 then 0 else j % m + 1 := by
    intro j
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega)]
    split_ifs with h
    · rw [h, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by have := Nat.mod_lt j hm0; omega)
  have hLA : ∀ j, ∀ s ∈ L j, R j * s * (R (j + 1))⁻¹ ∈ X := by
    intro j s hs
    simp only [L] at hs
    simp only [R, hj1 j]
    by_cases h : j % m = m - 1
    · simp only [if_pos h] at hs ⊢
      rw [if_neg (by omega), walkProd_zero, inv_one, mul_one]
      rcases hs with rfl | hs
      · have e : ((1 : P), zeta) * ((x, zeta) : P × C2) = (x, 1) := by
          ext
          · simp
          · simp [zeta_mul_zeta]
        rw [e]
        exact Subgroup.mem_zpowers _
      · rw [Set.mem_singleton_iff] at hs
        subst hs
        have e : ((1 : P), zeta) * ((x, zeta) : P × C2)⁻¹ = ((x, 1) : P × C2)⁻¹ := by
          ext
          · simp
          · simp
        rw [e]
        exact X.inv_mem (Subgroup.mem_zpowers _)
    · simp only [if_neg h] at hs ⊢
      rw [Set.mem_singleton_iff] at hs
      subst hs
      by_cases h' : j % m + 1 = m - 1
      · rw [if_pos h', ← walkProd_succ, h']
        exact hend
      · rw [if_neg h', walkProd_succ, mul_inv_cancel]
        exact X.one_mem
  have hlast : ((x, zeta) : P × C2) ∈ L (m - 1) := by
    simp [L, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
  have hlast' : ((x, zeta) : P × C2)⁻¹ ∈ L (m - 1) := by
    simp [L, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
  exact hasHamiltonianCycle_of_odd_layer hp2 hP S x h3 hm0 hcard R hRper hR0 hRlast hRdist L
    hLper hLne hLS hLA hlast hlast'

/-! ### The snake: its word and its coordinates -/

/-- The sign of block `t`: `-1` when `t ≡ -1 (mod p)` (the block then turns at row `1`) and `1`
otherwise (turn at row `-1`). -/
def fiberSnakeSign (p t : ℕ) : ZMod p := if t % p = p - 1 then -1 else 1

/-- Coordinates `(row, u, v)` of the vertex `r` (`r < 2 p`) of block `t` of the snake: the first
fiber (`r < p`) is `(t, ⌊t / p⌋)`, the second `(t + 1, ⌊(t + 1) / p⌋)`. -/
def fiberSnakeCoord (p t r : ℕ) : ZMod p × ZMod p × ZMod p :=
  if r < p then (fiberSnakeSign p t * (r : ZMod p), (t : ZMod p), ((t / p : ℕ) : ZMod p))
  else (-(fiberSnakeSign p t) * ((r : ZMod p) + 1), (t : ZMod p) + 1, (((t + 1) / p : ℕ) : ZMod p))

/-- The `ℤ₂`-coordinate of the vertex `r` of a block. -/
def fiberSnakeEps (p r : ℕ) : C2 := if r < p then 1 else zeta

/-- The letter after the vertex `r` of block `t`: `a` at the two turns, `b` or `b⁻¹` along the
fibers. -/
def fiberSnakeLetter {M : Type} [Group M] (a b : M) (p t r : ℕ) : M :=
  if r = p - 1 ∨ r = 2 * p - 1 then a else if (r < p ↔ t % p = p - 1) then b⁻¹ else b

/-- The snake word: block `j / (2 p)`, vertex `j % (2 p)`. -/
def fiberSnakeWord {M : Type} [Group M] (a b : M) (p j : ℕ) : M :=
  fiberSnakeLetter a b p (j / (2 * p)) (j % (2 * p))

theorem fiberSnakeSign_mul_self (p t : ℕ) : fiberSnakeSign p t * fiberSnakeSign p t = 1 := by
  unfold fiberSnakeSign
  split_ifs <;> ring

/-- `(n mod p, ⌊n / p⌋ mod p)` determines `n mod p²`. -/
theorem mod_sq_eq_of {p n n' : ℕ} (h1 : n % p = n' % p) (h2 : n / p % p = n' / p % p) :
    n % (p * p) = n' % (p * p) := by
  rw [Nat.mod_mul, Nat.mod_mul, h1, h2]

/-- The coordinates of the snake's vertices. -/
theorem fiberSnake_coord {p : ℕ} [Fact p.Prime] {P : Type} [Group P]
    (κ : P × C2 → ZMod p × ZMod p × ZMod p) (x y : P)
    (h1 : κ 1 = 0)
    (hb : ∀ h, κ (h * ((y, 1) : P × C2)) = κ h + (1, 0, 0))
    (ha0 : ∀ h, (κ h).1 = 0 → κ (h * ((x, zeta) : P × C2)) = κ h)
    (ha1 : ∀ h, (κ h).1 = 1 → κ (h * ((x, zeta) : P × C2)) = κ h + (0, 1, 1))
    (ham : ∀ h, (κ h).1 = -1 → κ (h * ((x, zeta) : P × C2)) = κ h + (0, 1, 0)) (j : ℕ) :
    κ (walkProd (fiberSnakeWord ((x, zeta) : P × C2) (y, 1) p) j) =
        fiberSnakeCoord p (j / (2 * p)) (j % (2 * p)) ∧
      (walkProd (fiberSnakeWord ((x, zeta) : P × C2) (y, 1) p) j).2 =
        fiberSnakeEps p (j % (2 * p)) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp0 : 0 < 2 * p := by omega
  have hpZ : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  have hbinv : ∀ h, κ (h * ((y, 1) : P × C2)⁻¹) = κ h - (1, 0, 0) := by
    intro h
    have e := hb (h * ((y, 1) : P × C2)⁻¹)
    rw [inv_mul_cancel_right] at e
    rw [e, add_sub_cancel_right]
  induction j with
  | zero =>
    rw [walkProd_zero, h1, Nat.zero_div, Nat.zero_mod]
    refine ⟨?_, ?_⟩
    · rw [fiberSnakeCoord, if_pos (by omega)]
      ext <;> simp
    · simp [fiberSnakeEps, show 0 < p by omega]
  | succ j ih =>
    obtain ⟨ihκ, ihε⟩ := ih
    set t := j / (2 * p) with ht
    set r := j % (2 * p) with hr
    have hr2 : r < 2 * p := Nat.mod_lt _ hp0
    have hjtr : r + 2 * p * t = j := Nat.mod_add_div j (2 * p)
    rw [walkProd_succ]
    have hw : fiberSnakeWord ((x, zeta) : P × C2) (y, 1) p j =
        fiberSnakeLetter (x, zeta) (y, 1) p t r := rfl
    rw [hw]
    by_cases hlast : r = 2 * p - 1
    · -- the turn at row `0`: next block
      have hnext : (j + 1) / (2 * p) = t + 1 ∧ (j + 1) % (2 * p) = 0 :=
        (Nat.div_mod_unique hp0).2 ⟨by rw [mul_add, mul_one, zero_add, ← hjtr, hlast]; omega,
          hp0⟩
      rw [hnext.1, hnext.2]
      have hlet : fiberSnakeLetter ((x, zeta) : P × C2) (y, 1) p t r = (x, zeta) := by
        rw [fiberSnakeLetter, if_pos (Or.inr hlast)]
      rw [hlet]
      have hrow : (κ (walkProd (fiberSnakeWord ((x, zeta) : P × C2) (y, 1) p) j)).1 = 0 := by
        rw [ihκ, fiberSnakeCoord, if_neg (by omega)]
        have e : ((r : ℕ) : ZMod p) + 1 = 0 := by
          rw [hlast, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega), Nat.cast_mul, hpZ,
            mul_zero]
        simp [e]
      refine ⟨?_, ?_⟩
      · rw [ha0 _ hrow, ihκ, fiberSnakeCoord, if_neg (by omega), fiberSnakeCoord, if_pos (by omega)]
        have e : ((r : ℕ) : ZMod p) + 1 = 0 := by
          rw [hlast, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega), Nat.cast_mul, hpZ,
            mul_zero]
        rw [e]
        simp
      · rw [Prod.snd_mul, ihε, fiberSnakeEps, if_neg (by omega), fiberSnakeEps, if_pos (by omega)]
        exact zeta_mul_zeta
    · have hnext : (j + 1) / (2 * p) = t ∧ (j + 1) % (2 * p) = r + 1 :=
        (Nat.div_mod_unique hp0).2 ⟨by omega, by omega⟩
      rw [hnext.1, hnext.2]
      by_cases hturn : r = p - 1
      · -- the turn at row `±1`: second fiber of the block
        have hlet : fiberSnakeLetter ((x, zeta) : P × C2) (y, 1) p t r = (x, zeta) := by
          rw [fiberSnakeLetter, if_pos (Or.inl hturn)]
        rw [hlet]
        have hrZ : ((r : ℕ) : ZMod p) = -1 := by
          rw [hturn, Nat.cast_sub (by omega), hpZ, Nat.cast_one, zero_sub]
        have hr1Z : ((r + 1 : ℕ) : ZMod p) + 1 = 1 := by
          rw [hturn, Nat.sub_add_cancel (by omega), hpZ, zero_add]
        refine ⟨?_, ?_⟩
        · rw [fiberSnakeCoord, if_neg (by omega), hr1Z]
          by_cases hσ : t % p = p - 1
          · have hrow : (κ (walkProd (fiberSnakeWord ((x, zeta) : P × C2) (y, 1) p) j)).1 = 1 := by
              rw [ihκ, fiberSnakeCoord, if_pos (by omega), fiberSnakeSign, if_pos hσ, hrZ]
              ring
            have hdiv : (t + 1) / p = t / p + 1 :=
              ((Nat.div_mod_unique (c := 0) (by omega)).2 ⟨by
                have := Nat.mod_add_div t p
                rw [hσ] at this
                rw [mul_add, mul_one]
                omega, by omega⟩).1
            rw [ha1 _ hrow, ihκ, fiberSnakeCoord, if_pos (by omega), fiberSnakeSign, if_pos hσ,
              hdiv, hrZ]
            push_cast
            ext <;> simp
          · have hrow : (κ (walkProd (fiberSnakeWord ((x, zeta) : P × C2) (y, 1) p) j)).1 = -1 := by
              rw [ihκ, fiberSnakeCoord, if_pos (by omega), fiberSnakeSign, if_neg hσ, hrZ]
              ring
            have hlt : t % p + 1 < p := by
              have := Nat.mod_lt t (show 0 < p by omega)
              omega
            have hdiv : (t + 1) / p = t / p :=
              ((Nat.div_mod_unique (c := t % p + 1) (by omega)).2 ⟨by
                have := Nat.mod_add_div t p
                omega, by omega⟩).1
            rw [ham _ hrow, ihκ, fiberSnakeCoord, if_pos (by omega), fiberSnakeSign, if_neg hσ,
              hdiv, hrZ]
            ext <;> simp
        · rw [Prod.snd_mul, ihε, fiberSnakeEps, if_pos (by omega), fiberSnakeEps, if_neg (by omega)]
          exact one_mul _
      · by_cases hlow : r < p
        · have hlow' : r + 1 < p := by omega
          refine ⟨?_, ?_⟩
          · rw [fiberSnakeCoord, if_pos hlow']
            by_cases hσ : t % p = p - 1
            · have hlet : fiberSnakeLetter ((x, zeta) : P × C2) (y, 1) p t r =
                  ((y, 1) : P × C2)⁻¹ := by
                rw [fiberSnakeLetter, if_neg (by omega), if_pos (iff_of_true hlow hσ)]
              rw [hlet, hbinv, ihκ, fiberSnakeCoord, if_pos hlow, fiberSnakeSign, if_pos hσ]
              ext <;> simp
              ring
            · have hlet : fiberSnakeLetter ((x, zeta) : P × C2) (y, 1) p t r =
                  ((y, 1) : P × C2) := by
                rw [fiberSnakeLetter, if_neg (by omega), if_neg (fun h => hσ (h.1 hlow))]
              rw [hlet, hb, ihκ, fiberSnakeCoord, if_pos hlow, fiberSnakeSign, if_neg hσ]
              ext <;> simp
          · have hlet : (fiberSnakeLetter ((x, zeta) : P × C2) (y, 1) p t r).2 = 1 := by
              rw [fiberSnakeLetter, if_neg (by omega)]
              split_ifs <;> simp
            rw [Prod.snd_mul, hlet, mul_one, ihε, fiberSnakeEps, if_pos hlow, fiberSnakeEps,
              if_pos hlow']
        · refine ⟨?_, ?_⟩
          · rw [fiberSnakeCoord, if_neg (by omega)]
            by_cases hσ : t % p = p - 1
            · have hlet : fiberSnakeLetter ((x, zeta) : P × C2) (y, 1) p t r =
                  ((y, 1) : P × C2) := by
                rw [fiberSnakeLetter, if_neg (by omega), if_neg (fun h => hlow (h.2 hσ))]
              rw [hlet, hb, ihκ, fiberSnakeCoord, if_neg hlow, fiberSnakeSign, if_pos hσ]
              ext <;> simp
            · have hlet : fiberSnakeLetter ((x, zeta) : P × C2) (y, 1) p t r =
                  ((y, 1) : P × C2)⁻¹ := by
                rw [fiberSnakeLetter, if_neg (by omega), if_pos (iff_of_false hlow hσ)]
              rw [hlet, hbinv, ihκ, fiberSnakeCoord, if_neg hlow, fiberSnakeSign, if_neg hσ]
              ext <;> simp
              ring
          · have hlet : (fiberSnakeLetter ((x, zeta) : P × C2) (y, 1) p t r).2 = 1 := by
              rw [fiberSnakeLetter, if_neg (by omega)]
              split_ifs <;> simp
            rw [Prod.snd_mul, hlet, mul_one, ihε, fiberSnakeEps, if_neg hlow, fiberSnakeEps,
              if_neg (by omega)]

/-- **Distinct fibers.** Two vertices of the snake (blocks `t, t' < p²`, positions `r, r' < 2 p`)
with equal coordinates are equal: `(t mod p, ⌊t / p⌋ mod p)` determines `t mod p²`. -/
theorem fiberSnake_inj {p : ℕ} [Fact p.Prime] {t t' r r' : ℕ} (ht : t < p * p) (ht' : t' < p * p)
    (hr : r < 2 * p) (hr' : r' < 2 * p)
    (h : fiberSnakeCoord p t r = fiberSnakeCoord p t' r')
    (he : fiberSnakeEps p r = fiberSnakeEps p r') :
    t = t' ∧ r = r' := by
  unfold fiberSnakeEps at he
  unfold fiberSnakeCoord at h
  by_cases hl : r < p <;> by_cases hl' : r' < p
  · rw [if_pos hl, if_pos hl'] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hrow, hu, hv⟩ := h
    rw [ZMod.natCast_eq_natCast_iff'] at hu hv
    have hq : t / p < p := Nat.div_lt_of_lt_mul ht
    have hq' : t' / p < p := Nat.div_lt_of_lt_mul ht'
    rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at hv
    have htt : t = t' := by
      rw [← Nat.mod_add_div t p, ← Nat.mod_add_div t' p, hu, hv]
    subst htt
    refine ⟨rfl, ?_⟩
    have hrr : (r : ZMod p) = r' := by
      linear_combination (fiberSnakeSign p t) * hrow
        - ((r : ZMod p) - r') * fiberSnakeSign_mul_self p t
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'] at hrr
    exact hrr
  · rw [if_pos hl, if_neg hl'] at he
    exact absurd he.symm zeta_ne_one
  · rw [if_neg hl, if_pos hl'] at he
    exact absurd he zeta_ne_one
  · rw [if_neg hl, if_neg hl'] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hrow, hu, hv⟩ := h
    have hu' : ((t + 1 : ℕ) : ZMod p) = ((t' + 1 : ℕ) : ZMod p) := by
      push_cast
      exact hu
    rw [ZMod.natCast_eq_natCast_iff'] at hu' hv
    have hsq := mod_sq_eq_of hu' hv
    have htt : t = t' := by
      rcases Nat.lt_or_ge (t + 1) (p * p) with h1 | h1 <;>
        rcases Nat.lt_or_ge (t' + 1) (p * p) with h2 | h2
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hsq
        omega
      · have e : t' + 1 = p * p := by omega
        rw [Nat.mod_eq_of_lt h1, e, Nat.mod_self] at hsq
        omega
      · have e : t + 1 = p * p := by omega
        rw [Nat.mod_eq_of_lt h2, e, Nat.mod_self] at hsq
        omega
      · omega
    subst htt
    refine ⟨rfl, ?_⟩
    have hrr : (r : ZMod p) = r' := by
      linear_combination (-(fiberSnakeSign p t)) * hrow
        - ((r : ZMod p) - r') * fiberSnakeSign_mul_self p t
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_sub_mod (show p ≤ r by omega),
      Nat.mod_eq_sub_mod (show p ≤ r' by omega), Nat.mod_eq_of_lt (show r - p < p by omega),
      Nat.mod_eq_of_lt (show r' - p < p by omega)] at hrr
    omega

/-! ### The fiber snake -/

/-- **Fiber snake.** Let `p` be an odd prime, `P` a finite `p`-group, `a = (x, ζ) ∈ S` and
`b = (y, 1) ∈ S`, and `X = ⟨(x, 1)⟩`. Let `κ : P × ℤ₂ → (ZMod p)³` (row, `u`, `v`) be constant
on the right cosets of `X` and separate them together with the `ℤ₂`-coordinate, with `κ 1 = 0`;
let `b` add `1` to the row, and `a` fix `κ` at row `0`, add `(0, 1, 1)` at row `1` and `(0, 1, 0)`
at row `-1`. Then `mulCayley S` has a Hamiltonian cycle. (The index of `X` is `2 p³`; it is
derived, not assumed.) -/
theorem hasHamiltonianCycle_of_fiber_snake {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x y : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (hy : ((y, 1) : P × C2) ∈ S)
    (κ : P × C2 → ZMod p × ZMod p × ZMod p)
    (hX : ∀ h, κ (((x, 1) : P × C2) * h) = κ h)
    (hsep : ∀ h h', κ h = κ h' → h.2 = h'.2 →
      h * h'⁻¹ ∈ Subgroup.zpowers ((x, 1) : P × C2))
    (h1 : κ 1 = 0)
    (hb : ∀ h, κ (h * ((y, 1) : P × C2)) = κ h + (1, 0, 0))
    (ha0 : ∀ h, (κ h).1 = 0 → κ (h * ((x, zeta) : P × C2)) = κ h)
    (ha1 : ∀ h, (κ h).1 = 1 → κ (h * ((x, zeta) : P × C2)) = κ h + (0, 1, 1))
    (ham : ∀ h, (κ h).1 = -1 → κ (h * ((x, zeta) : P × C2)) = κ h + (0, 1, 0)) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  have := Fintype.ofFinite P
  set X := Subgroup.zpowers ((x, 1) : P × C2) with hXdef
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpZ : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  set m := 2 * p * (p * p) with hmdef
  have hpp : 1 ≤ p * p := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2pm : 2 * p ≤ m := Nat.le_mul_of_pos_right _ (by omega)
  have hm : 2 ≤ m := by omega
  set W := walkProd (fiberSnakeWord ((x, zeta) : P × C2) (y, 1) p) with hWdef
  have hcoord := fiberSnake_coord κ x y h1 hb ha0 ha1 ham
  -- `κ` is constant on the right cosets of `X`
  have hκX : ∀ u ∈ X, ∀ h, κ (u * h) = κ h := by
    intro u hu
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
    clear hu
    induction n using Int.induction_on with
    | zero => intro h; rw [zpow_zero, one_mul]
    | succ n ih =>
      intro h
      rw [zpow_add_one, mul_assoc, ih, hX]
    | pred n ih =>
      intro h
      rw [zpow_sub_one, mul_assoc, ih, ← hX (((x, 1) : P × C2)⁻¹ * h), mul_inv_cancel_left]
  have hsnd : ∀ u ∈ X, u.2 = 1 := by
    intro u hu
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
    simp
  -- distinct positions have distinct coordinates
  have hinj : ∀ i j, i < m → j < m → κ (W i) = κ (W j) → (W i).2 = (W j).2 → i = j := by
    intro i j hi hj hκ hε
    obtain ⟨hκi, hεi⟩ := hcoord i
    obtain ⟨hκj, hεj⟩ := hcoord j
    rw [← hWdef] at hκi hεi hκj hεj
    rw [hκi, hκj] at hκ
    rw [hεi, hεj] at hε
    have hti : i / (2 * p) < p * p := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hi (by rw [hmdef]))
    have htj : j / (2 * p) < p * p := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hj (by rw [hmdef]))
    obtain ⟨ht,
      hr⟩ := fiberSnake_inj hti htj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hκ hε
    rw [← Nat.mod_add_div i (2 * p), ← Nat.mod_add_div j (2 * p), ht, hr]
  have hdist : ∀ i j, i < m → j < m → W i * (W j)⁻¹ ∈ X → i = j := by
    intro i j hi hj hX'
    refine hinj i j hi hj ?_ ?_
    · rw [← hκX _ hX' (W j), inv_mul_cancel_right]
    · have e := hsnd _ hX'
      rw [Prod.snd_mul, Prod.snd_inv, mul_inv_eq_one] at e
      exact e
  -- the index of `X` is `m`
  have hcardN : Nat.card (P × C2) = m * Nat.card X := by
    let f : Fin m → (ZMod p × ZMod p × ZMod p) × C2 := fun i => (κ (W i), (W i).2)
    have hf : Function.Injective f := by
      intro i j hij
      simp only [f, Prod.mk.injEq] at hij
      exact Fin.ext (hinj i j i.2 j.2 hij.1 hij.2)
    have hcod : Nat.card (Fin m) = Nat.card ((ZMod p × ZMod p × ZMod p) × C2) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_prod, Nat.card_prod,
        Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card (α := C2)]
      simp [hmdef]
      ring
    have hfb : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).2 ⟨hf, hcod⟩
    let Φ : Fin m × X → P × C2 := fun q => (q.2 : P × C2) * W q.1
    have hΦ : Function.Bijective Φ := by
      refine ⟨?_, ?_⟩
      · rintro ⟨i, u⟩ ⟨j, u'⟩ hij
        simp only [Φ] at hij
        have hmem : W i * (W j)⁻¹ ∈ X := by
          have e : W i * (W j)⁻¹ = (u : P × C2)⁻¹ * u' := by
            rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← hij, inv_mul_cancel_left]
          rw [e]
          exact X.mul_mem (X.inv_mem u.2) u'.2
        have hij' : i = j := Fin.ext (hdist i j i.2 j.2 hmem)
        subst hij'
        refine Prod.ext rfl (Subtype.ext (mul_right_cancel hij))
      · intro h
        obtain ⟨i, hi⟩ := hfb.2 (κ h, h.2)
        simp only [f, Prod.mk.injEq] at hi
        have hu : h * (W i)⁻¹ ∈ X := hsep h (W i) hi.1.symm hi.2.symm
        exact ⟨(i, ⟨_, hu⟩), by simp [Φ]⟩
    rw [← Nat.card_congr (Equiv.ofBijective Φ hΦ), Nat.card_prod,
      Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]
  have hcard : Fintype.card (P × C2) = m * Nat.card X := by
    rw [← Nat.card_eq_fintype_card, hcardN]
  have h3 : 3 ≤ Fintype.card (P × C2) := by
    rw [hcard]
    have := Nat.card_pos (α := X)
    nlinarith
  -- the last vertex lies in `X (1, ζ)`
  have hlast : (m - 1) / (2 * p) = p * p - 1 ∧ (m - 1) % (2 * p) = 2 * p - 1 := by
    refine (Nat.div_mod_unique (by omega)).2 ⟨?_, by omega⟩
    have := Nat.mul_sub_one (2 * p) (p * p)
    omega
  have hκz : κ (((1 : P), zeta) : P × C2) = 0 := by
    have e : (((1 : P), zeta) : P × C2) = ((x, 1) : P × C2)⁻¹ * (1 * ((x, zeta) : P × C2)) := by
      ext <;> simp
    rw [e, hκX _ (X.inv_mem (Subgroup.mem_zpowers _)), ha0 _ (by rw [h1]; rfl), h1]
  have hend : W (m - 1) * (((1 : P), zeta) : P × C2)⁻¹ ∈ X := by
    obtain ⟨hκe, hεe⟩ := hcoord (m - 1)
    rw [← hWdef, hlast.1, hlast.2] at hκe
    rw [← hWdef, hlast.2] at hεe
    refine hsep _ _ ?_ ?_
    · rw [hκe, hκz, fiberSnakeCoord, if_neg (by omega)]
      have e1 : ((2 * p - 1 : ℕ) : ZMod p) + 1 = 0 := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega), Nat.cast_mul, hpZ, mul_zero]
      have e2 : ((p * p - 1 : ℕ) : ZMod p) + 1 = 0 := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hpp, Nat.cast_mul, hpZ, zero_mul]
      have e3 : ((p * p - 1 + 1) / p : ℕ) = p := by
        rw [Nat.sub_add_cancel hpp, Nat.mul_div_cancel _ (by omega)]
      rw [e1, e2, e3, hpZ]
      ext <;> simp
    · rw [hεe, fiberSnakeEps, if_neg (by omega)]
  have hwS : ∀ j, j + 1 < m → fiberSnakeWord ((x, zeta) : P × C2) (y, 1) p j ∈ S ∨
      (fiberSnakeWord ((x, zeta) : P × C2) (y, 1) p j)⁻¹ ∈ S := by
    intro j _
    simp only [fiberSnakeWord, fiberSnakeLetter]
    split_ifs
    · exact Or.inl hx
    · exact Or.inr (by rwa [inv_inv])
    · exact Or.inl hy
  exact hasHamiltonianCycle_of_odd_path hp2 hP S x hx h3 hm hcard _ hwS hdist hend

end CayleyPGroupTimesTwo
