import CayleyPGroupTimesTwo.CommutatorSnake

set_option autoImplicit false

/-!
# The prism over a Hamiltonian path

Setting: `t 0, ..., t (2k - 2)` are the labels of a path `x 0, ..., x (2k - 1)` (prefix products
`x j = walkProd t j`), and `c` is a further label. The prism is the closed walk on the grid
`2k × (r + 2)` (columns `j`, rows `e`, vertex `x j * c ^ e`) traced by the commutator snake of
`CommutatorSnake.lean`: up the column `0`, a zigzag over the columns `1, ..., 2k - 1` on the rows
`1, ..., r + 1`, one step down to the row `0`, back along the row `0`. A column step `j → j + 1`
is labelled `t j`, the step back `(t j)⁻¹`, a step up `c`, a step down `c⁻¹`.

* `prism_image`: in a commutative quotient the `n`-th prefix product maps to
  `φ (x column) * φ c ^ row`.
* `prism_prod`: if `c * t j = t j * c * γ j` with every `γ j` central, the product of one period
  of the prism word is `∏_{j < 2k - 1} γ j ^ (r + 1 or 1)` (exponent `r + 1` on even `j`, `1` on
  odd `j`). The proof follows the potential `x column * c ^ row`: only the column steps in the
  rows `r + 1` (from an even column) and `1` (from an odd column) change it.
* `alternation`: if the weighted products of all rotations of a periodic central sequence `γ`
  of period `2k`, with `γ ^ k = 1` and window product `1`, are trivial, then `γ = 1`.
-/

namespace CayleyPGroupTimesTwo

section Prism

variable {G : Type} [Group G]

/-- Label of a grid step of the prism: column step `j → j + 1` is `t j`, back is `(t j)⁻¹`, up
is `c`, down is `c⁻¹`. -/
def prismLabel (t : ℕ → G) (c : G) (x y : ℕ × ℕ) : G :=
  if y.1 = x.1 + 1 then t x.1 else if x.1 = y.1 + 1 then (t y.1)⁻¹
  else if y.2 = x.2 + 1 then c else c⁻¹

/-- The prism over the path with labels `t` and the layer label `c`, on the grid
`2k × (r + 2)`, as a `2k (r + 2)`-periodic label word. -/
def prismWord (t : ℕ → G) (c : G) (r k n : ℕ) : G :=
  prismLabel t c (snakeCoord r k (n % (2 * k * (r + 2))))
    (snakeCoord r k (n % (2 * k * (r + 2)) + 1))

theorem prismWord_of_lt (t : ℕ → G) (c : G) {r k n : ℕ} (hn : n < 2 * k * (r + 2)) :
    prismWord t c r k n = prismLabel t c (snakeCoord r k n) (snakeCoord r k (n + 1)) := by
  rw [prismWord, Nat.mod_eq_of_lt hn]

theorem prismLabel_right (t : ℕ → G) (c : G) {x y : ℕ × ℕ} (h : y.1 = x.1 + 1) :
    prismLabel t c x y = t x.1 := by
  rw [prismLabel, if_pos h]

theorem prismLabel_left (t : ℕ → G) (c : G) {x y : ℕ × ℕ} (h : x.1 = y.1 + 1) :
    prismLabel t c x y = (t y.1)⁻¹ := by
  rw [prismLabel, if_neg (by omega), if_pos h]

theorem prismLabel_up (t : ℕ → G) (c : G) {x y : ℕ × ℕ} (h1 : y.1 = x.1)
    (h : y.2 = x.2 + 1) : prismLabel t c x y = c := by
  rw [prismLabel, if_neg (by omega), if_neg (by omega), if_pos h]

theorem prismLabel_down (t : ℕ → G) (c : G) {x y : ℕ × ℕ} (h1 : y.1 = x.1)
    (h : x.2 = y.2 + 1) : prismLabel t c x y = c⁻¹ := by
  rw [prismLabel, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The labels of the prism lie in `S ∪ S⁻¹`. -/
theorem prismWord_mem (S : Set G) {t : ℕ → G} {c : G} (ht : ∀ j, t j ∈ S ∨ (t j)⁻¹ ∈ S)
    (hc : c ∈ S) (r k n : ℕ) : prismWord t c r k n ∈ S ∨ (prismWord t c r k n)⁻¹ ∈ S := by
  unfold prismWord prismLabel
  split_ifs
  · exact ht _
  · rw [inv_inv]; exact (ht _).symm
  · exact Or.inl hc
  · exact Or.inr (by rwa [inv_inv])

/-- The prism word is periodic of period `2k (r + 2)`. -/
theorem prismWord_periodic (t : ℕ → G) (c : G) (r k n : ℕ) :
    prismWord t c r k (n + 2 * k * (r + 2)) = prismWord t c r k n := by
  rw [prismWord, prismWord, Nat.add_mod_right]

/-- The image of the prism in a commutative quotient: the `n`-th prefix product maps to
`φ (walkProd t column) * φ c ^ row`. -/
theorem prism_image {Q : Type} [CommGroup Q] (φ : G →* Q) (t : ℕ → G) (c : G) {r k : ℕ}
    (hk : 1 ≤ k) : ∀ n, n ≤ 2 * k * (r + 2) →
      φ (walkProd (prismWord t c r k) n) =
        φ (walkProd t (snakeCoord r k n).1) * φ c ^ (snakeCoord r k n).2 := by
  have htot := snake_total (r := r) hk
  intro n
  induction n with
  | zero => intro _; rw [snakeCoord_p1 (by omega)]; simp
  | succ n ih =>
    intro hn
    rw [walkProd_succ, map_mul, ih (by omega), prismWord_of_lt t c (by omega)]
    rcases snake_step (r := r) hk (t := n) (by omega) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [prismLabel_right t c h1, h1, h2, walkProd_succ, map_mul]
      exact mul_right_comm _ _ _
    · rw [prismLabel_left t c h1, map_inv, h1, ← h2, walkProd_succ, map_mul,
        mul_right_comm (φ (walkProd t _)) (φ (t _)), mul_inv_cancel_right]
    · rw [prismLabel_up t c h1 h2, h1, h2, pow_succ, mul_assoc]
    · rw [prismLabel_down t c h1 h2, map_inv, h1, h2, pow_succ, ← mul_assoc,
        mul_inv_cancel_right]

/-! ### The voltage of the prism -/

/-- Exponent of the commutator `γ j` in the voltage of the prism: `r + 1` on even columns, `1`
on odd columns. -/
def altE (r j : ℕ) : ℕ := if j % 2 = 0 then r + 1 else 1

theorem altE_add (r n : ℕ) : altE r n + altE r (n + 1) = r + 2 := by
  unfold altE
  split_ifs <;> omega

/-- A prefix product of central elements is central. -/
theorem walkProd_central {γ : ℕ → G} (hγ : ∀ j g, g * γ j = γ j * g) (n : ℕ) (g : G) :
    g * walkProd γ n = walkProd γ n * g := by
  induction n with
  | zero => simp
  | succ n ih => rw [walkProd_succ, ← mul_assoc, ih, mul_assoc, hγ, mul_assoc]

/-- The phase structure of the snake used by the prism: before the row `0` is reached, every
column step goes to the right, from the row `r + 1` on even columns and from the row `1` on odd
columns. -/
theorem snake_right_rows {r k n : ℕ} (hk : 1 ≤ k) (hn : n < snakeT3 r k + (r + 2)) :
    ¬ (snakeCoord r k n).1 = (snakeCoord r k (n + 1)).1 + 1 ∧
      ((snakeCoord r k (n + 1)).1 = (snakeCoord r k n).1 + 1 →
        (snakeCoord r k n).2 = altE r (snakeCoord r k n).1) := by
  have htot := snake_total (r := r) hk
  rcases snake_cases (r := r) (k := k) (t := n) (by omega) hk with
    h | ⟨q, ρ, hq, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩ | ⟨h1, _⟩
  · rw [snakeCoord_p1 h, snakeCoord_p1_le (by omega)]
    exact ⟨by simp, by simp⟩
  · rw [snakeCoord_blk hq hρ, show r + 1 + (2 * r + 2) * q + ρ + 1 =
      r + 1 + (2 * r + 2) * q + (ρ + 1) by ring, snakeCoord_blk_le hq (by omega)]
    unfold snakeBlock altE
    split_ifs <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;> (try dsimp only at *) <;> omega
  · by_cases hρ0 : ρ = 0
    · subst hρ0
      rw [snakeCoord_p3 hρ, if_pos rfl, add_assoc, snakeCoord_p3_le le_rfl (by omega)]
      refine ⟨by simp only; omega, fun _ => ?_⟩
      unfold altE
      rw [if_pos (by omega)]
    · rw [snakeCoord_p3 hρ, if_neg hρ0, add_assoc, snakeCoord_p3_le (by omega) (by omega)]
      exact ⟨by simp only; omega, fun h => by simp only at h; omega⟩
  · exfalso; omega

section Voltage

variable {t γ : ℕ → G} {c : G} (hγ : ∀ j g, g * γ j = γ j * g)
  (hct : ∀ j, c * t j = t j * c * γ j)
include hγ hct

/-- A column step to the right at the row `e`. -/
theorem prism_right_step (j e : ℕ) (E : G) (hE : ∀ g, g * E = E * g) :
    walkProd t j * c ^ e * E * t j = walkProd t (j + 1) * c ^ e * (E * γ j ^ e) := by
  have h1 : c ^ e * t j = t j * c ^ e * γ j ^ e := by
    have := pow_mul_pow_comm_central (hγ j) (hct j) e 1
    rwa [pow_one, one_mul] at this
  have h2 : E * γ j ^ e = γ j ^ e * E := (hE _).symm
  calc walkProd t j * c ^ e * E * t j = walkProd t j * (c ^ e * t j) * E := by
        rw [mul_assoc (walkProd t j * c ^ e), ← hE (t j)]; simp only [mul_assoc]
    _ = walkProd t (j + 1) * c ^ e * (E * γ j ^ e) := by
        rw [h1, h2, walkProd_succ]; simp only [mul_assoc]

/-- The prism potential before the row `0`: the `n`-th prefix product of the prism word is
`walkProd t col * c ^ row * ∏_{j < col} γ j ^ altE r j`. -/
theorem prism_potential {r k : ℕ} (hk : 1 ≤ k) : ∀ n, n ≤ snakeT3 r k + (r + 2) →
    walkProd (prismWord t c r k) n = walkProd t (snakeCoord r k n).1 *
      c ^ (snakeCoord r k n).2 * walkProd (fun j => γ j ^ altE r j) (snakeCoord r k n).1 := by
  have htot := snake_total (r := r) hk
  have hcen : ∀ j g, g * γ j ^ altE r j = γ j ^ altE r j * g := fun j g =>
    ((show Commute g (γ j) from hγ j g).pow_right _).eq
  intro n
  induction n with
  | zero => intro _; rw [snakeCoord_p1 (by omega)]; simp
  | succ n ih =>
    intro hn
    obtain ⟨hnl, hrow⟩ := snake_right_rows (r := r) hk (n := n) (by omega)
    rw [walkProd_succ, ih (by omega), prismWord_of_lt t c (by omega)]
    rcases snake_step (r := r) hk (t := n) (by omega) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [prismLabel_right t c h1, prism_right_step hγ hct _ _ _ (walkProd_central hcen _),
        h1, h2, walkProd_succ (fun j => γ j ^ altE r j), hrow h1]
    · exact absurd h1 hnl
    · rw [prismLabel_up t c h1 h2, h1, h2, pow_succ, mul_assoc (walkProd t _ * c ^ _),
        ← walkProd_central hcen _ c]
      simp only [mul_assoc]
    · rw [prismLabel_down t c h1 h2, h1, h2, pow_succ, mul_assoc (walkProd t _ * (c ^ _ * c)),
        ← walkProd_central hcen _ c⁻¹]
      simp only [mul_assoc, mul_inv_cancel_left]

/-- The product of one period of the prism word: `∏_{j < 2k - 1} γ j ^ altE r j`. -/
theorem prism_prod {r k : ℕ} (hk : 1 ≤ k) :
    walkProd (prismWord t c r k) (2 * k * (r + 2)) =
      walkProd (fun j => γ j ^ altE r j) (2 * k - 1) := by
  have htot := snake_total (r := r) hk
  have hcen : ∀ j g, g * γ j ^ altE r j = γ j ^ altE r j * g := fun j g =>
    ((show Commute g (γ j) from hγ j g).pow_right _).eq
  set T := snakeT3 r k + (r + 2) with hT
  have hstart := prism_potential hγ hct (r := r) hk T le_rfl
  rw [snakeCoord_p4 le_rfl, show 2 * k - 1 - (T - snakeT3 r k - (r + 2)) = 2 * k - 1 by omega,
    pow_zero, mul_one] at hstart
  have key : ∀ a, a ≤ 2 * k - 1 → walkProd (prismWord t c r k) (T + a) =
      walkProd t (2 * k - 1 - a) * walkProd (fun j => γ j ^ altE r j) (2 * k - 1) := by
    intro a
    induction a with
    | zero => intro _; simpa using hstart
    | succ a ih =>
      intro ha
      rw [← add_assoc, walkProd_succ, ih (by omega), prismWord_of_lt t c (by omega),
        snakeCoord_p4 (by omega), snakeCoord_p4 (by omega),
        prismLabel_left t c (by simp only; omega)]
      rw [show 2 * k - 1 - (T + a + 1 - snakeT3 r k - (r + 2)) = 2 * k - 1 - (a + 1) by omega,
        show 2 * k - 1 - a = (2 * k - 1 - (a + 1)) + 1 by omega, walkProd_succ,
        mul_assoc (walkProd t _ * t _), ← walkProd_central hcen _ (t _)⁻¹]
      simp only [mul_assoc, mul_inv_cancel_left]
  have h := key (2 * k - 1) le_rfl
  rw [show T + (2 * k - 1) = 2 * k * (r + 2) by omega, Nat.sub_self, walkProd_zero, one_mul] at h
  exact h

end Voltage

end Prism

/-! ### Alternation over the rotations -/

section Alternation

variable {C : Type} [CommGroup C]

/-- Products of the weighted words of two consecutive rotations. -/
theorem alt_pair (γ : ℕ → C) (r i : ℕ) : ∀ n, 1 ≤ n →
    walkProd (fun j => γ (i + j) ^ altE r j) n * walkProd (fun j => γ (i + 1 + j) ^ altE r j) n =
      walkProd (fun j => γ (i + j)) n ^ (r + 2) * (γ i)⁻¹ * γ (i + n) ^ altE r (n - 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [zero_add, walkProd_succ, walkProd_zero, one_mul, add_zero, Nat.sub_self]
      have hE : altE r 0 = r + 1 := by simp [altE]
      rw [hE, show i + 1 = i + 1 from rfl, pow_succ (γ i) (r + 1), mul_inv_cancel_right]
    · rw [walkProd_succ, walkProd_succ, walkProd_succ, mul_mul_mul_comm, ih hpos,
        show n + 1 - 1 = n by omega, show i + 1 + n = i + (n + 1) by ring, mul_pow]
      have hE := altE_add r (n - 1)
      rw [show n - 1 + 1 = n by omega] at hE
      have : γ (i + n) ^ (r + 2) = γ (i + n) ^ altE r (n - 1) * γ (i + n) ^ altE r n := by
        rw [← pow_add, hE]
      rw [this]
      simp only [mul_assoc, mul_comm, mul_left_comm]

/-- **Alternation.** Let `γ` be `2k`-periodic in a commutative group, with `γ m ^ k = 1` and
every window product of length `2k` equal to `1`. If the weighted product
`∏_{j < 2k - 1} γ (i + j) ^ altE r j` is `1` for every rotation `i`, then `γ = 1`. -/
theorem alternation (γ : ℕ → C) (r k : ℕ) (hk : 1 ≤ k) (hper : ∀ m, γ (m + 2 * k) = γ m)
    (hsum : ∀ i, walkProd (fun j => γ (i + j)) (2 * k) = 1) (hexp : ∀ m, γ m ^ k = 1)
    (hV : ∀ i, walkProd (fun j => γ (i + j) ^ altE r j) (2 * k - 1) = 1) : ∀ m, γ m = 1 := by
  -- consecutive terms are inverse
  have hinv : ∀ i, γ i * γ (i + (2 * k - 1)) = 1 := by
    intro i
    have h := alt_pair γ r i (2 * k - 1) (by omega)
    rw [hV, hV, one_mul] at h
    have hs := hsum i
    rw [show 2 * k = (2 * k - 1) + 1 by omega, walkProd_succ] at hs
    have hW : walkProd (fun j => γ (i + j)) (2 * k - 1) = (γ (i + (2 * k - 1)))⁻¹ :=
      eq_inv_of_mul_eq_one_left hs
    have hE : altE r (2 * k - 1 - 1) = r + 1 := by
      unfold altE; rw [if_pos (by omega)]
    rw [hW, hE, inv_pow, pow_succ] at h
    rw [mul_right_comm, mul_inv_rev, inv_mul_cancel_right, ← mul_inv_rev] at h
    exact inv_eq_one.1 h.symm
  have hnext : ∀ i, γ (i + 1) = (γ i)⁻¹ := by
    intro i
    have h := hinv (i + 1)
    rw [show i + 1 + (2 * k - 1) = i + 2 * k by omega, hper] at h
    exact eq_inv_of_mul_eq_one_left h
  have heven : ∀ q, γ (2 * q) = γ 0 ∧ γ (2 * q + 1) = (γ 0)⁻¹ := by
    intro q
    induction q with
    | zero => exact ⟨rfl, hnext 0⟩
    | succ q ih =>
      have h1 : γ (2 * (q + 1)) = γ 0 := by
        rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, hnext, ih.2, inv_inv]
      exact ⟨h1, by rw [hnext, h1]⟩
  -- the weighted product of the rotation `0`
  have hprod : ∀ q, walkProd (fun j => γ j ^ altE r j) (2 * q + 1) =
      γ 0 ^ ((q + 1) * (r + 1)) * (γ 0 ^ q)⁻¹ := by
    intro q
    induction q with
    | zero => simp [altE]
    | succ q ih =>
      rw [show 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1 by ring, walkProd_succ, walkProd_succ, ih,
        (heven q).2, show 2 * q + 1 + 1 = 2 * (q + 1) by ring, (heven (q + 1)).1]
      have h1 : altE r (2 * q + 1) = 1 := by unfold altE; rw [if_neg (by omega)]
      have h2 : altE r (2 * (q + 1)) = r + 1 := by unfold altE; rw [if_pos (by omega)]
      rw [h1, h2, pow_one, show (q + 1 + 1) * (r + 1) = (q + 1) * (r + 1) + (r + 1) by ring,
        pow_add, pow_succ]
      group
  have h0 := hV 0
  simp only [zero_add] at h0
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega, hprod, pow_mul,
    hexp, one_pow, one_mul, inv_eq_one] at h0
  have hg : γ 0 = 1 := by
    have := hexp 0
    rw [pow_succ, h0, one_mul] at this
    exact this
  intro m
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [(heven q).1, hg]
  · rw [(heven q).2, hg, inv_one]

end Alternation

end CayleyPGroupTimesTwo
