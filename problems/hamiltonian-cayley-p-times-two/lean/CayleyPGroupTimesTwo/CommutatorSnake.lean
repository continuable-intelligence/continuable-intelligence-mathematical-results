import CayleyPGroupTimesTwo.Residual

set_option autoImplicit false

/-!
# The commutator snake

Source (read): E. Ghaderpour, D. W. Morris, arXiv:1111.6216v1, Lemma 3.3, credited there to
K. Keating and D. Witte (1985, Case 6.1): if `|σ₁|` is even, an explicit Hamiltonian cycle of
`Cay(G/G'; {σ₁, σ₂})` has voltage `[σ₁, σ₂]`, which generates `G'`. Our form and proof:

* `snakeCoord r k t`: the `t`-th grid point `(column, row)` of a Hamiltonian cycle of the grid
  `2k × (r + 2)`: up the first column, a zigzag through the columns `1, ..., 2k - 2` on the rows
  `1, ..., r + 1`, down the last column, back along the row `0`. `snakeIndex` is a left inverse
  (`snakeIndex_coord`), `snake_step` says that consecutive points differ by one grid unit.
* `snakeWord a b r k`: the label word of the snake (`a` right, `a⁻¹` left, `b` up, `b⁻¹` down),
  periodic of period `2k (r + 2)`. `snake_image`: in a quotient where `a` and `b` commute, the
  prefix products are the grid elements `a ^ column * b ^ row`. `snake_prod`, `snake_prod_mul`:
  with `d = a⁻¹ b⁻¹ a b` central, the product of one period is `d ^ (1 - k (r + 2))`.
* `hasHamiltonianCycle_of_commutator_snake` (every finite group): `a, b ∈ S` generate `G`,
  `d = a⁻¹ b⁻¹ a b ≠ 1` is central of odd order, and some `χ : G →* ℤ₂` has `χ a ≠ 1`. Then
  `mulCayley S` has a Hamiltonian cycle. In `Q = G / ⟨d⟩` the image `u` of `a` has even order
  `2k`, the image `v` of `b` has order `m = r + 2 ≥ 2` modulo `⟨u⟩`, the grid `u ^ j v ^ i` is all
  of `Q`, and `d ^ k = 1` (from `a ^ (2k) ∈ ⟨d⟩` and `|d|` odd); so the voltage of the snake is
  `d`, and the Factor Group Lemma (`factor_group_lemma`, kernel `⟨d⟩`) gives the cycle.
* `hasHamiltonianCycle_of_two_generators`: the case `G = P × ℤ₂`, `|P|` odd, `a` odd.

The lemma is uniform in the group, the pair and the grid size; no group, word or cycle is
inspected case by case.
-/

namespace CayleyPGroupTimesTwo

/-- Prefix products along a constant run of labels. -/
theorem walkProd_run {M : Type} [Monoid M] (w : ℕ → M) (t0 L : ℕ) (c : M)
    (h : ∀ i, i < L → w (t0 + i) = c) : walkProd w (t0 + L) = walkProd w t0 * c ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← add_assoc, walkProd_succ, ih (fun i hi => h i (by omega)), h L (by omega), pow_succ,
      mul_assoc]

/-- Start of the third phase of the commutator snake on the grid `2k × (r + 2)`. -/
def snakeT3 (r k : ℕ) : ℕ := r + 1 + (2 * r + 2) * (k - 1)

/-- Grid point at offset `ρ` of block `q` of the commutator snake. -/
def snakeBlock (r q ρ : ℕ) : ℕ × ℕ :=
  if ρ = 0 then (2 * q, r + 1) else if ρ ≤ r + 1 then (2 * q + 1, r + 2 - ρ)
  else (2 * q + 2, ρ - r - 1)

/-- Grid point `(column, row)` of the `t`-th vertex of the commutator snake on the grid
`2k × (r + 2)`. -/
def snakeCoord (r k t : ℕ) : ℕ × ℕ :=
  if t < r + 1 then (0, t)
  else if t < snakeT3 r k then
    snakeBlock r ((t - (r + 1)) / (2 * r + 2)) ((t - (r + 1)) % (2 * r + 2))
  else if t = snakeT3 r k then (2 * k - 2, r + 1)
  else if t < snakeT3 r k + (r + 2) then (2 * k - 1, r + 2 - (t - snakeT3 r k))
  else (2 * k - 1 - (t - snakeT3 r k - (r + 2)), 0)

/-- Length of the snake: the four phases fill the grid `2k × (r + 2)`. -/
theorem snake_total {r k : ℕ} (hk : 1 ≤ k) :
    snakeT3 r k + (r + 2) + (2 * k - 1) = 2 * k * (r + 2) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [snakeT3, show k' + 1 - 1 = k' by omega, show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega]
  ring

/-- The first phase: up the first column. -/
theorem snakeCoord_p1 {r k t : ℕ} (ht : t < r + 1) : snakeCoord r k t = (0, t) := by
  rw [snakeCoord, if_pos ht]

/-- The second phase: block `q`, offset `ρ`. -/
theorem snakeCoord_blk {r k q ρ : ℕ} (hq : q < k - 1) (hρ : ρ < 2 * r + 2) :
    snakeCoord r k (r + 1 + (2 * r + 2) * q + ρ) = snakeBlock r q ρ := by
  have hle : (2 * r + 2) * (q + 1) ≤ (2 * r + 2) * (k - 1) := Nat.mul_le_mul_left _ (by omega)
  rw [mul_add, mul_one] at hle
  obtain ⟨h1, h2⟩ := div_mod_of_eq (m := r + 1 + (2 * r + 2) * q + ρ - (r + 1))
    (r := 2 * r + 2) (q := q) (ρ := ρ) (by omega) hρ (by omega)
  rw [snakeCoord, snakeT3, if_neg (by omega), if_pos (by omega), h1, h2]

/-- The third phase: one step right, then down the last column. -/
theorem snakeCoord_p3 {r k ρ : ℕ} (hρ : ρ < r + 2) :
    snakeCoord r k (snakeT3 r k + ρ) =
      if ρ = 0 then (2 * k - 2, r + 1) else (2 * k - 1, r + 2 - ρ) := by
  have h0 : r + 1 ≤ snakeT3 r k := by rw [snakeT3]; omega
  rw [snakeCoord, if_neg (by omega), if_neg (by omega)]
  by_cases hρ0 : ρ = 0
  · rw [if_pos (by omega), if_pos hρ0]
  · rw [if_neg (by omega), if_pos (by omega), if_neg hρ0, show snakeT3 r k + ρ - snakeT3 r k = ρ
      by omega]

/-- The fourth phase: back along the row `0`. -/
theorem snakeCoord_p4 {r k t : ℕ} (ht : snakeT3 r k + (r + 2) ≤ t) :
    snakeCoord r k t = (2 * k - 1 - (t - snakeT3 r k - (r + 2)), 0) := by
  have h0 : r + 1 ≤ snakeT3 r k := by rw [snakeT3]; omega
  rw [snakeCoord, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The start of block `q` (also the start of the third phase for `q = k - 1`). -/
theorem snakeCoord_start {r k q : ℕ} (hq : q ≤ k - 1) :
    snakeCoord r k (r + 1 + (2 * r + 2) * q) = (2 * q, r + 1) := by
  rcases lt_or_eq_of_le hq with hq | rfl
  · have := snakeCoord_blk (r := r) (k := k) hq (ρ := 0) (by omega)
    rw [add_zero] at this
    rw [this, snakeBlock, if_pos rfl]
  · have := snakeCoord_p3 (r := r) (k := k) (ρ := 0) (by omega)
    rw [add_zero, if_pos rfl] at this
    rw [show r + 1 + (2 * r + 2) * (k - 1) = snakeT3 r k from rfl, this]
    congr 1
    omega

/-- Inside block `q`, offsets up to the end of the block. -/
theorem snakeCoord_blk_le {r k q ρ : ℕ} (hq : q < k - 1) (hρ : ρ ≤ 2 * r + 2) :
    snakeCoord r k (r + 1 + (2 * r + 2) * q + ρ) = snakeBlock r q ρ := by
  rcases lt_or_eq_of_le hρ with hρ | rfl
  · exact snakeCoord_blk hq hρ
  · rw [show r + 1 + (2 * r + 2) * q + (2 * r + 2) = r + 1 + (2 * r + 2) * (q + 1) by ring,
      snakeCoord_start (by omega), snakeBlock, if_neg (by omega), if_neg (by omega)]
    congr 1
    omega

/-- Phase three, offsets `1 ≤ ρ ≤ r + 2`. -/
theorem snakeCoord_p3_le {r k ρ : ℕ} (h1 : 1 ≤ ρ) (hρ : ρ ≤ r + 2) :
    snakeCoord r k (snakeT3 r k + ρ) = (2 * k - 1, r + 2 - ρ) := by
  rcases lt_or_eq_of_le hρ with hρ | rfl
  · rw [snakeCoord_p3 hρ, if_neg (by omega)]
  · rw [snakeCoord_p4 le_rfl]
    congr 1
    · omega
    · omega

/-- The first column, rows `0, ..., r + 1`. -/
theorem snakeCoord_p1_le {r k t : ℕ} (ht : t ≤ r + 1) :
    snakeCoord r k t = (0, t) := by
  rcases lt_or_eq_of_le ht with ht | rfl
  · exact snakeCoord_p1 ht
  · have := snakeCoord_start (r := r) (k := k) (q := 0) (by omega)
    rw [mul_zero, add_zero, mul_zero] at this
    exact this

/-- Every index of one period lies in one of the four phases. -/
theorem snake_cases {r k t : ℕ} (ht : t < 2 * k * (r + 2)) (hk : 1 ≤ k) :
    t < r + 1 ∨ (∃ q ρ, q < k - 1 ∧ ρ < 2 * r + 2 ∧ t = r + 1 + (2 * r + 2) * q + ρ) ∨
      (∃ ρ, ρ < r + 2 ∧ t = snakeT3 r k + ρ) ∨
      (snakeT3 r k + (r + 2) ≤ t ∧ t < snakeT3 r k + (r + 2) + (2 * k - 1)) := by
  have htot := snake_total (r := r) hk
  by_cases h1 : t < r + 1
  · exact Or.inl h1
  by_cases h2 : t < snakeT3 r k
  · refine Or.inr (Or.inl ⟨(t - (r + 1)) / (2 * r + 2), (t - (r + 1)) % (2 * r + 2), ?_,
      Nat.mod_lt _ (by omega), ?_⟩)
    · rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]
      rw [snakeT3] at h2
      omega
    · have := Nat.div_add_mod (t - (r + 1)) (2 * r + 2)
      omega
  by_cases h3 : t < snakeT3 r k + (r + 2)
  · exact Or.inr (Or.inr (Or.inl ⟨t - snakeT3 r k, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- The grid points of the snake lie in the grid `2k × (r + 2)`. -/
theorem snakeCoord_lt {r k t : ℕ} (hk : 1 ≤ k) (ht : t < 2 * k * (r + 2)) :
    (snakeCoord r k t).1 < 2 * k ∧ (snakeCoord r k t).2 < r + 2 := by
  rcases snake_cases ht hk with h | ⟨q, ρ, hq, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩ | ⟨h1, h2⟩
  · rw [snakeCoord_p1 h]; exact ⟨by omega, by omega⟩
  · rw [snakeCoord_blk hq hρ, snakeBlock]
    split_ifs <;> exact ⟨by omega, by omega⟩
  · rw [snakeCoord_p3 hρ]
    split_ifs <;> exact ⟨by omega, by omega⟩
  · rw [snakeCoord_p4 h1]; exact ⟨by omega, by omega⟩

/-- Left inverse of `snakeCoord` on the grid. -/
def snakeIndex (r k : ℕ) (c : ℕ × ℕ) : ℕ :=
  if c.1 = 0 then c.2
  else if c.1 = 2 * k - 1 then snakeT3 r k + (r + 2 - c.2)
  else if c.2 = 0 then snakeT3 r k + (r + 2) + (2 * k - 1 - c.1)
  else if c.1 % 2 = 1 then r + 1 + (2 * r + 2) * (c.1 / 2) + (r + 2 - c.2)
  else r + 1 + (2 * r + 2) * (c.1 / 2 - 1) + (r + 1 + c.2)

/-- `snakeIndex` inverts `snakeCoord` on one period. -/
theorem snakeIndex_coord {r k t : ℕ} (hk : 1 ≤ k) (ht : t < 2 * k * (r + 2)) :
    snakeIndex r k (snakeCoord r k t) = t := by
  have htot := snake_total (r := r) hk
  rcases snake_cases ht hk with h | ⟨q, ρ, hq, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩ | ⟨h1, h2⟩
  · rw [snakeCoord_p1 h]
    simp only [snakeIndex]
    split_ifs <;> first | contradiction | omega
  · rw [snakeCoord_blk hq hρ]
    by_cases hρ0 : ρ = 0
    · subst hρ0
      rw [snakeBlock, if_pos rfl]
      by_cases hq0 : q = 0
      · subst hq0
        simp only [snakeIndex]
        split_ifs <;> first | contradiction | omega
      · have hm : (2 * r + 2) * (2 * q / 2 - 1) + (2 * r + 2) = (2 * r + 2) * q := by
          rw [← Nat.mul_succ, show (2 * q / 2 - 1).succ = q by omega]
        simp only [snakeIndex]
        split_ifs <;> first | contradiction | omega
    · by_cases hρ1 : ρ ≤ r + 1
      · have hm : (2 * r + 2) * ((2 * q + 1) / 2) = (2 * r + 2) * q := by
          rw [show (2 * q + 1) / 2 = q by omega]
        rw [snakeBlock, if_neg hρ0, if_pos hρ1]
        simp only [snakeIndex]
        split_ifs <;> first | contradiction | omega
      · have hm : (2 * r + 2) * ((2 * q + 2) / 2 - 1) = (2 * r + 2) * q := by
          rw [show (2 * q + 2) / 2 - 1 = q by omega]
        rw [snakeBlock, if_neg hρ0, if_neg hρ1]
        simp only [snakeIndex]
        split_ifs <;> first | contradiction | omega
  · rw [snakeCoord_p3 hρ]
    by_cases hρ0 : ρ = 0
    · subst hρ0
      rw [if_pos rfl]
      by_cases hk1 : k = 1
      · subst hk1
        simp only [snakeIndex, snakeT3]
        split_ifs <;> first | contradiction | omega
      · have hm : (2 * r + 2) * ((2 * k - 2) / 2 - 1) + (2 * r + 2) = (2 * r + 2) * (k - 1) := by
          rw [← Nat.mul_succ, show ((2 * k - 2) / 2 - 1).succ = k - 1 by omega]
        simp only [snakeIndex, snakeT3]
        split_ifs <;> first | contradiction | omega
    · rw [if_neg hρ0]
      simp only [snakeIndex]
      split_ifs <;> first | contradiction | omega
  · rw [snakeCoord_p4 h1]
    simp only [snakeIndex]
    split_ifs <;> first | contradiction | omega

/-- One step of the snake moves one grid unit. -/
def UnitStep (c c' : ℕ × ℕ) : Prop :=
  (c'.1 = c.1 + 1 ∧ c'.2 = c.2) ∨ (c.1 = c'.1 + 1 ∧ c'.2 = c.2) ∨
    (c'.1 = c.1 ∧ c'.2 = c.2 + 1) ∨ (c'.1 = c.1 ∧ c.2 = c'.2 + 1)

/-- Consecutive grid points of the snake differ by one unit. -/
theorem snake_step {r k t : ℕ} (hk : 1 ≤ k) (ht : t < 2 * k * (r + 2)) :
    UnitStep (snakeCoord r k t) (snakeCoord r k (t + 1)) := by
  have htot := snake_total (r := r) hk
  rcases snake_cases ht hk with h | ⟨q, ρ, hq, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩ | ⟨h1, h2⟩
  · rw [snakeCoord_p1 h, snakeCoord_p1_le (by omega)]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · rw [snakeCoord_blk hq hρ, show r + 1 + (2 * r + 2) * q + ρ + 1 =
      r + 1 + (2 * r + 2) * q + (ρ + 1) by ring, snakeCoord_blk_le hq (by omega)]
    unfold snakeBlock
    split_ifs <;> first | contradiction | (simp only [UnitStep, true_and]; omega)
  · by_cases hρ0 : ρ = 0
    · subst hρ0
      rw [snakeCoord_p3 hρ, if_pos rfl, add_assoc, snakeCoord_p3_le le_rfl (by omega)]
      exact Or.inl ⟨by simp only; omega, by simp only; omega⟩
    · rw [snakeCoord_p3 hρ, if_neg hρ0, add_assoc, snakeCoord_p3_le (by omega) (by omega)]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, by simp only; omega⟩))
  · rw [snakeCoord_p4 h1, snakeCoord_p4 (by omega)]
    exact Or.inr (Or.inl ⟨by simp only; omega, rfl⟩)

/-! ### The snake as a label word -/

/-- Label of a grid step: `a` to the right, `a⁻¹` to the left, `b` up, `b⁻¹` down. -/
def gridLabel {G : Type} [Group G] (a b : G) (c c' : ℕ × ℕ) : G :=
  if c'.1 = c.1 + 1 then a else if c.1 = c'.1 + 1 then a⁻¹ else if c'.2 = c.2 + 1 then b
  else b⁻¹

/-- The commutator snake on the grid `2k × (r + 2)` as a `2k (r + 2)`-periodic label word. -/
def snakeWord {G : Type} [Group G] (a b : G) (r k t : ℕ) : G :=
  gridLabel a b (snakeCoord r k (t % (2 * k * (r + 2))))
    (snakeCoord r k (t % (2 * k * (r + 2)) + 1))

section Word

variable {G : Type} [Group G]

/-- Inside one period the label is read off the two grid points. -/
theorem snakeWord_of_lt (a b : G) {r k t : ℕ} (ht : t < 2 * k * (r + 2)) :
    snakeWord a b r k t = gridLabel a b (snakeCoord r k t) (snakeCoord r k (t + 1)) := by
  rw [snakeWord, Nat.mod_eq_of_lt ht]

/-- A step to the right is labelled `a`. -/
theorem gridLabel_right (a b : G) {c c' : ℕ × ℕ} (h : c'.1 = c.1 + 1) :
    gridLabel a b c c' = a := by
  rw [gridLabel, if_pos h]

/-- A step to the left is labelled `a⁻¹`. -/
theorem gridLabel_left (a b : G) {c c' : ℕ × ℕ} (h : c.1 = c'.1 + 1) :
    gridLabel a b c c' = a⁻¹ := by
  rw [gridLabel, if_neg (by omega), if_pos h]

/-- A step up is labelled `b`. -/
theorem gridLabel_up (a b : G) {c c' : ℕ × ℕ} (h1 : c'.1 = c.1) (h : c'.2 = c.2 + 1) :
    gridLabel a b c c' = b := by
  rw [gridLabel, if_neg (by omega), if_neg (by omega), if_pos h]

/-- A step down is labelled `b⁻¹`. -/
theorem gridLabel_down (a b : G) {c c' : ℕ × ℕ} (h1 : c'.1 = c.1) (h : c.2 = c'.2 + 1) :
    gridLabel a b c c' = b⁻¹ := by
  rw [gridLabel, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The labels of the snake lie in `S ∪ S⁻¹`. -/
theorem snakeWord_mem (S : Set G) {a b : G} (ha : a ∈ S) (hb : b ∈ S) (r k t : ℕ) :
    snakeWord a b r k t ∈ S ∨ (snakeWord a b r k t)⁻¹ ∈ S := by
  unfold snakeWord gridLabel
  split_ifs
  · exact Or.inl ha
  · exact Or.inr (by rwa [inv_inv])
  · exact Or.inl hb
  · exact Or.inr (by rwa [inv_inv])

/-- The snake word is periodic of period `2k (r + 2)`. -/
theorem snakeWord_periodic (a b : G) (r k t : ℕ) :
    snakeWord a b r k (t + 2 * k * (r + 2)) = snakeWord a b r k t := by
  rw [snakeWord, snakeWord, Nat.add_mod_right]

/-- The image of the snake under a homomorphism in which the images of `a` and `b` commute: the
`t`-th prefix product maps to `φ a ^ column * φ b ^ row`. -/
theorem snake_image {Q : Type} [Group Q] (φ : G →* Q) (a b : G) (hcomm : Commute (φ a) (φ b))
    {r k : ℕ} (hk : 1 ≤ k) : ∀ t, t ≤ 2 * k * (r + 2) →
      φ (walkProd (snakeWord a b r k) t) =
        φ a ^ (snakeCoord r k t).1 * φ b ^ (snakeCoord r k t).2 := by
  have htot := snake_total (r := r) hk
  intro t
  induction t with
  | zero => intro _; rw [snakeCoord_p1 (by omega)]; simp
  | succ t ih =>
    intro ht
    rw [walkProd_succ, map_mul, ih (by omega), snakeWord_of_lt a b (by omega)]
    rcases snake_step (r := r) hk (t := t) (by omega) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [gridLabel_right a b h1, h1, h2, pow_succ, mul_assoc (φ a ^ _),
        (hcomm.symm.pow_left _).eq, ← mul_assoc]
    · rw [gridLabel_left a b h1, map_inv, h1, h2, mul_assoc, (hcomm.symm.pow_left _).inv_right.eq,
        ← mul_assoc, pow_succ, mul_inv_cancel_right]
    · rw [gridLabel_up a b h1 h2, h1, h2, pow_succ, mul_assoc]
    · rw [gridLabel_down a b h1 h2, map_inv, h1, h2, pow_succ, ← mul_assoc, mul_inv_cancel_right]

/-- The full product of the snake word, run by run. -/
theorem snake_prod (a b : G) {r k : ℕ} (hk : 1 ≤ k) :
    walkProd (snakeWord a b r k) (2 * k * (r + 2)) =
      b ^ (r + 1) * (a * b⁻¹ ^ r * a * b ^ r) ^ (k - 1) * a * b⁻¹ ^ (r + 1) *
        a⁻¹ ^ (2 * k - 1) := by
  have htot := snake_total (r := r) hk
  have hT3 : r + 1 ≤ snakeT3 r k := by rw [snakeT3]; omega
  set w := snakeWord a b r k with hw
  -- first column
  have h1 : walkProd w (r + 1) = b ^ (r + 1) := by
    have := walkProd_run w 0 (r + 1) b (fun i hi => by
      rw [zero_add, hw, snakeWord_of_lt a b (by omega), snakeCoord_p1 hi,
        snakeCoord_p1_le (by omega)]
      exact gridLabel_up a b rfl rfl)
    rwa [zero_add, walkProd_zero, one_mul] at this
  -- the blocks
  have hblk : ∀ q, q ≤ k - 1 →
      walkProd w (r + 1 + (2 * r + 2) * q) = b ^ (r + 1) * (a * b⁻¹ ^ r * a * b ^ r) ^ q := by
    intro q
    induction q with
    | zero => intro _; rw [mul_zero, add_zero, h1, pow_zero, mul_one]
    | succ q ih =>
      intro hq
      have hq' : q < k - 1 := by omega
      have hle : (2 * r + 2) * (q + 1) ≤ (2 * r + 2) * (k - 1) := Nat.mul_le_mul_left _ hq
      rw [mul_add, mul_one] at hle
      set t0 := r + 1 + (2 * r + 2) * q with ht0
      have hlt : ∀ ρ, ρ < 2 * r + 2 → t0 + ρ < 2 * k * (r + 2) := fun ρ hρ => by
        rw [snakeT3] at htot; omega
      have hA : w t0 = a := by
        have e := snakeCoord_blk_le (r := r) (k := k) hq' (ρ := 0) (by omega)
        have e' := snakeCoord_blk_le (r := r) (k := k) hq' (ρ := 1) (by omega)
        rw [add_zero] at e
        rw [hw, snakeWord_of_lt a b (by have := hlt 0 (by omega); omega), e, e',
          snakeBlock, snakeBlock, if_pos rfl, if_neg (by omega), if_pos (by omega)]
        exact gridLabel_right a b rfl
      have hD : ∀ i, i < r → w (t0 + 1 + i) = b⁻¹ := fun i hi => by
        have e := snakeCoord_blk_le (r := r) (k := k) hq' (ρ := 1 + i) (by omega)
        have e' := snakeCoord_blk_le (r := r) (k := k) hq' (ρ := 2 + i) (by omega)
        rw [hw, show t0 + 1 + i = t0 + (1 + i) by ring, snakeWord_of_lt a b (hlt _ (by omega)),
          e, show t0 + (1 + i) + 1 = t0 + (2 + i) by ring, e', snakeBlock, snakeBlock,
          if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        exact gridLabel_down a b rfl (by simp only; omega)
      have hA2 : w (t0 + 1 + r) = a := by
        have e := snakeCoord_blk_le (r := r) (k := k) hq' (ρ := r + 1) (by omega)
        have e' := snakeCoord_blk_le (r := r) (k := k) hq' (ρ := r + 2) (by omega)
        rw [hw, show t0 + 1 + r = t0 + (r + 1) by ring, snakeWord_of_lt a b (hlt _ (by omega)),
          e, show t0 + (r + 1) + 1 = t0 + (r + 2) by ring, e', snakeBlock, snakeBlock,
          if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        exact gridLabel_right a b rfl
      have hU : ∀ i, i < r → w (t0 + 1 + r + 1 + i) = b := fun i hi => by
        have e := snakeCoord_blk_le (r := r) (k := k) hq' (ρ := r + 2 + i) (by omega)
        have e' := snakeCoord_blk_le (r := r) (k := k) hq' (ρ := r + 3 + i) (by omega)
        rw [hw, show t0 + 1 + r + 1 + i = t0 + (r + 2 + i) by ring,
          snakeWord_of_lt a b (hlt _ (by omega)), e,
          show t0 + (r + 2 + i) + 1 = t0 + (r + 3 + i) by ring, e', snakeBlock, snakeBlock,
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact gridLabel_up a b rfl (by simp only; omega)
      have hend : r + 1 + (2 * r + 2) * (q + 1) = t0 + 1 + r + 1 + r := by rw [ht0]; ring
      rw [hend, walkProd_run w _ r b hU, walkProd_succ, hA2, walkProd_run w _ r b⁻¹ hD,
        walkProd_succ, hA, ih (by omega), pow_succ (a * b⁻¹ ^ r * a * b ^ r) q]
      simp only [mul_assoc]
  -- third phase
  have hT : walkProd w (snakeT3 r k) = b ^ (r + 1) * (a * b⁻¹ ^ r * a * b ^ r) ^ (k - 1) :=
    hblk (k - 1) le_rfl
  have hA3 : w (snakeT3 r k) = a := by
    have e := snakeCoord_p3 (r := r) (k := k) (ρ := 0) (by omega)
    have e' := snakeCoord_p3_le (r := r) (k := k) (ρ := 1) le_rfl (by omega)
    rw [add_zero, if_pos rfl] at e
    rw [hw, snakeWord_of_lt a b (by omega), e, e']
    exact gridLabel_right a b (by simp only; omega)
  have hD3 : ∀ i, i < r + 1 → w (snakeT3 r k + 1 + i) = b⁻¹ := fun i hi => by
    have e := snakeCoord_p3_le (r := r) (k := k) (ρ := 1 + i) (by omega) (by omega)
    have e' := snakeCoord_p3_le (r := r) (k := k) (ρ := 2 + i) (by omega) (by omega)
    rw [hw, show snakeT3 r k + 1 + i = snakeT3 r k + (1 + i) by ring,
      snakeWord_of_lt a b (by omega), e, show snakeT3 r k + (1 + i) + 1 = snakeT3 r k + (2 + i)
        by ring, e']
    exact gridLabel_down a b rfl (by simp only; omega)
  have hL : ∀ i, i < 2 * k - 1 → w (snakeT3 r k + 1 + (r + 1) + i) = a⁻¹ := fun i hi => by
    rw [hw, snakeWord_of_lt a b (by omega), snakeCoord_p4 (by omega), snakeCoord_p4 (by omega)]
    exact gridLabel_left a b (by simp only; omega)
  have hfin : 2 * k * (r + 2) = snakeT3 r k + 1 + (r + 1) + (2 * k - 1) := by omega
  rw [hfin, walkProd_run w _ _ a⁻¹ hL, walkProd_run w _ _ b⁻¹ hD3, walkProd_succ, hA3, hT]

end Word

/-! ### Commutator algebra -/

section Algebra

variable {G : Type} [Group G] {a b d : G}

/-- With `ab = bad`, `d` central: `a b ^ i = b ^ i a d ^ i`. -/
theorem mul_pow_comm_central (hcen : ∀ g, g * d = d * g) (hab : a * b = b * a * d) (i : ℕ) :
    a * b ^ i = b ^ i * a * d ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hbd : b * d ^ i = d ^ i * b := ((show Commute b d from hcen b).pow_right i).eq
    calc a * b ^ (i + 1) = a * b ^ i * b := by rw [pow_succ, mul_assoc]
      _ = b ^ i * a * (d ^ i * b) := by rw [ih, mul_assoc (b ^ i * a)]
      _ = b ^ i * (a * b) * d ^ i := by rw [← hbd]; simp only [mul_assoc]
      _ = b ^ (i + 1) * a * d ^ (i + 1) := by rw [hab, pow_succ, pow_succ']; simp only [mul_assoc]

/-- With `ab = bad`, `d` central: `a ^ j b ^ i = b ^ i a ^ j d ^ (i j)`. -/
theorem pow_mul_pow_comm_central (hcen : ∀ g, g * d = d * g) (hab : a * b = b * a * d)
    (j i : ℕ) : a ^ j * b ^ i = b ^ i * a ^ j * d ^ (i * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have had : a * d ^ (i * j) = d ^ (i * j) * a := ((show Commute a d from hcen a).pow_right _).eq
    calc a ^ (j + 1) * b ^ i = a ^ j * (a * b ^ i) := by rw [pow_succ, mul_assoc]
      _ = a ^ j * b ^ i * a * d ^ i := by
          rw [mul_pow_comm_central hcen hab]; simp only [mul_assoc]
      _ = b ^ i * a ^ j * (d ^ (i * j) * a) * d ^ i := by rw [ih]; simp only [mul_assoc]
      _ = b ^ i * a ^ (j + 1) * d ^ (i * (j + 1)) := by
          rw [← had, pow_succ, mul_add, mul_one, pow_add]; simp only [mul_assoc]

/-- The voltage of the commutator snake: with `ab = bad`, `d` central, the product of the snake
word times `d ^ ((r + 1)(2k' + 1))` is `d ^ (r k')`. -/
theorem snake_prod_mul (hcen : ∀ g, g * d = d * g) (hab : a * b = b * a * d) (r k' : ℕ) :
    b ^ (r + 1) * (a * b⁻¹ ^ r * a * b ^ r) ^ k' * a * b⁻¹ ^ (r + 1) * a⁻¹ ^ (2 * k' + 1) *
      d ^ ((r + 1) * (2 * k' + 1)) = d ^ (r * k') := by
  have hc : ∀ (x : G) (e : ℕ), x * d ^ e = d ^ e * x := fun x e =>
    ((show Commute x d from hcen x).pow_right e).eq
  -- the block is `a ^ 2 d ^ r`
  have hconj : b⁻¹ ^ r * a * b ^ r = a * d ^ r := by
    rw [mul_assoc, mul_pow_comm_central hcen hab, inv_pow, mul_assoc, inv_mul_cancel_left]
  have hβ : a * b⁻¹ ^ r * a * b ^ r = a ^ 2 * d ^ r := by
    have e : a * b⁻¹ ^ r * a * b ^ r = a * (b⁻¹ ^ r * a * b ^ r) := by simp only [mul_assoc]
    rw [e, hconj, ← mul_assoc, ← pow_two]
  have hβk : (a ^ 2 * d ^ r) ^ k' = a ^ (2 * k') * d ^ (r * k') := by
    rw [(show Commute (a ^ 2) (d ^ r) from hc _ _).mul_pow, ← pow_mul, ← pow_mul]
  -- `b ^ i a ^ j b⁻¹ ^ i d ^ (i j) = a ^ j`
  have hconj2 : ∀ i j, b ^ i * a ^ j * b⁻¹ ^ i * d ^ (i * j) = a ^ j := by
    intro i j
    have h := pow_mul_pow_comm_central hcen hab j i
    rw [inv_pow, mul_assoc (b ^ i * a ^ j), hc, ← mul_assoc, ← h, mul_inv_cancel_right]
  rw [hβ, hβk]
  calc b ^ (r + 1) * (a ^ (2 * k') * d ^ (r * k')) * a * b⁻¹ ^ (r + 1) * a⁻¹ ^ (2 * k' + 1) *
        d ^ ((r + 1) * (2 * k' + 1))
      = (b ^ (r + 1) * a ^ (2 * k' + 1) * b⁻¹ ^ (r + 1) * d ^ ((r + 1) * (2 * k' + 1))) *
          a⁻¹ ^ (2 * k' + 1) * d ^ (r * k') := by
        have hcl : ∀ (x y : G) (e : ℕ), d ^ e * (x * y) = x * (d ^ e * y) := fun x y e => by
          rw [← mul_assoc, ← hc, mul_assoc]
        rw [pow_succ a (2 * k')]
        simp only [mul_assoc]
        conv_lhs => rw [hcl, hcl, hcl]
        conv_rhs => rw [hcl]
        rw [pow_mul_comm d (r * k')]
    _ = d ^ (r * k') := by
        rw [hconj2, inv_pow, mul_inv_cancel, one_mul]

end Algebra

/-! ### The commutator snake lemma -/

open SimpleGraph in
/-- **Commutator snake lemma** (Keating-Witte, through Ghaderpour-Morris arXiv:1111.6216v1,
Lemma 3.3; our form and proof). In a finite group `G` generated by `a, b ∈ S`, if
`d = a⁻¹ b⁻¹ a b` is central of odd order, `d ≠ 1`, and `χ a ≠ 1` for some `χ : G →* ℤ₂`, then
`mulCayley S` has a Hamiltonian cycle: the snake on the grid of `G / ⟨d⟩` has voltage `d`, and the
Factor Group Lemma lifts it. -/
theorem hasHamiltonianCycle_of_commutator_snake {G : Type} [Group G] [Finite G]
    [DecidableEq G] (S : Set G) {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (hcen : ∀ g, g * (a⁻¹ * b⁻¹ * a * b) = a⁻¹ * b⁻¹ * a * b * g)
    (hd1 : a⁻¹ * b⁻¹ * a * b ≠ 1) (hodd : Odd (orderOf (a⁻¹ * b⁻¹ * a * b)))
    (χ : G →* C2) (hχ : χ a ≠ 1) : HasHamiltonianCycle (mulCayley S) := by
  classical
  let _instG : Fintype G := Fintype.ofFinite G
  set d := a⁻¹ * b⁻¹ * a * b with hd
  have hab : a * b = b * a * d := by rw [hd]; group
  have hnormal : (Subgroup.zpowers d).Normal := ⟨fun x hx g => by
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [((show Commute g d from hcen g).zpow_right z).eq, mul_inv_cancel_right]
    exact hx⟩
  let _inst : Fintype (G ⧸ Subgroup.zpowers d) := Fintype.ofFinite _
  set φ := QuotientGroup.mk' (Subgroup.zpowers d) with hφ
  have hφsurj : Function.Surjective φ := QuotientGroup.mk'_surjective _
  have hφd : φ d = 1 := (QuotientGroup.eq_one_iff d).2 (Subgroup.mem_zpowers d)
  set u := φ a with hu
  set v := φ b with hv
  have hcomm : Commute u v := by
    change φ a * φ b = φ b * φ a
    rw [← map_mul, hab, map_mul, hφd, mul_one, map_mul]
  -- `n = |u|` is even
  have hχd : χ d = 1 := by
    rw [hd, map_mul, map_mul, map_mul, map_inv, map_inv, mul_assoc (χ a)⁻¹,
      mul_comm (χ b)⁻¹ (χ a), ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel]
  let χ' : (G ⧸ Subgroup.zpowers d) →* C2 := QuotientGroup.lift _ χ (fun x hx => by
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    change χ (d ^ z) = 1
    rw [map_zpow, hχd, one_zpow])
  have hn2 : 2 ∣ orderOf u := by
    have h := orderOf_map_dvd χ' u
    rwa [show χ' u = χ a from rfl, orderOf_C2_of_ne_one hχ] at h
  obtain ⟨k, hk⟩ := hn2
  have hk1 : 1 ≤ k := by have := orderOf_pos u; omega
  -- `m`: the order of `v` modulo `⟨u⟩`
  have hex : ∃ i, 0 < i ∧ v ^ i ∈ Subgroup.zpowers u :=
    ⟨orderOf v, orderOf_pos v, by rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _⟩
  set m := Nat.find hex with hmdef
  obtain ⟨hm0, hmmem⟩ := Nat.find_spec hex
  rw [← hmdef] at hm0 hmmem
  have hmin : ∀ i, 0 < i → i < m → v ^ i ∉ Subgroup.zpowers u :=
    fun i hi him hmem => Nat.find_min hex him ⟨hi, hmem⟩
  -- the grid `u ^ j v ^ i`, `j < |u|`, `i < m`, is injective
  have hgrid : ∀ j j' i i', j < orderOf u → j' < orderOf u → i < m → i' < m →
      u ^ j * v ^ i = u ^ j' * v ^ i' → j = j' ∧ i = i' := by
    have key : ∀ j j' i i', i' ≤ i → i < m →
        u ^ j * v ^ i = u ^ j' * v ^ i' → i = i' := by
      intro j j' i i' hle hi h
      by_contra hne
      apply hmin (i - i') (by omega) (by omega)
      have h2 : u ^ j * v ^ (i - i') * v ^ i' = u ^ j' * v ^ i' := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, h]
      have h4 : v ^ (i - i') = (u ^ j)⁻¹ * u ^ j' := by
        rw [← mul_right_cancel h2, inv_mul_cancel_left]
      rw [h4]
      exact Subgroup.mul_mem _
        (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers u) _))
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers u) _)
    intro j j' i i' hj hj' hi hi' h
    have hii : i = i' := by
      rcases le_total i' i with hle | hle
      · exact key j j' i i' hle hi h
      · exact (key j' j i' i hle hi' h.symm).symm
    subst hii
    refine ⟨?_, rfl⟩
    have h2 := (pow_inj_mod).1 (mul_right_cancel h)
    rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h2
  -- the grid covers the quotient
  have hcl : Subgroup.closure ({u, v} : Set (G ⧸ Subgroup.zpowers d)) = ⊤ := by
    rw [show ({u, v} : Set (G ⧸ Subgroup.zpowers d)) = φ '' {a, b} by rw [Set.image_pair],
      ← MonoidHom.map_closure, hgen, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 hφsurj]
  have hsurj : ∀ x : G ⧸ Subgroup.zpowers d,
      ∃ j < orderOf u, ∃ i < m, u ^ j * v ^ i = x := by
    intro x
    have hx : x ∈ Subgroup.closure ({u, v} : Set (G ⧸ Subgroup.zpowers d)) :=
      hcl ▸ Subgroup.mem_top x
    have hP : ∃ y ∈ Subgroup.zpowers u, ∃ z : ℤ, x = y * v ^ z := by
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨u, Subgroup.mem_zpowers u, 0, by simp⟩
        · rw [Set.mem_singleton_iff] at hx
          exact ⟨1, Subgroup.one_mem _, 1, by simp [hx]⟩
      | one => exact ⟨1, Subgroup.one_mem _, 0, by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨y1, hy1, z1, rfl⟩ := hx
        obtain ⟨y2, hy2, z2, rfl⟩ := hy
        obtain ⟨e, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy2
        refine ⟨y1 * u ^ e, Subgroup.mul_mem _ hy1 hy2, z1 + z2, ?_⟩
        calc y1 * v ^ z1 * (u ^ e * v ^ z2) = y1 * (v ^ z1 * u ^ e) * v ^ z2 := by
              simp only [mul_assoc]
          _ = y1 * (u ^ e * v ^ z1) * v ^ z2 := by
              rw [((hcomm.zpow_left e).zpow_right z1).eq]
          _ = y1 * u ^ e * v ^ (z1 + z2) := by rw [zpow_add]; simp only [mul_assoc]
      | inv x _ hx =>
        obtain ⟨y1, hy1, z1, rfl⟩ := hx
        obtain ⟨e, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy1
        refine ⟨u ^ (-e), Subgroup.zpow_mem _ (Subgroup.mem_zpowers u) _, -z1, ?_⟩
        rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]
        exact ((hcomm.zpow_left (-e)).zpow_right (-z1)).symm.eq
    obtain ⟨y, hy, z, rfl⟩ := hP
    obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.1 hmmem
    have hm0' : (0 : ℤ) < m := by exact_mod_cast hm0
    have hzdec : v ^ z = (v ^ m) ^ (z / m) * v ^ (z % m) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add, Int.mul_ediv_add_emod]
    have hmod0 : 0 ≤ z % m := Int.emod_nonneg _ hm0'.ne'
    have hmodm : z % m < m := Int.emod_lt_of_pos _ hm0'
    have hy' : y * (v ^ m) ^ (z / m) ∈ Submonoid.powers u := by
      rw [mem_powers_iff_mem_zpowers]
      exact Subgroup.mul_mem _ hy (Subgroup.zpow_mem _ hmmem _)
    obtain ⟨j0, hj0⟩ := hy'
    have hj0' : u ^ j0 = y * (v ^ m) ^ (z / m) := hj0
    refine ⟨j0 % orderOf u, Nat.mod_lt _ (orderOf_pos u), (z % m).toNat, by omega, ?_⟩
    rw [pow_mod_orderOf, hj0', hzdec, ← mul_assoc,
      show v ^ (z % (m : ℤ)).toNat = v ^ (z % (m : ℤ)) by
        rw [← zpow_natCast, Int.toNat_of_nonneg hmod0]]
  -- `|Q| = |u| · m`
  have hcardQ : Fintype.card (G ⧸ Subgroup.zpowers d) = orderOf u * m := by
    let f : Fin (orderOf u) × Fin m → G ⧸ Subgroup.zpowers d :=
      fun x => u ^ (x.1 : ℕ) * v ^ (x.2 : ℕ)
    have hinj : Function.Injective f := fun x y hxy => by
      obtain ⟨h1, h2⟩ := hgrid _ _ _ _ x.1.2 y.1.2 x.2.2 y.2.2 hxy
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    have hsur : Function.Surjective f := fun x => by
      obtain ⟨j, hj, i, hi, h⟩ := hsurj x
      exact ⟨(⟨j, hj⟩, ⟨i, hi⟩), h⟩
    have := Fintype.card_of_bijective ⟨hinj, hsur⟩
    simpa [Fintype.card_prod, Fintype.card_fin] using this.symm
  -- `m ≥ 2`, since `d ≠ 1`
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    rw [hm1, pow_one] at hmmem
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 hmmem
    have h0 : φ (a ^ z) = φ b := by rw [map_zpow]; exact hz
    obtain ⟨y, hy, hyb⟩ := (QuotientGroup.mk'_eq_mk' _).1 h0
    obtain ⟨e, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    have hcab : Commute a b := by
      rw [← hyb]
      exact (Commute.self_zpow a z).mul_right ((show Commute a d from hcen a).zpow_right e)
    apply hd1
    have h3 : b * a * d = b * a * 1 := by rw [mul_one, ← hab, hcab.eq]
    exact mul_left_cancel h3
  obtain ⟨r, hr⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  -- `d ^ (k m) = 1`
  have hdn : d ^ orderOf u = 1 := by
    have hun : φ (a ^ orderOf u) = 1 := by rw [map_pow, ← hu, pow_orderOf_eq_one]
    obtain ⟨y, hy⟩ := Subgroup.mem_zpowers_iff.1 ((QuotientGroup.eq_one_iff _).1 hun)
    have hc : Commute (a ^ orderOf u) b := by
      rw [← hy]
      exact ((show Commute b d from hcen b).zpow_right y).symm
    have h2 := pow_mul_pow_comm_central hcen hab (orderOf u) 1
    rw [pow_one, one_mul, hc.eq] at h2
    exact (mul_left_cancel (h2.symm.trans (mul_one _).symm))
  have hdk : d ^ k = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one]
    have h1 := orderOf_dvd_of_pow_eq_one hdn
    rw [hk, mul_comm] at h1
    exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_comm.1 (Nat.coprime_two_left.2 hodd))
      h1)
  -- the voltage of the snake is `d`
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hvolt : walkProd (snakeWord a b r (k' + 1)) (2 * (k' + 1) * (r + 2)) = d := by
    rw [snake_prod a b (by omega), show k' + 1 - 1 = k' by omega,
      show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega]
    have halg := snake_prod_mul hcen hab r k'
    have hE : d ^ ((r + 1) * (2 * k' + 1)) * d = d ^ (r * k') := by
      rw [← pow_succ, show (r + 1) * (2 * k' + 1) + 1 = r * k' + (k' + 1) * (r + 2) by ring,
        pow_add, pow_mul d (k' + 1) (r + 2), hdk, one_pow, mul_one]
    rw [← hE, ← (show Commute d _ from ((show Commute d d from rfl).pow_right _)).eq] at halg
    exact mul_right_cancel halg
  have hcardQ' : Fintype.card (G ⧸ Subgroup.zpowers d) = 2 * (k' + 1) * (r + 2) := by
    rw [hcardQ, hk, hr]
  have hham := factor_group_lemma φ hφsurj S (snakeWord a b r (k' + 1))
    (fun i _ => snakeWord_mem S ha hb r (k' + 1) i)
    (fun i => by rw [hcardQ', snakeWord_periodic])
    (fun i j hi hj h => by
      rw [hcardQ'] at hi hj
      rw [snake_image φ a b hcomm (by omega) i hi.le,
        snake_image φ a b hcomm (by omega) j hj.le] at h
      obtain ⟨hi1, hi2⟩ := snakeCoord_lt (r := r) (by omega) hi
      obtain ⟨hj1, hj2⟩ := snakeCoord_lt (r := r) (by omega) hj
      obtain ⟨e1, e2⟩ := hgrid _ _ _ _ (by rw [hk]; exact hi1) (by rw [hk]; exact hj1)
        (by rw [hr]; exact hi2) (by rw [hr]; exact hj2) h
      rw [← snakeIndex_coord (r := r) (k := k' + 1) (by omega) hi,
        ← snakeIndex_coord (r := r) (k := k' + 1) (by omega) hj, Prod.ext e1 e2])
    (by
      rw [hcardQ', snake_image φ a b hcomm (by omega) _ le_rfl,
        snakeCoord_p4 (by have := snake_total (r := r) (k := k' + 1) (by omega); omega)]
      have := snake_total (r := r) (k := k' + 1) (by omega)
      rw [show 2 * (k' + 1) - 1 - (2 * (k' + 1) * (r + 2) - snakeT3 r (k' + 1) - (r + 2)) = 0
        by omega, pow_zero, pow_zero, one_mul])
    (by rw [hcardQ', hvolt, QuotientGroup.ker_mk', Nat.card_zpowers])
  refine hasHamiltonianCycle_of_isHamWord hham ?_
  have h1 := card_eq_card_mul_card_ker φ hφsurj
  have h2 : 0 < Nat.card φ.ker := Nat.card_pos
  rw [h1, hcardQ']
  nlinarith

open SimpleGraph in
/-- **The commutator snake for a generating pair.** For a finite group `P` of odd order and
`S ⊆ P × ℤ₂`: if
`a, b ∈ S` generate `P × ℤ₂`, `a` is odd (`a.2 = ζ`), and `a⁻¹ b⁻¹ a b ≠ 1` is central, then
`mulCayley S` has a Hamiltonian cycle. Covers every `P` of nilpotency class two with a generating
pair in `S`, e.g. the Heisenberg group of order `27` with `S = {(x, ζ), (y, 1)}`. -/
theorem hasHamiltonianCycle_of_two_generators {P : Type} [Group P] [Fintype P] [DecidableEq P]
    (hodd : Odd (Fintype.card P)) (S : Set (P × C2)) {a b : P × C2} (ha : a ∈ S) (hb : b ∈ S)
    (hgen : Subgroup.closure ({a, b} : Set (P × C2)) = ⊤) (ha2 : a.2 = zeta)
    (hcen : ∀ g, g * (a⁻¹ * b⁻¹ * a * b) = a⁻¹ * b⁻¹ * a * b * g)
    (hd1 : a⁻¹ * b⁻¹ * a * b ≠ 1) : HasHamiltonianCycle (mulCayley S) := by
  refine hasHamiltonianCycle_of_commutator_snake S ha hb hgen hcen hd1 ?_ (MonoidHom.snd P C2) ?_
  · have hd2 : (a⁻¹ * b⁻¹ * a * b).2 = 1 := by
      change a.2⁻¹ * b.2⁻¹ * a.2 * b.2 = 1
      rw [mul_assoc a.2⁻¹, mul_comm b.2⁻¹ a.2, ← mul_assoc, inv_mul_cancel, one_mul,
        inv_mul_cancel]
    rw [Prod.orderOf, hd2, orderOf_one, Nat.lcm_one_right]
    exact Odd.of_dvd_nat hodd orderOf_dvd_card
  · change a.2 ≠ 1
    rw [ha2]
    exact zeta_ne_one

end CayleyPGroupTimesTwo
