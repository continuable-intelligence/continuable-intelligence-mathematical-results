import ExactGapFamilyTwo.ReductionToBaseG
import ExactGapFamilyTwo.Small

/-!
# The block step for every block size

One query uniform over a block `B ⊆ A` of any size `b`, with the identity
`b ∑_{l ∈ B} x_l y_l = s_B s_B' + ½ ∑_{i,l ∈ B} (x_i - x_l)(y_i - y_l)` (`pair_sum`), sends every
pair part to the main routine on `A \ {i, l}` (whose sum equals `s_A` where `x_i ≠ x_l`) and
leaves one kernel `h s_B h' s_B'`. That kernel is the promise problem `Prom χ f d j b`:
`UNB_d` on `A` (`|A| = d + 2j`) under the promise `s_B ≠ 0`, with `d + j - 2` queries.

* `U_of_baseYb`: `U(m - 2, d + j - 2)` and `BaseYb χ f d j b` give `U(m, d + j - 1)`, `m = d + 2j`.
* `U_of_baseY`: the case of the block size `b = 2j` (`BaseY`).
* `baseYb_iff_prom`: the kernel `h s_B h' s_B'` is the promise problem `s_B ≠ 0`.
* `R_zero_iff_prom`: the subroutine `R(m, 0, T)` is the same promise problem with `B = A`.
* `prom_odd_iff`: for an odd block the promise is empty, so `Prom` is `U(m, d + j - 2)`.
* `column_of_prom`: for a fixed gap `d ≥ 2`, one block per size `j ≥ 2` gives `U(d + 2j, d + j - 1)`
  for every `j ≥ 1` (`j = 1` from `U_minority_all`); the block sizes `b = 2j` and
  `b = d + 2j` are instances of one family in `b`.
* `not_U_below`, `not_prom_odd`, `not_R_zero_odd`: in the model of `EXACT^n_{2,n-2}` the lower bound
  (`lower_half`) refutes every odd block and the subroutine `R(n, 0, n - 4)` at odd `n`.

No `decide`; `omega` only for arithmetic of sizes and budgets.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

/-- **The sum part of the block step at block size `b`**: on every instance the kernel
`h s_B h' s_B'` is decided with `d + j - 2` queries. -/
def BaseYb [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool) (d j b : ℕ) : Prop :=
  ∀ (A B : Finset ι) (h : X → ℝ), B ⊆ A → A.card = d + 2 * j → B.card = b →
    (∀ x, h x ≠ 0 → sA χ Finset.univ x = sA χ A x) →
      Solv χ f (d + j - 2) fun x y => h x * sA χ B x * (h y * sA χ B y)

/-- `BaseY`: the sum part of the block step at the block size `2j`. -/
def BaseY [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool) (d j : ℕ) : Prop :=
  ∀ (A B : Finset ι) (h : X → ℝ), B ⊆ A → A.card = d + 2 * j → B.card = 2 * j →
    (∀ x, h x ≠ 0 → sA χ Finset.univ x = sA χ A x) →
      Solv χ f (d + j - 2) fun x y => h x * sA χ B x * (h y * sA χ B y)

theorem baseY_iff [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool) (d j : ℕ) :
    BaseY χ f d j ↔ BaseYb χ f d j (2 * j) :=
  Iff.rfl

/-- **The promise problem `PROM(d, j, b)`**: `UNB_d` on `A` under `s_B ≠ 0`. -/
def Prom [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool) (d j b : ℕ) : Prop :=
  ∀ (A B : Finset ι) (g : X → ℝ), B ⊆ A → A.card = d + 2 * j → B.card = b →
    (∀ x, g x ≠ 0 → sA χ Finset.univ x = sA χ A x ∧ sA χ B x ≠ 0) →
      Solv χ f (d + j - 2) fun x y => g x * g y

/-- The kernel `h s_B h' s_B'` is the promise problem `s_B ≠ 0` (amplitude `g = h s_B`, and back
`h = g / s_B`). -/
theorem baseYb_iff_prom [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} {d j b : ℕ} :
    BaseYb χ f d j b ↔ Prom χ f d j b := by
  constructor
  · intro hY A B g hBA hA hB hg
    have hgB : ∀ x, g x / sA χ B x * sA χ B x = g x := by
      intro x
      by_cases h0 : g x = 0
      · rw [h0, zero_div, zero_mul]
      · exact div_mul_cancel₀ (g x) (hg x h0).2
    refine (hY A B (fun x => g x / sA χ B x) hBA hA hB fun x hx => ?_).of_eq fun x y => ?_
    · refine (hg x fun h0 => hx ?_).1
      simp only [h0, zero_div]
    · rw [hgB x, hgB y]
  · intro hP A B h hBA hA hB hh
    refine (hP A B (fun x => h x * sA χ B x) hBA hA hB fun x hx =>
      ⟨hh x (left_ne_zero_of_mul hx), right_ne_zero_of_mul hx⟩).of_eq fun x y => ?_
    ring

/-- The sum of the signs over `B` has the parity of `|B|`. -/
theorem sA_parity {χ : X → ι → ℝ} (hχ : IsSign χ) (x : X) (B : Finset ι) :
    ∃ z : ℤ, sA χ B x = 2 * (z : ℝ) + (B.card : ℝ) := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨0, by simp [sA]⟩
  | insert a B ha ih =>
    obtain ⟨z, hz⟩ := ih
    have hs : sA χ (insert a B) x = χ x a + sA χ B x := by
      unfold sA
      rw [Finset.sum_insert ha]
    rw [hs, hz, Finset.card_insert_of_notMem ha]
    rcases hχ x a with h1 | h1
    · exact ⟨z, by rw [h1]; push_cast; ring⟩
    · exact ⟨z - 1, by rw [h1]; push_cast; ring⟩

/-- Over an odd block the sum of the signs never vanishes. -/
theorem sA_ne_zero_of_odd {χ : X → ι → ℝ} (hχ : IsSign χ) (x : X) {B : Finset ι}
    (hB : Odd B.card) : sA χ B x ≠ 0 := by
  obtain ⟨z, hz⟩ := sA_parity hχ x B
  obtain ⟨k, hk⟩ := hB
  rw [hz, hk]
  push_cast
  intro h
  have h' : (2 * z + (2 * (k : ℤ) + 1) : ℤ) = 0 := by exact_mod_cast h
  omega

/-- **An odd block is no promise**: `PROM(d, j, b)` with `b` odd is `U(d + 2j, d + j - 2)`. -/
theorem prom_odd_iff [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {d j b : ℕ}
    (hb : Odd b) (hbm : b ≤ d + 2 * j) :
    Prom χ f d j b ↔ U χ f (d + 2 * j) (d + j - 2) := by
  constructor
  · intro hP A h hA hh
    obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (show b ≤ A.card by omega)
    have hBo : Odd B.card := by
      rw [hB]
      exact hb
    exact hP A B h hBA hA hB fun x hx => ⟨hh x hx, sA_ne_zero_of_odd hχ x hBo⟩
  · intro hU A B g _ hA _ hg
    exact hU A g hA fun x hx => (hg x hx).1

/-- The level list `[s s', 0]` of `R(m, 0, T)` is the kernel `s s'`. -/
theorem Ker_zero [DecidableEq ι] (χ : X → ι → ℝ) (A : Finset ι) (x y : X) :
    Ker χ [fun s s' => s * s', fun _ _ => 0] A x y = sA χ A x * sA χ A y := by
  simp [Ker]

/-- **`R(m, 0, T)` is the promise problem `s_A ≠ 0`** (block `B = A`). -/
theorem R_zero_iff_prom [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} {f : X → Bool}
    {d j m : ℕ} (hm : m = d + 2 * j) :
    R χ f m 0 (d + j - 2) ↔ Prom χ f d j m := by
  constructor
  · intro hR A B g hBA hA hB hg
    have hBA' : B = A := Finset.eq_of_subset_of_card_le hBA (by omega)
    rw [hBA'] at hg
    have hgA : ∀ x, g x / sA χ A x * sA χ A x = g x := by
      intro x
      by_cases h0 : g x = 0
      · rw [h0, zero_div, zero_mul]
      · exact div_mul_cancel₀ (g x) (hg x h0).2
    refine (hR A (fun x => g x / sA χ A x) (by omega) fun x hx => ?_).of_eq fun x y => ?_
    · refine (hg x fun h0 => hx ?_).1
      simp only [h0, zero_div]
    · rw [Ker_zero]
      calc g x * g y = g x / sA χ A x * sA χ A x * (g y / sA χ A y * sA χ A y) := by
            rw [hgA x, hgA y]
        _ = _ := by ring
  · intro hP A h hA hh
    refine (hP A A (fun x => h x * sA χ A x) subset_rfl (by omega) hA fun x hx =>
      ⟨hh x (left_ne_zero_of_mul hx), right_ne_zero_of_mul hx⟩).of_eq fun x y => ?_
    rw [Ker_zero]
    ring

/-- **The block step at any block size** (AIN Lemma 5.1 for every block `B ⊆ A`,
`1 ≤ |B| = b ≤ m`). -/
theorem U_of_baseYb [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {d j b : ℕ}
    (hb : 1 ≤ b) (hbm : b ≤ d + 2 * j) (hdj : 2 ≤ d + j)
    (hU : U χ f (d + 2 * j - 2) (d + j - 2)) (hY : BaseYb χ f d j b) :
    U χ f (d + 2 * j) (d + j - 1) := by
  classical
  intro A h hA hh
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (show b ≤ A.card by omega)
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos, hB]
    omega
  -- the pair parts: `U(m - 2)` on `A \ {i, l}`
  have hpairs : Solv χ f (d + j - 2) fun x y =>
      h x * h y * (1 / 2 * ∑ i ∈ B, ∑ l ∈ B, (χ x i - χ x l) * (χ y i - χ y l)) := by
    have hs1 : Solv χ f (d + j - 2) fun x y => ∑ i ∈ B, ∑ l ∈ B,
        h x * (χ x i - χ x l) * (h y * (χ y i - χ y l)) := by
      refine solv_sum B _ _ fun i hi => solv_sum B _ _ fun l hl => ?_
      by_cases hil : i = l
      · subst hil
        exact (solv_zero _).of_eq fun x y => by ring
      · have hiA := hBA hi
        have hlA := hBA hl
        refine hU ((A.erase i).erase l) (fun x => h x * (χ x i - χ x l)) ?_ fun x hx => ?_
        · rw [card_erase_erase hiA hlA hil, hA]
        · have hx1 := left_ne_zero_of_mul hx
          have hx2 := right_ne_zero_of_mul hx
          rw [hh x hx1, sA_erase hχ hiA hlA hx2]
    refine (hs1.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).of_eq fun x y => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  -- the sum part: `BaseYb`
  have hsum := hY A B h hBA hA hB hh
  have hT : d + j - 1 = d + j - 2 + 1 := by omega
  rw [hT]
  have hBc : (B.card : ℝ) ≠ 0 := by
    rw [hB]
    exact_mod_cast (show b ≠ 0 by omega)
  have hc : (0 : ℝ) ≤ 1 / (B.card : ℝ) ^ 2 := by positivity
  refine Solv.unif (isGram_rank_one h) B hBne (((hsum.add hpairs).smul hc).of_eq fun x y => ?_)
  have hp : 1 / 2 * ∑ i ∈ B, ∑ l ∈ B, (χ x i - χ x l) * (χ y i - χ y l) =
      (B.card : ℝ) * ∑ i ∈ B, χ x i * χ y i - (∑ i ∈ B, χ x i) * ∑ i ∈ B, χ y i :=
    pair_sum B (fun i => χ x i) (fun i => χ y i)
  rw [hp]
  unfold sA
  field_simp
  ring

/-- **The block step at the block size `2j`** (`BaseY`), with no `[DecidableEq ι]`. -/
theorem U_of_baseY : ∀ (X ι : Type) [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool)
    (d j : ℕ), IsSign χ → 2 ≤ j → IsUnb χ f d → U χ f (d + 2 * j - 2) (d + j - 2) →
      BaseY χ f d j → U χ f (d + 2 * j) (d + j - 1) := by
  intro X ι _ χ f d j hχ hj _ hU hY
  exact U_of_baseYb (b := 2 * j) hχ (by omega) (by omega) (by omega) hU ((baseY_iff χ f d j).1 hY)

/-- **The column from one block per size** (block steps by induction on `j`): for a gap `d ≥ 2`, a
promise problem `PROM(d, j, b)` with some block size `1 ≤ b ≤ d + 2j` at every `j ≥ 2` gives
the main routine `U(d + 2j, d + j - 1)` at every `j ≥ 1`. -/
theorem column_of_prom [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {d : ℕ}
    (hd : 2 ≤ d) (hf : IsUnb χ f d)
    (hP : ∀ j, 2 ≤ j → ∃ b, 1 ≤ b ∧ b ≤ d + 2 * j ∧ Prom χ f d j b) :
    ∀ j, 1 ≤ j → U χ f (d + 2 * j) (d + j - 1) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    have h1 := U_minority_all hχ hd hf
    have e1 : d + 2 * 1 = d + 2 := by omega
    have e2 : d + 1 - 1 = d := by omega
    rw [e1, e2]
    exact h1
  | succ j hj ih =>
    obtain ⟨b, hb1, hbm, hPb⟩ := hP (j + 1) (by omega)
    have e1 : d + 2 * (j + 1) - 2 = d + 2 * j := by omega
    have e2 : d + (j + 1) - 2 = d + j - 1 := by omega
    have hU : U χ f (d + 2 * (j + 1) - 2) (d + (j + 1) - 2) := by
      rw [e1, e2]
      exact ih
    exact U_of_baseYb hχ hb1 hbm (by omega) hU (baseYb_iff_prom.2 hPb)

/-- In the model of `EXACT^n_{2,n-2}` the main routine needs `n - 3` queries (`lower_half`). -/
theorem not_U_below (n : ℕ) (hn : 6 ≤ n) :
    ¬ U (bitSign (n := n)) (exactFn n 2 (n - 2)) n (n - 4) := by
  intro hU
  have h := mem_lowerBounds.1 (lower_half n hn) (n - 4) (computesExactly_of_U hU)
  omega

/-- **No odd block** at `j = 2` in the model of `EXACT^n_{2,n-2}`, `d = n - 4`: for every odd
`b ≤ n` the promise problem `PROM(n - 4, 2, b)` is refuted by the lower bound. -/
theorem not_prom_odd (n : ℕ) (hn : 6 ≤ n) {b : ℕ} (hb : Odd b) (hbn : b ≤ n) :
    ¬ Prom (bitSign (n := n)) (exactFn n 2 (n - 2)) (n - 4) 2 b := by
  intro hP
  have hU := (prom_odd_iff (isSign_bitSign n) hb (by omega)).1 hP
  have e1 : n - 4 + 2 * 2 = n := by omega
  have e2 : n - 4 + 2 - 2 = n - 4 := by omega
  rw [e1, e2] at hU
  exact not_U_below n hn hU

/-- **No `γ = 0` base at odd size** in the model of `EXACT^n_{2,n-2}`: for odd `n` (odd gap
`d = n - 4`) the subroutine `R(n, 0, n - 4)` is refuted by the lower bound. -/
theorem not_R_zero_odd (n : ℕ) (hn : 6 ≤ n) (hodd : Odd n) :
    ¬ R (bitSign (n := n)) (exactFn n 2 (n - 2)) n 0 (n - 4) := by
  intro hR
  have e2 : n - 4 = n - 4 + 2 - 2 := by omega
  rw [e2] at hR
  exact not_prom_odd n hn hodd le_rfl ((R_zero_iff_prom (by omega)).1 hR)

end ExactGapFamilyTwo
