import ExactGapFamilyTwo.Eight

/-!
# The virtual sign row by row: `E_0`, `H = E_1` and the split "C first" of `G = E_2`

Notation. The signs of `{p, q} ∪ C` are read against the sign of a reference
variable `r`, with the promise that `x_p` and `x_q` do not both differ from `x_r` (the virtual
sign `u = x_p x_q`). `BaseE k m` (`|C| = m`) asks whether exactly `k` of the `m + 2` signs differ
from `x_r`, with `m + 1 - k` queries, the budget of `EXACT_k` on the `m + 1` signs `{u} ∪ C`.

* `baseE_zero` (row `k = 0`, every `m`): the measured product `x_p x_q`, then the star of pairs
  `(r, c)`, `c ∈ C`, of `U_equality` (`solv_and`).
* `H_succ` (row `k = 1`): `H(m - 2) → H(m)` for every `m ≥ 2`, `H(m) := BaseE 1 m`. One measured
  product `x_{c₁} x_{c₂}`; unequal: the rest has no sign different from `x_r` (`solv_and`); equal:
  one measured product `x_{c₁} x_r`, a sign of `c₁` different from `x_r` rejects, otherwise
  `H(m - 2)` on `C \ {c₁, c₂}`. `H_all`: `∀ m ≥ 3, H(m)` from the two bases `H(3)`, `H(4)`.
* `baseG_iff`: `BaseG = BaseE 2` (row `k = 2`).
* `G_of_H_GS` (the split "C first"): `G(d) ← H(d - 2) ∧ GS(d)` for every `d ≥ 2`. The first query
  has weight `α` on the reference and `β / d` on every `c ∈ C`, so the kernel is
  `(1 / (a + d²)) (a x_r y_r + s_C s_C') + (1 / (a + d²)) ½ ∑_{i, j ∈ C} (x_i - x_j)(y_i - y_j)`
  (`pair_sum`); the part of the pair `i, j` lives on `x_i ≠ x_j` and is `H(d - 2)` on
  `C \ {i, j}`; the first part is the subject `GS(d)` (`BaseGS`).
* `E_split` (every row `k ≥ 1`): `E_k(m) ← E_{k-1}(m - 2) ∧ ES_k(m)`, the same first query; the pair
  parts are `E_{k-1}` on `C \ {i, j}` with exactly the budget `m - k`, the sum part is the subject
  `ES_k(m)` (`BaseES`; `BaseGS = ES_2`). `H_of_HS`: `H(m) ← HS(m)` with the pair parts `E_0(m - 2)`.
* `Gstar_of_split`, `statement_of_split`: `G*` and `Statement` from `G(5)`, `H(3)`, `H(4)` and
  `GS(d)` for every `d ≥ 6`.

`BaseE 1 3`, `BaseE 1 4`, `BaseGS` and `BaseG 5` are subjects of implications here, not premises of
`Statement`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

/-- A Gram kernel that vanishes between accepting and rejecting inputs decides `f` with no
query. -/
theorem solv_of_cross [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} {K : X → X → ℝ}
    (hK : IsGram K) (h : ∀ x y, f x = true → f y = false → K x y = 0) : Solv χ f 0 K := by
  refine ⟨hK, fun x y hxy => ?_⟩
  cases hfx : f x with
  | true =>
    have hfy : f y = false := by
      cases hfy : f y with
      | true => exact absurd (hfx.trans hfy.symm) hxy
      | false => rfl
    exact h x y hfx hfy
  | false =>
    have hfy : f y = true := by
      cases hfy : f y with
      | true => rfl
      | false => exact absurd (hfx.trans hfy.symm) hxy
    rw [hK.symm]
    exact h y x hfy hfx

/-! ### Signs against a reference -/

theorem ref_mul_le {χ : X → ι → ℝ} (hχ : IsSign χ) (x : X) (r c : ι) :
    χ x r * χ x c ≤ 1 := by
  rcases hχ x r with h | h <;> rcases hχ x c with h' | h' <;> rw [h, h'] <;> norm_num

theorem eq_of_ref_mul {χ : X → ι → ℝ} (hχ : IsSign χ) {x : X} {r c : ι}
    (h : χ x r * χ x c = 1) : χ x c = χ x r :=
  calc χ x c = χ x r * χ x r * χ x c := by rw [hχ.sq, one_mul]
    _ = χ x r := by rw [mul_assoc, h, mul_one]

theorem ref_sA_le {χ : X → ι → ℝ} (hχ : IsSign χ) (D : Finset ι) (r : ι) (x : X) :
    χ x r * sA χ D x ≤ D.card := by
  unfold sA
  rw [Finset.mul_sum]
  calc ∑ c ∈ D, χ x r * χ x c ≤ ∑ _c ∈ D, (1 : ℝ) :=
        Finset.sum_le_sum fun c _ => ref_mul_le hχ x r c
    _ = D.card := by simp

theorem eq_of_ref_sA {χ : X → ι → ℝ} (hχ : IsSign χ) {D : Finset ι} {r : ι} {x : X}
    (h : χ x r * sA χ D x = D.card) : ∀ c ∈ D, χ x c = χ x r := by
  have e : ∑ c ∈ D, (1 - χ x r * χ x c) = (D.card : ℝ) - χ x r * sA χ D x := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [sA]
  have hz : ∑ c ∈ D, (1 - χ x r * χ x c) = 0 := by rw [e, h, sub_self]
  intro c hc
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sub_nonneg.2 (ref_mul_le hχ x r c)).1
    hz c hc
  exact eq_of_ref_mul hχ (by linarith)

theorem ref_sA_of_eq {χ : X → ι → ℝ} (hχ : IsSign χ) {D : Finset ι} {r : ι} {x : X}
    (h : ∀ c ∈ D, χ x c = χ x r) : χ x r * sA χ D x = D.card := by
  unfold sA
  rw [Finset.mul_sum, Finset.sum_congr rfl fun c hc => by rw [h c hc, hχ.sq]]
  simp

/-- All signs of `{p, q} ∪ D` equal `x_r` iff their sum against `x_r` is `|D| + 2`. -/
theorem all_ref_iff {χ : X → ι → ℝ} (hχ : IsSign χ) (D : Finset ι) (p q r : ι) (x : X) :
    χ x r * (χ x p + χ x q + sA χ D x) = (D.card : ℝ) + 2 ↔
      χ x p = χ x r ∧ χ x q = χ x r ∧ ∀ c ∈ D, χ x c = χ x r := by
  have hp := ref_mul_le hχ x r p
  have hq := ref_mul_le hχ x r q
  have hD := ref_sA_le hχ D r x
  constructor
  · intro h
    have e : χ x r * (χ x p + χ x q + sA χ D x) =
        χ x r * χ x p + χ x r * χ x q + χ x r * sA χ D x := by ring
    refine ⟨eq_of_ref_mul hχ (by linarith), eq_of_ref_mul hχ (by linarith),
      eq_of_ref_sA hχ (by linarith)⟩
  · rintro ⟨h1, h2, h3⟩
    have e : χ x r * (χ x p + χ x q + sA χ D x) =
        χ x r * χ x p + χ x r * χ x q + χ x r * sA χ D x := by ring
    rw [e, h1, h2, ref_sA_of_eq hχ h3, hχ.sq]
    ring

/-! ### The family `E_k(m)` -/

/-- **The base `E_k(m)`.** On the `m + 2` signs of `{p, q} ∪ C` (`|C| = m`), relative to the sign
of a reference variable `r`, with the promise that `x_p, x_q` do not both differ from `x_r`, decide
whether exactly `k` of the `m + 2` signs differ from `x_r`, with `m + 1 - k` queries. -/
def BaseE [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool) (k m : ℕ) : Prop :=
  ∀ (C : Finset ι) (p q r : ι) (g : X → ℝ), C.card = m → p ∉ C → q ∉ C → r ∉ C → p ≠ q →
    r ≠ p → r ≠ q →
    (∀ x, g x ≠ 0 → χ x p = χ x r ∨ χ x q = χ x r) →
    (∀ x, g x ≠ 0 → (f x = true ↔
      χ x r * (χ x p + χ x q + sA χ C x) = (m : ℝ) + 2 - 2 * (k : ℝ))) →
    Solv χ f (m + 1 - k) fun x y => g x * g y

/-- `E_k(m)` in every model of signs. -/
def BaseEAll (k m : ℕ) : Prop :=
  ∀ (X ι : Type) [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool), IsSign χ → BaseE χ f k m

/-- **The row `k = 0` as a step: all signs against a reference.** On `{p, q} ∪ D` with the
promise, deciding whether every sign equals `x_r` costs `|D| + 1` queries: the measured product
`x_p x_q` (one measurement of the virtual sign), then the star of pairs `(r, c)`, `c ∈ D`. -/
theorem solv_and [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    (D : Finset ι) (p q r : ι) (g : X → ℝ)
    (hprom : ∀ x, g x ≠ 0 → χ x p = χ x r ∨ χ x q = χ x r)
    (hacc : ∀ x, g x ≠ 0 →
      (f x = true ↔ χ x r * (χ x p + χ x q + sA χ D x) = (D.card : ℝ) + 2)) :
    Solv χ f (D.card + 1) fun x y => g x * g y := by
  classical
  let ue : X → ℝ := fun x => g x * ((χ x p + χ x q) / 2)
  let un : X → ℝ := fun x => g x * ((χ x p - χ x q) / 2)
  have hsplit : ∀ x y, g x * g y * pairK χ p q x y = ue x * ue y + un x * un y := by
    intro x y
    simp only [ue, un, pairK]
    ring
  -- the part `x_p = x_q`: the star of pairs `(r, c)`
  have hE : Solv χ f D.card fun x y => ue x * ue y := by
    have h0 : Solv χ f 0 fun x y => ue x * ue y * ∏ c ∈ D, pairK χ r c x y := by
      refine solv_of_cross ((isGram_rank_one ue).mul (isGram_prod_pairK χ r D))
        fun x y hx hy => ?_
      by_cases hux : ue x = 0
      · rw [hux]; ring
      by_cases huy : ue y = 0
      · rw [huy]; ring
      have hgx : g x ≠ 0 := left_ne_zero_of_mul hux
      have hgy : g y ≠ 0 := left_ne_zero_of_mul huy
      have hpq : χ y p + χ y q ≠ 0 := fun h0 => huy (by simp only [ue, h0]; ring)
      have hqp := sign_eq_of_add_ne (hχ y p) (hχ y q) hpq
      have hyp : χ y p = χ y r := by
        rcases hprom y hgy with h | h
        · exact h
        · rw [← hqp]; exact h
      have hyq : χ y q = χ y r := by rw [hqp, hyp]
      obtain ⟨-, -, hxD⟩ := (all_ref_iff hχ D p q r x).1 ((hacc x hgx).1 hx)
      have hnot : ¬ ∀ c ∈ D, χ y c = χ y r := by
        intro hall
        have h1 := (hacc y hgy).2 ((all_ref_iff hχ D p q r y).2 ⟨hyp, hyq, hall⟩)
        rw [hy] at h1
        exact Bool.false_ne_true h1
      push Not at hnot
      obtain ⟨c, hc, hcr⟩ := hnot
      have hneg := sign_neg_of_sub_ne (hχ y r) (hχ y c) (sub_ne_zero.2 (Ne.symm hcr))
      have hz : pairK χ r c x y = 0 := by
        unfold pairK
        rw [hxD c hc, hneg]
        ring
      rw [Finset.prod_eq_zero hc hz, mul_zero]
    have h1 := Solv.pairs (χ := χ) (f := f) r D 0 _ (isGram_rank_one ue) h0
    rwa [zero_add] at h1
  -- the part `x_p ≠ x_q`: one of `p, q` differs from `x_r`, reject
  have hN : Solv χ f D.card fun x y => un x * un y := by
    refine Solv.mono (Nat.zero_le _) (solv_of_acc (isGram_rank_one un) fun x y hx => ?_)
    by_cases hux : un x = 0
    · rw [hux, zero_mul]
    have hgx : g x ≠ 0 := left_ne_zero_of_mul hux
    have hpq : χ x p - χ x q ≠ 0 := fun h0 => hux (by simp only [un, h0]; ring)
    obtain ⟨h1, h2, -⟩ := (all_ref_iff hχ D p q r x).1 ((hacc x hgx).1 hx)
    exact absurd (by rw [h1, h2, sub_self]) hpq
  exact Solv.pair (isGram_rank_one g) p q ((hE.add hN).of_eq hsplit)

/-- **The row `k = 0`**: `E_0(m)` for every `m`. -/
theorem baseE_zero [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (m : ℕ) :
    BaseE χ f 0 m := by
  intro C p q r g hC _ _ _ _ _ _ hprom hacc
  have h := solv_and hχ C p q r g hprom fun x hx => by
    rw [hacc x hx, hC]
    push_cast
    ring_nf
  rw [hC] at h
  exact h

/-- **`BaseG` is the row `k = 2`.** -/
theorem baseG_iff [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} (d : ℕ) :
    BaseG χ f d ↔ BaseE χ f 2 d := by
  have e1 : d + 1 - 2 = d - 1 := by omega
  have e2 : (d : ℝ) + 2 - 2 * ((2 : ℕ) : ℝ) = (d : ℝ) - 2 := by push_cast; ring
  unfold BaseG BaseE
  rw [e1, e2]

/-! ### The row `k = 1`: `H(m - 2) → H(m)` -/

/-- **The recursion of the row `k = 1`**: `H(m - 2) → H(m)` for every `m ≥ 2`. -/
theorem H_succ [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {m : ℕ} (hm : 2 ≤ m)
    (hH : BaseE χ f 1 (m - 2)) : BaseE χ f 1 m := by
  classical
  intro C p q r g hC hpC hqC hrC hpq hrp hrq hprom hacc
  rw [show m + 1 - 1 = m by omega]
  have hacc' : ∀ x, g x ≠ 0 →
      (f x = true ↔ χ x r * (χ x p + χ x q + sA χ C x) = (m : ℝ)) := by
    intro x hx
    rw [hacc x hx]
    push_cast
    ring_nf
  -- two variables `c₁, c₂` of `C` and the rest `D`
  obtain ⟨c1, h1⟩ : C.Nonempty := by
    rw [← Finset.card_pos, hC]
    omega
  obtain ⟨c2, h2⟩ : (C.erase c1).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h1, hC]
    omega
  obtain ⟨n21, a2⟩ := Finset.mem_erase.1 h2
  obtain ⟨D, hDdef⟩ : ∃ D : Finset ι, D = (C.erase c1).erase c2 := ⟨_, rfl⟩
  have hD : D.card = m - 2 := by
    rw [hDdef, card_erase_erase h1 a2 n21.symm, hC]
  have hDC : ∀ {i : ι}, i ∉ C → i ∉ D := fun hi h =>
    hi (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hDdef ▸ h)))
  have hsC : ∀ x, sA χ C x = χ x c1 + χ x c2 + sA χ D x := by
    intro x
    unfold sA
    rw [hDdef, ← Finset.add_sum_erase C _ h1, ← Finset.add_sum_erase (C.erase c1) _ h2]
    ring
  have hDm : (D.card : ℝ) = (m : ℝ) - 2 := by
    rw [hD, Nat.cast_sub hm]
    push_cast
    ring
  have hrx : ∀ x, χ x r * (χ x p + χ x q + sA χ C x) =
      χ x r * χ x c1 + χ x r * χ x c2 + χ x r * (χ x p + χ x q + sA χ D x) := by
    intro x
    rw [hsC x]
    ring
  -- the measured product `x_{c₁} x_{c₂}`
  let ue : X → ℝ := fun x => g x * ((χ x c1 + χ x c2) / 2)
  let un : X → ℝ := fun x => g x * ((χ x c1 - χ x c2) / 2)
  have hsplit : ∀ x y, g x * g y * pairK χ c1 c2 x y = ue x * ue y + un x * un y := by
    intro x y
    simp only [ue, un, pairK]
    ring
  -- unequal: the rest has no sign different from `x_r`
  have hne : Solv χ f (m - 1) fun x y => un x * un y := by
    have h := solv_and hχ D p q r un (fun x hx => hprom x (left_ne_zero_of_mul hx))
      fun x hx => by
        have hgx : g x ≠ 0 := left_ne_zero_of_mul hx
        have hd : χ x c1 - χ x c2 ≠ 0 := fun h0 => hx (by simp only [un, h0]; ring)
        have hc2 := sign_neg_of_sub_ne (hχ x c1) (hχ x c2) hd
        rw [hacc' x hgx, hrx x, hc2, hDm]
        constructor <;> intro h <;> linarith
    rwa [hD, show m - 2 + 1 = m - 1 by omega] at h
  -- equal: the measured product `x_{c₁} x_r`
  have heq : Solv χ f (m - 1) fun x y => ue x * ue y := by
    let ve : X → ℝ := fun x => ue x * ((χ x c1 + χ x r) / 2)
    let vn : X → ℝ := fun x => ue x * ((χ x c1 - χ x r) / 2)
    have hsplit' : ∀ x y, ue x * ue y * pairK χ c1 r x y = ve x * ve y + vn x * vn y := by
      intro x y
      simp only [ve, vn, pairK]
      ring
    have hfacts : ∀ x, ue x ≠ 0 → g x ≠ 0 ∧ χ x c2 = χ x c1 := by
      intro x hx
      have hs : χ x c1 + χ x c2 ≠ 0 := fun h0 => hx (by simp only [ue, h0]; ring)
      exact ⟨left_ne_zero_of_mul hx, sign_eq_of_add_ne (hχ x c1) (hχ x c2) hs⟩
    have hve : Solv χ f (m - 2) fun x y => ve x * ve y := by
      have h := hH D p q r ve hD (hDC hpC) (hDC hqC) (hDC hrC) hpq hrp hrq
        (fun x hx => hprom x (hfacts x (left_ne_zero_of_mul hx)).1) fun x hx => by
          obtain ⟨hgx, hc2⟩ := hfacts x (left_ne_zero_of_mul hx)
          have hs : χ x c1 + χ x r ≠ 0 := fun h0 => hx (by simp only [ve, h0]; ring)
          have hc1 := sign_eq_of_add_ne (hχ x c1) (hχ x r) hs
          rw [hacc' x hgx, hrx x, hc2, ← hc1, hχ.sq, Nat.cast_sub hm]
          push_cast
          constructor <;> intro h <;> linarith
      rwa [show m - 2 + 1 - 1 = m - 2 by omega] at h
    have hvn : Solv χ f (m - 2) fun x y => vn x * vn y := by
      refine Solv.mono (Nat.zero_le _) (solv_of_acc (isGram_rank_one vn) fun x y hx => ?_)
      by_cases hvx : vn x = 0
      · rw [hvx, zero_mul]
      obtain ⟨hgx, hc2⟩ := hfacts x (left_ne_zero_of_mul hvx)
      have hs : χ x c1 - χ x r ≠ 0 := fun h0 => hvx (by simp only [vn, h0]; ring)
      have hc1 := sign_neg_of_sub_ne (hχ x c1) (hχ x r) hs
      have hrc1 : χ x r * χ x c1 = -1 := by
        rw [hc1]
        linear_combination (-1 : ℝ) * hχ.sq x c1
      have h1 := (hacc' x hgx).1 hx
      rw [hrx x, hc2] at h1
      have hp := ref_mul_le hχ x r p
      have hq := ref_mul_le hχ x r q
      have hDle := ref_sA_le hχ D r x
      have e : χ x r * (χ x p + χ x q + sA χ D x) =
          χ x r * χ x p + χ x r * χ x q + χ x r * sA χ D x := by ring
      exfalso
      linarith
    have h := Solv.pair (isGram_rank_one ue) c1 r ((hve.add hvn).of_eq hsplit')
    rwa [show m - 2 + 1 = m - 1 by omega] at h
  have h := Solv.pair (isGram_rank_one g) c1 c2 ((heq.add hne).of_eq hsplit)
  rwa [show m - 1 + 1 = m by omega] at h

/-- **`H* ` from two bases**: `H(m)` for every `m ≥ 3` from `H(3)` and `H(4)`. -/
theorem H_all [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    (h3 : BaseE χ f 1 3) (h4 : BaseE χ f 1 4) : ∀ m, 3 ≤ m → BaseE χ f 1 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases (by omega : m = 3 ∨ m = 4 ∨ 5 ≤ m) with rfl | rfl | h5
    · exact h3
    · exact h4
    · exact H_succ hχ (by omega) (ih (m - 2) (by omega) (by omega))

/-! ### The split "C first" of `G(d)` -/

/-- **One query with weight `α` on a variable `r` and `β / |S|` on every variable of `S`.** -/
theorem Solv.refUnif [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} {T : ℕ} {K : X → X → ℝ}
    (hK : IsGram K) (r : ι) (S : Finset ι) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) (hS : S.Nonempty)
    (h : Solv χ f T fun x y =>
      K x y * (α * (χ x r * χ y r) + β / (S.card : ℝ) * ∑ j ∈ S, χ x j * χ y j)) :
    Solv χ f (T + 1) K := by
  classical
  have hc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hS).ne'
  have hb : 0 ≤ β / (S.card : ℝ) := div_nonneg hβ (Nat.cast_nonneg _)
  refine ⟨fun i x y => match i with
      | none => 0
      | some j => (if j = r then α else 0) * K x y +
          (if j ∈ S then β / (S.card : ℝ) else 0) * K x y, fun i => ?_, fun x y => ?_,
    h.of_eq fun x y => ?_⟩
  · cases i with
    | none => exact isGram_zero
    | some j =>
      refine (hK.smul ?_).add (hK.smul ?_)
      · split_ifs
        · exact hα
        · exact le_refl 0
      · split_ifs
        · exact hb
        · exact le_refl 0
  · rw [Fintype.sum_option]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp
    linear_combination (-(K x y)) * hαβ
  · rw [Fintype.sum_option]
    simp only [sgn, mul_zero, zero_add, mul_add, Finset.sum_add_distrib, ite_mul, zero_mul,
      mul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.mul_sum]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ => by ring)

/-- **The subject `GS(d)`.** On the promise of `G(d)`, the kernel `a x_r y_r + s_C s_C'` (for some
`a ≥ 0`) is decided with `d - 2` queries. -/
def BaseGS [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool) (d : ℕ) : Prop :=
  ∀ (C : Finset ι) (p q r : ι) (g : X → ℝ), C.card = d → p ∉ C → q ∉ C → r ∉ C → p ≠ q →
    r ≠ p → r ≠ q →
    (∀ x, g x ≠ 0 → χ x p = χ x r ∨ χ x q = χ x r) →
    (∀ x, g x ≠ 0 → (f x = true ↔ χ x r * (χ x p + χ x q + sA χ C x) = (d : ℝ) - 2)) →
    ∃ a : ℝ, 0 ≤ a ∧ Solv χ f (d - 2) fun x y =>
      g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y)

/-- `GS(d)` in every model of signs. -/
def BaseGSAll (d : ℕ) : Prop :=
  ∀ (X ι : Type) [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool), IsSign χ → BaseGS χ f d

/-- **The split "C first"**: `G(d) ← H(d - 2) ∧ GS(d)` for every `d ≥ 2`. -/
theorem G_of_H_GS [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {d : ℕ}
    (hd : 2 ≤ d) (hH : BaseE χ f 1 (d - 2)) (hS : BaseGS χ f d) : BaseG χ f d := by
  classical
  intro C p q r g hC hpC hqC hrC hpq hrp hrq hprom hacc
  obtain ⟨a, ha, hGS⟩ := hS C p q r g hC hpC hqC hrC hpq hrp hrq hprom hacc
  -- the parts of the pairs `i, j` of `C`: `H(d - 2)` on `C \ {i, j}`
  have hpairs : Solv χ f (d - 2) fun x y =>
      g x * g y * (1 / 2 * ∑ i ∈ C, ∑ j ∈ C, (χ x i - χ x j) * (χ y i - χ y j)) := by
    have hs1 : Solv χ f (d - 2) fun x y => ∑ i ∈ C, ∑ j ∈ C,
        g x * (χ x i - χ x j) * (g y * (χ y i - χ y j)) := by
      refine solv_sum C (d - 2) _ fun i hi => solv_sum C (d - 2) _ fun j hj => ?_
      by_cases hij : i = j
      · subst hij
        exact (solv_zero (d - 2)).of_eq fun x y => by ring
      · have hDC : ∀ {k : ι}, k ∉ C → k ∉ (C.erase i).erase j := fun hk h =>
          hk (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        have h := hH ((C.erase i).erase j) p q r (fun x => g x * (χ x i - χ x j))
          (by rw [card_erase_erase hi hj hij, hC]) (hDC hpC) (hDC hqC) (hDC hrC) hpq hrp hrq
          (fun x hx => hprom x (left_ne_zero_of_mul hx)) fun x hx => by
            have hx1 := left_ne_zero_of_mul hx
            have hx2 := right_ne_zero_of_mul hx
            rw [hacc x hx1, sA_erase hχ hi hj hx2, Nat.cast_sub hd]
            push_cast
            constructor <;> intro h <;> linarith
        rwa [show d - 2 + 1 - 1 = d - 2 by omega] at h
    refine (hs1.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).of_eq fun x y => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  -- the first query: weight `a / (a + d²)` on `r`, `d / (a + d²)` on every `c ∈ C`
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hN : (0 : ℝ) < a + (d : ℝ) ^ 2 := by positivity
  have hCne : C.Nonempty := by
    rw [← Finset.card_pos, hC]
    omega
  have key : ∀ x y, g x * g y * (a / (a + (d : ℝ) ^ 2) * (χ x r * χ y r) +
      (d : ℝ) ^ 2 / (a + (d : ℝ) ^ 2) / (C.card : ℝ) * ∑ j ∈ C, χ x j * χ y j) =
      1 / (a + (d : ℝ) ^ 2) * (g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y)) +
      1 / (a + (d : ℝ) ^ 2) * (g x * g y *
        (1 / 2 * ∑ i ∈ C, ∑ j ∈ C, (χ x i - χ x j) * (χ y i - χ y j))) := by
    intro x y
    rw [pair_sum C (χ x) (χ y), hC]
    simp only [sA]
    field_simp
    ring
  have h := Solv.refUnif (isGram_rank_one g) r C (by positivity) (by positivity)
    (by field_simp) hCne (((hGS.smul (by positivity)).add (hpairs.smul (by positivity))).of_eq key)
  rwa [show d - 2 + 1 = d - 1 by omega] at h

/-- **`G*` from the split**: `G(d)` for every `d ≥ 5` from `G(5)`, `H(3)`, `H(4)` and `GS(d)` for
every `d ≥ 6`. -/
theorem Gstar_of_split (hG5 : BaseGAll 5) (h3 : BaseEAll 1 3) (h4 : BaseEAll 1 4)
    (hS : ∀ d, 6 ≤ d → BaseGSAll d) : ∀ d, 5 ≤ d → BaseGAll d := by
  intro d hd X ι _ χ f hχ
  rcases (by omega : d = 5 ∨ 6 ≤ d) with rfl | h6
  · exact hG5 X ι χ f hχ
  · exact G_of_H_GS hχ (by omega)
      (H_all hχ (h3 X ι χ f hχ) (h4 X ι χ f hχ) (d - 2) (by omega)) (hS d h6 X ι χ f hχ)

/-- **`Statement` from the split.** -/
theorem statement_of_split (hG5 : BaseGAll 5) (h3 : BaseEAll 1 3) (h4 : BaseEAll 1 4)
    (hS : ∀ d, 6 ≤ d → BaseGSAll d) : Statement :=
  statement_of_Gstar (Gstar_of_split hG5 h3 h4 hS)

/-! ### The split "C first" for every row `k ≥ 1` -/

/-- **The subject `ES_k(m)`** (the sum part of `E_k(m)` after a first query uniform over `C` and the
reference): on the promise of `E_k(m)`, the kernel `a x_r y_r + s_C s_C'` (for some `a ≥ 0`) is
decided with `m - k` queries. `BaseGS d` is `ES_2(d)`. -/
def BaseES [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool) (k m : ℕ) : Prop :=
  ∀ (C : Finset ι) (p q r : ι) (g : X → ℝ), C.card = m → p ∉ C → q ∉ C → r ∉ C → p ≠ q →
    r ≠ p → r ≠ q →
    (∀ x, g x ≠ 0 → χ x p = χ x r ∨ χ x q = χ x r) →
    (∀ x, g x ≠ 0 → (f x = true ↔
      χ x r * (χ x p + χ x q + sA χ C x) = (m : ℝ) + 2 - 2 * (k : ℝ))) →
    ∃ a : ℝ, 0 ≤ a ∧ Solv χ f (m - k) fun x y =>
      g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y)

/-- **The split "C first" of the row `k`**: `E_k(m) ← E_{k-1}(m - 2) ∧ ES_k(m)` for every `k ≥ 1`,
`m ≥ 2`, `k ≤ m`. -/
theorem E_split [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {k m : ℕ}
    (hk : 1 ≤ k) (hm : 2 ≤ m) (hkm : k ≤ m) (hE : BaseE χ f (k - 1) (m - 2))
    (hS : BaseES χ f k m) : BaseE χ f k m := by
  classical
  intro C p q r g hC hpC hqC hrC hpq hrp hrq hprom hacc
  obtain ⟨a, ha, hGS⟩ := hS C p q r g hC hpC hqC hrC hpq hrp hrq hprom hacc
  have hpairs : Solv χ f (m - k) fun x y =>
      g x * g y * (1 / 2 * ∑ i ∈ C, ∑ j ∈ C, (χ x i - χ x j) * (χ y i - χ y j)) := by
    have hs1 : Solv χ f (m - k) fun x y => ∑ i ∈ C, ∑ j ∈ C,
        g x * (χ x i - χ x j) * (g y * (χ y i - χ y j)) := by
      refine solv_sum C (m - k) _ fun i hi => solv_sum C (m - k) _ fun j hj => ?_
      by_cases hij : i = j
      · subst hij
        exact (solv_zero (m - k)).of_eq fun x y => by ring
      · have hDC : ∀ {l : ι}, l ∉ C → l ∉ (C.erase i).erase j := fun hl h =>
          hl (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        have h := hE ((C.erase i).erase j) p q r (fun x => g x * (χ x i - χ x j))
          (by rw [card_erase_erase hi hj hij, hC]) (hDC hpC) (hDC hqC) (hDC hrC) hpq hrp hrq
          (fun x hx => hprom x (left_ne_zero_of_mul hx)) fun x hx => by
            have hx1 := left_ne_zero_of_mul hx
            have hx2 := right_ne_zero_of_mul hx
            rw [hacc x hx1, sA_erase hχ hi hj hx2, Nat.cast_sub hm, Nat.cast_sub hk]
            push_cast
            constructor <;> intro h <;> linarith
        rwa [show m - 2 + 1 - (k - 1) = m - k by omega] at h
    refine (hs1.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).of_eq fun x y => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hN : (0 : ℝ) < a + (m : ℝ) ^ 2 := by positivity
  have hCne : C.Nonempty := by
    rw [← Finset.card_pos, hC]
    omega
  have key : ∀ x y, g x * g y * (a / (a + (m : ℝ) ^ 2) * (χ x r * χ y r) +
      (m : ℝ) ^ 2 / (a + (m : ℝ) ^ 2) / (C.card : ℝ) * ∑ j ∈ C, χ x j * χ y j) =
      1 / (a + (m : ℝ) ^ 2) * (g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y)) +
      1 / (a + (m : ℝ) ^ 2) * (g x * g y *
        (1 / 2 * ∑ i ∈ C, ∑ j ∈ C, (χ x i - χ x j) * (χ y i - χ y j))) := by
    intro x y
    rw [pair_sum C (χ x) (χ y), hC]
    simp only [sA]
    field_simp
    ring
  have h := Solv.refUnif (isGram_rank_one g) r C (by positivity) (by positivity)
    (by field_simp) hCne (((hGS.smul (by positivity)).add (hpairs.smul (by positivity))).of_eq key)
  rwa [show m - k + 1 = m + 1 - k by omega] at h

/-- **`H(m)` from its sum part**: `H(m) ← HS(m)` for every `m ≥ 2` (the pair parts are `E_0(m - 2)`,
`baseE_zero`). -/
theorem H_of_HS [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {m : ℕ} (hm : 2 ≤ m)
    (hS : BaseES χ f 1 m) : BaseE χ f 1 m :=
  E_split hχ le_rfl hm (by omega) (baseE_zero hχ (m - 2)) hS

end ExactGapFamilyTwo
