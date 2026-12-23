import ExactGapFamilyTwo.Equality
import ExactGapFamilyTwo.Realize

/-!
# The cases `n = 6, 7` (gaps `d = 2, 3`)

In the `±1` form, `EXACT^n_{2,n-2}` asks whether the sum `s` of the `n` signs satisfies
`s² = (n - 4)²` (`isUnb_exactFn`), so the upper half of `Statement` at `n` is the main routine
`U(n, n - 3)` of the recursion of Ambainis, Iraids and Nagaj (`computesExactly_of_U`).

For `d = n - 4 ∈ {2, 3}` the recursion closes from two bases:

* `R(2, 0, 0)` (`R_two`): on two signs the sum is `0` or `±2`, and the kernel `s s'` vanishes at
  `s = 0`, so no query is needed;
* `R(3, 1/64, 1)` (`R_three`): one query. The part of the state that queries the variable `l ∈ A`
  has the amplitude `3/8 s - 1/8 x_l` with weight `3`; the parts sum to
  `s s' + 1/64 (3 ∑ x_i y_i - s s')`. After the query the amplitude is `3/8 s x_l - 1/8`, which is
  `1` on every accepting input (`x_l s = 3`) and sums over `l` to `3/8 (s'² - 1) = 0` on every
  rejecting input (`s'² = 1`).

The rest is the recursion already in the kernel: `R_succ` (Lemma 4 of the source) with
`next(2, 4, 0) = 1/9`, `next(2, 6, 1/9) = 11/128`, `next(3, 5, 1/64) = 37/112`,
`next(3, 7, 37/112) = 257/600`, `U_succ` (Lemma 5) and the base `U(d, d - 1)` (`U_equality`).
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

/-- The nested kernel of two levels whose second level is a constant. -/
theorem Ker_two [DecidableEq ι] (χ : X → ι → ℝ) (P : ℝ → ℝ → ℝ) (γ : ℝ) (A : Finset ι)
    (x y : X) :
    Ker χ [P, fun _ _ => γ] A x y = P (sA χ A x) (sA χ A y) +
      γ * ((A.card : ℝ) * ∑ i ∈ A, χ x i * χ y i - sA χ A x * sA χ A y) := by
  have hp := pair_sum A (χ x) (χ y)
  simp only [Ker, mul_zero, Finset.sum_const_zero, add_zero]
  have e : ∑ i ∈ A, ∑ j ∈ A, (χ x i - χ x j) * (χ y i - χ y j) * γ =
      γ * ∑ i ∈ A, ∑ j ∈ A, (χ x i - χ x j) * (χ y i - χ y j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  unfold sA
  linear_combination γ * hp

/-- On two signs the sum is `0` or `±2`. -/
theorem sum_two_signs {χ : X → ι → ℝ} (hχ : IsSign χ) {A : Finset ι}
    (hA : A.card = 2) (x : X) : sA χ A x * (sA χ A x ^ 2 - 4) = 0 := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hA
  rw [sA, Finset.sum_pair hab]
  rcases hχ x a with h1 | h1 <;> rcases hχ x b with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- On three signs the sum is `±1` or `±3`. -/
theorem sum_three_signs {χ : X → ι → ℝ} (hχ : IsSign χ) {A : Finset ι}
    (hA : A.card = 3) (x : X) : (sA χ A x ^ 2 - 1) * (sA χ A x ^ 2 - 9) = 0 := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hA
  rw [sA, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  rcases hχ x a with h1 | h1 <;> rcases hχ x b with h2 | h2 <;> rcases hχ x c with h3 | h3 <;>
    rw [h1, h2, h3] <;> norm_num

/-- **The base `R(2, 0, 0)`**: no query. -/
theorem R_two [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    (hf : IsUnb χ f 2) : R χ f 2 0 0 := by
  intro A h hA hh
  have key : ∀ x, f x = false → h x * sA χ A x = 0 := by
    intro x hx
    by_cases h0 : h x = 0
    · rw [h0, zero_mul]
    · have h2 : sA χ A x ^ 2 - 4 ≠ 0 := by
        intro h4
        have h5 : f x = true := (hf x).2 (by rw [hh x h0]; linear_combination h4)
        rw [hx] at h5
        exact Bool.false_ne_true h5
      rw [(mul_eq_zero.1 (sum_two_signs hχ hA x)).resolve_right h2, mul_zero]
  refine (show Solv χ f 0 fun x y => (h x * sA χ A x) * (h y * sA χ A y) from
    ⟨isGram_rank_one _, fun x y hxy => ?_⟩).of_eq fun x y => ?_
  · beta_reduce
    cases hfx : f x with
    | false => rw [key x hfx, zero_mul]
    | true =>
      have hfy : f y = false := by
        cases hfy : f y with
        | true => exact absurd (hfx.trans hfy.symm) hxy
        | false => rfl
      rw [key y hfy, mul_zero]
  · simp only [Ker_two]
    ring

/-- The amplitude of the part of the state of `R(3, 1/64, 1)` that queries the variable `l`. -/
noncomputable def amp3 (χ : X → ι → ℝ) (A : Finset ι) (x : X) (l : ι) : ℝ :=
  3 / 8 * sA χ A x - 1 / 8 * χ x l

/-- After the query, on an input with `s² = 9`, every amplitude is `1`. -/
theorem amp3_accept {χ : X → ι → ℝ} (hχ : IsSign χ) {A : Finset ι}
    (hA : A.card = 3) {x : X} (hx : sA χ A x ^ 2 = 9) {l : ι} (hl : l ∈ A) :
    χ x l * amp3 χ A x l = 1 := by
  have hc := const_of_sq hχ (A := A) (x := x) (by rw [hx, hA]; norm_num) hl
  have hs : sA χ A x = 3 * χ x l := by
    rw [sA, Finset.sum_congr rfl hc, Finset.sum_const, hA, nsmul_eq_mul]
    norm_num
  have h1 := hχ.sq x l
  rw [amp3, hs]
  linear_combination h1

/-- After the query, on an input with `s² = 1`, the amplitudes sum to `0`. -/
theorem amp3_reject {χ : X → ι → ℝ} (hχ : IsSign χ) {A : Finset ι} (hA : A.card = 3) {y : X}
    (hy : sA χ A y ^ 2 = 1) : ∑ l ∈ A, χ y l * amp3 χ A y l = 0 := by
  have e : ∀ l ∈ A, χ y l * amp3 χ A y l = 3 / 8 * sA χ A y * χ y l - 1 / 8 := by
    intro l _
    rw [amp3]
    linear_combination (-1 / 8 : ℝ) * hχ.sq y l
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hA,
    nsmul_eq_mul]
  change 3 / 8 * sA χ A y * sA χ A y - _ = 0
  push_cast
  linear_combination (3 / 8 : ℝ) * hy

/-- **The base `R(3, 1/64, 1)`**: one query. -/
theorem R_three [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    (hf : IsUnb χ f 3) : R χ f 3 (1 / 64) 1 := by
  classical
  intro A h hA hh
  -- every accepted input with `h ≠ 0` has `s² = 9`, every rejected one `s² = 1`
  have hacc : ∀ x, f x = true → h x ≠ 0 → sA χ A x ^ 2 = 9 := by
    intro x hx h0
    rw [← hh x h0, (hf x).1 hx]
    norm_num
  have hrej : ∀ y, f y = false → h y ≠ 0 → sA χ A y ^ 2 = 1 := by
    intro y hy h0
    have h2 : sA χ A y ^ 2 - 9 ≠ 0 := by
      intro h4
      have h5 : f y = true := (hf y).2 (by rw [hh y h0]; linear_combination h4)
      rw [hy] at h5
      exact Bool.false_ne_true h5
    exact sub_eq_zero.1 ((mul_eq_zero.1 (sum_three_signs hχ hA y)).resolve_right h2)
  -- the final kernel vanishes between an accepted and a rejected input
  have key : ∀ x y, f x = true → f y = false →
      ∑ l ∈ A, 3 * (h x * (χ x l * amp3 χ A x l)) * (h y * (χ y l * amp3 χ A y l)) = 0 := by
    intro x y hx hy
    by_cases hx0 : h x = 0
    · simp [hx0]
    by_cases hy0 : h y = 0
    · simp [hy0]
    have e : ∀ l ∈ A, 3 * (h x * (χ x l * amp3 χ A x l)) * (h y * (χ y l * amp3 χ A y l)) =
        3 * h x * h y * (χ y l * amp3 χ A y l) := by
      intro l hl
      rw [amp3_accept hχ hA (hacc x hx hx0) hl]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, amp3_reject hχ hA (hrej y hy hy0), mul_zero]
  refine ⟨fun i x y => match i with
    | none => 0
    | some l => if l ∈ A then 3 * (h x * amp3 χ A x l) * (h y * amp3 χ A y l) else 0,
    fun i => ?_, fun x y => ?_, ⟨?_, fun x y hxy => ?_⟩⟩
  · cases i with
    | none => exact isGram_zero
    | some l =>
      by_cases hl : l ∈ A
      · have h1 := (isGram_rank_one fun x => h x * amp3 χ A x l).smul
          (show (0 : ℝ) ≤ 3 by norm_num)
        simpa only [if_pos hl, mul_assoc] using h1
      · simpa only [if_neg hl] using (isGram_zero : IsGram fun _ _ : X => (0 : ℝ))
  · beta_reduce
    rw [Fintype.sum_option, zero_add, Finset.sum_ite_mem, Finset.univ_inter, Ker_two]
    have e : ∀ l ∈ A, 3 * (h x * amp3 χ A x l) * (h y * amp3 χ A y l) =
        27 / 64 * (h x * h y * sA χ A x * sA χ A y) -
          9 / 64 * (h x * h y * sA χ A x) * χ y l - 9 / 64 * (h x * h y * sA χ A y) * χ x l +
            3 / 64 * (h x * h y) * (χ x l * χ y l) := by
      intro l _
      rw [amp3, amp3]
      ring
    rw [Finset.sum_congr rfl e]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hA]
    change _ = _ - _ * sA χ A y - _ * sA χ A x + _
    push_cast
    ring
  · exact isGram_sum Finset.univ _ fun i _ => by
      cases i with
      | none => exact isGram_zero.congr _
      | some l =>
        by_cases hl : l ∈ A
        · have h1 := ((isGram_rank_one fun x => h x * amp3 χ A x l).smul
            (show (0 : ℝ) ≤ 3 by norm_num)).congr fun x => sgn χ x (some l)
          simpa only [if_pos hl, mul_assoc] using h1
        · simpa only [if_neg hl, mul_zero] using (isGram_zero : IsGram fun _ _ : X => (0 : ℝ))
  · have e : ∀ x y, ∑ i : Option ι, sgn χ x i * sgn χ y i * (match i with
        | none => 0
        | some l => if l ∈ A then 3 * (h x * amp3 χ A x l) * (h y * amp3 χ A y l) else 0) =
        ∑ l ∈ A, 3 * (h x * (χ x l * amp3 χ A x l)) * (h y * (χ y l * amp3 χ A y l)) := by
      intro x y
      rw [Fintype.sum_option]
      simp only [mul_zero, zero_add, sgn, mul_ite]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact Finset.sum_congr rfl fun l _ => by ring
    beta_reduce
    rw [e]
    cases hfx : f x with
    | true =>
      have hfy : f y = false := by
        cases hfy : f y with
        | true => exact absurd (hfx.trans hfy.symm) hxy
        | false => rfl
      exact key x y hfx hfy
    | false =>
      have hfy : f y = true := by
        cases hfy : f y with
        | true => rfl
        | false => exact absurd (hfx.trans hfy.symm) hxy
      rw [← key y x hfy hfx]
      exact Finset.sum_congr rfl fun l _ => by ring

/-- **`U(6, 3)`** for the gap `d = 2`. -/
theorem U_six [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    (hf : IsUnb χ f 2) : U χ f 6 3 := by
  classical
  have r4 : R χ f 4 (1 / 9) 1 := by
    have h := R_succ hχ hf (m := 4) (γ := 0) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (R_two hχ hf)
    have e : next ((2 : ℕ) : ℝ) ((4 : ℕ) : ℝ) 0 = 1 / 9 := by norm_num [next]
    rwa [e] at h
  have r6 : R χ f 6 (11 / 128) 2 := by
    have h := R_succ hχ hf (m := 6) (γ := 1 / 9) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) r4
    have e : next ((2 : ℕ) : ℝ) ((6 : ℕ) : ℝ) (1 / 9) = 11 / 128 := by norm_num [next]
    rwa [e] at h
  have u2 : U χ f 2 1 := U_equality hχ hf (by norm_num)
  have u4 : U χ f 4 2 := U_succ hχ (m := 4) (by norm_num) (by norm_num) r4 u2
  exact U_succ hχ (m := 6) (by norm_num) (by norm_num) r6 u4

/-- **`U(7, 4)`** for the gap `d = 3`. -/
theorem U_seven [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    (hf : IsUnb χ f 3) : U χ f 7 4 := by
  classical
  have r5 : R χ f 5 (37 / 112) 2 := by
    have h := R_succ hχ hf (m := 5) (γ := 1 / 64) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (R_three hχ hf)
    have e : next ((3 : ℕ) : ℝ) ((5 : ℕ) : ℝ) (1 / 64) = 37 / 112 := by norm_num [next]
    rwa [e] at h
  have r7 : R χ f 7 (257 / 600) 3 := by
    have h := R_succ hχ hf (m := 7) (γ := 37 / 112) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) r5
    have e : next ((3 : ℕ) : ℝ) ((7 : ℕ) : ℝ) (37 / 112) = 257 / 600 := by norm_num [next]
    rwa [e] at h
  have u3 : U χ f 3 2 := U_equality hχ hf (by norm_num)
  have u5 : U χ f 5 3 := U_succ hχ (m := 5) (by norm_num) (by norm_num) r5 u3
  exact U_succ hχ (m := 7) (by norm_num) (by norm_num) r7 u5

/-! ## The bridge to `ComputesExactly` -/

theorem isSign_bitSign (n : ℕ) : IsSign (bitSign (n := n)) := by
  intro x i
  unfold bitSign
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem sum_bitSign {n : ℕ} (x : Input n) : ∑ i, bitSign x i = (n : ℝ) - 2 * weight x := by
  have h : ∀ i, bitSign x i = 1 - 2 * (if x i = true then (1 : ℝ) else 0) := by
    intro i
    unfold bitSign
    split <;> norm_num
  simp only [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, weight, Finset.sum_boole]
  simp

/-- In the `±1` form `EXACT^n_{2,n-2}` asks whether `s² = (n - 4)²`. -/
theorem isUnb_exactFn {n : ℕ} (hn : 4 ≤ n) :
    IsUnb (bitSign (n := n)) (exactFn n 2 (n - 2)) (n - 4) := by
  intro x
  have hs : sA bitSign Finset.univ x = (n : ℝ) - 2 * weight x := sum_bitSign x
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hs, exactFn, decide_eq_true_iff, Nat.cast_sub hn]
  constructor
  · rintro (h | h)
    · rw [h]
      push_cast
      ring
    · rw [h, hn2]
      ring
  · intro h
    have h1 : ((weight x : ℝ) - 2) * ((weight x : ℝ) - ((n : ℝ) - 2)) = 0 := by
      push_cast at h
      linear_combination h / 4
    rcases mul_eq_zero.1 h1 with h2 | h2
    · left
      exact_mod_cast sub_eq_zero.1 h2
    · right
      have h3 : (weight x : ℝ) = ((n - 2 : ℕ) : ℝ) := by
        rw [hn2]
        exact sub_eq_zero.1 h2
      exact_mod_cast h3

/-- **The bridge.** The main routine on all `n` variables is an exact algorithm. -/
theorem computesExactly_of_U {n T : ℕ} {f : Input n → Bool} (hU : U bitSign f n T) :
    ComputesExactly f T := by
  have hS := hU Finset.univ (fun _ => 1) (by simp) (fun _ _ => rfl)
  exact computesExactly_of_solv (hS.of_eq fun x y => by norm_num)

theorem upper_six : ComputesExactly (exactFn 6 2 (6 - 2)) (6 - 3) :=
  computesExactly_of_U (U_six (isSign_bitSign 6) (isUnb_exactFn (n := 6) (by norm_num)))

theorem upper_seven : ComputesExactly (exactFn 7 2 (7 - 2)) (7 - 3) :=
  computesExactly_of_U (U_seven (isSign_bitSign 7) (isUnb_exactFn (n := 7) (by norm_num)))

/-- **The upper half of `Statement` for `n = 6, 7`** (the gaps `d = 2, 3`). -/
theorem upper_six_seven (n : ℕ) (h6 : 6 ≤ n) (h7 : n ≤ 7) :
    ComputesExactly (exactFn n 2 (n - 2)) (n - 3) := by
  interval_cases n
  · exact upper_six
  · exact upper_seven

end ExactGapFamilyTwo
