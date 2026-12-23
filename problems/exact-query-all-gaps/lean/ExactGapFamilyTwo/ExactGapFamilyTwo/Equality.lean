import ExactGapFamilyTwo.Family

/-!
# Equality of `m` signs with `m - 1` queries

The base `U(d, d - 1)` of the recursion: when the sum of all signs equals the sum over a set `A` of
`d` variables, the question "is the sum `±d`" is the question "are the `d` signs on `A` equal", and
it is decided by `d - 1` nonadaptive queries. Fix `a ∈ A`; the query of the pair `a, j` in the
uniform superposition of `a` and `j` multiplies the Gram kernel of the state by
`½ (x_a y_a + x_j y_j)`. After the pairs `a, j` for all `j ∈ A \ {a}` the kernel is
`h(x) h(y) ∏_j ½ (x_a y_a + x_j y_j)`. If all signs of `x` on `A` equal `c` and `y_j ≠ y_a`, then
`y_j = -y_a` and the factor of `j` is `½ c (y_a + y_j) = 0`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

/-- The Schur product of two Gram kernels is a Gram kernel. -/
theorem IsGram.mul {K L : X → X → ℝ} (hK : IsGram K) (hL : IsGram L) :
    IsGram fun x y => K x y * L x y := by
  obtain ⟨V, _, v, hv⟩ := hK
  obtain ⟨W, _, w, hw⟩ := hL
  refine ⟨V × W, inferInstance, fun x p => v x p.1 * w x p.2, fun x y => ?_⟩
  beta_reduce
  rw [hv, hw, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- The kernel factor of one query of the pair `a, j`: `½ (x_a y_a + x_j y_j)`. -/
noncomputable def pairK (χ : X → ι → ℝ) (a j : ι) (x y : X) : ℝ :=
  1 / 2 * (χ x a * χ y a + χ x j * χ y j)

theorem pairK_comm (χ : X → ι → ℝ) (a j : ι) (x y : X) : pairK χ a j x y = pairK χ a j y x := by
  unfold pairK
  ring

theorem isGram_pairK (χ : X → ι → ℝ) (a j : ι) : IsGram (pairK χ a j) := by
  have h := ((isGram_rank_one fun x => χ x a).add (isGram_rank_one fun x => χ x j)).smul
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  unfold pairK
  exact h

theorem isGram_prod_pairK (χ : X → ι → ℝ) (a : ι) (B : Finset ι) :
    IsGram fun x y => ∏ j ∈ B, pairK χ a j x y := by
  classical
  induction B using Finset.induction_on with
  | empty => simpa using isGram_rank_one fun _ : X => (1 : ℝ)
  | insert j B hj ih =>
    have h := (isGram_pairK χ a j).mul ih
    simpa only [Finset.prod_insert hj] using h

/-- **One query of a pair** multiplies a Gram kernel by `pairK χ a j`. -/
theorem Solv.pair [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} {T : ℕ}
    {K : X → X → ℝ} (hK : IsGram K) (a j : ι)
    (h : Solv χ f T fun x y => K x y * pairK χ a j x y) : Solv χ f (T + 1) K := by
  classical
  refine ⟨fun i x y => (if i = some a then 1 / 2 * K x y else 0) +
      (if i = some j then 1 / 2 * K x y else 0), fun i => ?_, fun x y => ?_,
    h.of_eq fun x y => ?_⟩
  · have h2 := hK.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    refine IsGram.add ?_ ?_
    · by_cases hi : i = some a
      · simpa only [hi, if_true] using h2
      · simpa only [hi, if_false] using (isGram_zero : IsGram fun _ _ : X => (0 : ℝ))
    · by_cases hi : i = some j
      · simpa only [hi, if_true] using h2
      · simpa only [hi, if_false] using (isGram_zero : IsGram fun _ _ : X => (0 : ℝ))
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, sgn, pairK]
    ring

/-- **Nonadaptive pairs.** The queries of the pairs `a, j` for `j ∈ B` cost `|B|` queries. -/
theorem Solv.pairs [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} (a : ι) :
    ∀ (B : Finset ι) (T : ℕ) (K : X → X → ℝ), IsGram K →
      (Solv χ f T fun x y => K x y * ∏ j ∈ B, pairK χ a j x y) → Solv χ f (T + B.card) K := by
  classical
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro T K _ h
    simpa using h
  | insert j B hj ih =>
    intro T K hK h
    have h1 : Solv χ f (T + B.card) fun x y => K x y * pairK χ a j x y :=
      ih T _ (hK.mul (isGram_pairK χ a j)) (h.of_eq fun x y => by
        rw [Finset.prod_insert hj]
        ring)
    rw [Finset.card_insert_of_notMem hj, ← add_assoc]
    exact h1.pair hK a j

/-- If the sum of the `|A|` signs on `A` is `±|A|`, all the signs on `A` are equal. -/
theorem const_of_sq {χ : X → ι → ℝ} (hχ : IsSign χ) {A : Finset ι} {x : X}
    (hx : sA χ A x ^ 2 = (A.card : ℝ) ^ 2) {a : ι} (ha : a ∈ A) :
    ∀ j ∈ A, χ x j = χ x a := by
  have key : ∀ c : ℝ, (c = 1 ∨ c = -1) → sA χ A x = c * A.card → ∀ j ∈ A, χ x j = c := by
    intro c hc hs j hj
    have hc2 : c * c = 1 := by
      rcases hc with rfl | rfl <;> norm_num
    have h2 : ∑ i ∈ A, (1 - c * χ x i) = 0 := by
      have e : ∑ i ∈ A, (1 - c * χ x i) = A.card - c * sA χ A x := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [sA]
      rw [e, hs, ← mul_assoc, hc2, one_mul, sub_self]
    have h3 : ∀ i ∈ A, 0 ≤ 1 - c * χ x i := by
      intro i _
      rcases hc with rfl | rfl <;> rcases hχ x i with h | h <;> rw [h] <;> norm_num
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg h3).1 h2 j hj
    have h5 : c * χ x j = 1 := by linarith
    calc χ x j = c * c * χ x j := by rw [hc2, one_mul]
      _ = c := by rw [mul_assoc, h5, mul_one]
  have h1 : (sA χ A x - A.card) * (sA χ A x + A.card) = 0 := by linear_combination hx
  intro j hj
  rcases mul_eq_zero.1 h1 with h | h
  · rw [key 1 (Or.inl rfl) (by linarith) j hj, key 1 (Or.inl rfl) (by linarith) a ha]
  · rw [key (-1) (Or.inr rfl) (by linarith) j hj, key (-1) (Or.inr rfl) (by linarith) a ha]

/-- Equal signs on `A` sum to `±|A|`. -/
theorem sq_of_const {χ : X → ι → ℝ} (hχ : IsSign χ) {A : Finset ι} {y : X} {a : ι}
    (hc : ∀ j ∈ A, χ y j = χ y a) : sA χ A y ^ 2 = (A.card : ℝ) ^ 2 := by
  have e : sA χ A y = A.card * χ y a := by
    rw [sA, Finset.sum_congr rfl hc]
    simp
  rw [e, mul_pow, sq (χ y a), hχ.sq, mul_one]

/-- **The base `U(d, d - 1)`: equality of `d` signs with `d - 1` queries**, for every `d ≥ 1`. -/
theorem U_equality [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    {d : ℕ} (hf : IsUnb χ f d) (hd : 0 < d) : U χ f d (d - 1) := by
  classical
  intro A h hA hh
  obtain ⟨a, ha⟩ : A.Nonempty := by
    rw [← Finset.card_pos, hA]
    exact hd
  have hB : (A.erase a).card = d - 1 := by rw [Finset.card_erase_of_mem ha, hA]
  have hG : IsGram fun x y => h x * h y := isGram_rank_one h
  have key : ∀ x y, f x = true → f y = false →
      h x * h y * ∏ j ∈ A.erase a, pairK χ a j x y = 0 := by
    intro x y hx hy
    by_cases hx0 : h x = 0
    · rw [hx0]
      ring
    by_cases hy0 : h y = 0
    · rw [hy0]
      ring
    have hsx : sA χ A x ^ 2 = (A.card : ℝ) ^ 2 := by
      rw [← hh x hx0, hA]
      exact (hf x).1 hx
    have hcx := const_of_sq hχ hsx ha
    have hny : ¬ ∀ j ∈ A, χ y j = χ y a := by
      intro hc
      have h1 : f y = true := (hf y).2 (by
        rw [hh y hy0, ← hA]
        exact sq_of_const hχ hc)
      rw [hy] at h1
      exact Bool.false_ne_true h1
    push Not at hny
    obtain ⟨j, hj, hja⟩ := hny
    have hj' : j ∈ A.erase a := Finset.mem_erase.2 ⟨fun e => hja (by rw [e]), hj⟩
    have hsum : χ y j + χ y a = 0 := by
      have e : (χ y j - χ y a) * (χ y j + χ y a) = 0 := by
        linear_combination hχ.sq y j - hχ.sq y a
      exact (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hja)
    have hz : pairK χ a j x y = 0 := by
      unfold pairK
      rw [hcx j hj]
      linear_combination (1 / 2 * χ x a) * hsum
    rw [Finset.prod_eq_zero hj' hz, mul_zero]
  have hS := Solv.pairs (χ := χ) (f := f) a (A.erase a) 0 _ hG
    ⟨hG.mul (isGram_prod_pairK χ a _), fun x y hxy => ?_⟩
  · rwa [zero_add, hB] at hS
  · change h x * h y * ∏ j ∈ A.erase a, pairK χ a j x y = 0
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
      have e := key y x hfy hfx
      rw [Finset.prod_congr rfl fun j _ => pairK_comm χ a j y x] at e
      linear_combination e

end ExactGapFamilyTwo
