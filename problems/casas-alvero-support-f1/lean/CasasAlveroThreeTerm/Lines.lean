import CasasAlveroThreeTerm.Reduction

set_option autoImplicit false

/-!
# The three conditions as linear forms, and the uniradical scenario

For a nonzero `θ` put `u₀ = θ^d`, `u₁ = a θ^(d-m₁)`, `u₂ = b θ^(d-m₂)`, `u₃ = c θ^(d-m₃)`. Then
`f(θ) = 0` is `u₀ + u₁ + u₂ + u₃ = 0`, and the condition of index `m_k` at `θ` is a unit lower
triangular linear form in `u` (Marashdeh, arXiv:2608.14726v1, Theorem 4.1, credited):

* `m₁`: `C(d, d-m₁) u₀ + u₁ = 0`;
* `m₂`: `C(d, d-m₂) u₀ + C(d-m₁, d-m₂) u₁ + u₂ = 0`;
* `m₃`: `C(d, d-m₃) u₀ + C(d-m₁, d-m₃) u₁ + C(d-m₂, d-m₃) u₂ + u₃ = 0`.

`beta3` is the integer left when one root realises all three conditions; it is the number of
permutations of `{1, ..., d}` with descent set `{m₁, m₂, m₃}` (Marashdeh, Theorem 4.4, credited).
`one_le_beta3` proves `1 ≤ beta3` by an inequality between binomial coefficients, and
`not_uniradical` is the scenario `t = 1` on the three-element stratum.
-/

namespace CasasAlveroThreeTerm

open Polynomial

variable {K : Type} [Field K]

section hyp

variable {d m₁ m₂ m₃ : ℕ} {a b c : K}

lemma isRoot_threeTerm_iff_lin (θ : K) :
    (threeTerm d m₁ m₂ m₃ a b c).IsRoot θ ↔
      θ ^ d + a * θ ^ (d - m₁) + b * θ ^ (d - m₂) + c * θ ^ (d - m₃) = 0 :=
  isRoot_threeTerm_iff d m₁ m₂ m₃ a b c θ

/-- The condition of index `m₁` at a nonzero `θ`. -/
lemma cond₁_iff [CharZero K] (h1 : 2 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1)
    {θ : K} (hθ : θ ≠ 0) :
    (derivative^[d - m₁] (threeTerm d m₁ m₂ m₃ a b c)).IsRoot θ ↔
      (d.choose (d - m₁) : K) * θ ^ d + a * θ ^ (d - m₁) = 0 := by
  rw [isRoot_iterate_derivative_threeTerm_iff d m₁ m₂ m₃ a b c (d - m₁) hθ, Nat.choose_self,
    Nat.choose_eq_zero_of_lt (show d - m₂ < d - m₁ by omega),
    Nat.choose_eq_zero_of_lt (show d - m₃ < d - m₁ by omega)]
  constructor <;> intro h <;> linear_combination h

/-- The condition of index `m₂` at a nonzero `θ`. -/
lemma cond₂_iff [CharZero K] (h1 : 2 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1)
    {θ : K} (hθ : θ ≠ 0) :
    (derivative^[d - m₂] (threeTerm d m₁ m₂ m₃ a b c)).IsRoot θ ↔
      (d.choose (d - m₂) : K) * θ ^ d + ((d - m₁).choose (d - m₂) : K) * (a * θ ^ (d - m₁))
        + b * θ ^ (d - m₂) = 0 := by
  rw [isRoot_iterate_derivative_threeTerm_iff d m₁ m₂ m₃ a b c (d - m₂) hθ, Nat.choose_self,
    Nat.choose_eq_zero_of_lt (show d - m₃ < d - m₂ by omega)]
  constructor <;> intro h <;> linear_combination h

/-- The condition of index `m₃` at a nonzero `θ`. -/
lemma cond₃_iff [CharZero K] {θ : K} (hθ : θ ≠ 0) :
    (derivative^[d - m₃] (threeTerm d m₁ m₂ m₃ a b c)).IsRoot θ ↔
      (d.choose (d - m₃) : K) * θ ^ d + ((d - m₁).choose (d - m₃) : K) * (a * θ ^ (d - m₁))
        + ((d - m₂).choose (d - m₃) : K) * (b * θ ^ (d - m₂)) + c * θ ^ (d - m₃) = 0 := by
  rw [isRoot_iterate_derivative_threeTerm_iff d m₁ m₂ m₃ a b c (d - m₃) hθ, Nat.choose_self]
  constructor <;> intro h <;> linear_combination h

end hyp

/-- The integer of the uniradical scenario on the support `{m₁, m₂, m₃}` (with the binomials in the
orientation of the conditions). -/
def beta3 (d m₁ m₂ m₃ : ℕ) : ℤ :=
  (d.choose (d - m₁) : ℤ) * ((d - m₁).choose (d - m₂)) * ((d - m₂).choose (d - m₃))
    - (d.choose (d - m₁) : ℤ) * ((d - m₁).choose (d - m₂))
    - (d.choose (d - m₁) : ℤ) * ((d - m₁).choose (d - m₃))
    - (d.choose (d - m₂) : ℤ) * ((d - m₂).choose (d - m₃))
    + d.choose (d - m₁) + d.choose (d - m₂) + d.choose (d - m₃) - 1

/-- `k + 1 ≤ C(n, k)` for `k < n`. -/
lemma succ_le_choose_of_lt {n k : ℕ} (h : k < n) : k + 1 ≤ n.choose k := by
  have := Nat.choose_le_choose k (show k + 1 ≤ n by omega)
  rwa [Nat.choose_succ_self_right] at this

/-- **`1 ≤ beta3`**: the uniradical integer of a three-element support is positive. -/
theorem one_le_beta3 {d m₁ m₂ m₃ : ℕ} (h1 : 2 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (h3 : m₃ ≤ d - 1) : 1 ≤ beta3 d m₁ m₂ m₃ := by
  by_cases hex : d = 6 ∧ m₁ = 2 ∧ m₂ = 3 ∧ m₃ = 4
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hex
    decide
  -- the binomials
  set A := d.choose (d - m₁) with hA
  set B := d.choose (d - m₂) with hB
  set Cc := d.choose (d - m₃) with hC
  set x := (d - m₂).choose (d - m₃) with hx
  set e12 := (d - m₁).choose (d - m₂) with he12
  set e13 := (d - m₁).choose (d - m₃) with he13
  set L := m₂.choose (m₂ - m₁) with hL
  set μ := (m₃ - m₁).choose (m₃ - m₂) with hμ
  -- the two Vandermonde-type identities
  have iA : A * e12 = B * L := by
    have := Nat.choose_mul (n := d) (k := d - m₁) (s := d - m₂) (by omega)
    rw [show d - (d - m₂) = m₂ by omega, show d - m₁ - (d - m₂) = m₂ - m₁ by omega] at this
    exact this
  have iB : e12 * x = e13 * μ := by
    have := Nat.choose_mul (n := d - m₁) (k := d - m₂) (s := d - m₃) (by omega)
    rw [show d - m₁ - (d - m₃) = m₃ - m₁ by omega, show d - m₂ - (d - m₃) = m₃ - m₂ by omega]
      at this
    exact this
  -- lower bounds
  have hA1 : 1 ≤ A := Nat.choose_pos (by omega)
  have hC1 : 1 ≤ Cc := Nat.choose_pos (by omega)
  have hx2 : 2 ≤ x := by
    have := succ_le_choose_of_lt (show d - m₃ < d - m₂ by omega)
    omega
  have hL3 : 3 ≤ L := by
    rw [hL, Nat.choose_symm (by omega)]
    have := succ_le_choose_of_lt (show m₁ < m₂ by omega)
    omega
  have hμ2 : 2 ≤ μ := by
    have := succ_le_choose_of_lt (show m₃ - m₂ < m₃ - m₁ by omega)
    omega
  have hB0 : 0 ≤ (B : ℤ) := by positivity
  -- beta3 in the form used below
  have hform : beta3 d m₁ m₂ m₃ =
      (B : ℤ) * ((x : ℤ) - 1) * ((L : ℤ) - 1) - (A : ℤ) * e13 + Cc + A - 1 := by
    have iA' : (A : ℤ) * e12 = B * L := by exact_mod_cast iA
    simp only [beta3]
    rw [← hA, ← hB, ← hC, ← hx, ← he12, ← he13]
    linear_combination ((x : ℤ)) * iA' - iA'
  rw [hform]
  have iB' : (e12 : ℤ) * x = e13 * μ := by exact_mod_cast iB
  have iA' : (A : ℤ) * e12 = B * L := by exact_mod_cast iA
  -- key: μ (x - 1)(L - 1) ≥ x L gives B (x - 1)(L - 1) ≥ A e13
  by_cases hμ3 : 3 ≤ μ
  · have key : (x : ℤ) * L ≤ (μ : ℤ) * ((x : ℤ) - 1) * ((L : ℤ) - 1) := by
      have hx' : (2 : ℤ) ≤ x := by exact_mod_cast hx2
      have hL' : (3 : ℤ) ≤ L := by exact_mod_cast hL3
      have hμ' : (3 : ℤ) ≤ μ := by exact_mod_cast hμ3
      nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hL'),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hμ') (by linarith : (0 : ℤ) ≤ (x : ℤ) - 1))
          (by linarith : (0 : ℤ) ≤ (L : ℤ) - 1)]
    have hμpos : (0 : ℤ) < μ := by exact_mod_cast (show 0 < μ by omega)
    have : (A : ℤ) * e13 ≤ (B : ℤ) * ((x : ℤ) - 1) * ((L : ℤ) - 1) := by
      have h2 : (μ : ℤ) * ((A : ℤ) * e13) ≤
          (μ : ℤ) * ((B : ℤ) * ((x : ℤ) - 1) * ((L : ℤ) - 1)) := by
        have e : (μ : ℤ) * ((A : ℤ) * e13) = (B : ℤ) * (x * L) := by
          linear_combination (x : ℤ) * iA' - (A : ℤ) * iB'
        rw [e]
        nlinarith [mul_le_mul_of_nonneg_left key hB0]
      exact le_of_mul_le_mul_left h2 hμpos
    have hC1' : (1 : ℤ) ≤ Cc := by exact_mod_cast hC1
    have hA1' : (1 : ℤ) ≤ A := by exact_mod_cast hA1
    linarith
  · -- μ = 2: then m₂ = m₁ + 1 and m₃ = m₁ + 2
    have hm3 : m₃ - m₁ = 2 := by
      by_contra hne
      apply hμ3
      rcases Nat.lt_or_ge 1 (m₃ - m₂) with h | h
      · have := succ_le_choose_of_lt (show m₃ - m₂ < m₃ - m₁ by omega)
        have h' := Nat.choose_le_choose (m₃ - m₂) (show m₃ - m₂ + 1 ≤ m₃ - m₁ by omega)
        rw [hμ]
        calc 3 ≤ m₃ - m₂ + 1 := by omega
          _ ≤ (m₃ - m₁).choose (m₃ - m₂) := this
      · rw [hμ, Nat.choose_symm_of_eq_add (show m₃ - m₁ = (m₃ - m₂) + (m₂ - m₁) by omega)]
        have := succ_le_choose_of_lt (show m₂ - m₁ < m₃ - m₁ by omega)
        omega
    have hm2 : m₂ = m₁ + 1 := by omega
    have hμe : μ = 2 := by
      rw [hμ, hm3, show m₃ - m₂ = 1 by omega]; rfl
    have hLe : L = m₂ := by
      rw [hL, show m₂ - m₁ = 1 by omega, Nat.choose_one_right]
    have hxe : x = d - m₂ := by
      rw [hx, show d - m₃ = (d - m₂) - 1 by omega, Nat.choose_symm (show 1 ≤ d - m₂ by omega),
        Nat.choose_one_right]
    -- 2 A e13 = B x L
    have e : (2 : ℤ) * ((A : ℤ) * e13) = (B : ℤ) * (x * L) := by
      have := iB'
      rw [hμe] at this
      push_cast at this
      linear_combination (x : ℤ) * iA' - (A : ℤ) * this
    have hC1' : (1 : ℤ) ≤ Cc := by exact_mod_cast hC1
    have hA1' : (1 : ℤ) ≤ A := by exact_mod_cast hA1
    by_cases hgood : 2 ≤ (x - 2) * (L - 2)
    · have hx' : (2 : ℤ) ≤ x := by exact_mod_cast hx2
      have hL' : (3 : ℤ) ≤ L := by exact_mod_cast hL3
      have hg : (2 : ℤ) ≤ ((x : ℤ) - 2) * ((L : ℤ) - 2) := by
        have : ((x - 2 : ℕ) : ℤ) = (x : ℤ) - 2 := by push_cast [Nat.cast_sub hx2]; ring
        have h' : ((L - 2 : ℕ) : ℤ) = (L : ℤ) - 2 := by
          push_cast [Nat.cast_sub (show 2 ≤ L by omega)]; ring
        rw [← this, ← h']
        exact_mod_cast hgood
      have h4 : 0 ≤ (B : ℤ) * (((x : ℤ) - 2) * ((L : ℤ) - 2) - 2) :=
        mul_nonneg hB0 (by linarith)
      have h5 : 2 * ((B : ℤ) * ((x : ℤ) - 1) * ((L : ℤ) - 1) - (A : ℤ) * e13) =
          (B : ℤ) * (((x : ℤ) - 2) * ((L : ℤ) - 2) - 2) := by
        linear_combination (-1 : ℤ) * e
      linarith
    · -- exceptional: x = 2 (d = m₂ + 2), or x = L = 3 (d = 6, support {2, 3, 4})
      have hcases : x = 2 ∨ (x = 3 ∧ L = 3) := by
        by_contra hne
        apply hgood
        rcases Nat.lt_or_ge x 4 with hx4 | hx4
        · have : x = 3 := by omega
          have : 4 ≤ L := by omega
          calc 2 ≤ 1 * 2 := by norm_num
            _ ≤ (x - 2) * (L - 2) := Nat.mul_le_mul (by omega) (by omega)
        · calc 2 ≤ 2 * 1 := by norm_num
            _ ≤ (x - 2) * (L - 2) := Nat.mul_le_mul (by omega) (by omega)
      rcases hcases with hx2' | ⟨hx3, hL3'⟩
      · -- d = m₂ + 2: A = C(d, 3), B = C(d, 2), Cc = d
        have hd : d - m₁ = 3 := by omega
        have hA3 : A = d.choose 3 := by rw [hA, hd]
        have hB2 : B = d.choose 2 := by rw [hB, show d - m₂ = 2 by omega]
        have hCd : Cc = d := by rw [hC, show d - m₃ = 1 by omega, Nat.choose_one_right]
        have he13 : e13 = 3 := by
          rw [he13, hd, show d - m₃ = 1 by omega]; rfl
        -- 3 C(d, 3) = C(d, 2) (d - 2)
        have i3 : d.choose 3 * 3 = d.choose 2 * (d - 2) := by
          have := Nat.choose_succ_right_eq d 2
          simpa using this
        have hd5 : 5 ≤ d := by omega
        have i3' : (d.choose 3 : ℤ) * 3 = (d.choose 2 : ℤ) * ((d : ℤ) - 2) := by
          have : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by
            push_cast [Nat.cast_sub (show 2 ≤ d by omega)]; ring
          rw [← this]; exact_mod_cast i3
        rw [hx2', hLe, hA3, hB2, hCd, he13]
        have hd' : (5 : ℤ) ≤ d := by exact_mod_cast hd5
        have hm2' : ((m₂ : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
        rw [hm2']
        have hB0' : (0 : ℤ) ≤ d.choose 2 := by positivity
        have h6 : (0 : ℤ) ≤ (d.choose 2 : ℤ) * ((d : ℤ) - 5) := mul_nonneg hB0' (by linarith)
        have h7 : ∀ E : ℤ, 3 * E = (d.choose 2 : ℤ) * ((d : ℤ) - 5) + 3 * ((d : ℤ) - 1) →
            1 ≤ E := fun E hE => by linarith
        apply h7
        push_cast
        linear_combination (-2 : ℤ) * i3'
      · -- d = 6, support {2, 3, 4}
        exfalso
        apply hex
        rw [hxe] at hx3
        rw [hLe] at hL3'
        omega
section scenarios

variable {d m₁ m₂ m₃ : ℕ} {a b c : K}

/-- **Scenario `t = 1`** (Marashdeh, arXiv:2608.14726v1, Theorem B, credited; the positivity of the
integer for a three-element support is `one_le_beta3`). No nonzero `θ` realises the three
conditions at once. -/
theorem not_uniradical [CharZero K] (h1 : 2 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (h3 : m₃ ≤ d - 1) {θ : K} (hθ : θ ≠ 0) :
    ¬ ((threeTerm d m₁ m₂ m₃ a b c).IsRoot θ ∧
      (derivative^[d - m₁] (threeTerm d m₁ m₂ m₃ a b c)).IsRoot θ ∧
      (derivative^[d - m₂] (threeTerm d m₁ m₂ m₃ a b c)).IsRoot θ ∧
      (derivative^[d - m₃] (threeTerm d m₁ m₂ m₃ a b c)).IsRoot θ) := by
  rintro ⟨hF, hD1, hD2, hD3⟩
  rw [isRoot_threeTerm_iff] at hF
  rw [cond₁_iff h1 h12 h23 h3 hθ] at hD1
  rw [cond₂_iff h1 h12 h23 h3 hθ] at hD2
  rw [cond₃_iff hθ] at hD3
  set c12 : K := ((d - m₁).choose (d - m₂) : K)
  set c13 : K := ((d - m₁).choose (d - m₃) : K)
  set c23 : K := ((d - m₂).choose (d - m₃) : K)
  have key : θ ^ d * (beta3 d m₁ m₂ m₃ : K) = 0 := by
    simp only [beta3]
    push_cast
    linear_combination (-1 : K) * hF + hD3 + (1 - c23) * hD2 + (1 - c13 - (1 - c23) * c12) * hD1
  have hb : (beta3 d m₁ m₂ m₃ : K) ≠ 0 := by
    have := one_le_beta3 h1 h12 h23 h3
    exact_mod_cast (show beta3 d m₁ m₂ m₃ ≠ 0 by omega)
  exact mul_ne_zero (pow_ne_zero _ hθ) hb key

/-- The support reduction with the three conditions written as linear forms: the Casas-Alvero
property on the three-element stratum is the existence of three nonzero roots `θ₁, θ₂, θ₃` (not
necessarily distinct), `θ_k` realising the condition of index `m_k`. -/
theorem hasCasasAlveroProperty_threeTerm_iff_lin [CharZero K] (h1 : 2 ≤ m₁) (h12 : m₁ < m₂)
    (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    HasCasasAlveroProperty (threeTerm d m₁ m₂ m₃ a b c) ↔
      (∃ θ : K, θ ≠ 0 ∧ θ ^ d + a * θ ^ (d - m₁) + b * θ ^ (d - m₂) + c * θ ^ (d - m₃) = 0 ∧
        (d.choose (d - m₁) : K) * θ ^ d + a * θ ^ (d - m₁) = 0) ∧
      (∃ θ : K, θ ≠ 0 ∧ θ ^ d + a * θ ^ (d - m₁) + b * θ ^ (d - m₂) + c * θ ^ (d - m₃) = 0 ∧
        (d.choose (d - m₂) : K) * θ ^ d + ((d - m₁).choose (d - m₂) : K) * (a * θ ^ (d - m₁))
          + b * θ ^ (d - m₂) = 0) ∧
      (∃ θ : K, θ ≠ 0 ∧ θ ^ d + a * θ ^ (d - m₁) + b * θ ^ (d - m₂) + c * θ ^ (d - m₃) = 0 ∧
        (d.choose (d - m₃) : K) * θ ^ d + ((d - m₁).choose (d - m₃) : K) * (a * θ ^ (d - m₁))
          + ((d - m₂).choose (d - m₃) : K) * (b * θ ^ (d - m₂)) + c * θ ^ (d - m₃) = 0) := by
  rw [hasCasasAlveroProperty_threeTerm_iff h1 h12 h23 h3 ha hb hc]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine and_congr ?_ (and_congr ?_ ?_) <;> refine exists_congr fun θ => ?_ <;>
    refine ⟨fun ⟨hθ, hF, hD⟩ => ⟨hθ, ?_, ?_⟩, fun ⟨hθ, hF, hD⟩ => ⟨hθ, ?_, ?_⟩⟩
  · exact (isRoot_threeTerm_iff _ _ _ _ _ _ _ _).mp hF
  · exact (cond₁_iff h1 h12 h23 h3 hθ).mp hD
  · exact (isRoot_threeTerm_iff _ _ _ _ _ _ _ _).mpr hF
  · exact (cond₁_iff h1 h12 h23 h3 hθ).mpr hD
  · exact (isRoot_threeTerm_iff _ _ _ _ _ _ _ _).mp hF
  · exact (cond₂_iff h1 h12 h23 h3 hθ).mp hD
  · exact (isRoot_threeTerm_iff _ _ _ _ _ _ _ _).mpr hF
  · exact (cond₂_iff h1 h12 h23 h3 hθ).mpr hD
  · exact (isRoot_threeTerm_iff _ _ _ _ _ _ _ _).mp hF
  · exact (cond₃_iff hθ).mp hD
  · exact (isRoot_threeTerm_iff _ _ _ _ _ _ _ _).mpr hF
  · exact (cond₃_iff hθ).mpr hD

end scenarios

end CasasAlveroThreeTerm
