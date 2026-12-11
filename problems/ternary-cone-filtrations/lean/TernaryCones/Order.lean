import TernaryCones.Elimination

set_option autoImplicit false

/-!
# Exponents and the order
-/

namespace TernaryCones

open scoped MonomialOrder

variable {d : ℕ}

@[simp] theorem mon_zero (a b c : ℕ) : mon a b c 0 = a := by simp [mon]
@[simp] theorem mon_one (a b c : ℕ) : mon a b c 1 = b := by simp [mon]
@[simp] theorem mon_two (a b c : ℕ) : mon a b c 2 = c := by simp [mon]

theorem mon_add (a b c a' b' c' : ℕ) :
    mon a b c + mon a' b' c' = mon (a + a') (b + b') (c + c') := by
  ext i
  fin_cases i <;> simp

theorem eq_mon (α : Fin 3 →₀ ℕ) : α = mon (α 0) (α 1) (α 2) := by
  ext i
  fin_cases i <;> simp

theorem mon_inj {a b c a' b' c' : ℕ} :
    mon a b c = mon a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using DFunLike.congr_fun h 0
    · simpa using DFunLike.congr_fun h 1
    · simpa using DFunLike.congr_fun h 2
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem degree_mon (a b c : ℕ) : (mon a b c).degree = a + b + c := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three, mon_zero, mon_one, mon_two]

theorem value_mon {R : Type*} [CommSemiring R] (x : Fin 3 → R) (a b c : ℕ) :
    value x (mon a b c) = x 0 ^ a * x 1 ^ b * x 2 ^ c := by
  simp [value, Fin.prod_univ_three]

/-- The exponent of the monomial `x₀ ^ (d - a - b) * x₁ ^ a * x₂ ^ b`. -/
noncomputable def ex (d a b : ℕ) (h : a + b ≤ d) : Exponent d :=
  ⟨mon (d - a - b) a b, Finset.mem_finsuppAntidiag.2 ⟨by
    have := degree_mon (d - a - b) a b
    rw [Finsupp.degree_eq_sum] at this
    change ∑ i, mon (d - a - b) a b i = d
    omega, Finset.subset_univ _⟩⟩

theorem ex_val {a b : ℕ} (h : a + b ≤ d) : (ex d a b h).1 = mon (d - a - b) a b := rfl

theorem sum_exponent (α : Exponent d) : α.1 0 + α.1 1 + α.1 2 = d := by
  have := degree_exponent α
  rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at this

theorem eq_ex (α : Exponent d) :
    α = ex d (α.1 1) (α.1 2) (by have := sum_exponent α; omega) := by
  refine Subtype.ext ?_
  rw [ex_val]
  conv_lhs => rw [eq_mon α.1]
  have := sum_exponent α
  rw [mon_inj]
  exact ⟨by omega, rfl, rfl⟩

theorem ex_add {a b a' b' : ℕ} (h : a + b ≤ d) (h' : a' + b' ≤ d) :
    (ex d a b h).1 + (ex d a' b' h').1 = mon (2 * d - (a + a') - (b + b')) (a + a') (b + b') := by
  rw [ex_val, ex_val, mon_add, mon_inj]
  exact ⟨by omega, rfl, rfl⟩

variable (m : MonomialOrder (Fin 3))

theorem trade {α β γ δ : Fin 3 →₀ ℕ} (h : α + δ = β + γ) (h' : γ ≺[m] δ) : α ≺[m] β := by
  have e := congrArg m.toSyn h
  rw [map_add, map_add] at e
  by_contra hcon
  have h1 : m.toSyn β ≤ m.toSyn α := not_lt.1 hcon
  have h2 : m.toSyn β + m.toSyn γ < m.toSyn α + m.toSyn δ := add_lt_add_of_le_of_lt h1 h'
  exact absurd e.symm h2.ne

variable {m}

/-- Moves towards `x₀` increase a monomial. -/
theorem dominance (h21 : mon 0 0 1 ≺[m] mon 0 1 0) (h10 : mon 0 1 0 ≺[m] mon 1 0 0)
    {a b c a' b' c' : ℕ} (hs : a + b + c = a' + b' + c') (h1 : a ≤ a') (h2 : c' ≤ c)
    (hne : a ≠ a' ∨ c ≠ c') : mon a b c ≺[m] mon a' b' c' := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
  refine trade m (γ := j • mon 0 0 1 + i • mon 0 1 0) (δ := j • mon 0 1 0 + i • mon 1 0 0) ?_ ?_
  · ext k
    have e0 : (mon a b (c' + j) + (j • mon 0 1 0 + i • mon 1 0 0)) k =
        (mon (a + i) b' c' + (j • mon 0 0 1 + i • mon 0 1 0)) k := by
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      fin_cases k
      · simp
      · simp
        omega
      · simp
    exact e0
  · rw [map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_nsmul]
    by_cases hi : i = 0
    · have hj : j ≠ 0 := by omega
      exact add_lt_add_of_lt_of_le (nsmul_lt_nsmul_right hj h21) (nsmul_le_nsmul_right h10.le i)
    · exact add_lt_add_of_le_of_lt (nsmul_le_nsmul_right h21.le j) (nsmul_lt_nsmul_right hi h10)

theorem dominance_le (h21 : mon 0 0 1 ≺[m] mon 0 1 0) (h10 : mon 0 1 0 ≺[m] mon 1 0 0)
    {a b c a' b' c' : ℕ} (hs : a + b + c = a' + b' + c') (h1 : a ≤ a') (h2 : c' ≤ c) :
    mon a b c ≼[m] mon a' b' c' := by
  by_cases h : a = a' ∧ c = c'
  · obtain ⟨rfl, rfl⟩ := h
    have : b = b' := by omega
    rw [this]
  · exact (dominance h21 h10 hs h1 h2 (by omega)).le

/-- In an initial segment above `α` no two monomials have the sum `2 α`. -/
theorem add_ne (α : Exponent d) {β γ : Exponent d} (hβ : β ∈ strictlyAbove m α)
    (hγ : γ ∈ strictlyAbove m α) : β.1 + γ.1 ≠ α.1 + α.1 := by
  intro h
  have e := congrArg m.toSyn h
  rw [map_add, map_add] at e
  exact absurd e (add_lt_add (show m.toSyn α.1 < m.toSyn β.1 from hβ) hγ).ne'

theorem strictlyAbove_subset (α : Exponent d) : strictlyAbove m α ⊆ above m α :=
  fun _ h => le_of_lt h

/-- The form of the strict inclusions: a form in the larger cone outside the smaller one. -/
theorem strict_of_exists (α : Exponent d)
    (h : ∃ f, f ∈ cone (above m α) ∧ f ∉ cone (strictlyAbove m α)) :
    cone (strictlyAbove m α) ⊂ cone (above m α) := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨cone_mono (strictlyAbove_subset α), fun hcon => h2 (hcon h1)⟩

end TernaryCones
