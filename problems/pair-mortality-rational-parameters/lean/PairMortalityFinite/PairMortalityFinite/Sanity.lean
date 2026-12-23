import PairMortalityFinite.Statement
import PairMortalityOrbit.Orbit

/-!
# Sanity of `Statement`

* `main_witness`: the satisfiability formula of `Statement`, one instance per conjunct
  (`p = 3`, `ρ = 1/3`; `ρ = 5`; `H = [[1, 1], [1, 2]]`).
* `archBound_one_two`: `archBound [[1, 1], [1, 2]] = 5` (the constant evaluated at one instance).
* `mortal_two`: the predicate negated in conjuncts 1 and 2 holds at `ρ = 2`,
  `H = [[1, 1], [1, 2]]` (the word `m = 1` of the orbit form), so the negations are not vacuous and
  the finite set of conjunct 3 is not empty at that `H` (a fixed instance, not evidence).
* `mortal_of_corner_zero`, `infinite_of_corner_zero`: with `h₁₁ = 0` every base gives mortality,
  so the hypothesis "four nonzero entries" cannot be dropped from conjunct 3.
* `padic_beyond_trap`: at `p = 2`, `ρ = 1/4`, `H = [[1, 2], [1, 1]]` the hypotheses of conjunct 1
  hold while the valuation order of the earlier trap (`PairMortalityOrbit.Trap`) fails
  (`v₂(h₁₂) = 1 > 0 = v₂(h₁₁)`): conjunct 1 is not the earlier trap.
-/

set_option autoImplicit false

namespace PairMortalityFinite

open Matrix PairMortalityThree PairMortalityOrbit

theorem nonzero_one_two : ∀ i j, (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ) i j ≠ 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

theorem archBound_one_two : archBound !![1, 1; 1, 2] = 5 := by
  norm_num [archBound, ratioBound]

/-- The hypotheses of conjunct 1 at `p = 3`, `ρ = 1/3`, `H = [[1, 1], [1, 2]]`. -/
theorem padic_three :
    padicValRat 3 ((1 : ℚ) / 3) < 0 ∧
      padicValRat 3 ((1 : ℚ) / 3) + 2 * padicValRat 3 ((!![1, 1; 1, 2] :
        Matrix (Fin 2) (Fin 2) ℚ) 1 1) < padicValRat 3 ((!![1, 1; 1, 2] :
        Matrix (Fin 2) (Fin 2) ℚ) 0 1 * (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ) 1 0) ∧
      padicValRat 3 ((1 : ℚ) / 3) + padicValRat 3 ((!![1, 1; 1, 2] :
        Matrix (Fin 2) (Fin 2) ℚ) 0 1 * (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ) 1 0) <
        2 * padicValRat 3 ((!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ) 0 0) := by
  have := Fact.mk Nat.prime_three
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by norm_num)]
  have h33 : padicValRat 3 (3 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 3) (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> simp [h2, h33]

/-- The satisfiability formula of `Statement`. -/
theorem main_witness :
    (∃ (p : ℕ) (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ), ∃ _ : p.Prime, ∃ _ : (∀ i j, H i j ≠ 0),
      ∃ _ : padicValRat p ρ < 0,
      ∃ _ : padicValRat p ρ + 2 * padicValRat p (H 1 1) < padicValRat p (H 0 1 * H 1 0),
      ∃ _ : padicValRat p ρ + padicValRat p (H 0 1 * H 1 0) < 2 * padicValRat p (H 0 0), True) ∧
    (∃ (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ), ∃ _ : (∀ i j, H i j ≠ 0),
      ∃ _ : archBound H ≤ |ρ|, True) ∧
    (∃ H : Matrix (Fin 2) (Fin 2) ℚ, ∃ _ : (∀ i j, H i j ≠ 0), True) :=
  ⟨⟨3, 1 / 3, _, Nat.prime_three, nonzero_one_two, padic_three.1, padic_three.2.1,
      padic_three.2.2, trivial⟩,
    ⟨5, _, nonzero_one_two, by rw [archBound_one_two]; norm_num, trivial⟩,
    ⟨_, nonzero_one_two, trivial⟩⟩

/-- Mortality at `ρ = 2`, `H = [[1, 1], [1, 2]]`: `h₁₁² + (1 - 2) h₁₂ h₂₁ = 0`. Fixed instance. -/
theorem mortal_two :
    Mortal ({pairA 2, pairB !![1, 1; 1, 2]} : Set (Matrix (Fin 3) (Fin 3) ℚ)) := by
  refine mortal_of_orbit 2 _ ⟨[1], by simp, ?_⟩
  simp [diagStep, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

theorem mortal_of_corner_zero (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (h : H 0 0 = 0) :
    Mortal ({pairA ρ, pairB H} : Set (Matrix (Fin 3) (Fin 3) ℚ)) :=
  mortal_of_orbit ρ H ⟨[], by simp, by simpa using h⟩

/-- With `h₁₁ = 0` the set of mortal bases is all of `ℚ`. -/
theorem infinite_of_corner_zero :
    ({ρ : ℚ | Mortal ({pairA ρ, pairB !![0, 1; 1, 1]} :
      Set (Matrix (Fin 3) (Fin 3) ℚ))}).Infinite := by
  have h : {ρ : ℚ | Mortal ({pairA ρ, pairB !![0, 1; 1, 1]} : Set (Matrix (Fin 3) (Fin 3) ℚ))} =
      Set.univ := Set.eq_univ_of_forall fun ρ => mortal_of_corner_zero ρ _ (by simp)
  rw [h]
  exact Set.infinite_univ

/-- Conjunct 1 reaches beyond the earlier trap: its hypotheses hold at `p = 2`, `ρ = 1/4`,
`H = [[1, 2], [1, 1]]`, where `Trap` fails. -/
theorem padic_beyond_trap :
    padicValRat 2 ((1 : ℚ) / 4) < 0 ∧
      padicValRat 2 ((1 : ℚ) / 4) + 2 * padicValRat 2 ((!![1, 2; 1, 1] :
        Matrix (Fin 2) (Fin 2) ℚ) 1 1) < padicValRat 2 ((!![1, 2; 1, 1] :
        Matrix (Fin 2) (Fin 2) ℚ) 0 1 * (!![1, 2; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ) 1 0) ∧
      padicValRat 2 ((1 : ℚ) / 4) + padicValRat 2 ((!![1, 2; 1, 1] :
        Matrix (Fin 2) (Fin 2) ℚ) 0 1 * (!![1, 2; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ) 1 0) <
        2 * padicValRat 2 ((!![1, 2; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ) 0 0) ∧
      ¬ Trap 2 (1 / 4) !![1, 2; 1, 1] := by
  have := Fact.mk Nat.prime_two
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) (by norm_num)
  have h4 : padicValRat 2 (4 : ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 * 2 by norm_num, padicValRat.mul (by norm_num) (by norm_num), h2]
    norm_num
  refine ⟨by simp [h4], by simp [h4, h2], by simp [h4, h2], ?_⟩
  rintro ⟨-, -, -, -, -, h, -⟩
  simp [h2] at h

end PairMortalityFinite
