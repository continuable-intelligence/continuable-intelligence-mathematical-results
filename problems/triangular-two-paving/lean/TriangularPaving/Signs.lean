import Mathlib

set_option autoImplicit false

/-!
# Signs

A mean over all choices of signs: for `τ i > i` the mean of `∏ (1 - ε_i ε_{τ i})` is one. Hence a
determinant with the factors `ε_i - ε_{ρ r}` in its entries is not zero for some signs.
-/

namespace TriangularPaving

open Finset Matrix

variable {K : Type*} [Field K] {ι P : Type*} [Fintype ι] [LinearOrder ι]

/-- The sign as an element of the field. -/
def sgn (ε : ι → ℤˣ) (i : ι) : K := ((ε i : ℤ) : K)

omit [Fintype ι] [LinearOrder ι] in
theorem sgn_mul_self (ε : ι → ℤˣ) (i : ι) : (sgn ε i : K) * sgn ε i = 1 := by
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [sgn, h]

/-- Change of the sign number `a`. -/
def flip (a : ι) (ε : ι → ℤˣ) : ι → ℤˣ := Function.update ε a (-ε a)

omit [Fintype ι] in
theorem flip_involutive (a : ι) : Function.Involutive (flip a) := fun ε => by
  simp [flip]

omit [Fintype ι] in
theorem sgn_flip_self (a : ι) (ε : ι → ℤˣ) : (sgn (flip a ε) a : K) = -sgn ε a := by
  simp [sgn, flip]

omit [Fintype ι] in
theorem sgn_flip_of_ne {a i : ι} (h : i ≠ a) (ε : ι → ℤˣ) :
    (sgn (flip a ε) i : K) = sgn ε i := by
  simp [sgn, flip, h]

/-- The mean of `∏ (1 - ε_i ε_{τ i})` is one if `τ i > i`. -/
theorem sum_prod_sgn [NeZero (2 : K)] {p : P → ι} (hp : Function.Injective p) (τ : P → ι)
    (s : Finset P) : (∀ i ∈ s, p i < τ i) →
      ∑ ε : ι → ℤˣ, ∏ i ∈ s, (1 - (sgn ε (p i) : K) * sgn ε (τ i)) =
        (Fintype.card (ι → ℤˣ) : K) := by
  classical
  induction s using Finset.induction_on_min_value p with
  | empty => intro; simp
  | insert a s ha hmin ih =>
    intro h
    have hs : ∀ i ∈ s, p i < τ i := fun i hi => h i (mem_insert_of_mem hi)
    have hτa : τ a ≠ p a := (h a (mem_insert_self a s)).ne'
    set f : (ι → ℤˣ) → K := fun ε => ∏ i ∈ s, (1 - (sgn ε (p i) : K) * sgn ε (τ i)) with hf
    have hflip : ∀ ε, f (flip (p a) ε) = f ε := fun ε => by
      refine prod_congr rfl fun i hi => ?_
      have h1 : p i ≠ p a := fun h => ha (hp h ▸ hi)
      have h2 : τ i ≠ p a := ((hmin i hi).trans_lt (hs i hi)).ne'
      rw [sgn_flip_of_ne h1, sgn_flip_of_ne h2]
    have hzero : ∑ ε : ι → ℤˣ, (sgn ε (p a) : K) * sgn ε (τ a) * f ε = 0 := by
      have h1 := (Equiv.sum_comp (flip_involutive (p a)).toPerm
        fun ε => (sgn ε (p a) : K) * sgn ε (τ a) * f ε)
      have h2 : ∀ ε, (sgn (flip (p a) ε) (p a) : K) * sgn (flip (p a) ε) (τ a) *
          f (flip (p a) ε) = -((sgn ε (p a) : K) * sgn ε (τ a) * f ε) := fun ε => by
        rw [hflip, sgn_flip_self, sgn_flip_of_ne hτa]
        ring
      simp only [Function.Involutive.coe_toPerm, h2, sum_neg_distrib] at h1
      have h3 : (2 : K) * ∑ ε : ι → ℤˣ, (sgn ε (p a) : K) * sgn ε (τ a) * f ε = 0 := by
        linear_combination -h1
      exact (mul_eq_zero.1 h3).resolve_left (NeZero.ne 2)
    have hprod : ∀ ε : ι → ℤˣ, ∏ i ∈ insert a s, (1 - (sgn ε (p i) : K) * sgn ε (τ i)) =
        f ε - (sgn ε (p a) : K) * sgn ε (τ a) * f ε := fun ε => by
      rw [prod_insert ha]
      ring
    simp_rw [hprod]
    rw [sum_sub_distrib, hzero, sub_zero]
    exact ih hs

omit [Fintype ι] in
/-- Signs for a determinant with strictly triangular entries. -/
theorem exists_signs [Finite ι] [NeZero (2 : K)] [Fintype P] [DecidableEq P] {p : P → ι}
    (hp : Function.Injective p) (ρ : P → ι) (G : Matrix P P K) (hdet : G.det ≠ 0)
    (hG : ∀ r i, ρ r ≤ p i → G r i = 0) : ∃ ε : ι → ℤˣ,
      (Matrix.of fun r i => G r i * ((sgn ε (p i) : K) - sgn ε (ρ r))).det ≠ 0 := by
  have := Fintype.ofFinite ι
  by_contra hcon
  push Not at hcon
  have hsum : ∑ ε : ι → ℤˣ, (∏ i, (sgn ε (p i) : K)) *
      (Matrix.of fun r i => G r i * ((sgn ε (p i) : K) - sgn ε (ρ r))).det =
      (Fintype.card (ι → ℤˣ) : K) * G.det := by
    have h1 : ∀ ε : ι → ℤˣ, (∏ i, (sgn ε (p i) : K)) *
        (Matrix.of fun r i => G r i * ((sgn ε (p i) : K) - sgn ε (ρ r))).det =
        ∑ σ : Equiv.Perm P, (Equiv.Perm.sign σ : K) * (∏ i, G (σ i) i) *
          ∏ i, (1 - (sgn ε (p i) : K) * sgn ε (ρ (σ i))) := fun ε => by
      rw [det_apply', mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      rw [mul_left_comm, mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
      refine congrArg _ (prod_congr rfl fun i _ => ?_)
      rw [of_apply]
      linear_combination G (σ i) i * sgn_mul_self (K := K) ε (p i)
    simp_rw [h1]
    rw [sum_comm, det_apply', mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [← mul_sum]
    by_cases h : ∀ i, p i < ρ (σ i)
    · rw [sum_prod_sgn hp (fun i => ρ (σ i)) univ fun i _ => h i]
      ring
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have h0 : ∏ i, G (σ i) i = 0 := prod_eq_zero (mem_univ i) (hG _ _ hi)
      rw [h0]
      ring
  rw [sum_eq_zero fun ε _ => by rw [hcon ε, mul_zero]] at hsum
  have hcard : (Fintype.card (ι → ℤˣ) : K) ≠ 0 := by
    rw [Fintype.card_fun, Fintype.card_units_int]
    push_cast
    exact pow_ne_zero _ (NeZero.ne 2)
  exact mul_ne_zero hcard hdet hsum.symm

end TriangularPaving
