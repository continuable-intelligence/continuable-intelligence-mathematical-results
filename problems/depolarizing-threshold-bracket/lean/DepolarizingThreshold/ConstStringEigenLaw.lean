import DepolarizingThreshold.HermitianPointLaw
import DepolarizingThreshold.CommutatorLaw
import DepolarizingThreshold.NearQuarter

/-!
The commutator term at an eigenvector, and the constant-string point.

For Hermitian `H`, `K` the Schwarz form splits as
`Ω(H + iK) = Ω(H) + Ω(K) + 2i [Φ H, Φ K]` (`schwarzForm_hermitian_split`); with `K` replaced by
`t K`, `t` real, the value at `x` is `a + b t² + c t`, `c = x* 2i [Φ H, Φ K] x`. At an
eigenvector `x` of the Hermitian `Φ H` with a real eigenvalue the commutator has zero expectation
(`dotProduct_commutator_mulVec_eq_zero_of_eigen`), so `c = 0` for every Hermitian `K` and the value
is `a + b ≥ 0` (`schwarzForm_value_nonneg_of_eigen`).

The indicator `g` of the constant strings of `m ≥ 1` bits is an eigenvector of `Φ_m(g gᵀ)`,
`Φ_m` the Heisenberg map of `D_p^{⊗m}`, with eigenvalue `((1 + η)/2)^m + ((1 - η)/2)^m + η^m`,
`η = 1 - 4p/3` (`adjointMap_constStringGram_mulVec`): of the eight products of the site kernel
over the constant strings two vanish and six give the three powers. Hence at `x = g` the output
commutator of `g gᵀ` with any `K` has zero expectation (`commutator_constString_eq_zero`), and the
Schwarz value of `D_p^{⊗m}` at `(g, g gᵀ + i K)` is nonnegative for every Hermitian `K`, every
`m ≥ 1` and `0 ≤ p ≤ 1` (`schwarzValue_constString_nonneg`).

Tactic marks: `fin_cases` on one index of `Fin 2` in the eight site-kernel values.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

section EigenCommutator

variable {n : Type*} [Fintype n]

/-- At an eigenvector of a Hermitian `A` with a real eigenvalue the commutator with any `B` has
zero expectation. -/
theorem dotProduct_commutator_mulVec_eq_zero_of_eigen {A B : Matrix n n ℂ} (hA : Aᴴ = A)
    {x : n → ℂ} {r : ℝ} (hx : A *ᵥ x = (r : ℂ) • x) :
    star x ⬝ᵥ ((A * B - B * A) *ᵥ x) = 0 := by
  have hl : star x ᵥ* A = (r : ℂ) • star x := by
    have h := congrArg star hx
    rw [star_mulVec, hA, star_smul, Complex.star_def, Complex.conj_ofReal] at h
    exact h
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hx, mulVec_smul, dotProduct_sub,
    dotProduct_mulVec, hl, smul_dotProduct, dotProduct_smul, sub_self]

end EigenCommutator

section EigenSchwarz

variable {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]

/-- At an eigenvector of `Φ H` the Schwarz value of `H + iK` is nonnegative for every Hermitian
`K`: the commutator term vanishes and the two Kadison-Schwarz terms remain. -/
theorem schwarzForm_value_nonneg_of_eigen [DecidableEq α] {N : κ → Matrix β α ℂ}
    (hN : IsTracePreserving N) {H K : Matrix β β ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    {x : α → ℂ} {r : ℝ} (hx : adjointMap N H *ᵥ x = (r : ℂ) • x) :
    0 ≤ star x ⬝ᵥ (schwarzForm N (H + Complex.I • K) *ᵥ x) := by
  have hH' : (adjointMap N H)ᴴ = adjointMap N H := by
    rw [← adjointMap_conjTranspose, hH.eq]
  rw [schwarzForm_hermitian_split N hH hK, add_mulVec, add_mulVec, dotProduct_add,
    dotProduct_add, smul_mulVec, dotProduct_smul,
    dotProduct_commutator_mulVec_eq_zero_of_eigen hH' hx, smul_zero, add_zero]
  exact add_nonneg
    ((schwarzForm_normal_posSemidef hN (by rw [hH.eq])).dotProduct_mulVec_nonneg x)
    ((schwarzForm_normal_posSemidef hN (by rw [hK.eq])).dotProduct_mulVec_nonneg x)

end EigenSchwarz

section ConstantStringEigen

variable {m : ℕ}

/-- The eigenvalue of the constant-string point, `((1 + e)/2)^m + ((1 - e)/2)^m + e^m`. -/
noncomputable def constStringEigen (e : ℝ) (m : ℕ) : ℝ :=
  ((1 + e) / 2) ^ m + ((1 - e) / 2) ^ m + e ^ m

theorem constStringVec_apply_const (t : Fin 2) : constStringVec m (fun _ => t) = 1 := by
  simp [constStringVec]

theorem constString_zero_ne_one (hm : m ≠ 0) : (fun _ : Fin m => (0 : Fin 2)) ≠ fun _ => 1 := by
  intro h
  have h' := congrFun h ⟨0, Nat.pos_of_ne_zero hm⟩
  simp at h'

theorem constStringVec_eq_zero (hm : m ≠ 0) {y : Fin m → Fin 2} (h0 : y ≠ fun _ => 0)
    (h1 : y ≠ fun _ => 1) : constStringVec m y = 0 := by
  simp only [constStringVec]
  rw [if_neg]
  intro hc
  have i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hy : y = fun _ => y i0 := funext fun i => hc i i0
  have key : ∀ v : Fin 2, v = 0 ∨ v = 1 := fun v => by fin_cases v <;> simp
  rcases key (y i0) with h | h
  · exact h0 (by rw [hy, h])
  · exact h1 (by rw [hy, h])

/-- A sum against `g` is the sum of the two constant strings. -/
theorem sum_mul_constStringVec (hm : m ≠ 0) (f : (Fin m → Fin 2) → ℂ) :
    ∑ y, f y * constStringVec m y = f (fun _ => 0) + f (fun _ => 1) := by
  rw [Fintype.sum_eq_add (f := fun y => f y * constStringVec m y) (fun _ => 0) (fun _ => 1)
    (constString_zero_ne_one hm)
    (fun y hy => by simp only [constStringVec_eq_zero hm hy.1 hy.2, mul_zero])]
  simp only [constStringVec_apply_const, mul_one]

/-- A double sum against `g gᵀ` is the sum over the four pairs of constant strings. -/
theorem sum_sum_constStringGram_mul (hm : m ≠ 0)
    (P : (Fin m → Fin 2) → (Fin m → Fin 2) → ℂ) :
    ∑ y, ∑ y', constStringGram m y y' * P y y' =
      P (fun _ => 0) (fun _ => 0) + P (fun _ => 0) (fun _ => 1) +
        (P (fun _ => 1) (fun _ => 0) + P (fun _ => 1) (fun _ => 1)) := by
  have h : ∀ y, ∑ y', constStringGram m y y' * P y y' =
      (∑ y', P y y' * constStringVec m y') * constStringVec m y := by
    intro y
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp only [constStringGram, vecMulVec_apply]
    ring
  rw [Finset.sum_congr rfl fun y _ => h y, sum_mul_constStringVec hm, sum_mul_constStringVec hm,
    sum_mul_constStringVec hm]

theorem prod_ite_const_eq (a : Fin m → Fin 2) (t : Fin 2) (c : ℂ) :
    ∏ i, (if a i = t then c else 0) = if a = (fun _ => t) then c ^ m else 0 := by
  by_cases h : a = fun _ => t
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ t := by
      by_contra hc
      exact h (funext fun i => not_not.mp fun hi => hc ⟨i, hi⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem scaleKernel_zero_zero_zero (k : ℝ) (t : Fin 2) :
    scaleKernel k 0 0 t 0 = if t = 0 then (((1 + k) / 2 : ℝ) : ℂ) else 0 := by
  fin_cases t <;> simp [scaleKernel]
  ring

theorem scaleKernel_zero_zero_one (k : ℝ) (t : Fin 2) :
    scaleKernel k 0 0 t 1 = if t = 1 then (((1 - k) / 2 : ℝ) : ℂ) else 0 := by
  fin_cases t <;> simp [scaleKernel]

theorem scaleKernel_zero_one_zero (k : ℝ) (t : Fin 2) : scaleKernel k 0 1 t 0 = 0 := by
  fin_cases t <;> simp [scaleKernel]

theorem scaleKernel_zero_one_one (k : ℝ) (t : Fin 2) :
    scaleKernel k 0 1 t 1 = if t = 0 then (k : ℂ) else 0 := by
  fin_cases t <;> simp [scaleKernel]

theorem scaleKernel_one_zero_zero (k : ℝ) (t : Fin 2) :
    scaleKernel k 1 0 t 0 = if t = 1 then (k : ℂ) else 0 := by
  fin_cases t <;> simp [scaleKernel]

theorem scaleKernel_one_zero_one (k : ℝ) (t : Fin 2) : scaleKernel k 1 0 t 1 = 0 := by
  fin_cases t <;> simp [scaleKernel]

theorem scaleKernel_one_one_zero (k : ℝ) (t : Fin 2) :
    scaleKernel k 1 1 t 0 = if t = 0 then (((1 - k) / 2 : ℝ) : ℂ) else 0 := by
  fin_cases t <;> simp [scaleKernel]

theorem scaleKernel_one_one_one (k : ℝ) (t : Fin 2) :
    scaleKernel k 1 1 t 1 = if t = 1 then (((1 + k) / 2 : ℝ) : ℂ) else 0 := by
  fin_cases t <;> simp [scaleKernel]
  ring

/-- `g` is an eigenvector of `Φ_m(g gᵀ)` with eigenvalue `((1 + η)/2)^m + ((1 - η)/2)^m + η^m`. -/
theorem adjointMap_constStringGram_mulVec {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hm : m ≠ 0) :
    adjointMap (krausPow (depolarizing p) m) (constStringGram m) *ᵥ constStringVec m =
      ((constStringEigen (1 - 4 * p / 3) m : ℝ) : ℂ) • constStringVec m := by
  ext a
  have e : (adjointMap (krausPow (depolarizing p) m) (constStringGram m) *ᵥ
      constStringVec m) a = ∑ b, adjointMap (krausPow (depolarizing p) m) (constStringGram m) a b *
        constStringVec m b := rfl
  rw [e, sum_mul_constStringVec hm, adjointMap_krausPow_apply, adjointMap_krausPow_apply,
    sum_sum_constStringGram_mul hm, sum_sum_constStringGram_mul hm]
  simp only [heisKernel_depolarizing h0 h1, scaleKernel_zero_zero_zero, scaleKernel_zero_zero_one,
    scaleKernel_zero_one_zero, scaleKernel_zero_one_one, scaleKernel_one_zero_zero,
    scaleKernel_one_zero_one, scaleKernel_one_one_zero, scaleKernel_one_one_one,
    prod_ite_const_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_pow hm,
    Pi.smul_apply, smul_eq_mul]
  by_cases ha0 : a = fun _ => 0
  · subst ha0
    simp only [ite_true, if_neg (constString_zero_ne_one hm),
      constStringVec_apply_const, mul_one]
    rw [constStringEigen]
    push_cast
    ring
  · by_cases ha1 : a = fun _ => 1
    · subst ha1
      simp only [ite_true, if_neg (constString_zero_ne_one hm).symm,
        constStringVec_apply_const, mul_one]
      rw [constStringEigen]
      push_cast
      ring
    · simp only [if_neg ha0, if_neg ha1, constStringVec_eq_zero hm ha0 ha1, mul_zero, add_zero]

/-- At `g` the output commutator of `g gᵀ` with any `K` has zero expectation: on the
constant-string point the term `c` of the line `H + i t K` vanishes for every `K`. -/
theorem commutator_constString_eq_zero {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hm : m ≠ 0)
    (K : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    star (constStringVec m) ⬝ᵥ
      ((adjointMap (krausPow (depolarizing p) m) (constStringGram m) *
          adjointMap (krausPow (depolarizing p) m) K -
        adjointMap (krausPow (depolarizing p) m) K *
          adjointMap (krausPow (depolarizing p) m) (constStringGram m)) *ᵥ
        constStringVec m) = 0 :=
  dotProduct_commutator_mulVec_eq_zero_of_eigen
    (by rw [← adjointMap_conjTranspose, conjTranspose_constStringGram])
    (adjointMap_constStringGram_mulVec h0 h1 hm)

/-- For every Hermitian `K`, every `m ≥ 1` and `0 ≤ p ≤ 1` the Schwarz value of `D_p^{⊗m}`
at `(g, g gᵀ + i K)` is nonnegative. -/
theorem schwarzValue_constString_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hm : m ≠ 0)
    {K : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hK : K.IsHermitian) :
    0 ≤ schwarzValue (krausPow (depolarizing p) m) (constStringVec m)
      (constStringGram m + Complex.I • K) :=
  schwarzForm_value_nonneg_of_eigen
    (isTracePreserving_krausPow (depolarizing_isTracePreserving h0 h1) m)
    (conjTranspose_constStringGram m) hK (adjointMap_constStringGram_mulVec h0 h1 hm)

end ConstantStringEigen

end DepolarizingThreshold
