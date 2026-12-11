import Mathlib

set_option autoImplicit false

/-!
# Lower bounds for commuting dilation constants

Definitions: M. Gerhold, M. Scherer, O. Shalit, *Empirical bounds for commuting dilations of free
unitaries and the universal commuting dilation constant*, arXiv:2510.12540v2, abstract and
Section 1; M. Gerhold, S. K. Pandey, O. Shalit, B. Solel, *Dilations of unitary tuples*,
arXiv:2006.01869v3, Problem 1.2.

The constant of a tuple `T` is the smallest `c` such that the operators of `T` are a simultaneous
compression of commuting normal operators of norm at most `c`; the universal constant `C_d` is the
smallest `c` that serves all `d`-tuples of contractions.
-/

namespace CommutingDilation

open Matrix
open scoped InnerProduct

/-- The operators `T 1, …, T d` on the Hilbert space `H` are a simultaneous compression of commuting
normal operators of norm at most `c`; the Hilbert space `K` and the embedding of `H` in `K` are
arbitrary. -/
def IsDilationBound {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : Fin d → H →L[ℂ] H) (c : ℝ) : Prop :=
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (J : H →ₗᵢ[ℂ] K) (N : Fin d → K →L[ℂ] K),
    (∀ i j, Commute (N i) (N j)) ∧ (∀ i, IsStarNormal (N i)) ∧ (∀ i, ‖N i‖ ≤ c) ∧
      ∀ i, T i = (J.toContinuousLinearMap)† ∘L N i ∘L J.toContinuousLinearMap

/-- The commuting dilation constant of the tuple `T`. -/
noncomputable def dilationConstant {d : ℕ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : Fin d → H →L[ℂ] H) : ℝ :=
  sInf {c | IsDilationBound T c}

/-- The number `c` serves all `d`-tuples of contractions on all Hilbert spaces. -/
def IsUniversalBound (d : ℕ) (c : ℝ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : Fin d → H →L[ℂ] H), (∀ i, ‖T i‖ ≤ 1) → IsDilationBound T c

/-- The universal commuting dilation constant `C_d`. -/
noncomputable def universalConstant (d : ℕ) : ℝ :=
  sInf {c | IsUniversalBound d c}

/-- The real part `(M + M*) / 2` of a matrix. -/
noncomputable def rePart {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (M + Mᴴ)

/-- The number `sup λ_max (Re (∑ z i • A i))`, the supremum over the torus `|z i| = 1`. -/
noncomputable def symbolMax {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ⨆ z : Fin d → Circle, sSup (spectrum ℝ (rePart (∑ i, (z i : ℂ) • A i)))

/-- A positive vector `w` on `ℤ / r` is a supersolution for the Harper matrix at the angle `p / r`:
`w (j - 1) + w (j + 1) + 2 cos (2 π p j / r) w j ≤ t w j`. -/
def HarperSupersolution (r : ℕ) (p : ZMod r) (w : ZMod r → ℝ) (t : ℝ) : Prop :=
  (∀ j, 0 < w j) ∧
    ∀ j, w (j - 1) + w (j + 1) + 2 * Real.cos (2 * Real.pi * ((p * j).val / r)) * w j ≤ t * w j

/-- The statement.

1. For all tuples of matrices `U` and all test tuples `A` with `symbolMax A > 0`, the commuting
   dilation constant of `U` is at least `Re (∑ tr (A i U i)) / (n symbolMax A)`.
2. A positive supersolution of a Harper matrix with bound `t` gives `C_{2k} ≥ √k (4 / t)`, in
   particular `C_2 ≥ 4 / t`, and `C_{2k+1} ≥ √(k (4 / t)² + 1)`.
3. `C_2 ≥ 4 / 2.59462 > 1.5416`, `C_{2k} ≥ √k (4 / 2.59462)` and
   `C_{2k+1} ≥ √(k (4 / 2.59462)² + 1)`; for even `d > 0`, `C_d > 1.09 √d`. -/
def Statement : Prop :=
  (∀ (d n : ℕ) (U A : Fin d → Matrix (Fin n) (Fin n) ℂ), 0 < symbolMax A →
    (∑ i, (A i * U i).trace).re / n / symbolMax A ≤
      dilationConstant fun i => toEuclideanCLM (𝕜 := ℂ) (U i)) ∧
  (∀ (r : ℕ) [NeZero r] (p : ZMod r) (w : ZMod r → ℝ) (t : ℝ), IsUnit p →
    HarperSupersolution r p w t →
      (∀ k : ℕ, √k * (4 / t) ≤ universalConstant (2 * k)) ∧
      ∀ k : ℕ, √(k * (4 / t) ^ 2 + 1) ≤ universalConstant (2 * k + 1)) ∧
  (4 / 2.59462 ≤ universalConstant 2 ∧ 1.5416 < universalConstant 2) ∧
  (∀ k : ℕ, √k * (4 / 2.59462) ≤ universalConstant (2 * k)) ∧
  (∀ k : ℕ, √(k * (4 / 2.59462) ^ 2 + 1) ≤ universalConstant (2 * k + 1)) ∧
  ∀ d : ℕ, 0 < d → Even d → 1.09 * √d < universalConstant d

/-- The bounds from the Harper matrix at the angle `181 / 437` and `t = 2.591046794`:
`C_2 ≥ 4 / 2.591046794 > 1.5437775995`, the bounds for all `d`, and `C_d > 1.0916156 √d` for even
`d > 0`. -/
def Statement437 : Prop :=
  (4 / 2.591046794 ≤ universalConstant 2 ∧ 1.5437775995 < universalConstant 2) ∧
  (∀ k : ℕ, √k * (4 / 2.591046794) ≤ universalConstant (2 * k)) ∧
  (∀ k : ℕ, √(k * (4 / 2.591046794) ^ 2 + 1) ≤ universalConstant (2 * k + 1)) ∧
  ∀ d : ℕ, 0 < d → Even d → 1.0916156 * √d < universalConstant d

end CommutingDilation
