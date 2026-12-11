import Mathlib

/-! # Tightness of the isoholonomic inequality for isospectral cyclic mixed states

A density operator on `ℂ^N` with distinct positive eigenvalues `p_1, …, p_l` of multiplicities
`m_1, …, m_l` is `ρ = ∑ p_j F_j F_jᴴ` with a family of mutually orthogonal orthonormal frames
`F_j : ℂ^{m_j} → ℂ^N`. A curve is given with its horizontal lift: `F_jᴴ F_j' = 0` for every `j`
(the products `F_jᴴ F_k'`, `j ≠ k`, are free). -/

namespace IsoholonomicMixed

open Matrix Set
open scoped ComplexOrder

/-- Mutually orthogonal orthonormal frames, one for each eigenvalue. -/
def IsFrames {N l : ℕ} {m : Fin l → ℕ} (E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ) : Prop :=
  (∀ j, (E j)ᴴ * E j = 1) ∧ ∀ j k, j ≠ k → (E j)ᴴ * E k = 0

/-- The operator `∑ p_j E_j E_jᴴ` with eigenvalues `p_j` on the ranges of the frames. -/
noncomputable def state {N l : ℕ} {m : Fin l → ℕ} (p : Fin l → ℝ)
    (E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j, (p j : ℂ) • (E j * (E j)ᴴ)

/-- A continuously differentiable closed curve `t ↦ state p (F t)` on `[0, T]` with the horizontal
lift `F` and its velocity `F'`. -/
def IsHorizontalLoop {N l : ℕ} {m : Fin l → ℕ} (p : Fin l → ℝ) (T : ℝ)
    (F F' : ℝ → ∀ j, Matrix (Fin N) (Fin (m j)) ℂ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) T, ∀ j r a,
    HasDerivWithinAt (fun u => F u j r a) (F' t j r a) (Icc 0 T) t) ∧
  (∀ j r a, ContinuousOn (fun t => F' t j r a) (Icc 0 T)) ∧
  (∀ t ∈ Icc (0 : ℝ) T, IsFrames (F t)) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ j, (F t j)ᴴ * F' t j = 0) ∧
  state p (F T) = state p (F 0)

/-- The length of the curve in the quotient metric: the speed of the horizontal amplitude
`∑ √p_j F_j`, whose square is `∑ p_j ‖F_j'‖²` (Hilbert-Schmidt norm). -/
noncomputable def length {N l : ℕ} {m : Fin l → ℕ} (p : Fin l → ℝ) (T : ℝ)
    (F' : ℝ → ∀ j, Matrix (Fin N) (Fin (m j)) ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..T, √(∑ j, p j * ∑ r, ∑ a, ‖F' t j r a‖ ^ 2)

/-- `∑ θ_a (2π - θ_a)` over the eigenphases of a unitary matrix, with multiplicity; the summand
takes the same value at the principal argument and at the phase in `[0, 2π)`. -/
noncomputable def isoBoundSq {k : ℕ} (Γ : Matrix (Fin k) (Fin k) ℂ) : ℝ :=
  (Γ.charpoly.roots.map fun z => |Complex.arg z| * (2 * Real.pi - |Complex.arg z|)).sum

/-- The square of the isoholonomic bound of a block holonomy. -/
noncomputable def boundSq {l : ℕ} {m : Fin l → ℕ} (p : Fin l → ℝ)
    (Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ) : ℝ :=
  ∑ j, p j * isoBoundSq (Γ j)

/-- Some closed curve on `[0, T]`, starting at `state p E`, has the holonomy `Γ` at `E` and the
length equal to the isoholonomic bound of `Γ`. -/
def Attained {N l : ℕ} {m : Fin l → ℕ} (p : Fin l → ℝ) (T : ℝ)
    (E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ) (Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ) : Prop :=
  ∃ F F' : ℝ → ∀ j, Matrix (Fin N) (Fin (m j)) ℂ,
    IsHorizontalLoop p T F F' ∧ F 0 = E ∧ (∀ j, F T j = E j * Γ j) ∧
      length p T F' ^ 2 = boundSq p Γ

/-- An orthogonal projection of `ℂ^N` whose compressions to the frames are logarithms of `Γ`. -/
def ProjectionCriterion {N l : ℕ} {m : Fin l → ℕ} (E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ)
    (Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ) : Prop :=
  ∃ R : Matrix (Fin N) (Fin N) ℂ, Rᴴ = R ∧ R * R = R ∧
    ∀ j, NormedSpace.exp ((-(2 * Real.pi * Complex.I) : ℂ) • ((E j)ᴴ * R * E j)) = Γ j

/-- A Hermitian matrix `0 ≤ S ≤ 1` of order `n = ∑ m_j` with at most `N - n` eigenvalues in the
open interval `(0, 1)`, whose diagonal blocks are logarithms of `Γ`. -/
def SpectralCriterion {l : ℕ} {m : Fin l → ℕ} (N : ℕ)
    (Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ) : Prop :=
  ∃ S : Matrix (Σ j, Fin (m j)) (Σ j, Fin (m j)) ℂ, S.PosSemidef ∧ (1 - S).PosSemidef ∧
    ∑ j, m j + (S - S * S).rank ≤ N ∧
    ∀ j, NormedSpace.exp ((-(2 * Real.pi * Complex.I) : ℂ) •
      S.submatrix (Sigma.mk j) (Sigma.mk j)) = Γ j

/-- For distinct positive eigenvalues `p_j`, every initial frame family `E` and every `T > 0`:

1. the isoholonomic inequality;
2. the bound of a given block-unitary `Γ` is attained iff the projection criterion holds, iff the
   spectral criterion holds;
3. the bound is attained for every block-unitary `Γ` iff `N ≥ n + max m_j`;
4. for `N = n` and `m_j = 1`, the bound is attained exactly for `∏ Γ_j = 1`. -/
def Statement : Prop :=
  (∀ (N l : ℕ) (m : Fin l → ℕ) (p : Fin l → ℝ), (∀ j, 0 < p j) → Function.Injective p →
    ∀ E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ, IsFrames E → ∀ T : ℝ, 0 < T →
      (∀ F F' : ℝ → ∀ j, Matrix (Fin N) (Fin (m j)) ℂ, IsHorizontalLoop p T F F' → F 0 = E →
        (∀ j, (E j)ᴴ * F T j ∈ unitary (Matrix (Fin (m j)) (Fin (m j)) ℂ)) ∧
        (∀ j, F T j = E j * ((E j)ᴴ * F T j)) ∧
        boundSq p (fun j => (E j)ᴴ * F T j) ≤ length p T F' ^ 2) ∧
      (∀ Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ,
        (∀ j, Γ j ∈ unitary (Matrix (Fin (m j)) (Fin (m j)) ℂ)) →
        (Attained p T E Γ ↔ ProjectionCriterion E Γ) ∧
        (Attained p T E Γ ↔ SpectralCriterion N Γ)) ∧
      ((∀ Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ,
        (∀ j, Γ j ∈ unitary (Matrix (Fin (m j)) (Fin (m j)) ℂ)) → Attained p T E Γ) ↔
        ∑ j, m j + Finset.univ.sup m ≤ N)) ∧
  ∀ (l : ℕ) (p : Fin l → ℝ), (∀ j, 0 < p j) → Function.Injective p →
    ∀ E : Fin l → Matrix (Fin l) (Fin 1) ℂ, IsFrames (m := fun _ => 1) E → ∀ T : ℝ, 0 < T →
      ∀ Γ : Fin l → Matrix (Fin 1) (Fin 1) ℂ,
        (∀ j, Γ j ∈ unitary (Matrix (Fin 1) (Fin 1) ℂ)) →
        (Attained (m := fun _ => 1) p T E Γ ↔ ∏ j, Γ j 0 0 = 1)

end IsoholonomicMixed
