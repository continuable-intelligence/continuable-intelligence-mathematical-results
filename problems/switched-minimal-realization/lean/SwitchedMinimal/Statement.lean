import Mathlib

/-!
# Minimal realizations of a switched linear system with a known switching signal

The modes are numbered `0, ..., m`, mode `k` is active on `[s k, s (k+1))`; the data of a system
with index larger than `m` play no role. `J k` is the jump map from mode `k` to mode `k + 1`.
-/

set_option autoImplicit false

namespace SwitchedMinimal

open MeasureTheory

noncomputable section

/-- Coefficients of a switched linear system with the state spaces `X k`, the input space `V` and
the output space `Y`: `x' = A k x + B k u`, `y = C k x` in mode `k`, and
`x(s (k+1)⁺) = J k x(s (k+1)⁻)`. -/
structure Switched (X : ℕ → Type*) (V Y : Type*)
    [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- the state matrix of a mode -/
  A : ∀ k, X k →L[ℝ] X k
  /-- the input matrix of a mode -/
  B : ∀ k, V →L[ℝ] X k
  /-- the output matrix of a mode -/
  C : ∀ k, X k →L[ℝ] Y
  /-- the jump map from mode `k` to mode `k + 1` -/
  J : ∀ k, X k →L[ℝ] X (k + 1)

/-- A switched linear system with `p` inputs, `q` outputs and `n k` states in mode `k`. -/
abbrev System (n : ℕ → ℕ) (p q : ℕ) :=
  Switched (fun k => Fin (n k) → ℝ) (Fin p → ℝ) (Fin q → ℝ)

section Invariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `⟨a | V⟩ = V + a V + a² V + ...`, the smallest `a`-invariant subspace that contains `V`. -/
def reach (a : E →L[ℝ] E) (V : Submodule ℝ E) : Submodule ℝ E :=
  ⨆ j : ℕ, V.map (a ^ j).toLinearMap

/-- `⟨V | a⟩ = V ∩ a⁻¹ V ∩ a⁻² V ∩ ...`, the largest `a`-invariant subspace contained in `V`. -/
def unobs (a : E →L[ℝ] E) (V : Submodule ℝ E) : Submodule ℝ E :=
  ⨅ j : ℕ, V.comap (a ^ j).toLinearMap

end Invariant

/-- The dwell times `τ k = s (k+1) - s k`. -/
def dwell (s : ℕ → ℝ) (k : ℕ) : ℝ := s (k + 1) - s k

namespace Switched

variable {X : ℕ → Type*} {V Y : Type*}
  [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (S : Switched X V Y)

/-- The state of mode `k` at time `t`, if it is `x` at time `a` and the input is `u`. -/
def flow (k : ℕ) (a t : ℝ) (x : X k) (u : ℝ → V) : X k :=
  NormedSpace.exp ((t - a) • S.A k) x +
    ∫ r in a..t, NormedSpace.exp ((t - r) • S.A k) (S.B k (u r))

/-- The state `x(s k ⁺)` at the beginning of mode `k` for the zero initial value, the input `u`. -/
def entry (s : ℕ → ℝ) (u : ℝ → V) : ∀ k, X k
  | 0 => 0
  | k + 1 => S.J k (S.flow k (s k) (s (k + 1)) (entry s u k) u)

/-- The output in mode `k` at time `t` for the zero initial value and the input `u`. -/
def output (s : ℕ → ℝ) (u : ℝ → V) (k : ℕ) (t : ℝ) : Y :=
  S.C k (S.flow k (s k) t (S.entry s u k) u)

/-- `R_k`, the reachable space of mode `k`. -/
def localReach (k : ℕ) : Submodule ℝ (X k) := reach (S.A k) (LinearMap.range (S.B k).toLinearMap)

/-- `U_k`, the unobservable space of mode `k`. -/
def localUnobs (k : ℕ) : Submodule ℝ (X k) := unobs (S.A k) (LinearMap.ker (S.C k).toLinearMap)

/-- `M_k`, the states reachable at the end of mode `k`. -/
def reachable (τ : ℕ → ℝ) : ∀ k, Submodule ℝ (X k)
  | 0 => S.localReach 0
  | k + 1 => S.localReach (k + 1) ⊔
      ((reachable τ k).map (S.J k).toLinearMap).map
        (NormedSpace.exp (τ (k + 1) • S.A (k + 1))).toLinearMap

/-- `N_k`, the states at the beginning of mode `k` that are unobservable, if `i` modes follow. -/
def unobservable (τ : ℕ → ℝ) : ∀ _ k : ℕ, Submodule ℝ (X k)
  | 0, k => S.localUnobs k
  | i + 1, k => S.localUnobs k ⊓
      ((unobservable τ i (k + 1)).comap (S.J k).toLinearMap).comap
        (NormedSpace.exp (τ k • S.A k)).toLinearMap

/-- `Z_k = J M_{k-1}`, the states reachable at the beginning of mode `k`; `Z_0 = 0`. -/
def entrySpace (τ : ℕ → ℝ) : ∀ k, Submodule ℝ (X k)
  | 0 => ⊥
  | k + 1 => (S.reachable τ k).map (S.J k).toLinearMap

/-- `N'_k = J⁻¹ N_{k+1}`, the states at the end of mode `k` without influence on the later outputs;
the whole space for the last mode `m`. -/
def exitSpace (τ : ℕ → ℝ) (m k : ℕ) : Submodule ℝ (X k) :=
  if k < m then (S.unobservable τ (m - (k + 1)) (k + 1)).comap (S.J k).toLinearMap else ⊤

/-- `P_k = R_k + ⟨A_k | Z_k⟩`. -/
def extReach (τ : ℕ → ℝ) (k : ℕ) : Submodule ℝ (X k) :=
  S.localReach k ⊔ reach (S.A k) (S.entrySpace τ k)

/-- `W_k = ⟨N'_k | A_k⟩`. -/
def silent (τ : ℕ → ℝ) (m k : ℕ) : Submodule ℝ (X k) := unobs (S.A k) (S.exitSpace τ m k)

/-- The correction `δ_k`: with `e = exp (τ_k A_k)`,
`δ_k = dim (e ((Z_k + R_k) ∩ U_k) + (R_k ∩ U_k) + N'_k) - dim ((R_k ∩ U_k) + N'_k)`. -/
def correction (τ : ℕ → ℝ) (m k : ℕ) : ℕ :=
  Module.finrank ℝ ↥(((S.entrySpace τ k ⊔ S.localReach k) ⊓ S.localUnobs k).map
        (NormedSpace.exp (τ k • S.A k)).toLinearMap
      ⊔ (S.localReach k ⊓ S.localUnobs k ⊔ S.exitSpace τ m k))
    - Module.finrank ℝ ↥(S.localReach k ⊓ S.localUnobs k ⊔ S.exitSpace τ m k)

/-- The minimal dimension of mode `k` for the dwell times `τ`:
`(dim (P + U) - dim (R + U)) + (dim R - dim (R ∩ U ∩ W)) + δ`. -/
def minDim (τ : ℕ → ℝ) (m k : ℕ) : ℕ :=
  (Module.finrank ℝ ↥(S.extReach τ k ⊔ S.localUnobs k)
      - Module.finrank ℝ ↥(S.localReach k ⊔ S.localUnobs k))
    + (Module.finrank ℝ ↥(S.localReach k)
      - Module.finrank ℝ ↥(S.localReach k ⊓ S.localUnobs k ⊓ S.silent τ m k))
    + S.correction τ m k

/-- The extended reachable spaces of Hossain and Trenn. -/
def extendedReach : ∀ k, Submodule ℝ (X k)
  | 0 => S.localReach 0
  | k + 1 => S.localReach (k + 1) ⊔
      reach (S.A (k + 1)) ((extendedReach k).map (S.J k).toLinearMap)

/-- The restricted unobservable spaces of Hossain and Trenn, if `i` modes follow. -/
def restrictedUnobs : ∀ _ k : ℕ, Submodule ℝ (X k)
  | 0, k => S.localUnobs k
  | i + 1, k => S.localUnobs k ⊓
      unobs (S.A k) ((restrictedUnobs i (k + 1)).comap (S.J k).toLinearMap)

/-- The dimension of mode `k` after the reduction of Hossain and Trenn. -/
def uniformDim (m k : ℕ) : ℕ :=
  Module.finrank ℝ ↥(S.extendedReach k)
    - Module.finrank ℝ ↥(S.extendedReach k ⊓ S.restrictedUnobs (m - k) k)

end Switched

/-- Equal input-output behaviour for the switching signal `s` on `[s 0, s (m+1))`, with the zero
initial value and all locally integrable inputs. -/
def SameIO {X X' : ℕ → Type*} {V Y : Type*}
    [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)]
    [∀ k, NormedAddCommGroup (X' k)] [∀ k, NormedSpace ℝ (X' k)]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : ℕ) (s : ℕ → ℝ) (S : Switched X V Y) (S' : Switched X' V Y) : Prop :=
  ∀ u : ℝ → V, LocallyIntegrable u → ∀ k ≤ m, ∀ t ∈ Set.Ico (s k) (s (k + 1)),
    S.output s u k t = S'.output s u k t

/-- A fixed signal: the dimension of mode `k` of every realization of the input-output behaviour is
at least `minDim`, one realization attains these numbers in all modes, and so the dimensions of
every realization of the smallest total dimension are these numbers. -/
def Statement : Prop :=
  ∀ (p q m : ℕ) (n : ℕ → ℕ) (S : System n p q) (s : ℕ → ℝ), (∀ k ≤ m, s k < s (k + 1)) →
    (∀ (n' : ℕ → ℕ) (S' : System n' p q), SameIO m s S S' →
      ∀ k ≤ m, S.minDim (dwell s) m k ≤ n' k) ∧
    (∃ (n' : ℕ → ℕ) (S' : System n' p q), SameIO m s S S' ∧
      ∀ k ≤ m, n' k = S.minDim (dwell s) m k) ∧
    (∀ (n' : ℕ → ℕ) (S' : System n' p q), SameIO m s S S' →
      (∀ (n'' : ℕ → ℕ) (S'' : System n'' p q), SameIO m s S S'' →
        ∑ k ∈ Finset.range (m + 1), n' k ≤ ∑ k ∈ Finset.range (m + 1), n'' k) →
      ∀ k ≤ m, n' k = S.minDim (dwell s) m k)

/-- One realization for all dwell times of an open box `∏ (α k, β k)`: the dimension of mode `k` is
at least `uniformDim`, and one system attains these numbers and has the same input-output behaviour
for all signals. -/
def UniformStatement : Prop :=
  ∀ (p q m : ℕ) (n : ℕ → ℕ) (S : System n p q),
    (∀ (t₀ : ℝ) (α β : ℕ → ℝ), (∀ k ≤ m, 0 ≤ α k ∧ α k < β k) →
      ∀ (n' : ℕ → ℕ) (S' : System n' p q),
        (∀ s : ℕ → ℝ, s 0 = t₀ → (∀ k ≤ m, dwell s k ∈ Set.Ioo (α k) (β k)) → SameIO m s S S') →
        ∀ k ≤ m, S.uniformDim m k ≤ n' k) ∧
    (∃ (n' : ℕ → ℕ) (S' : System n' p q),
      (∀ s : ℕ → ℝ, (∀ k ≤ m, s k < s (k + 1)) → SameIO m s S S') ∧
      ∀ k ≤ m, n' k = S.uniformDim m k)

end

end SwitchedMinimal
