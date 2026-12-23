import G1AbsStability.Statement
import G1AbsStability.Copositive
import G1AbsStability.LmiMatrix

set_option autoImplicit false

/-!
# Kharitenko's window hierarchy reaches the absolute-stability margin of `G₁`

The plant is `G₁(z) = (1.1 z + 0.6) / (z² + 1.8 z + 0.9)` (A. Kharitenko, arXiv:2607.23599v1,
Example 2, (10)) in positive feedback with the class `Δ₁(0, κ)` of slope-restricted
nonlinearities. `RobustlyStable κ` (uniform gain over the class) and
`κ_abs(G₁) = kappaAbs = sup {κ > 0 | RobustlyStable κ}` are the definitions of the module
`G1AbsStability.Statement` (byte-identical copy from the projects of our notes on the interval
`107/50 ≤ κ_abs(G₁) ≤ 73/34` and on the value `κ_abs(G₁) = 73/34`).

**The window test** (arXiv:2607.23599v1, Corollary 1 with (9) in place of (8), as used for the
row `Π^N_SO` of the table of Example 2). For a window length `N = M + 1` and a slope bound
`κ > 0`, the loop-transformed plant `G₁ - 1/κ` is driven by `y = φ(v)` and gives
`x = v - y/κ`; the filter `Ψ_N` of Lemma 4 there stores
`ξ_t = (x_{t-1}, …, x_{t-N+1}, y_{t-1}, …, y_{t-N+1})` and outputs the window
`z_t = (x_t, …, x_{t-N+1}, y_t, …, y_{t-N+1})`. In the product state `η = (s, ξ)` (`SIdx M`: the
plant state `s` of the realization `A = [[-9/5, -9/10], [1, 0]]`, `B = (1, 0)`,
`C = (11/10, 3/5)`, then `ξ`), with input `w = y_t`, one step is linear in `(η, w)`:
`η_{t+1} = Φ (η, w)`, `η_t = I₀ (η, w)`, `z_t = Ω (η, w)` (`phiM`, `i0M`, `omegaM` of the copied
module `G1AbsStability.LmiMatrix`). The first matrix of (7) is
`[I 0; A B]ᵀ diag(-X, X) [I 0; A B] + [C D]ᵀ Π [C D] = Φᵀ X Φ - I₀ᵀ X I₀ + Ωᵀ Π Ω = lmi7 M κ Π X`.
The test asks for `Π ∈ S^{2N×2N}` and `X ∈ S^{(2(N-1)+2)×(2(N-1)+2)}` with

* (7): `lmi7 M κ Π X < 0` (negative definite), `X ⪰ 0`, `tr X = 1`;
* (9): for every `σ ∈ S_{N+1}`, `K_σᵀ Π K_σ ∈ S₊ + ℝ₊` (a positive semidefinite matrix plus an
  entrywise nonnegative one), `K_σ = diag(L_σ, L_σ)` with `L_σ` of (3) (`Kmat`, `Lmat` of the copied
  module `G1AbsStability.Copositive`).

(The definition fixes this realization of `G₁` and orders the state plant first, filter second;
Kharitenko's product realization puts the filter first.)

`κ_N(G₁) = kappaWin N` is the supremum of the slope bounds `κ > 0` at which the window-`N` test is
feasible. Example 2 of arXiv:2607.23599v1 tabulates upper bounds on `κ` obtained "via bisection"
with condition (9) (`2.1466` at `N = 5` and `N = 6`, floating point). For `N = 0` there is no
window, the test is never feasible and `kappaWin 0 = sSup ∅ = 0`.

Our note on the interval `107/50 ≤ κ_abs(G₁) ≤ 73/34` (Section 4, "Other plants") asks whether
`sup_N κ_N(G) = κ_abs(G)` for every stable plant `G` of order 2.
`Statement` answers it at `G₁`: `κ_abs(G₁) = 73/34`, every window `N ≥ 5` reaches it,
`κ_N(G₁) = κ_abs(G₁)`, and the supremum over all windows is `κ_abs(G₁)`.
-/

namespace G1Window

open Matrix G1AbsStability

/-- **Kharitenko's window-`N` test at the slope bound `κ`** (arXiv:2607.23599v1, Corollary 1 with
(9)) for the loop of `G₁`: for the window length `N = M + 1` there are a symmetric multiplier
`Π` (here `Q`) on the window `z_t` and a storage matrix `X` on the product state with the first
matrix of (7) negative definite, `X ⪰ 0`, `tr X = 1`, and for every permutation `σ` of the
`N + 1` labels a splitting `K_σᵀ Π K_σ = P + Nn` with `P ⪰ 0` and `Nn ≥ 0` entrywise. -/
def WindowTest (N : ℕ) (κ : ℝ) : Prop :=
  ∃ M : ℕ, N = M + 1 ∧
    ∃ (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
      (X : Matrix (SIdx M) (SIdx M) ℝ),
      Q.IsSymm ∧ (-lmi7 M κ Q X).PosDef ∧ X.PosSemidef ∧ X.trace = 1 ∧
        ∀ σ : Equiv.Perm (Fin (M + 1 + 1)),
          ∃ P Nn : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ,
            (Kmat σ)ᵀ * Q * Kmat σ = P + Nn ∧ P.PosSemidef ∧ ∀ a b, 0 ≤ Nn a b

/-- `κ_N(G₁)`: the supremum of the slope bounds `κ > 0` at which the window-`N` test is
feasible. -/
noncomputable def kappaWin (N : ℕ) : ℝ :=
  sSup {κ : ℝ | 0 < κ ∧ WindowTest N κ}

/-- **The window hierarchy of `G₁` reaches `κ_abs(G₁)`.** `κ_abs(G₁) = 73/34`; for every window
length `N ≥ 5`, `κ_N(G₁) = κ_abs(G₁)`; and `sup_N κ_N(G₁) = κ_abs(G₁)`. -/
def Statement : Prop :=
  kappaAbs = 73 / 34 ∧ (∀ N : ℕ, 5 ≤ N → kappaWin N = kappaAbs) ∧
    (⨆ N : ℕ, kappaWin N) = kappaAbs

end G1Window
