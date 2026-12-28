import DepolarizingThreshold.NormErasureLadder

/-! Monotonicity of the norm test of `m` uses beside a fixed channel.

In the parameter `η = 1 - 4p/3` the composition of depolarizing channels multiplies `η`: for
`0 ≤ p ≤ p' ≤ 3/4`, `D_{p'}^{⊗m} ⊗ E = (D_q^{⊗m} ⊗ 1) ∘ (D_p^{⊗m} ⊗ E)` with
`η_q = η_{p'}/η_p`, so in the Heisenberg picture the map of `D_{p'}^{⊗m} ⊗ E` is the map of
`D_p^{⊗m} ⊗ E` after the map of a channel, and the norm test passes along
(`normTest_of_adjointMap_eq`). Hence the set of `p` where `D_p^{⊗m} ⊗ E` passes the norm test is
an up-set of `[0, 3/4]` (`normTest_tensor_krausPow_mono`), and with the ladder in the number of
uses (`normTest_tensor_krausPow_of_le`) the set of pairs `(m, p)` is a down-set in `m` and an
up-set in `p` (`normTest_tensor_krausPow_of_le_of_le`): the threshold
`q_m = inf {p | NormTest (D_p^{⊗m} ⊗ E)}` bounds an interval and does not decrease in `m`. A
failing point `(m, p₀)` fails on all of `[0, p₀]` (`not_normTest_tensor_krausPow_of_le`).

Tactic marks: `decide`: none; `fin_cases`: none; `omega`: none.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-- The norm test of `m` uses next to a fixed channel is monotone in the noise on `[0, 3/4]`:
`D_{p'}^{⊗m} ⊗ E = (D_q^{⊗m} ⊗ 1) ∘ (D_p^{⊗m} ⊗ E)` with `η_q = η_{p'}/η_p`. -/
theorem normTest_tensor_krausPow_mono {μ γ : Type*} [Fintype μ] [Fintype γ] [DecidableEq γ]
    {E : μ → Matrix γ γ ℂ} {p p' : ℝ} {m : ℕ} (h0 : 0 ≤ p) (hpp' : p ≤ p') (hp' : p' ≤ 3 / 4)
    (h : NormTest (tensor (krausPow (depolarizing p) m) E)) :
    NormTest (tensor (krausPow (depolarizing p') m) E) := by
  classical
  rcases eq_or_lt_of_le (le_trans hpp' hp') with hp | hp
  · have : p' = p := by linarith
    rw [this]
    exact h
  · have hη : 0 < 1 - 4 * p / 3 := by linarith
    set q := 3 / 4 * (1 - (1 - 4 * p' / 3) / (1 - 4 * p / 3)) with hq
    have hρ0 : 0 ≤ (1 - 4 * p' / 3) / (1 - 4 * p / 3) := div_nonneg (by linarith) hη.le
    have hρ1 : (1 - 4 * p' / 3) / (1 - 4 * p / 3) ≤ 1 := (div_le_one hη).mpr (by linarith)
    have hq0 : 0 ≤ q := by rw [hq]; linarith
    have hq1 : q ≤ 1 := by rw [hq]; linarith
    have hrel : 1 - 4 * p' / 3 = (1 - 4 * p / 3) * (1 - 4 * q / 3) := by
      have hc : (1 - 4 * p / 3) * ((1 - 4 * p' / 3) / (1 - 4 * p / 3)) = 1 - 4 * p' / 3 :=
        mul_div_cancel₀ _ hη.ne'
      rw [hq]
      linear_combination -hc
    have hD : heisKernel (comp (krausPow (depolarizing q) m) (krausPow (depolarizing p) m)) =
        heisKernel (krausPow (depolarizing p') m) :=
      heisKernel_eq_of_adjointMap fun X => by
        rw [adjointMap_comp, ← adjointMap_krausPow_comp]
        exact adjointMap_krausPow_congr (fun Y => adjointMap_depolarizing_comp h0 (by linarith)
          hq0 hq1 (by linarith) (by linarith) hrel Y) m X
    have hI : heisKernel (comp (idKraus (ξ := γ)) E) = heisKernel E :=
      heisKernel_eq_of_adjointMap fun X => by rw [adjointMap_comp, adjointMap_idKraus]
    have key : ∀ X, adjointMap (tensor (krausPow (depolarizing p') m) E) X =
        adjointMap (tensor (krausPow (depolarizing p) m) E)
          (adjointMap (tensor (krausPow (depolarizing q) m) (idKraus (ξ := γ))) X) := fun X => by
      rw [← adjointMap_comp]
      refine adjointMap_congr_of_heisKernel ?_ X
      rw [heisKernel_comp_tensor]
      funext y y' a a'
      rw [heisKernel_tensor, heisKernel_tensor, hD, hI]
    exact normTest_of_adjointMap_eq (isTracePreserving_tensor
      (isTracePreserving_krausPow (depolarizing_isTracePreserving hq0 hq1) m)
      isTracePreserving_idKraus) h key

/-- The region of the norm test next to a fixed channel: the test at `(m, p)` gives the test at
`(n, p')` for `n ≤ m` and `p ≤ p' ≤ 3/4`. -/
theorem normTest_tensor_krausPow_of_le_of_le {μ γ : Type*} [Fintype μ] [Fintype γ]
    [DecidableEq γ] {E : μ → Matrix γ γ ℂ} {p p' : ℝ} {n m : ℕ} (h0 : 0 ≤ p) (hpp' : p ≤ p')
    (hp' : p' ≤ 3 / 4) (hnm : n ≤ m) (h : NormTest (tensor (krausPow (depolarizing p) m) E)) :
    NormTest (tensor (krausPow (depolarizing p') n) E) :=
  normTest_tensor_krausPow_of_le (depolarizing_isTracePreserving (by linarith) (by linarith)) hnm
    (normTest_tensor_krausPow_mono h0 hpp' hp' h)

/-- A failing point `(m, p₀)` of the norm test next to a fixed channel fails on `[0, p₀]`. -/
theorem not_normTest_tensor_krausPow_of_le {μ γ : Type*} [Fintype μ] [Fintype γ] [DecidableEq γ]
    {E : μ → Matrix γ γ ℂ} {p p₀ : ℝ} {m : ℕ} (h0 : 0 ≤ p) (hp : p ≤ p₀) (hp₀ : p₀ ≤ 3 / 4)
    (h : ¬ NormTest (tensor (krausPow (depolarizing p₀) m) E)) :
    ¬ NormTest (tensor (krausPow (depolarizing p) m) E) := fun hN =>
  h (normTest_tensor_krausPow_mono h0 hp hp₀ hN)

end DepolarizingThreshold
