import DualMeanValueTwo.Band
import DualMeanValueTwo.Sanity

set_option autoImplicit false

/-!
# The main theorem

`Statement` follows from the far mode bound (`statement_of_hardZone`, `Far.lean`), and the far
mode bound holds on the whole boundary circle for every pair with `M ≤ K` (`hardZone_far`,
`Band.lean`); the far pairs are `(K, M) = (m, k)` with `m ≥ k + 2`.
-/

namespace DualMeanValueTwo

open Polynomial

/-- The dual mean value conjecture for polynomials with exactly two distinct critical points. -/
theorem main : Statement :=
  statement_of_hardZone fun k m _ hkm => hardZone_far m k (by omega) (by omega)

/-- Satisfiability of the hypotheses of `main`, in the telescope form of the gate: `n = 3`,
`f = z - z³/3` (`Sanity.lean`). -/
theorem witness_main :
    ∃ n : ℕ, ∃ _ : 2 ≤ n, ∃ f : ℂ[X], ∃ _ : InPn n f, ∃ _ : TwoCriticalValues f, True :=
  ⟨3, by norm_num, witnessPoly, witness_inPn, witness_two, trivial⟩

end DualMeanValueTwo
