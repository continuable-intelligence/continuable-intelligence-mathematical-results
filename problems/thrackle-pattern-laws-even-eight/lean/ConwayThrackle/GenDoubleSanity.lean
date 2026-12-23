import ConwayThrackle.GenDouble
import ConwayThrackle.Sanity

set_option autoImplicit false

/-!
# Check of Conway doubling on the cycle (one fixed pattern)

The doubled pentagram pattern `dbl pentagram` on `C₁₀` satisfies (K) (`dbl_pentagram_condK`). This
checks one fixed certificate by `decide` (the pentagram is the crossing pattern of the straight-line
pentagram, `RankParity.pentagram`); it is a check of the orientation of the formula in `GenDouble`,
not evidence for the uniform statement.

The reduction `condK2_cycle` (on `Cₙ` (K2) follows from the instances with the edges `prv z, z` at
`z` and `prv w, w` at `w`) is `Gen.condK2_of_two` for the cycle; it leaves `n³` instances for a
fixed pattern.
-/

namespace ConwayThrackle.Double

open ConwayThrackle.RankParity

variable {n : ℕ}

/-- **(K2) on `Cₙ` from the instances `(prv z, z, prv w, w)`.** -/
theorem condK2_cycle (hn : 3 ≤ n) (P : Gen.Pattern (Gen.cycleGraph n hn))
    (h : ∀ (r z w : Fin n), z ≠ w → Gen.Off (Gen.cycleGraph n hn) r z →
      Gen.Off (Gen.cycleGraph n hn) r w → Gen.K2At P r z w (prv z) z (prv w) w) :
    Gen.CondK2 P :=
  Gen.condK2_of_two P prv id (fun z => prv_ne_self (by omega) z)
    (fun z => (incident_iff (prv z) z).mpr (Or.inr rfl))
    (fun z => (incident_iff z z).mpr (Or.inl rfl))
    (fun e z hez => ((incident_iff e z).mp hez).symm) h

/-- **The doubled pentagram satisfies (K)** on `C₁₀`. `decide` checks the `10³` instances of
`condK2_cycle` for this one fixed pattern (a fixed certificate, not a family). -/
theorem dbl_pentagram_condK :
    CondK (dbl (k := 5) (by norm_num) (by norm_num) pentagram) :=
  (Gen.condK_ofN1 (hn := by norm_num) _).mp
    ⟨Gen.condK1_cycle _, condK2_cycle (by norm_num) _ (by decide)⟩

end ConwayThrackle.Double
