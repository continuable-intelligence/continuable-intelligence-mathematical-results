import BCMPK3.Drift

/-!
# The main theorem: Lemma Y.1 and Theorem R

`lemmaY1` (`BCMPK3.Drift`) proves Lemma Y.1; Theorem R follows from it by `lemmaY1_imp_theoremR`
(`BCMPK3.Basic`).
-/

set_option autoImplicit false

namespace BCMPK3

/-- **Main theorem.** Lemma Y.1 and Theorem R for the class `G_alt`. -/
theorem main : Statement := ⟨lemmaY1, lemmaY1_imp_theoremR lemmaY1⟩

end BCMPK3
