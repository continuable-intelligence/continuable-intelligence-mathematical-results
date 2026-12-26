import Lake
open Lake DSL

package IsoholonomicVerification where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩,
    ⟨`maxSynthPendingDepth, 3⟩
  ]

require "leanprover-community" / "mathlib" @ git "0df444a360eaa60ab8c11dca51a86af692955474"

@[default_target]
lean_lib IsoholonomicVerification where
  globs := #[
    .one `IsoholonomicVerification,
    .one `ActualWitness,
    .one `AlignedNorms,
    .one `FourModeWitness,
    .one `RankReduction,
    .one `Weighted,
    .one `WindowExtraction,
    .submodules `Isoholonomic
  ]
