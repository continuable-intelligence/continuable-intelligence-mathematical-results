import PairMortalityFinite.Finite

/-!
# `main : Statement`

Conjunct 1: `not_mortal_of_padic` (Padic.lean). Conjunct 2: `not_mortal_of_large` (Arch.lean).
Conjunct 3: `finite_mortal` (Finite.lean).
-/

set_option autoImplicit false

namespace PairMortalityFinite

theorem main : Statement :=
  ⟨fun p ρ H hp hH hρ h1 h2 => not_mortal_of_padic p ρ H hp hH hρ h1 h2,
    fun ρ H hH hρ => not_mortal_of_large ρ H hH hρ,
    fun H hH => finite_mortal H hH⟩

end PairMortalityFinite
