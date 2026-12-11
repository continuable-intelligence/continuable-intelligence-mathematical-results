import VaropoulosConstant.Sharp

set_option autoImplicit false

/-!
# The main theorem
-/

namespace VaropoulosConstant

/-- The quadratic von Neumann constant of triples of real Varopoulos operators and the polarization
constant of homogeneous quadratic polynomials on `ℓ_∞³` are equal to `cStar`. -/
theorem main : Statement :=
  ⟨⟨cStar_mem_vonNeumannConstants, fun _ h => cStar_le_of_mem (h 2)⟩,
    ⟨cStar_mem_vonNeumannConstants 2, fun _ h => cStar_le_of_mem h⟩,
    ⟨cStar_mem_polarizationConstants, fun _ h => cStar_le_of_mem_polarization h⟩⟩

end VaropoulosConstant
