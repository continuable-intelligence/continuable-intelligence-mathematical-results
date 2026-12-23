import ConwayThrackle.EightCplCRho
import ConwayThrackle.EightMirLaw

set_option autoImplicit false

/-!
# The gauge law: the touching rotation `ρ₀` is a mirror gauge on block tables

* `cplc_NoBlock` (the no-block law): no (K)-pattern on an F-eight is a block table `(xfc_S, xfc_T)`,
  with no condition at the hub.
* `cplc_noBlock_of_CPLC`, `cplc_CPLC_iff_noBlock` (the gauge law): `xfc_CPLC ↔ cplc_NoBlock`. By the
  hub parity `xfc_hub_par` the two hub bits agree; when both are `true` the mirror `jmir_pat P`
  keeps (K) (`jmir_condK`), keeps `lt` and hence the block table, and turns both hub bits to `false`
  (`jmir_rot_flip`).

So `ρ₀` (and its cross form `cplc_rho0X`) carries no information toward `False` beyond (K) and the
block table: the block exclusion at the touching rotation is exactly the no-block law.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue

/-- **The no-block law**: no (K)-pattern on an F-eight is a block table of the edges of `B` and `A`. -/
def cplc_NoBlock : Prop :=
  ∀ (p q : ℕ) (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q), xfc_F p q →
    ∀ P : Pattern (eight hp hq), CondK P → BlockTable P xfc_S xfc_T → False

/-- **The gauge law, the hard direction**: the block exclusion at the touching rotation gives the
 no-block law. -/
theorem cplc_noBlock_of_CPLC (hC : xfc_CPLC) : cplc_NoBlock := by
  intro p q hp hq hF P hK hB
  have hpar := xfc_hub_par hp hq P hK
  cases h1 : xfc_b1 hp hq P
  · exact hC p q hp hq hF P hK hB ⟨h1, hpar ▸ h1⟩
  · have h2 : xfc_b2 hp hq P = true := hpar ▸ h1
    refine hC p q hp hq hF (jmir_pat P) (jmir_condK P hK) hB ⟨?_, ?_⟩
    · unfold xfc_b1 at h1 ⊢
      exact jmir_rot_flip P h1
    · unfold xfc_b2 at h2 ⊢
      exact jmir_rot_flip P h2

/-- **The gauge law**: the block exclusion at the touching rotation is exactly the no-block law. -/
theorem cplc_CPLC_iff_noBlock : xfc_CPLC ↔ cplc_NoBlock :=
  ⟨cplc_noBlock_of_CPLC, fun h p q hp hq hF P hK hB _ => h p q hp hq hF P hK hB⟩

end ConwayThrackle.Gen.EightHub
