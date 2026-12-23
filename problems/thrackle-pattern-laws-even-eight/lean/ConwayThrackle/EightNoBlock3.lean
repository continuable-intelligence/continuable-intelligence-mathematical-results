import ConwayThrackle.EightCplCOrd
import ConwayThrackle.EightBlkSwitch

set_option autoImplicit false

/-!
# The no-block law and the no-switch law: the split of the touching exclusion on every even-even eight with `p, q ≥ 3`

* `nb3_NoBlock3`: no (K)-pattern on `Glue.eight (2p) (2q)` is a block table of the edges of `B` and
  `A`.
* `nb3_NoSw3` (the no-switch law): every (K)-pattern with `ρ₀` has no switch (no switch along the
  edges of B and no switch along the edges of A).
* `nb3_XF` (the touching exclusion on all sizes) and `nb3_XF_iff`: `nb3_XF ↔ nb3_NoBlock3 ∧
  nb3_NoSw3`.
* `nb3_eightQuestion`: the no-block law and the no-switch law give `EightQuestion p q` for every `p,
  q ≥ 3`.
* `nb3_noBlock`, `nb3_CPLC`, `nb3_BLK`: the restriction to `F`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue

/-- **The no-block law**: no (K)-pattern on an even-even eight with `p, q ≥ 3` is a block table of the
 edges of `B` and `A`. -/
def nb3_NoBlock3 : Prop :=
  ∀ (p q : ℕ) (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q), 3 ≤ p → 3 ≤ q →
    ∀ P : Pattern (eight hp hq), CondK P → BlockTable P xfc_S xfc_T → False

/-- **The no-switch law**: on an even-even eight with `p, q ≥ 3`, a (K)-pattern with `ρ₀` has no switch
 at two consecutive edges of either cycle. -/
def nb3_NoSw3 : Prop :=
  ∀ (p q : ℕ) (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q), 3 ≤ p → 3 ≤ q →
    ∀ P : Pattern (eight hp hq), CondK P → xfc_rho0 hp hq P →
      jblk_noSwitchA hp hq P ∧ jblk_noSwitchB hp hq P

/-- **The touching exclusion on all sizes**: no (K)-pattern with `ρ₀` on an even-even eight with `p, q
 ≥ 3`. -/
def nb3_XF : Prop :=
  ∀ (p q : ℕ) (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q), 3 ≤ p → 3 ≤ q →
    ∀ P : Pattern (eight hp hq), CondK P → xfc_rho0 hp hq P → False

/-- The no-block law and the no-switch law exclude every (K)-pattern with `ρ₀`: by the switch law along
 B and the switch law along A the pattern is a block table. -/
theorem nb3_noRho0 (hN : nb3_NoBlock3) (hS : nb3_NoSw3) {p q : ℕ} (hp : 3 ≤ 2 * p)
    (hq : 3 ≤ 2 * q) (h1 : 3 ≤ p) (h2 : 3 ≤ q) (P : Pattern (eight hp hq)) (hK : CondK P)
    (hρ : xfc_rho0 hp hq P) : False := by
  obtain ⟨hA, hB⟩ := hS p q hp hq h1 h2 P hK hρ
  exact hN p q hp hq h1 h2 P hK ⟨(jblk_block_iff P).mpr hA, (jblk_block_iff' P).mpr hB⟩

/-- The touching exclusion excludes every block (K)-pattern, whatever its hub bits: by the hub parity
 the bits agree, and when both are `true` the mirror keeps (K) and the block table and has `ρ₀`. -/
theorem nb3_noBlock3_of_XF (h : nb3_XF) : nb3_NoBlock3 := by
  intro p q hp hq h1 h2 P hK hB
  have hpar := xfc_hub_par hp hq P hK
  cases hb1 : xfc_b1 hp hq P
  · exact h p q hp hq h1 h2 P hK ⟨hb1, hpar ▸ hb1⟩
  · have hb2 : xfc_b2 hp hq P = true := hpar ▸ hb1
    refine h p q hp hq h1 h2 (jmir_pat P) (jmir_condK P hK) ⟨?_, ?_⟩
    · unfold xfc_b1 at hb1 ⊢
      exact jmir_rot_flip P hb1
    · unfold xfc_b2 at hb2 ⊢
      exact jmir_rot_flip P hb2

/-- **The split of the touching exclusion on all sizes**: `nb3_XF ↔ nb3_NoBlock3 ∧ nb3_NoSw3`. -/
theorem nb3_XF_iff : nb3_XF ↔ nb3_NoBlock3 ∧ nb3_NoSw3 := by
  constructor
  · intro h
    exact ⟨nb3_noBlock3_of_XF h,
      fun p q hp hq h1 h2 P hK hρ => (h p q hp hq h1 h2 P hK hρ).elim⟩
  · rintro ⟨hN, hS⟩ p q hp hq h1 h2 P hK hρ
    exact nb3_noRho0 hN hS hp hq h1 h2 P hK hρ

/-- **EightQuestion on every even-even eight with `p, q ≥ 3`** from the no-block law and the no-switch
 law. -/
theorem nb3_eightQuestion (hN : nb3_NoBlock3) (hS : nb3_NoSw3) :
    ∀ (p q : ℕ) (h1 : 3 ≤ p) (h2 : 3 ≤ q), EightQuestion p q (by omega) (by omega) := by
  intro p q h1 h2
  apply eightQuestion_of_noK
  rintro ⟨P, hK⟩
  have hX := nb3_XF_iff.mpr ⟨hN, hS⟩
  have hpar := xfc_hub_par (by omega) (by omega) P hK
  cases hb1 : xfc_b1 (by omega) (by omega) P
  · exact hX p q _ _ h1 h2 P hK ⟨hb1, hpar ▸ hb1⟩
  · have hb2 : xfc_b2 (by omega) (by omega) P = true := hpar ▸ hb1
    refine hX p q _ _ h1 h2 (jmir_pat P) (jmir_condK P hK) ⟨?_, ?_⟩
    · unfold xfc_b1 at hb1 ⊢
      exact jmir_rot_flip P hb1
    · unfold xfc_b2 at hb2 ⊢
      exact jmir_rot_flip P hb2

/-- The no-block law gives the no-block law on `F`. -/
theorem nb3_noBlock (h : nb3_NoBlock3) : cplc_NoBlock :=
  fun p q hp hq hF P hK hB => h p q hp hq hF.1 hF.2.1 P hK hB

/-- The no-block law gives the block exclusion at the touching rotation (`xfc_CPLC`) by the gauge law. -/
theorem nb3_CPLC (h : nb3_NoBlock3) : xfc_CPLC :=
  cplc_CPLC_iff_noBlock.mpr (nb3_noBlock h)

/-- The no-switch law gives the block property (`xfc_BLK`) by the switch law. -/
theorem nb3_BLK (h : nb3_NoSw3) : xfc_BLK :=
  jblk_blk_iff.mpr fun p q hp hq hF P hK hρ => h p q hp hq hF.1 hF.2.1 P hK hρ

end ConwayThrackle.Gen.EightHub
