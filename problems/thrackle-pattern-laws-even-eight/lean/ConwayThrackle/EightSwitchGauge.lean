import ConwayThrackle.EightNoBlock3
import ConwayThrackle.EightCycleSwap
import ConwayThrackle.EightMirLaw

set_option autoImplicit false

/-!
# The gauge of the no-switch law: the hub type and the second cycle carry nothing

Setting: the figure-eight `Glue.eight hm hn`, `A` the `inl` edges, `B` the `inr` edges,
`jblk_noSwitchA` and `jblk_noSwitchB` the absence of a switch at two
consecutive edges of one cycle along the edges of the other. Three laws act on a
(K)-pattern without changing its switches or its condition (K): the mirror `jmir_pat` (the same
orders, the hub bits negated), the swap of the cycles `swapPat` (an A-switch of the swap is a
B-switch of the pattern) and, on an even-even eight, the hub parity `xfc_hub_par` (the two hub
bits agree). Hence:

* `noSwitchA_of_rho0`: at one size, no A-switch for the (K)-patterns with `ρ₀` gives no A-switch
  for all (K)-patterns.
* `nb3_NoSw3_iff_noSwA3`: the no-switch law holds iff no (K)-pattern on any even-even eight
  with `p, q ≥ 3` has an A-switch; the hypothesis `ρ₀` and the B half are redundant.
* `noSwDiag_iff_blockTable`: on the diagonal `p = q`, the no-switch law with `ρ₀` holds iff
  every (K)-pattern is a block table.
* `noK_diag_iff`, `eightQuestion_diag`: no (K)-pattern on `C_2p ∨ C_2p` iff the no-switch law
  and the no-block law hold at that size; given the no-switch law there, `EightQuestion p p`
  rests on the no-block law alone.
* `condK_diag_splits`: one (K)-pattern on `C_2p ∨ C_2p` refutes the no-switch law or the no-block
  law at that size.

decide sites: none (no `decide` tactic in this module).
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue

section Swap

variable {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The block law along the edges of the first cycle of the swap is the block law along the
edges of `A`. -/
theorem block_of_swapPat (P : Pattern (eight hm hn))
    (hB : Block (swapPat P) xfc_S xfc_T) : Block P xfc_T xfc_S := by
  rintro e f g k ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨j', rfl⟩ ⟨i', rfl⟩ h1 h2
  exact hB (.inr i) (.inl j) (.inl j') (.inr i') ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨j', rfl⟩ ⟨i', rfl⟩ h1 h2

/-- `jblk_noSwitchA` of the swapped pattern is `jblk_noSwitchB` of the pattern. -/
theorem noSwitchB_of_swapPat (P : Pattern (eight hm hn))
    (h : jblk_noSwitchA hn hm (swapPat P)) : jblk_noSwitchB hm hn P :=
  (jblk_block_iff' P).mp (block_of_swapPat P ((jblk_block_iff (swapPat P)).mpr h))

/-- The mirror keeps every order, hence every switch. -/
theorem noSwitchA_jmir (P : Pattern (eight hm hn)) :
    jblk_noSwitchA hm hn (jmir_pat P) ↔ jblk_noSwitchA hm hn P :=
  Iff.rfl

end Swap

/-- **The A-switch gauge at one size.** If no (K)-pattern with `ρ₀` on `Glue.eight (2p) (2q)`
has an A-switch, then no (K)-pattern on it has one: the two hub bits agree, and when both are
`true` the mirror has `ρ₀`, condition (K) and the same orders. -/
theorem noSwitchA_of_rho0 {p q : ℕ} (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q)
    (hS : ∀ P : Pattern (eight hp hq), CondK P → xfc_rho0 hp hq P → jblk_noSwitchA hp hq P)
    (P : Pattern (eight hp hq)) (hK : CondK P) : jblk_noSwitchA hp hq P := by
  have hpar := xfc_hub_par hp hq P hK
  cases hb1 : xfc_b1 hp hq P
  · exact hS P hK ⟨hb1, hpar ▸ hb1⟩
  · have hb2 : xfc_b2 hp hq P = true := hpar ▸ hb1
    refine (noSwitchA_jmir P).mp (hS (jmir_pat P) (jmir_condK P hK) ⟨?_, ?_⟩)
    · unfold xfc_b1 at hb1 ⊢
      exact jmir_rot_flip P hb1
    · unfold xfc_b2 at hb2 ⊢
      exact jmir_rot_flip P hb2

/-- No A-switch (`jblk_noSwitchA`) on every even-even eight with `p, q ≥ 3`, for every
(K)-pattern, with no hub hypothesis. -/
def noSwA3 : Prop :=
  ∀ (p q : ℕ) (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q), 3 ≤ p → 3 ≤ q →
    ∀ P : Pattern (eight hp hq), CondK P → jblk_noSwitchA hp hq P

/-- **The gauge of the no-switch law.** The no-switch law holds iff no (K)-pattern on an
even-even eight with `p, q ≥ 3` has a switch at two consecutive A-edges: `ρ₀` is a gauge, and
`jblk_noSwitchB` is `jblk_noSwitchA` of the swapped eight. -/
theorem nb3_NoSw3_iff_noSwA3 : nb3_NoSw3 ↔ noSwA3 := by
  constructor
  · intro h p q hp hq h1 h2 P hK
    exact noSwitchA_of_rho0 hp hq (fun Q hQ hρ => (h p q hp hq h1 h2 Q hQ hρ).1) P hK
  · intro h p q hp hq h1 h2 P hK _
    exact ⟨h p q hp hq h1 h2 P hK,
      noSwitchB_of_swapPat P (h q p hq hp h2 h1 (swapPat P) (condK_swapPat P hK))⟩

/-- The no-switch law on the diagonal eight `C_2p ∨ C_2p` in its `ρ₀` form. -/
def noSwDiag (p : ℕ) (hp : 3 ≤ 2 * p) : Prop :=
  ∀ P : Pattern (eight hp hp), CondK P → xfc_rho0 hp hp P →
    jblk_noSwitchA hp hp P ∧ jblk_noSwitchB hp hp P

/-- The no-block law on the diagonal eight `C_2p ∨ C_2p`. -/
def noBlockDiag (p : ℕ) (hp : 3 ≤ 2 * p) : Prop :=
  ∀ P : Pattern (eight hp hp), CondK P → BlockTable P xfc_S xfc_T → False

/-- The no-switch law contains its diagonal form on every diagonal eight with `p ≥ 3`. -/
theorem noSwDiag_of_NoSw3 (h : nb3_NoSw3) {p : ℕ} (hp : 3 ≤ 2 * p) (h1 : 3 ≤ p) :
    noSwDiag p hp :=
  fun P hK hρ => h p p hp hp h1 h1 P hK hρ

/-- **The no-switch law on the diagonal is the block law of every (K)-pattern**: every
(K)-pattern with `ρ₀` on `C_2p ∨ C_2p` has no switch on either cycle iff every (K)-pattern on it
is a block table. -/
theorem noSwDiag_iff_blockTable {p : ℕ} (hp : 3 ≤ 2 * p) :
    noSwDiag p hp ↔ ∀ P : Pattern (eight hp hp), CondK P → BlockTable P xfc_S xfc_T := by
  constructor
  · intro h P hK
    have hA : ∀ Q : Pattern (eight hp hp), CondK Q → jblk_noSwitchA hp hp Q :=
      noSwitchA_of_rho0 hp hp (fun Q hQ hρ => (h Q hQ hρ).1)
    exact ⟨(jblk_block_iff P).mpr (hA P hK),
      (jblk_block_iff' P).mpr (noSwitchB_of_swapPat P (hA (swapPat P) (condK_swapPat P hK)))⟩
  · intro h P hK _
    exact ⟨(jblk_block_iff P).mp (h P hK).1, (jblk_block_iff' P).mp (h P hK).2⟩

/-- **The split of the diagonal.** No (K)-pattern on `C_2p ∨ C_2p` iff the no-switch law and the
no-block law hold there. -/
theorem noK_diag_iff {p : ℕ} (hp : 3 ≤ 2 * p) :
    (¬ ∃ P : Pattern (eight hp hp), CondK P) ↔ noSwDiag p hp ∧ noBlockDiag p hp := by
  constructor
  · intro h
    exact ⟨fun P hK _ => (h ⟨P, hK⟩).elim, fun P hK _ => h ⟨P, hK⟩⟩
  · rintro ⟨hS, hN⟩ ⟨P, hK⟩
    exact hN P hK ((noSwDiag_iff_blockTable hp).mp hS P hK)

/-- **The diagonal question from the two laws**: given the no-switch law at `C_2p ∨ C_2p`,
`EightQuestion p p` rests on the no-block law at that size alone. -/
theorem eightQuestion_diag {p : ℕ} (hp : 3 ≤ 2 * p) (hS : noSwDiag p hp)
    (hN : noBlockDiag p hp) : EightQuestion p p hp hp :=
  eightQuestion_of_noK p p hp hp ((noK_diag_iff hp).mpr ⟨hS, hN⟩)

/-- **A (K)-pattern on the diagonal refutes one of the two laws**: a (K)-pattern on
`C_2p ∨ C_2p` refutes the no-switch law or the no-block law at that size, as it is a block table
or not. -/
theorem condK_diag_splits {p : ℕ} (hp : 3 ≤ 2 * p) (P : Pattern (eight hp hp))
    (hK : CondK P) : ¬ noSwDiag p hp ∨ ¬ noBlockDiag p hp := by
  by_cases hB : BlockTable P xfc_S xfc_T
  · exact Or.inr fun h => h P hK hB
  · exact Or.inl fun h => hB ((noSwDiag_iff_blockTable hp).mp h P hK)

end ConwayThrackle.Gen.EightHub
