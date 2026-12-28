import ConwayThrackle.EightHubCrossTable
import ConwayThrackle.EightCheckCupCount

set_option autoImplicit false

/-!
# The corrected check table has no carrier under (K2)

The corrected check table of `hubCrossCutLaws_hubCheck` (module `EightHubCrossTable`) has the
sign bits `checkS` and the orders `checkO` of the check table; it differs from it only in the
hub bits, the side bits and the own data of the hub edges. Along one A-edge off the hub these sign
bits and orders alone meet the parity law of interleaving cups (`tableCut_no_carrier`), so the
hub data take no part.

* `hubCheck_no_carrier`: no pattern with (K2) on `C_10 ∨ C_10` carries the row `A_x`
  (`1 ≤ x ≤ 8`) of the corrected table: the sign bits `checkS x` and the orders `checkO x` on
  distinct B-edges.
* `hubCheck_row_class`: the check pattern `checkPat`, which has a block table, carries every such
  row, so the class of the hypotheses other than (K2) is not empty.
* `hubCheck_laws_no_carrier`: the corrected table meets `HubCrossCutLaws`, and no pattern with
  (K2) carries one of its rows off the hub.

decide sites: the two residues of `ZMod 2` in `sgnBit_bitSgn_bit`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue

/-- A bit read back through its sign (decide on the two residues of `ZMod 2`). -/
theorem sgnBit_bitSgn_bit (c : ZMod 2) : sgnBit (bitSgn c) = c := by
  revert c
  decide

/-- **No carrier of one row of the corrected table.** No pattern on `C_10 ∨ C_10` with (K2) has,
along one A-edge `A_x` off the hub, the sign bits `checkS x` against the B-edges and the orders
`checkO x` on distinct B-edges. Every bit read lies on an independent pair. -/
theorem hubCheck_no_carrier
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) (hK : CondK2 P)
    (x : ℕ) (hx1 : 1 ≤ x) (hx8 : x ≤ 8)
    (hS : ∀ b < 10, tabSgn P x b = checkS x b)
    (hO : ∀ b < 10, ∀ b' < 10, b ≠ b' → tabOrdA P x b b' = checkO x b b') : False := by
  have hxm : x < 10 := by omega
  have hX : ¬ AtHub (⟨x, hxm⟩ : Fin 10) := by
    rw [atHub_iff]
    change ¬ (x = 0 ∨ x + 1 = 10)
    omega
  have i : ∀ b : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl ⟨x, hxm⟩) (.inr b) :=
    fun b => (indep_lr _ _).mpr (fun h => hX h.1)
  refine tableCut_no_carrier P hK ⟨x, hxm⟩ hX (if x % 2 = 0 then -1 else 1)
    (by split_ifs <;> simp) (fun u => ?_) (fun b b' => ?_)
  · have e : sgnBit (P.sgn (.inl ⟨x, hxm⟩) (.inr u)) = checkS x u.val := by
      have e0 := hS u.val u.isLt
      unfold tabSgn at e0
      rw [dif_pos ⟨hxm, u.isLt⟩] at e0
      exact e0
    have s : P.sgn (.inl ⟨x, hxm⟩) (.inr u) = bitSgn (checkS x u.val) := by
      rw [← e, bitSgn_sgnBit (P.sgn_unit _ _ (i u))]
    rw [P.sgn_anti _ _ (i u), s, bitSgn_checkS]
    split_ifs <;> omega
  · by_cases hb : b = b'
    · subst hb
      rw [P.lt_irrefl]
      unfold checkO
      simp
    · have e := hO b.val b.isLt b'.val b'.isLt (fun k => hb (Fin.ext k))
      unfold tabOrdA at e
      rw [dif_pos ⟨hxm, b.isLt, b'.isLt⟩] at e
      exact e

/-- **The class of one row without (K2) is not empty.** The check pattern has a block table and
carries every row `A_x` (`1 ≤ x ≤ 8`) of the corrected table. -/
theorem hubCheck_row_class :
    BlockTable checkPat xfc_S xfc_T ∧
    ∀ x : ℕ, 1 ≤ x → x ≤ 8 →
      (∀ b < 10, tabSgn checkPat x b = checkS x b) ∧
      ∀ b < 10, ∀ b' < 10, b ≠ b' → tabOrdA checkPat x b b' = checkO x b b' := by
  obtain ⟨hB, hS, hO, -⟩ := checkPat_class
  refine ⟨hB, fun x hx1 hx8 => ?_⟩
  have hxm : x < 10 := by omega
  have hX : ¬ AtHub (⟨x, hxm⟩ : Fin 10) := by
    rw [atHub_iff]
    change ¬ (x = 0 ∨ x + 1 = 10)
    omega
  have i : ∀ b : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl ⟨x, hxm⟩) (.inr b) :=
    fun b => (indep_lr _ _).mpr (fun h => hX h.1)
  refine ⟨fun b hb => ?_, fun b hb b' hb' _ => ?_⟩
  · unfold tabSgn
    rw [dif_pos ⟨hxm, hb⟩, hS ⟨x, hxm⟩ ⟨b, hb⟩ (i ⟨b, hb⟩)]
    exact sgnBit_bitSgn_bit _
  · unfold tabOrdA
    rw [dif_pos ⟨hxm, hb, hb'⟩]
    exact hO ⟨x, hxm⟩ ⟨b, hb⟩ ⟨b', hb'⟩ (i ⟨b, hb⟩) (i ⟨b', hb'⟩)

/-- **The corrected table meets the table laws and has no carrier.** It meets `HubCrossCutLaws`
(`EdgeCutLaws` and the hub cross laws of both cycles), and no pattern with (K2) carries one of its
rows off the hub. -/
theorem hubCheck_laws_no_carrier :
    HubCrossCutLaws 10 10 checkS (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) checkO checkO hubCheckBeta0 hubCheckBeta1 ∧
    ∀ P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)), CondK2 P →
      ∀ x : ℕ, 1 ≤ x → x ≤ 8 →
        ¬ ((∀ b < 10, tabSgn P x b = checkS x b) ∧
          ∀ b < 10, ∀ b' < 10, b ≠ b' → tabOrdA P x b b' = checkO x b b') :=
  ⟨hubCrossCutLaws_hubCheck, fun P hK x hx1 hx8 h => hubCheck_no_carrier P hK x hx1 hx8 h.1 h.2⟩

end ConwayThrackle.Gen.EightHub
