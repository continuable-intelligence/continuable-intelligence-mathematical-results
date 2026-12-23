import G1OddZamesFalb.Statement
import G1AbsStability.Upper

set_option autoImplicit false

/-!
# Robust stability of the loop of `G₁` over the odd members of `Δ₁(0, κ)`: first facts

`IsOddFun` and `OddRobustlyStable` are defined in `Statement.lean`. The loop, the
class `Δ₁(0, κ)` (`G1AbsStability.SlopeRestricted`), well-posedness (`Total`, `Causal`) and
the truncated norms (`cutNorm`) are those of our note on the absolute-stability interval of
`G₁` (`G1AbsStability`, copied verbatim), after A. Kharitenko and C. W. Scherer,
arXiv:2210.14992v1, Sections 2.2-2.3. `OddRobustlyStable κ` is `G1AbsStability.RobustlyStable κ`
with the class restricted to the odd functions: every odd member gives a well-posed loop, and one
gain `γ` bounds every odd member, the offset `β` allowed to depend on the member.

`kappaAbsOdd` is the supremum of the slope bounds `κ > 0` with robust stability over the odd
members, the odd counterpart of `G1AbsStability.kappaAbs`.
-/

namespace G1OddZamesFalb

open G1AbsStability

/-- `κ_abs^odd(G₁)`: the supremum of the slope bounds `κ > 0` with robust stability over the odd
members of `Δ₁(0, κ)`. -/
noncomputable def kappaAbsOdd : ℝ :=
  sSup {κ : ℝ | 0 < κ ∧ OddRobustlyStable κ}

/-- Robust stability over all members gives robust stability over the odd ones. -/
theorem OddRobustlyStable.of_robustlyStable {κ : ℝ} (h : RobustlyStable κ) :
    OddRobustlyStable κ :=
  ⟨fun φ hφ _ => h.1 φ hφ, h.2.elim fun γ hγ => ⟨γ, fun φ hφ _ => hγ φ hφ⟩⟩

/-- `Δ₁(0, κ) ⊆ Δ₁(0, κ')` for `κ ≤ κ'`. -/
theorem slopeRestricted_mono {κ κ' : ℝ} (hk : κ ≤ κ') {φ : ℝ → ℝ}
    (hφ : SlopeRestricted κ φ) : SlopeRestricted κ' φ :=
  ⟨hφ.1, fun a b hab => ⟨(hφ.2 a b hab).1,
    (hφ.2 a b hab).2.trans (mul_le_mul_of_nonneg_right hk (by linarith))⟩⟩

/-- Robust stability over the odd members passes to smaller slope bounds. -/
theorem OddRobustlyStable.mono {κ κ' : ℝ} (h : OddRobustlyStable κ') (hk : κ ≤ κ') :
    OddRobustlyStable κ :=
  ⟨fun φ hφ ho => h.1 φ (slopeRestricted_mono hk hφ) ho,
    h.2.elim fun γ hγ => ⟨γ, fun φ hφ ho => hγ φ (slopeRestricted_mono hk hφ) ho⟩⟩

end G1OddZamesFalb
