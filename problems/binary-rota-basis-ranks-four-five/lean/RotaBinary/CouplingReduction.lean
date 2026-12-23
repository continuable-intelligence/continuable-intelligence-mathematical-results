import RotaBinary.AdmissibleOccupiedCount
import RotaBinary.ColumnCoord
import RotaBinary.EsLaw
import RotaBinary.BridgeMain

/-!
# The coupling law gives Rota's basis conjecture for every binary matroid

`CouplingStatement` is the coupling law: for every `n ≥ 4` and every admissible occupied flat
`F_ab (A i0)` of `n` bases of `𝔽₂ⁿ⁺¹` there are an invertible matrix `g` with two distinct rows
`c0`, `c1` vanishing on the flat, and a placement `σ` with every entry of column `c` in the kernel
of row `c` of `g` and every column independent.

* `r2'_of_coupling`: the coupling law gives `R2' n` for every `n ≥ 4`. The flat is supplied by
  `admissibleOccupied_succ`; the placement has independent column normals by the coordinate
  criterion `linearIndependent_columnNormal_iff_coord`.
* `vectorStatement_of_coupling` and **`statement_of_coupling`**: with `vectorStatementAt_of_r2'`,
  the ranks at most four (`vectorStatement_iff_five_le`) and the bridge `main_bridge`, the
  coupling law gives `Statement`.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

universe u

/-- The coupling law: at every admissible occupied flat `F_ab (A i0)` of `n ≥ 4` bases of
`𝔽₂ⁿ⁺¹`, an invertible `g` with two distinct rows vanishing on the flat and a placement whose
column `c` lies in the kernel of row `c` of `g`, with independent columns. -/
def CouplingStatement : Prop :=
  ∀ n, 4 ≤ n → ∀ A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2,
    (∀ i, LinearIndependent (ZMod 2) (A i)) →
    ∀ (i0 j : Fin n) (k a b : Fin (n + 1)), j ≠ i0 → a ≠ b →
      A j k ∈ Submodule.span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) → AdmissibleAt A i0 a b →
      ∃ g : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2), g.det ≠ 0 ∧
        (∃ c0 c1, c0 ≠ c1 ∧ ∀ t, t ≠ a → t ≠ b → (g *ᵥ A i0 t) c0 = 0 ∧ (g *ᵥ A i0 t) c1 = 0) ∧
        ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), (∀ i c, (g *ᵥ A i (σ i c)) c = 0) ∧
          ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)

/-- The coupling law gives `R2' n` for every `n ≥ 4`. -/
theorem r2'_of_coupling (h : CouplingStatement) {n : ℕ} (hn : 4 ≤ n) : R2' n := by
  intro A hA
  obtain ⟨i0, j, hj, k, a, b, hab, hmem, hadm⟩ := admissibleOccupied_succ (by omega) A hA
  obtain ⟨g, hg, -, σ, hzero, hcol⟩ := h n hn A hA i0 j k a b hj hab hmem hadm
  exact ⟨σ, (linearIndependent_columnNormal_iff_coord A σ).2 ⟨hcol, g, hg, hzero⟩⟩

/-- The coupling law gives Rota's basis conjecture for `𝔽₂ⁿ` in every dimension. -/
theorem vectorStatement_of_coupling (h : CouplingStatement) : VectorStatement := by
  refine vectorStatement_iff_five_le.2 fun N hN => ?_
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact vectorStatementAt_of_r2' (r2'_of_coupling h (by omega))

/-- **The coupling law gives Rota's basis conjecture for every binary matroid.** -/
theorem statement_of_coupling (h : CouplingStatement) : Statement.{u} :=
  main_bridge.{u}.2 (vectorStatement_of_coupling h)

end RotaBinary
