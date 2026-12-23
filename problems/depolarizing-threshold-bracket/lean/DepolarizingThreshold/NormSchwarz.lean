import DepolarizingThreshold.NormLaw
import DepolarizingThreshold.Bracket

/-! The Schwarz test gives the norm law.

For a trace-preserving Kraus family `K` with Heisenberg map `N`, Hermitian contractions `A, B`
and `c² + s² ≤ 1`, put `L = c A + i s B` and `T = N(L)`. Then
`L Lᴴ + Lᴴ L = 2 (c² A² + s² B²) ≤ 2`, so `N(L Lᴴ + Lᴴ L) ≤ 2` by positivity and unitality,
and the symmetrized Schwarz test `2 T Tᴴ ≤ N(L Lᴴ + Lᴴ L)` gives `T Tᴴ ≤ 1`
(`posSemidef_one_sub_mul_conjTranspose`). The block operator `[[1, T], [Tᴴ, 1]]` is then
`[[1 - T Tᴴ, 0], [0, 0]] + Wᴴ W` with `W = [Tᴴ, 1]` (`blockOp_one_posSemidef`).

The symmetrized Schwarz test of `N` is exactly the commutator condition
`i[N(H), N(K)] ≤ Δ(H) + Δ(K)`; the theorem below is that sufficient condition.
Consumer: `not_statement_of_normLaw`. Satisfiability witness of the hypothesis:
`schwarzTest_quarter` (so `normLaw_quarter`).

The hypothesis `∀ m, SchwarzTest (krausPow (depolarizing p) m)` is the subject of the
implication, not a premise.

Decide sites: none. `fin_cases` sites: one, in `blockOp_one_posSemidef`,
`fin_cases i <;> fin_cases j` on the 4 blocks of one fixed `2 × 2` block identity. `omega` sites:
none. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

/-- `1 - H² ⪰ 0` for a Hermitian contraction: `2 (1 - H²) = (1 - H)(1 + H)(1 - H) +
(1 + H)(1 - H)(1 + H)`. -/
theorem posSemidef_one_sub_mul_self {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (h1 : (1 - H).PosSemidef) (h2 : (1 + H).PosSemidef) : (1 - H * H).PosSemidef := by
  have hH : Hᴴ = H := conjTranspose_eq_of_one_sub h1
  have e1 : (1 - H)ᴴ = 1 - H := by rw [conjTranspose_sub, conjTranspose_one, hH]
  have e2 : (1 + H)ᴴ = 1 + H := by rw [conjTranspose_add, conjTranspose_one, hH]
  have a := h2.conjTranspose_mul_mul_same (1 - H)
  have b := h1.conjTranspose_mul_mul_same (1 + H)
  rw [e1] at a
  rw [e2] at b
  have key : (1 - H) * (1 + H) * (1 - H) + (1 + H) * (1 - H) * (1 + H) =
      (1 - H * H) + (1 - H * H) := by noncomm_ring
  have hs := (a.add b).smul (Complex.zero_le_real.mpr (show (0 : ℝ) ≤ 1 / 2 by norm_num))
  rw [key] at hs
  convert hs using 1
  rw [← two_smul ℂ (1 - H * H), smul_smul]
  norm_num

/-- `L Lᴴ + Lᴴ L = 2 (X² + Y²)` for `L = X + i Y` with `X, Y` Hermitian. -/
theorem mul_conjTranspose_add_swap {n : Type*} [Fintype n] {X Y : Matrix n n ℂ} (hX : Xᴴ = X)
    (hY : Yᴴ = Y) :
    (X + Complex.I • Y) * (X + Complex.I • Y)ᴴ + (X + Complex.I • Y)ᴴ * (X + Complex.I • Y) =
      (2 : ℂ) • (X * X + Y * Y) := by
  have hL : (X + Complex.I • Y)ᴴ = X + (-Complex.I) • Y := by
    rw [conjTranspose_add, conjTranspose_smul, hX, hY, Complex.star_def, Complex.conj_I]
  rw [hL]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  match_scalars
  all_goals first | ring1 | linear_combination (-2 : ℂ) * Complex.I_sq

/-- From the Schwarz test of a trace-preserving family: `T Tᴴ ≤ 1` for
`T = c N(A) + i s N(B)`, `A, B` Hermitian contractions, `c² + s² ≤ 1`. -/
theorem posSemidef_one_sub_mul_conjTranspose {κ α β : Type*} [Fintype κ] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K)
    (hS : SchwarzTest K) {A B : Matrix β β ℂ} (ha1 : (1 - A).PosSemidef)
    (ha2 : (1 + A).PosSemidef) (hb1 : (1 - B).PosSemidef) (hb2 : (1 + B).PosSemidef) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 ≤ 1) :
    (1 - ((c : ℂ) • adjointMap K A + ((s : ℂ) * Complex.I) • adjointMap K B) *
      ((c : ℂ) • adjointMap K A + ((s : ℂ) * Complex.I) • adjointMap K B)ᴴ).PosSemidef := by
  have hA : Aᴴ = A := conjTranspose_eq_of_one_sub ha1
  have hB : Bᴴ = B := conjTranspose_eq_of_one_sub hb1
  set X : Matrix β β ℂ := (c : ℂ) • A with hXd
  set Y : Matrix β β ℂ := (s : ℂ) • B with hYd
  have hX : Xᴴ = X := by rw [hXd, conjTranspose_smul, hA, Complex.star_def, Complex.conj_ofReal]
  have hY : Yᴴ = Y := by rw [hYd, conjTranspose_smul, hB, Complex.star_def, Complex.conj_ofReal]
  have hT : adjointMap K (X + Complex.I • Y) =
      (c : ℂ) • adjointMap K A + ((s : ℂ) * Complex.I) • adjointMap K B := by
    simp only [hXd, hYd, adjointMap_add, adjointMap_smul, smul_smul, mul_comm Complex.I]
  rw [← hT]
  set T := adjointMap K (X + Complex.I • Y)
  set Q : Matrix β β ℂ := X * X + Y * Y with hQd
  -- `1 - Q = (1 - c² - s²) 1 + c² (1 - A²) + s² (1 - B²) ⪰ 0`
  have hQ : (1 - Q).PosSemidef := by
    have e : 1 - Q = ((1 - c ^ 2 - s ^ 2 : ℝ) : ℂ) • (1 : Matrix β β ℂ) +
        ((c ^ 2 : ℝ) : ℂ) • (1 - A * A) + ((s ^ 2 : ℝ) : ℂ) • (1 - B * B) := by
      rw [hQd, hXd, hYd]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      push_cast
      module
    rw [e]
    refine ((PosSemidef.one.smul ?_).add ((posSemidef_one_sub_mul_self ha1 ha2).smul ?_)).add
      ((posSemidef_one_sub_mul_self hb1 hb2).smul ?_)
    · exact Complex.zero_le_real.mpr (by linarith)
    · exact Complex.zero_le_real.mpr (sq_nonneg c)
    · exact Complex.zero_le_real.mpr (sq_nonneg s)
  have h1 := posSemidef_adjointMap K hQ
  rw [adjointMap_sub, adjointMap_one hK] at h1
  have h2 := hS (X + Complex.I • Y)
  rw [mul_conjTranspose_add_swap hX hY, adjointMap_smul] at h2
  have h3 := ((h1.smul (Complex.zero_le_real.mpr (show (0 : ℝ) ≤ 2 by norm_num))).add h2).smul
    (Complex.zero_le_real.mpr (show (0 : ℝ) ≤ 1 / 2 by norm_num))
  convert h3 using 1
  simp only [smul_sub, smul_add, smul_smul]
  norm_num
  abel

/-- `[[1, T], [Tᴴ, 1]] ⪰ 0` when `1 - T Tᴴ ⪰ 0`. -/
theorem blockOp_one_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ}
    (hT : (1 - T * Tᴴ).PosSemidef) : (blockOp 1 T 1).PosSemidef := by
  let V : Matrix ι (Fin 2 × ι) ℂ :=
    Matrix.of fun x ij => if ij.1 = 0 then (1 : Matrix ι ι ℂ) x ij.2 else 0
  let W : Matrix ι (Fin 2 × ι) ℂ :=
    Matrix.of fun x ij => if ij.1 = 0 then Tᴴ x ij.2 else (1 : Matrix ι ι ℂ) x ij.2
  have e : blockOp 1 T 1 = Vᴴ * (1 - T * Tᴴ) * V + Wᴴ * W := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases j <;>
      simp [V, W, blockOp, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
        Matrix.sub_apply, eq_comm]
  rw [e]
  exact (hT.conjTranspose_mul_mul_same V).add (posSemidef_conjTranspose_mul_self W)

/-- The Schwarz test at every `m` gives the norm law. -/
theorem normLaw_of_schwarzTest {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hT : ∀ m : ℕ, SchwarzTest (krausPow (depolarizing p) m)) : NormLaw p := by
  intro m A B ha1 ha2 hb1 hb2 c s hcs
  exact blockOp_one_posSemidef (posSemidef_one_sub_mul_conjTranspose
    (isTracePreserving_krausPow (depolarizing_isTracePreserving h0 h1) m) (hT m) ha1 ha2 hb1 hb2
    hcs)

/-- The Schwarz test at every `m` and one `p₀ ∈ [0, 1/4)` refutes `Statement` through the norm
law. -/
theorem not_statement_of_schwarzTest_normLaw {p₀ : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ < 1 / 4)
    (hT : ∀ m : ℕ, SchwarzTest (krausPow (depolarizing p₀) m)) : ¬ Statement :=
  not_statement_of_normLaw h0 h1 (normLaw_of_schwarzTest h0 (by linarith) hT)

/-- Satisfiability witness of the hypothesis of `normLaw_of_schwarzTest`: the Schwarz test
holds for every `m` at `p = 1/4`, so the norm law holds
there. -/
theorem normLaw_quarter : NormLaw (1 / 4) :=
  normLaw_of_schwarzTest (by norm_num) (by norm_num) schwarzTest_quarter

end DepolarizingThreshold
