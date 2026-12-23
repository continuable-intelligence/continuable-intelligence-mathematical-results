import DepolarizingThreshold.KappaFrontier

/-! No positive simulator of `D_p` from its Kraus complement below `1/4`.

The Kraus complement of a Kraus family `K` is `complMap K ρ = (tr (K k ρ K l^*))_{k l}`. The
simulation law asks for a positive trace-preserving `A` with `D_p = A ∘ D_p^c`. The certificate:
`D_p^c(|0⟩⟨0|) - D_p^c(|1⟩⟨1|) = P - N` with `P`, `N` positive of trace
`2 s + 2p/3`, `s = √(1 - p) √(p/3)` (`complMap_basis_sub`), while `D_p(|0⟩⟨0|) - D_p(|1⟩⟨1|)` has
diagonal `(η, -η)`, `η = 1 - 4p/3`. The diagonal of `A P` and `A N` gives `η ≤ 2 s + 2p/3`,
which fails for every `p ∈ [0, 1/4)` (`not_positive_simulator`). The hypotheses on `A` are the
subject of the negation; the negated predicate is satisfiable at `p = 3/4`
(`positiveSimulator_threeQuarter`, the replacement map).

Decide sites: none. `fin_cases` sites: one, in `complMap_pauli_basis_sub`
(`fin_cases k <;> fin_cases l` on the 16 entries of one fixed `4 × 4` matrix identity).
`omega` sites: none. -/

set_option autoImplicit false

open Matrix

open scoped ComplexOrder

namespace DepolarizingThreshold

/-- The Kraus complement `ρ ↦ (tr (K k ρ K l^*))_{k l}` of a Kraus family. -/
noncomputable def complMap {κ α β : Type*} [Fintype β] (K : κ → Matrix β α ℂ)
    [Fintype α] (ρ : Matrix α α ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun k l => (K k * ρ * (K l)ᴴ).trace

/-- The trace of the complement is the trace of the channel output. -/
theorem trace_complMap {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]
    (K : κ → Matrix β α ℂ) (ρ : Matrix α α ℂ) :
    (complMap K ρ).trace = (krausMap K ρ).trace := by
  rw [krausMap, Matrix.trace_sum]
  rfl

theorem pure_apply {α : Type*} (φ : α → ℂ) (i j : α) :
    DepolarizingThreshold.pure φ i j = φ i * star (φ j) := rfl

/-- The positive part of the certificate, with weights `s` (on `e₀ + e₃`) and `t` (on
`e₁ + i e₂`). -/
noncomputable def complPosPart (s t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (s : ℂ) • pure ![1, 0, 0, 1] + (t : ℂ) • pure ![0, 1, Complex.I, 0]

/-- The negative part of the certificate. -/
noncomputable def complNegPart (s t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (s : ℂ) • pure ![1, 0, 0, -1] + (t : ℂ) • pure ![0, 1, -Complex.I, 0]

theorem posSemidef_real_smul_pure {c : ℝ} (hc : 0 ≤ c) (φ : Fin 4 → ℂ) :
    ((c : ℂ) • pure φ).PosSemidef :=
  (posSemidef_vecMulVec_self_star φ).smul (Complex.zero_le_real.mpr hc)

theorem complPosPart_posSemidef {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (complPosPart s t).PosSemidef :=
  (posSemidef_real_smul_pure hs _).add (posSemidef_real_smul_pure ht _)

theorem complNegPart_posSemidef {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (complNegPart s t).PosSemidef :=
  (posSemidef_real_smul_pure hs _).add (posSemidef_real_smul_pure ht _)

theorem trace_complPosPart (s t : ℝ) : (complPosPart s t).trace = ((2 * s + 2 * t : ℝ) : ℂ) := by
  simp [complPosPart, Matrix.trace, Fin.sum_univ_four, pure_apply]
  ring

theorem trace_complNegPart (s t : ℝ) : (complNegPart s t).trace = ((2 * s + 2 * t : ℝ) : ℂ) := by
  simp [complNegPart, Matrix.trace, Fin.sum_univ_four, pure_apply]
  ring

/-- The complement certificate for a Pauli family with real weights `c`:
`C(|0⟩⟨0|) - C(|1⟩⟨1|) = P - N` with `s = c₀ c₃`, `t = c₁ c₂`. -/
theorem complMap_pauli_basis_sub (c : Fin 4 → ℝ) :
    complMap (fun k => ((c k : ℝ) : ℂ) • pauli k) (pure ![1, 0]) -
        complMap (fun k => ((c k : ℝ) : ℂ) • pauli k) (pure ![0, 1]) =
      complPosPart (c 0 * c 3) (c 1 * c 2) - complNegPart (c 0 * c 3) (c 1 * c 2) := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [complMap, complPosPart, complNegPart, pure_apply, pauli, Matrix.trace, Fin.sum_univ_two,
      mul_apply, conjTranspose_apply] <;>
    ring_nf

/-- The complement certificate for `D_p`: `s = √(1 - p) √(p/3)`, `t = p/3`. -/
theorem complMap_basis_sub {p : ℝ} (h0 : 0 ≤ p) :
    complMap (depolarizing p) (pure ![1, 0]) - complMap (depolarizing p) (pure ![0, 1]) =
      complPosPart (Real.sqrt (1 - p) * Real.sqrt (p / 3)) (p / 3) -
        complNegPart (Real.sqrt (1 - p) * Real.sqrt (p / 3)) (p / 3) := by
  have h := complMap_pauli_basis_sub (fun k => Real.sqrt (depolWeight p k))
  have ht : Real.sqrt (depolWeight p 1) * Real.sqrt (depolWeight p 2) = p / 3 := by
    exact Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ p / 3)
  beta_reduce at h
  rw [ht] at h
  exact h

/-- `D_p(|0⟩⟨0|) - D_p(|1⟩⟨1|)` has diagonal `(η, -η)`, `η = 1 - 4p/3`. -/
theorem krausMap_basis_sub_diag {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (krausMap (depolarizing p) (pure ![1, 0]) - krausMap (depolarizing p) (pure ![0, 1])) 0 0 =
      ((1 - 4 * p / 3 : ℝ) : ℂ) ∧
    (krausMap (depolarizing p) (pure ![1, 0]) - krausMap (depolarizing p) (pure ![0, 1])) 1 1 =
      -((1 - 4 * p / 3 : ℝ) : ℂ) := by
  rw [krausMap_depolarizing h0 h1, krausMap_depolarizing h0 h1]
  constructor <;>
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, pure_apply] <;>
    simp [pauli] <;> ring

/-- No positive trace-preserving map simulates `D_p` from its Kraus complement, for every
`p ∈ [0, 1/4)`. -/
theorem not_positive_simulator {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1 / 4)
    (A : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hpos : ∀ Y : Matrix (Fin 4) (Fin 4) ℂ, Y.PosSemidef → (A Y).PosSemidef)
    (htp : ∀ Y : Matrix (Fin 4) (Fin 4) ℂ, (A Y).trace = Y.trace) :
    ¬ ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      krausMap (depolarizing p) ρ = A (complMap (depolarizing p) ρ) := by
  intro hsim
  have hp1 : p ≤ 1 := by linarith
  set s : ℝ := Real.sqrt (1 - p) * Real.sqrt (p / 3) with hs_def
  have key : krausMap (depolarizing p) (pure ![1, 0]) - krausMap (depolarizing p) (pure ![0, 1]) =
      A (complPosPart s (p / 3)) - A (complNegPart s (p / 3)) := by
    rw [hsim, hsim, ← map_sub, complMap_basis_sub h0, map_sub]
  obtain ⟨d0, d1⟩ := krausMap_basis_sub_diag h0 hp1
  rw [key] at d0 d1
  have hs0 : 0 ≤ s := by positivity
  have hP := hpos _ (complPosPart_posSemidef hs0 (by positivity : (0 : ℝ) ≤ p / 3))
  have hN := hpos _ (complNegPart_posSemidef hs0 (by positivity : (0 : ℝ) ≤ p / 3))
  have tP := htp (complPosPart s (p / 3))
  rw [trace_complPosPart] at tP
  have e0 : (A (complPosPart s (p / 3)) 0 0).re - (A (complNegPart s (p / 3)) 0 0).re =
      1 - 4 * p / 3 := by
    have := congrArg Complex.re d0
    simpa [Matrix.sub_apply] using this
  have eT : (A (complPosPart s (p / 3)) 0 0).re + (A (complPosPart s (p / 3)) 1 1).re =
      2 * s + 2 * (p / 3) := by
    have := congrArg Complex.re tP
    simpa [trace, Fin.sum_univ_two] using this
  have nN : 0 ≤ (A (complNegPart s (p / 3)) 0 0).re :=
    (Complex.le_def.mp (hN.diag_nonneg (i := 0))).1
  have nP : 0 ≤ (A (complPosPart s (p / 3)) 1 1).re :=
    (Complex.le_def.mp (hP.diag_nonneg (i := 1))).1
  have hs2 : s * s = (1 - p) * (p / 3) := by
    rw [hs_def, mul_mul_mul_comm, Real.mul_self_sqrt (by linarith),
      Real.mul_self_sqrt (by positivity)]
  have hle : 1 - 2 * p ≤ 2 * s := by linarith
  have hpos' : 0 ≤ 1 - 2 * p := by linarith
  have hsq := mul_self_le_mul_self hpos' hle
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - 4 * p) (by linarith : (0 : ℝ) < 3 - 4 * p)]

/-- The replacement map `Y ↦ (tr Y / 2) 1`. -/
noncomputable def replaceHalf : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.traceLinearMap (Fin 4) ℂ ℂ).smulRight ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Satisfiability witness of the negated predicate: at `p = 3/4` the replacement map is a
positive trace-preserving simulator of `D_{3/4}` from its complement. -/
theorem positiveSimulator_threeQuarter :
    ∃ A : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      (∀ Y : Matrix (Fin 4) (Fin 4) ℂ, Y.PosSemidef → (A Y).PosSemidef) ∧
      (∀ Y : Matrix (Fin 4) (Fin 4) ℂ, (A Y).trace = Y.trace) ∧
      ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
        krausMap (depolarizing (3 / 4)) ρ = A (complMap (depolarizing (3 / 4)) ρ) := by
  refine ⟨replaceHalf, ?_, ?_, ?_⟩
  · intro Y hY
    simp only [replaceHalf, LinearMap.smulRight_apply, traceLinearMap_apply]
    exact (PosSemidef.one.smul (by norm_num [Complex.le_def])).smul hY.trace_nonneg
  · intro Y
    simp [replaceHalf, trace_smul, trace_one]
  · intro ρ
    have ht : (complMap (depolarizing (3 / 4)) ρ).trace = ρ.trace := by
      rw [trace_complMap]
      exact trace_krausMap (depolarizing_isTracePreserving (by norm_num) (by norm_num)) ρ
    simp only [replaceHalf, LinearMap.smulRight_apply, traceLinearMap_apply, ht, smul_smul,
      krausMap_depolarizing_three_quarters]
    congr 1
    ring

end DepolarizingThreshold
