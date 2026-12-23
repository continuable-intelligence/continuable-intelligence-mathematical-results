import DepolarizingThreshold.PairLaw

/-! The twirl closure of the Schwarz test.

The symmetrized Schwarz test is closed under convex mixtures of channels (`schwarzTest_mixKraus`):
with `Yᵢ = Φᵢ(L)` and `Ȳ = ∑ tᵢ Yᵢ`, operator convexity of `X ↦ X Xᴴ` reads
`∑ tᵢ Yᵢ Yᵢᴴ - Ȳ Ȳᴴ = ∑ tᵢ (Yᵢ - Ȳ)(Yᵢ - Ȳ)ᴴ`. With closure under unitary encoding and decoding
(`schwarzTest_comp`), the Pauli twirl `N ↦ (1/4) ∑_c σ_c N(σ_c · σ_c) σ_c` keeps the test
(`schwarzTest_pauliTwirl`), and the twirl is Pauli diagonal with eigenvalues the Bloch diagonal
`μ_a = (1/2) Re tr(σ_a Φ(σ_a))` (`adjointMap_pauliTwirl_pauli`). So a code over `m` uses of `D_p`
whose Bloch diagonal leaves the disk of the pair law refutes `CodeSchwarzTest p`
(`not_codeSchwarzTest_of_bloch`), whatever its effective map; Bloch witnesses arbitrarily close
below `1/4` refute `CodeSchwarzTest` on all of `[0, 1/4)`
(`forall_not_codeSchwarzTest_of_blochWitness`, through `codeSchwarzTest_mono`). This refutes the
code test on an interval, never `Statement`. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

/-! ### Convex mixtures -/

section Mixture

variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype β]

/-- The Kraus family of the mixture `∑ᵢ tᵢ Kᵢ`: the operator of `(i, k)` is `√tᵢ Kᵢ k`. -/
noncomputable def mixKraus (t : ι → ℝ) (K : ι → κ → Matrix β α ℂ) : ι × κ → Matrix β α ℂ :=
  fun ik => ((Real.sqrt (t ik.1) : ℝ) : ℂ) • K ik.1 ik.2

theorem adjointMap_mixKraus {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (K : ι → κ → Matrix β α ℂ)
    (X : Matrix β β ℂ) :
    adjointMap (mixKraus t K) X = ∑ i, (t i : ℂ) • adjointMap (K i) X := by
  simp only [adjointMap, mixKraus, Fintype.sum_prod_type, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ht i)]

/-- Operator convexity of `X ↦ X Xᴴ` in the form used by the test. -/
theorem mix_identity [Fintype α] (t : ι → ℝ) (h1 : ∑ i, t i = 1) (A Y : ι → Matrix α α ℂ) :
    ∑ i, (t i : ℂ) • A i - (2 : ℂ) • ((∑ i, (t i : ℂ) • Y i) * (∑ i, (t i : ℂ) • Y i)ᴴ) =
      ∑ i, (t i : ℂ) • (A i - (2 : ℂ) • (Y i * (Y i)ᴴ)) +
        (2 : ℂ) • ∑ i, (t i : ℂ) • ((Y i - ∑ j, (t j : ℂ) • Y j) *
          (Y i - ∑ j, (t j : ℂ) • Y j)ᴴ) := by
  set Yb := ∑ j, (t j : ℂ) • Y j with hYb
  have hc : Ybᴴ = ∑ i, (t i : ℂ) • (Y i)ᴴ := by
    simp only [hYb, conjTranspose_sum, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  have a1 : ∑ i, (t i : ℂ) • (Y i * Ybᴴ) = Yb * Ybᴴ := by
    rw [hYb, Finset.sum_mul]
    simp only [Matrix.smul_mul]
  have a2 : ∑ i, (t i : ℂ) • (Yb * (Y i)ᴴ) = Yb * Ybᴴ := by
    rw [hc, Finset.mul_sum]
    simp only [Matrix.mul_smul]
  have a3 : ∑ i, (t i : ℂ) • (Yb * Ybᴴ) = Yb * Ybᴴ := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, h1, Complex.ofReal_one, one_smul]
  have e1 : ∑ i, (t i : ℂ) • ((Y i - Yb) * (Y i - Yb)ᴴ) =
      ∑ i, (t i : ℂ) • (Y i * (Y i)ᴴ) - Yb * Ybᴴ := by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, smul_sub,
      Finset.sum_sub_distrib, a1, a2, a3]
    abel
  rw [e1]
  simp only [smul_sub, Finset.sum_sub_distrib, smul_comm _ (2 : ℂ), ← Finset.smul_sum]
  abel

/-- Convex mixtures of maps passing the test pass it. -/
theorem schwarzTest_mixKraus [Fintype α] {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (h1 : ∑ i, t i = 1)
    {K : ι → κ → Matrix β α ℂ} (hK : ∀ i, SchwarzTest (K i)) : SchwarzTest (mixKraus t K) := by
  intro L
  rw [adjointMap_mixKraus ht, adjointMap_mixKraus ht, mix_identity t h1]
  have ht' : ∀ i, (0 : ℂ) ≤ (t i : ℂ) := fun i => Complex.zero_le_real.mpr (ht i)
  exact (posSemidef_sum _ fun i _ => (hK i L).smul (ht' i)).add
    ((posSemidef_sum _ fun i _ => (posSemidef_self_mul_conjTranspose _).smul (ht' i)).smul
      (by norm_num))

end Mixture

/-! ### The Pauli twirl -/

/-- The one-operator Kraus family of the unitary channel `ρ ↦ U ρ Uᴴ`. -/
def unitaryKraus (U : Matrix (Fin 2) (Fin 2) ℂ) : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ => U

theorem isTracePreserving_unitaryKraus_pauli (c : Fin 4) :
    IsTracePreserving (unitaryKraus (pauli c)) := by
  simp [IsTracePreserving, unitaryKraus, pauli_conjTranspose, pauli_mul_self]

theorem adjointMap_unitaryKraus_pauli (c : Fin 4) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap (unitaryKraus (pauli c)) X = pauli c * X * pauli c := by
  simp [adjointMap, unitaryKraus, pauli_conjTranspose]

section Twirl

variable {κ : Type*} [Fintype κ]

/-- The Pauli twirl `N ↦ (1/4) ∑_c σ_c N(σ_c · σ_c) σ_c` of a qubit map. -/
noncomputable def pauliTwirl (K : κ → Matrix (Fin 2) (Fin 2) ℂ) :
    Fin 4 × (Unit × (κ × Unit)) → Matrix (Fin 2) (Fin 2) ℂ :=
  mixKraus (fun _ : Fin 4 => (1 / 4 : ℝ))
    (fun c => comp (unitaryKraus (pauli c)) (comp K (unitaryKraus (pauli c))))

/-- Case (iii): the Pauli twirl keeps the test. -/
theorem schwarzTest_pauliTwirl {K : κ → Matrix (Fin 2) (Fin 2) ℂ} (hK : SchwarzTest K) :
    SchwarzTest (pauliTwirl K) :=
  schwarzTest_mixKraus (fun _ => by norm_num) (by simp) fun c =>
    schwarzTest_comp (isTracePreserving_unitaryKraus_pauli c) hK
      (isTracePreserving_unitaryKraus_pauli c)

theorem adjointMap_pauliTwirl (K : κ → Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap (pauliTwirl K) X =
      ∑ c, ((1 / 4 : ℝ) : ℂ) • (pauli c * adjointMap K (pauli c * X * pauli c) * pauli c) := by
  rw [pauliTwirl, adjointMap_mixKraus (fun _ => by norm_num)]
  simp only [adjointMap_comp, adjointMap_unitaryKraus_pauli]

end Twirl

/-! ### The twirl is Pauli diagonal -/

/-- `σ_c σ_a σ_c = s(c, a) σ_a` (from `pauli_mul_comm`). -/
theorem pauli_conj (c a : Fin 4) :
    pauli c * pauli a * pauli c = ((pauliSign c a : ℝ) : ℂ) • pauli a := by
  rw [pauli_mul_comm a c, Matrix.smul_mul, Matrix.mul_assoc, pauli_mul_self, Matrix.mul_one,
    pauliSign_symm]

/-- The signed Pauli average picks the `σ_a` coordinate: `(1/4) ∑_c s(c, a) σ_c Y σ_c =
(1/2) tr(σ_a Y) σ_a`. -/
theorem pauli_avg (a : Fin 4) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ c, (((1 / 4 : ℝ) : ℂ) * ((pauliSign c a : ℝ) : ℂ)) • (pauli c * Y * pauli c) =
      ((1 / 2 : ℂ) * (pauli a * Y).trace) • pauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, pauli, pauliSign, mul_apply, Fin.sum_univ_two, trace, vecMul,
      dotProduct] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

section Bloch

variable {κ : Type*} [Fintype κ]

/-- The Bloch diagonal `μ_a = (1/2) Re tr(σ_a Φ(σ_a))` of a qubit map. -/
noncomputable def blochDiag (K : κ → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ((pauli a * adjointMap K (pauli a)).trace).re

theorem blochDiag_ofReal (K : κ → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 4) :
    ((blochDiag K a : ℝ) : ℂ) = (1 / 2 : ℂ) * (pauli a * adjointMap K (pauli a)).trace := by
  have hs : star ((pauli a * adjointMap K (pauli a)).trace) =
      (pauli a * adjointMap K (pauli a)).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, ← adjointMap_conjTranspose, pauli_conjTranspose,
      trace_mul_comm]
  have hr := Complex.conj_eq_iff_re.mp hs
  rw [blochDiag, Complex.ofReal_mul, hr]
  push_cast
  ring

/-- The twirl is Pauli diagonal with the Bloch diagonal as eigenvalues. -/
theorem adjointMap_pauliTwirl_pauli (K : κ → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 4) :
    adjointMap (pauliTwirl K) (pauli a) = (blochDiag K a : ℂ) • pauli a := by
  rw [adjointMap_pauliTwirl, blochDiag_ofReal, ← pauli_avg]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pauli_conj, adjointMap_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

/-- A Pauli-diagonal map has its eigenvalues as Bloch diagonal. -/
theorem blochDiag_of_pauli {K : κ → Matrix (Fin 2) (Fin 2) ℂ} {lam : Fin 4 → ℝ}
    (hK : ∀ c, adjointMap K (pauli c) = (lam c : ℂ) • pauli c) (a : Fin 4) :
    blochDiag K a = lam a := by
  rw [blochDiag, hK, Matrix.mul_smul, pauli_mul_self, trace_smul, trace_one]
  simp
  ring

end Bloch

/-! ### The code test refuted through the Bloch diagonal -/

/-- Consumer of the twirl closure: a code over `m` uses of `D_p` whose Bloch diagonal leaves the
disk of the pair law, `μ_b² < 1 < μ_a² + μ_b²`, refutes `CodeSchwarzTest p`. -/
theorem not_codeSchwarzTest_of_bloch {p : ℝ} {m r s : ℕ}
    {E : Fin r → Matrix (Fin m → Fin 2) (Fin 2) ℂ}
    {D : Fin s → Matrix (Fin 2) (Fin m → Fin 2) ℂ} (hE : IsTracePreserving E)
    (hD : IsTracePreserving D) {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hlb : blochDiag (comp D (comp (krausPow (depolarizing p) m) E)) b ^ 2 < 1)
    (hpair : 1 < blochDiag (comp D (comp (krausPow (depolarizing p) m) E)) a ^ 2 +
      blochDiag (comp D (comp (krausPow (depolarizing p) m) E)) b ^ 2) :
    ¬ CodeSchwarzTest p := fun h =>
  not_schwarzTest_of_pauli_pair _ (adjointMap_pauliTwirl_pauli _) ha hb hab hlb hpair
    (schwarzTest_pauliTwirl (h m r s E D hE hD))

/-- A Bloch witness at noise `p`: a code over `m` uses of `D_p` whose Bloch diagonal leaves the
disk of the pair law. It contains `CodeWitness p` (`blochWitness_of_codeWitness`). -/
def BlochWitness (p : ℝ) : Prop :=
  ∃ (m r s : ℕ) (E : Fin r → Matrix (Fin m → Fin 2) (Fin 2) ℂ)
    (D : Fin s → Matrix (Fin 2) (Fin m → Fin 2) ℂ) (a b : Fin 4),
    IsTracePreserving E ∧ IsTracePreserving D ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      blochDiag (comp D (comp (krausPow (depolarizing p) m) E)) b ^ 2 < 1 ∧
      1 < blochDiag (comp D (comp (krausPow (depolarizing p) m) E)) a ^ 2 +
        blochDiag (comp D (comp (krausPow (depolarizing p) m) E)) b ^ 2

theorem not_codeSchwarzTest_of_blochWitness {p : ℝ} (h : BlochWitness p) : ¬ CodeSchwarzTest p := by
  obtain ⟨m, r, s, E, D, a, b, hE, hD, ha, hb, hab, hlb, hpair⟩ := h
  exact not_codeSchwarzTest_of_bloch hE hD ha hb hab hlb hpair

/-- Bloch witnesses arbitrarily close below `1/4` refute `CodeSchwarzTest` on all of `[0, 1/4)`
(by `codeSchwarzTest_mono`). The hypothesis is the subject of the implication, not a premise. -/
theorem forall_not_codeSchwarzTest_of_blochWitness
    (h : ∀ δ : ℝ, 0 < δ → ∃ p : ℝ, 1 / 4 - δ < p ∧ p < 1 / 4 ∧ BlochWitness p) :
    ∀ p₀ : ℝ, 0 ≤ p₀ → p₀ < 1 / 4 → ¬ CodeSchwarzTest p₀ := by
  intro p₀ h0 h1 hC
  obtain ⟨p, hp1, hp2, hw⟩ := h (1 / 4 - p₀) (by linarith)
  exact not_codeSchwarzTest_of_blochWitness hw
    (codeSchwarzTest_mono h0 (by linarith) (by linarith) hC)

theorem blochWitness_of_codeWitness {p : ℝ} (h : CodeWitness p) : BlochWitness p := by
  obtain ⟨m, r, s, E, D, lam, a, b, hE, hD, hK, ha, hb, hab, hlb, hpair⟩ := h
  refine ⟨m, r, s, E, D, a, b, hE, hD, ha, hb, hab, ?_, ?_⟩
  · rwa [blochDiag_of_pauli hK]
  · rwa [blochDiag_of_pauli hK, blochDiag_of_pauli hK]

/-- Satisfiability witness of `BlochWitness` and of the hypotheses of
`not_codeSchwarzTest_of_bloch`: the trivial code at `p = 1/5` (`codeWitness_one_fifth`). -/
theorem blochWitness_one_fifth : BlochWitness (1 / 5) :=
  blochWitness_of_codeWitness codeWitness_one_fifth

/-- Satisfiability witness of the hypotheses of `schwarzTest_mixKraus` and `schwarzTest_pauliTwirl`:
the twirl of `D_{1/4}`. -/
theorem schwarzTest_pauliTwirl_witness : SchwarzTest (pauliTwirl (depolarizing (1 / 4))) :=
  schwarzTest_pauliTwirl schwarzTest_of_pauli_pair_witness

end DepolarizingThreshold
