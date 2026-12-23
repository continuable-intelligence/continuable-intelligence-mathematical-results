import DepolarizingThreshold.SchwarzBridge

/-! The reachable-set law of the parity cone, and its converse bridge to the Schwarz test.

The least family of pairs containing `(E_1, W_1)` and closed under the transfer step is the set of
reachable pairs `(E_m, W_m)` (`evenPart`, `oddPart`). Hence `HasParityCone p₀` holds exactly when
`(E_m - J) ∘ G_ρ` is positive for every `m` and every state `ρ`
(`hasParityCone_iff_reachable`): a parity cone at `p₀` needs only the right side there. The helper
`trace_mul_nonneg_of_posSemidef` (`0 ≤ tr(ρ Δ)` for two positive semidefinite matrices) serves the
converse bridge: the Schwarz test of `D_p^{⊗m}` makes `T_m ∘ G_ρ` positive
(`posSemidef_multiplier_of_schwarzTest`, with `G_ρ` and `T_m` symmetric), and for `η = 1 - 4p/3 ≠ 0`
the congruence by `diag(1/c_m)` gives back `(E_m - J) ∘ G_ρ` (`posSemidef_parity_of_multiplier`). So
for `0 ≤ p₀ ≤ 1`, `p₀ ≠ 3/4`, the law `HasParityCone p₀` is exactly the Schwarz test of every tensor
power (`hasParityCone_iff_schwarzTest`); at `p₀ = 1/4` both sides hold (`hasParityCone_quarter`).

The symmetric violation lemma: a qubit map with Pauli eigenvalues `λ` fails the Schwarz test when
two distinct non-identity eigenvalues satisfy `λ_b² < 1 < λ_a² + λ_b²`
(`not_schwarzTest_of_pauli_pair`; test operator `σ_a + i t σ_b`, test projection `(1 - H)/2` with
`H = i σ_a σ_b`). -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder MatrixOrder

namespace DepolarizingThreshold

theorem hasParityCone_iff_reachable {p₀ : ℝ} :
    HasParityCone p₀ ↔ ∀ (m : ℕ) (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ), ρ.PosSemidef →
      (((evenPart (depolSiteB (1 - 4 * p₀ / 3)) pauliSign m - of fun _ _ => 1).map
        ((↑) : ℝ → ℂ)) ⊙ pauliGram ρ).PosSemidef := by
  set B := depolSiteB (1 - 4 * p₀ / 3)
  constructor
  · rintro ⟨C⟩ m ρ hρ
    have hK : ∀ m : ℕ,
        C.K (m + 1) (evenPart B pauliSign (m + 1)) (oddPart B pauliSign (m + 1)) := by
      intro m
      induction m with
      | zero => exact C.base
      | succ m ih =>
        rw [evenPart_succ B pauliSign (m + 1), oddPart_succ B pauliSign (m + 1)]
        exact C.step _ _ _ ih
    cases m with
    | zero =>
      rw [evenPart_zero, sub_self]
      simpa using (PosSemidef.zero : (0 : Matrix (Fin 0 → Fin 4) (Fin 0 → Fin 4) ℂ).PosSemidef)
    | succ m => exact C.pos _ _ _ (hK m) ρ hρ
  · intro h
    exact ⟨{ K := fun m E W => E = evenPart B pauliSign m ∧ W = oddPart B pauliSign m
             base := ⟨rfl, rfl⟩
             step := by
               rintro m E W ⟨rfl, rfl⟩
               exact ⟨(evenPart_succ B pauliSign m).symm, (oddPart_succ B pauliSign m).symm⟩
             pos := by
               rintro m E W ⟨rfl, rfl⟩ ρ hρ
               exact h m ρ hρ }⟩

theorem trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n] {ρ Δ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hΔ : Δ.PosSemidef) : 0 ≤ (ρ * Δ).trace := by
  classical
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [star_eq_conjTranspose, Matrix.mul_assoc, trace_mul_comm]
  exact (hΔ.mul_mul_conjTranspose_same R).trace_nonneg

/-- (i) For Hermitian `ρ`, the Pauli Gram matrix is Hermitian: `star G(Q, P) = G(P, Q)`. -/
theorem pauliGram_apply_swap {m : ℕ} {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ}
    (hρ : ρ.IsHermitian) (P Q : Fin m → Fin 4) :
    star (pauliGram ρ Q P) = pauliGram ρ P Q := by
  simp only [pauliGram, of_apply]
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, pauliStr_conjTranspose,
    pauliStr_conjTranspose, hρ.eq]
  exact trace_mul_comm _ _

theorem strProd_symm {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : ∀ a b, X a b = X b a) (m : ℕ)
    (P Q : Fin m → Fin 4) : strProd X m P Q = strProd X m Q P := by
  simp only [strProd, of_apply, hX]

theorem depolSiteA_symm (η : ℝ) (a b : Fin 4) : depolSiteA η a b = depolSiteA η b a := by
  simp only [depolSiteA, of_apply, eq_comm]

theorem pauliSign_symm (a b : Fin 4) : pauliSign a b = pauliSign b a := by
  simp only [pauliSign, of_apply, eq_comm, or_left_comm]

/-- (ii) The multiplier `T_m` of `D_p` is symmetric. -/
theorem depolMultiplier_swap (p : ℝ) (m : ℕ) (P Q : Fin m → Fin 4) :
    depolMultiplier p m P Q = depolMultiplier p m Q P := by
  have hA := depolSiteA_symm (1 - 4 * p / 3)
  have hAS : ∀ a b, (depolSiteA (1 - 4 * p / 3) ⊙ pauliSign) a b =
      (depolSiteA (1 - 4 * p / 3) ⊙ pauliSign) b a := by
    intro a b
    simp only [hadamard_apply, hA a b, pauliSign_symm a b]
  simp only [depolMultiplier, schwarzMultiplier, of_apply]
  rw [strProd_symm hA m P Q, strProd_symm hAS m P Q]
  congr 1
  exact Finset.prod_congr rfl fun i _ => mul_comm _ _

/-- (iii) The Schwarz test of `D_p^{⊗m}` makes `T_m ∘ G_ρ` positive for every state `ρ`. -/
theorem posSemidef_multiplier_of_schwarzTest {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {m : ℕ}
    (hTS : SchwarzTest (krausPow (depolarizing p) m))
    {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    (((depolMultiplier p m).map ((↑) : ℝ → ℂ)) ⊙ pauliGram ρ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext P Q
    simp only [conjTranspose_apply, hadamard_apply, map_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    rw [← Complex.star_def, pauliGram_apply_swap hρ.isHermitian, depolMultiplier_swap]
  · have htr := trace_mul_nonneg_of_posSemidef hρ (hTS (∑ P, star v P • pauliStr P))
    rw [trace_schwarz_pauliSum h0 h1] at htr
    have hs : star v ⬝ᵥ ((((depolMultiplier p m).map ((↑) : ℝ → ℂ)) ⊙ pauliGram ρ) *ᵥ v) =
        ∑ P, ∑ Q, star v P * ((((depolMultiplier p m).map ((↑) : ℝ → ℂ)) ⊙ pauliGram ρ) P Q) *
          star (star v Q) := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_star, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
      ring
    rw [hs]
    calc (0 : ℂ) ≤ (1 / 2 : ℂ) * (2 * ∑ P, ∑ Q, star v P *
          ((((depolMultiplier p m).map ((↑) : ℝ → ℂ)) ⊙ pauliGram ρ) P Q) * star (star v Q)) :=
          mul_nonneg (by simp) htr
      _ = _ := by ring

/-- (iv) For `η = 1 - 4p/3 ≠ 0`, positivity passes back from `T_m ∘ G` to `(E_m - J) ∘ G`
(congruence by `diag(1/c_m)`). -/
theorem posSemidef_parity_of_multiplier {p : ℝ} (hη : (1 - 4 * p / 3 : ℝ) ≠ 0) (m : ℕ)
    (G : Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℂ)
    (h : (((depolMultiplier p m).map ((↑) : ℝ → ℂ)) ⊙ G).PosSemidef) :
    (((evenPart (depolSiteB (1 - 4 * p / 3)) pauliSign m - of fun _ _ => 1).map
      ((↑) : ℝ → ℂ)) ⊙ G).PosSemidef := by
  set d : (Fin m → Fin 4) → ℂ := fun P => ((∏ i, depolSiteC (1 - 4 * p / 3) (P i))⁻¹ : ℝ)
    with hd
  have hc : ∀ P : Fin m → Fin 4, (∏ i, depolSiteC (1 - 4 * p / 3) (P i)) ≠ 0 := fun P =>
    Finset.prod_ne_zero_iff.mpr fun i _ => depolSiteC_ne_zero hη (P i)
  have hT : ∀ P Q : Fin m → Fin 4, depolMultiplier p m P Q =
      (∏ i, depolSiteC (1 - 4 * p / 3) (P i)) * (∏ i, depolSiteC (1 - 4 * p / 3) (Q i)) *
        (evenPart (depolSiteB (1 - 4 * p / 3)) pauliSign m P Q - 1) := fun P Q =>
    depol_schwarzMultiplier_eq hη m P Q
  have e : ((evenPart (depolSiteB (1 - 4 * p / 3)) pauliSign m - of fun _ _ => 1).map
      ((↑) : ℝ → ℂ)) ⊙ G =
      (diagonal d)ᴴ * (((depolMultiplier p m).map ((↑) : ℝ → ℂ)) ⊙ G) * diagonal d := by
    ext P Q
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    simp only [hadamard_apply, map_apply, Matrix.sub_apply, of_apply, hT, hd, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal]
    generalize (1 - 4 * p / 3 : ℝ) = η at hc ⊢
    have hP : ((∏ i, depolSiteC η (P i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc P
    have hQ : ((∏ i, depolSiteC η (Q i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc Q
    push_cast at hP hQ ⊢
    field_simp
  rw [e]
  exact h.conjTranspose_mul_mul_same _

/-- The converse bridge: for `0 ≤ p₀ ≤ 1`, `p₀ ≠ 3/4`, the parity cone exists at `p₀` exactly
when every tensor power of `D_{p₀}` passes the Schwarz test. -/
theorem hasParityCone_iff_schwarzTest {p₀ : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ ≤ 1) (h34 : p₀ ≠ 3 / 4) :
    HasParityCone p₀ ↔ ∀ m : ℕ, SchwarzTest (krausPow (depolarizing p₀) m) := by
  have hη : (1 - 4 * p₀ / 3 : ℝ) ≠ 0 := by
    intro h
    apply h34
    linarith
  rw [hasParityCone_iff_reachable]
  constructor
  · intro hE m
    exact schwarzTest_of_multiplier h0 h1 fun ρ hρ =>
      posSemidef_multiplier_of_parity _ pauliSign (depolSiteA_eq hη) m _ (hE m ρ hρ)
  · intro hTS m ρ hρ
    exact posSemidef_parity_of_multiplier hη m _
      (posSemidef_multiplier_of_schwarzTest h0 h1 (hTS m) hρ)

/-- Satisfiability witness of the hypotheses of `hasParityCone_iff_schwarzTest`: at `p₀ = 1/4` both
sides hold, so the parity cone exists there. -/
theorem hasParityCone_quarter : HasParityCone (1 / 4) :=
  (hasParityCone_iff_schwarzTest (by norm_num) (by norm_num) (by norm_num)).mpr schwarzTest_quarter

section PauliPair

variable {κ : Type*} [Fintype κ] {K : κ → Matrix (Fin 2) (Fin 2) ℂ}

theorem pauli_zero : pauli 0 = 1 := rfl

theorem pauli_anticomm {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    pauli b * pauli a = -(pauli a * pauli b) := by
  rw [pauli_mul_comm a b]
  have hs : pauliSign a b = -1 := by simp [pauliSign, ha, hb, hab]
  rw [hs]
  simp

/-- The trace form of the Schwarz test on `L = σ_a + i t σ_b`, tested against the projection
`(1 - H)/2`, `H = i σ_a σ_b`: for a map with Pauli eigenvalues `λ`,
`0 ≤ λ_0 (1 + t²) - λ_a² - t² λ_b² - 2 t λ_a λ_b`. -/
theorem schwarzTest_pauli_pair_le (lam : Fin 4 → ℝ)
    (hK : ∀ a, adjointMap K (pauli a) = (lam a : ℂ) • pauli a)
    {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hS : SchwarzTest K) (t : ℝ) :
    0 ≤ lam 0 * (1 + t ^ 2) - lam a ^ 2 - t ^ 2 * lam b ^ 2 - 2 * t * lam a * lam b := by
  set P := pauli a with hPdef
  set Q := pauli b with hQdef
  have hPP : P * P = 1 := pauli_mul_self a
  have hQQ : Q * Q = 1 := pauli_mul_self b
  have hQP : Q * P = -(P * Q) := pauli_anticomm ha hb hab
  have hPh : Pᴴ = P := pauli_conjTranspose a
  have hQh : Qᴴ = Q := pauli_conjTranspose b
  have hK0 : adjointMap K 1 = (lam 0 : ℂ) • 1 := hK 0
  have hKP : adjointMap K P = (lam a : ℂ) • P := hK a
  have hKQ : adjointMap K Q = (lam b : ℂ) • Q := hK b
  have htr : (P * Q).trace = 0 := by
    rw [hPdef, hQdef, trace_pauli_mul, if_neg hab]
  set H : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (P * Q) with hH
  have hPQPQ : P * Q * (P * Q) = -1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQP, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc, hQQ, Matrix.mul_one, hPP]
  have hHH : H * H = 1 := by
    rw [hH, smul_mul_smul_comm, hPQPQ, Complex.I_mul_I]
    simp
  set L : Matrix (Fin 2) (Fin 2) ℂ := P + ((t : ℂ) * Complex.I) • Q with hL
  have hLh : Lᴴ = P - ((t : ℂ) * Complex.I) • Q := by
    rw [hL, conjTranspose_add, conjTranspose_smul, hPh, hQh, sub_eq_add_neg, ← neg_smul]
    congr 2
    simp [Complex.conj_ofReal]
  have hsum : L * Lᴴ + Lᴴ * L = ((2 * (1 + t ^ 2) : ℝ) : ℂ) • 1 := by
    rw [hLh, hL]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, hPP, hQQ, hQP]
    match_scalars <;> ring_nf
    simp [Complex.I_sq]
  have hPhi : adjointMap K L = (lam a : ℂ) • P + ((t : ℂ) * Complex.I * lam b) • Q := by
    rw [hL, adjointMap_add, adjointMap_smul, hKP, hKQ, smul_smul]
  have hPhih : (adjointMap K L)ᴴ = (lam a : ℂ) • P - ((t : ℂ) * Complex.I * lam b) • Q := by
    rw [hPhi, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hPh, hQh,
      sub_eq_add_neg, ← neg_smul]
    congr 2
    · simp [Complex.conj_ofReal]
    · simp [Complex.conj_ofReal]
  have hX : adjointMap K (L * Lᴴ + Lᴴ * L) -
      (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ) =
      ((2 * (1 + t ^ 2) * lam 0 - 2 * (lam a ^ 2 + t ^ 2 * lam b ^ 2) : ℝ) : ℂ) • 1 +
        ((4 * t * lam a * lam b : ℝ) : ℂ) • H := by
    rw [hsum, adjointMap_smul, hK0, hPhih, hPhi, hH]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hPP, hQQ, hQP]
    match_scalars
    · ring_nf
      simp [Complex.I_sq]
      ring
    · ring
  have hΔ : (1 - H)ᴴ * (1 - H) = (2 : ℂ) • (1 - H) := by
    have hHh : Hᴴ = H := by
      rw [hH, conjTranspose_smul, conjTranspose_mul, hPh, hQh, hQP, smul_neg, ← neg_smul]
      congr 1
      simp
    rw [conjTranspose_sub, conjTranspose_one, hHh]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hHH]
    module
  have hpos := trace_mul_nonneg_of_posSemidef (hS L) (posSemidef_conjTranspose_mul_self (1 - H))
  rw [hX, hΔ] at hpos
  have htrH : H.trace = 0 := by
    rw [hH, trace_smul, htr, smul_zero]
  have hval : ((((2 * (1 + t ^ 2) * lam 0 - 2 * (lam a ^ 2 + t ^ 2 * lam b ^ 2) : ℝ) : ℂ) • 1 +
        ((4 * t * lam a * lam b : ℝ) : ℂ) • H) * ((2 : ℂ) • (1 - H))).trace =
      ((8 * (lam 0 * (1 + t ^ 2) - lam a ^ 2 - t ^ 2 * lam b ^ 2 - 2 * t * lam a * lam b) : ℝ) :
        ℂ) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hHH, trace_add, trace_sub, trace_smul,
      trace_one, htrH, smul_eq_mul]
    simp only [Fintype.card_fin]
    push_cast
    ring
  rw [hval] at hpos
  have h8 := Complex.zero_le_real.mp hpos
  linarith

/-- The symmetric violation lemma: a qubit map with Pauli eigenvalues `λ` fails the Schwarz
test as soon as two distinct non-identity eigenvalues satisfy `λ_b² < 1 < λ_a² + λ_b²`. -/
theorem not_schwarzTest_of_pauli_pair (lam : Fin 4 → ℝ)
    (hK : ∀ a, adjointMap K (pauli a) = (lam a : ℂ) • pauli a)
    {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hlb : lam b ^ 2 < 1)
    (hpair : 1 < lam a ^ 2 + lam b ^ 2) : ¬ SchwarzTest K := by
  intro hS
  by_cases h0 : 1 < lam 0
  · have h := (hS 1).trace_nonneg
    have hK0 : adjointMap K 1 = (lam 0 : ℂ) • 1 := hK 0
    have e : (adjointMap K (1 * 1ᴴ + 1ᴴ * 1) - (2 : ℂ) • (adjointMap K 1 * (adjointMap K 1)ᴴ)).trace
        = ((4 * lam 0 * (1 - lam 0) : ℝ) : ℂ) := by
      rw [conjTranspose_one, Matrix.mul_one, adjointMap_add, hK0, conjTranspose_smul,
        conjTranspose_one]
      simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul, trace_sub,
        trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, Complex.star_def,
        Complex.conj_ofReal]
      push_cast
      ring
    rw [e] at h
    have h' := Complex.zero_le_real.mp h
    nlinarith
  · push Not at h0
    have hd : 0 < 1 - lam b ^ 2 := by linarith
    set t := lam a * lam b / (1 - lam b ^ 2) with ht
    have htd : t * (1 - lam b ^ 2) = lam a * lam b := by
      rw [ht]
      field_simp
    have hf := schwarzTest_pauli_pair_le lam hK ha hb hab hS t
    have h1 : lam 0 * (1 + t ^ 2) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
    have key : ((1 + t ^ 2) - lam a ^ 2 - t ^ 2 * lam b ^ 2 - 2 * t * lam a * lam b) *
        (1 - lam b ^ 2) = 1 - lam a ^ 2 - lam b ^ 2 := by
      have : t ^ 2 * (1 - lam b ^ 2) * (1 - lam b ^ 2) = (lam a * lam b) ^ 2 := by
        rw [← htd]
        ring
      nlinarith [this, htd]
    nlinarith [key, hd, hf, h1]

/-- The Heisenberg map of a Pauli channel with probabilities `w` on a Pauli matrix:
`Φ(σ_a) = (∑_k w_k S(a, k)) σ_a`. -/
theorem adjointMap_pauliChannel (w : Fin 4 → ℝ) (hw : ∀ k, 0 ≤ w k) (a : Fin 4) :
    adjointMap (fun k => (Real.sqrt (w k) : ℂ) • pauli k) (pauli a) =
      ((∑ k, w k * pauliSign a k : ℝ) : ℂ) • pauli a := by
  simp only [adjointMap, conjTranspose_smul, pauli_conjTranspose, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hk : ∀ k, pauli k * pauli a * pauli k = ((pauliSign a k : ℝ) : ℂ) • pauli a := by
    intro k
    rw [pauli_mul_comm a k, Matrix.smul_mul, Matrix.mul_assoc, pauli_mul_self, Matrix.mul_one]
  simp only [hk, smul_smul, ← Finset.sum_smul]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw k)]

/-- Satisfiability witness of the hypotheses of `not_schwarzTest_of_pauli_pair`: the Pauli channel
with probabilities `(3/4, 3/20, 1/10, 0)` has eigenvalues
`(1, 4/5, 7/10, 1/2)`, and the pair `a = 1`, `b = 2` gives `49/100 < 1 < 113/100`. -/
theorem not_schwarzTest_pauliPair_witness :
    ¬ SchwarzTest (fun k : Fin 4 =>
      (Real.sqrt (![3 / 4, 3 / 20, 1 / 10, 0] k) : ℂ) • pauli k) := by
  have hw : ∀ k : Fin 4, 0 ≤ (![3 / 4, 3 / 20, 1 / 10, 0] : Fin 4 → ℝ) k := by
    intro k
    fin_cases k <;> norm_num
  refine not_schwarzTest_of_pauli_pair
    (fun a => ∑ k, (![3 / 4, 3 / 20, 1 / 10, 0] : Fin 4 → ℝ) k * pauliSign a k)
    (adjointMap_pauliChannel _ hw) (a := 1) (b := 2) (by decide) (by decide) (by decide) ?_ ?_
  · simp [Fin.sum_univ_four, pauliSign]
    norm_num
  · simp [Fin.sum_univ_four, pauliSign]
    norm_num

end PauliPair

end DepolarizingThreshold
