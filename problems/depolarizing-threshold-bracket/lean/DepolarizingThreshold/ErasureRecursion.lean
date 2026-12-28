import DepolarizingThreshold.ErasureTables

/-! The recursion of the decomposable class over the uses of `D_p` beside the half-erasure channel.

A qubit table `t : Fin 5 → ℝ` carries the coefficients of the five basis elements of one site of
`D_p`, at the label pairs `(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)`; `siteMatrix t` is its label
matrix. The table cone of the side `x ⊗ conj L` is `SideP` (positive label matrix); the cone of
the side `x ⊗ L` is its image `SideQ` under the exchange `siteGamma` of the matrix indices
(the integer matrix `gammaD`). The site tables of `S1`, `T2`, `S3` at `η = 1 - 4p/3` are
`tableOne`, `tableTwo`, `tableThree`.

A recursion certificate (`RecursionCertificate η`) consists of generators `(a_j, b_j, c_j)`, each
with a positive form `a Φ(L Lᴴ) + b Φ(Lᴴ L) - c Φ(L) Φ(L)ᴴ` at the half-erasure node
(`nodeForm`; the generator `(1, 1, 2)` is the Schwarz test, `schwarzTest_halfErasure_iff_nodeForm`),
a positive combination of the generators equal to `(1, 1, 2)`, tables `ρ_ji` in both cones and
Kadison-Schwarz atoms (`S1 - S3` and `S3` with tables in `SideP`, `T2 - S4` and `S4` with tables
in `SideQ`), with the identities of the coefficients of `S1`, `T2`, `S3`, `S4` for one more use.

The value at `L = 1` (`mass`, the label form at `(1, 2, 0)`) is `1` on the three site tables and
positive on both cones, and the node gives `a + b - c ≥ 0` (at `L = 1`) and `b ≥ 0` (at
`L = |0⟩⟨2|`, entry `(1, 1)`). The mass of the coefficients of `S1 + T2 - S3` then forces the
`T2 - S4` atoms of the combination to have mass zero, and the coefficient of `T2` writes
`tableTwo η` as a table of both cones plus such an atom. The diagonal entries at the label `1` and
the label form at `(1, 3, 0)` bound the atom from both sides, which is possible only for
`η ≤ 2/3` (`false_of_recursionCertificate`): there is no recursion certificate for any
`p < 1/4` (`false_of_recursionCertificate_of_lt`), in particular at the positive root of
`η³ + 3η² - η - 1` (`false_of_recursionCertificate_of_cubic`).

Tactic marks: `decide`: none; `fin_cases`: none; `omega`: none.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

namespace HalfErasure

noncomputable section

/-! ### Qubit tables and their cones -/

/-- The label matrix of a qubit table: the coefficient of a basis element at its label pair. -/
def siteMatrix (t : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t 0, t 1, 0; t 2, t 3, 0; 0, 0, t 4]

/-- The table cone of the side `x ⊗ conj L`: tables with a positive label matrix. -/
def SideP (t : Fin 5 → ℝ) : Prop :=
  (siteMatrix t).PosSemidef

/-- The exchange of the matrix indices of the side `x ⊗ L`, `b ↦ b (9 Γ)`. -/
def siteGamma : (Fin 5 → ℝ) →ₗ[ℝ] Fin 5 → ℝ where
  toFun b := fun k => ∑ i, b i * (gammaD i k : ℝ)
  map_add' s t := by
    funext k
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r t := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The table cone of the side `x ⊗ L`: the image of `SideP` under the exchange. -/
def SideQ (t : Fin 5 → ℝ) : Prop :=
  ∃ b, SideP b ∧ t = siteGamma b

/-- The value of a table at `L = 1`: its label form at `(1, 2, 0)`. -/
def mass : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun t := t 0 + 2 * t 1 + 2 * t 2 + 4 * t 3
  map_add' s t := by
    simp only [Pi.add_apply]
    ring
  map_smul' r t := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The site table of `S1` at `η`. -/
def tableOne (η : ℝ) : Fin 5 → ℝ := fun k => ((dOneZero k : ℝ) + η * dOneOne k) / 18

/-- The site table of `T2` at `η`. -/
def tableTwo (η : ℝ) : Fin 5 → ℝ := fun k => ((dTwoZero k : ℝ) + η * dTwoOne k) / 18

/-- The site table of `S3` at `η`. -/
def tableThree (η : ℝ) : Fin 5 → ℝ := fun k =>
  ((dThreeZZ k : ℝ) + η * dThreeZO k + η ^ 2 * dThreeOO k) / 4

theorem mass_apply (t : Fin 5 → ℝ) : mass t = t 0 + 2 * t 1 + 2 * t 2 + 4 * t 3 := rfl

theorem siteGamma_apply (b : Fin 5 → ℝ) (k : Fin 5) :
    siteGamma b k = ∑ i, b i * (gammaD i k : ℝ) := rfl

theorem siteGamma_apply_zero (b : Fin 5 → ℝ) : siteGamma b 0 = -3 * b 0 + 72 * b 4 := by
  simp [siteGamma_apply, Fin.sum_univ_five, gammaD]
  ring

theorem siteGamma_apply_three (b : Fin 5 → ℝ) :
    siteGamma b 3 = -3 * b 0 + 9 * b 3 + 18 * b 4 := by
  simp [siteGamma_apply, Fin.sum_univ_five, gammaD]
  ring

theorem siteGamma_apply_four (b : Fin 5 → ℝ) : siteGamma b 4 = b 0 + 3 * b 4 := by
  simp [siteGamma_apply, Fin.sum_univ_five, gammaD]
  ring

/-- The exchange multiplies the value at `L = 1` by `9`. -/
theorem mass_siteGamma (b : Fin 5 → ℝ) : mass (siteGamma b) = 9 * mass b := by
  simp [mass_apply, siteGamma_apply, Fin.sum_univ_five, gammaD]
  ring

theorem mass_tableOne (η : ℝ) : mass (tableOne η) = 1 := by
  simp [mass_apply, tableOne, dOneZero, dOneOne]
  ring

theorem mass_tableTwo (η : ℝ) : mass (tableTwo η) = 1 := by
  simp [mass_apply, tableTwo, dTwoZero, dTwoOne]
  ring

theorem mass_tableThree (η : ℝ) : mass (tableThree η) = 1 := by
  simp [mass_apply, tableThree, dThreeZZ, dThreeZO, dThreeOO]
  ring

theorem tableTwo_apply_zero (η : ℝ) : tableTwo η 0 = (6 - 12 * η) / 18 := by
  simp [tableTwo, dTwoZero, dTwoOne]
  ring

theorem tableTwo_apply_three (η : ℝ) : tableTwo η 3 = (6 - 12 * η) / 18 := by
  simp [tableTwo, dTwoZero, dTwoOne]
  ring

theorem tableTwo_apply_four (η : ℝ) : tableTwo η 4 = (1 + η) / 18 := by
  simp [tableTwo, dTwoZero, dTwoOne]

theorem siteMatrix_add (s t : Fin 5 → ℝ) : siteMatrix (s + t) = siteMatrix s + siteMatrix t := by
  simp [siteMatrix]

theorem siteMatrix_smul (r : ℝ) (t : Fin 5 → ℝ) : siteMatrix (r • t) = r • siteMatrix t := by
  simp [siteMatrix]

theorem SideP.add {s t : Fin 5 → ℝ} (hs : SideP s) (ht : SideP t) : SideP (s + t) := by
  unfold SideP
  rw [siteMatrix_add]
  exact Matrix.PosSemidef.add hs ht

theorem SideP.smul {t : Fin 5 → ℝ} (ht : SideP t) {r : ℝ} (hr : 0 ≤ r) : SideP (r • t) := by
  unfold SideP
  rw [siteMatrix_smul]
  exact Matrix.PosSemidef.smul ht hr

theorem sideP_zero : SideP 0 := by
  have h : siteMatrix 0 = (0 : ℝ) • siteMatrix 0 := by rw [← siteMatrix_smul, zero_smul]
  unfold SideP
  rw [h, zero_smul]
  exact Matrix.PosSemidef.zero

/-- `SideP` is a convex cone. -/
theorem sideP_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (t : ι → Fin 5 → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, SideP (t i)) : SideP (∑ i ∈ s, w i • t i) :=
  Finset.sum_induction _ SideP (fun _ _ => SideP.add) sideP_zero
    fun i hi => (ht i hi).smul (hw i hi)

/-- The label form of a table of `SideP` at `(u, v, 0)`. -/
theorem SideP.form_nonneg {t : Fin 5 → ℝ} (h : SideP t) (u v : ℝ) :
    0 ≤ u * u * t 0 + u * v * (t 1 + t 2) + v * v * t 3 := by
  have h' := Matrix.PosSemidef.dotProduct_mulVec_nonneg h ![u, v, 0]
  have e : star ![u, v, 0] ⬝ᵥ (siteMatrix t *ᵥ ![u, v, 0]) =
      u * u * t 0 + u * v * (t 1 + t 2) + v * v * t 3 := by
    simp [siteMatrix, dotProduct, mulVec, Fin.sum_univ_three]
    ring
  rwa [e] at h'

theorem SideP.three_nonneg {t : Fin 5 → ℝ} (h : SideP t) : 0 ≤ t 3 := by
  have h' : 0 ≤ siteMatrix t 1 1 := Matrix.PosSemidef.diag_nonneg h
  simpa [siteMatrix] using h'

theorem SideP.four_nonneg {t : Fin 5 → ℝ} (h : SideP t) : 0 ≤ t 4 := by
  have h' : 0 ≤ siteMatrix t 2 2 := Matrix.PosSemidef.diag_nonneg h
  simpa [siteMatrix] using h'

theorem SideP.mass_nonneg {t : Fin 5 → ℝ} (h : SideP t) : 0 ≤ mass t := by
  have h' := h.form_nonneg 1 2
  rw [mass_apply]
  linarith

theorem SideQ.mass_nonneg {t : Fin 5 → ℝ} (h : SideQ t) : 0 ≤ mass t := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [mass_siteGamma]
  have h' := hb.mass_nonneg
  linarith

/-! ### The half-erasure node -/

/-- The form `a Φ(L Lᴴ) + b Φ(Lᴴ L) - c Φ(L) Φ(L)ᴴ` of a generator `(a, b, c)` at the half-erasure
node, `Φ` the Heisenberg-picture map of `halfErasure`. -/
def nodeForm (a b c : ℝ) (L : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (a : ℂ) • adjointMap halfErasure (L * Lᴴ) + (b : ℂ) • adjointMap halfErasure (Lᴴ * L) -
    (c : ℂ) • (adjointMap halfErasure L * (adjointMap halfErasure L)ᴴ)

theorem nodeForm_one_one_two (L : Matrix (Fin 3) (Fin 3) ℂ) :
    nodeForm 1 1 2 L = adjointMap halfErasure (L * Lᴴ + Lᴴ * L) -
      (2 : ℂ) • (adjointMap halfErasure L * (adjointMap halfErasure L)ᴴ) := by
  rw [nodeForm, adjointMap_add, Complex.ofReal_one, one_smul, one_smul, Complex.ofReal_ofNat]

/-- The generator `(1, 1, 2)` is the Schwarz test of the half-erasure channel. -/
theorem schwarzTest_halfErasure_iff_nodeForm :
    SchwarzTest halfErasure ↔ ∀ L, (nodeForm 1 1 2 L).PosSemidef := by
  unfold SchwarzTest
  exact forall_congr' fun L => by rw [nodeForm_one_one_two]

theorem nodeForm_one (a b c : ℝ) :
    nodeForm a b c 1 = ((a + b - c : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [nodeForm, conjTranspose_one, Matrix.mul_one, adjointMap_one isTracePreserving_halfErasure,
    conjTranspose_one, Matrix.mul_one, Complex.ofReal_sub, Complex.ofReal_add, sub_smul,
    add_smul]

theorem nodeForm_single_apply (a b c : ℝ) :
    nodeForm a b c (Matrix.single 0 2 1) 1 1 = ((b / 2 : ℝ) : ℂ) := by
  simp [nodeForm, mul_apply, adjointMap_apply, heisKernel_halfErasure, erasureKernel,
    Fin.sum_univ_three, Matrix.single_apply]
  ring

/-- A generator with a positive form at the node has `b ≥ 0` and `a + b - c ≥ 0`. -/
theorem nonneg_of_nodeForm {a b c : ℝ} (h : ∀ L, (nodeForm a b c L).PosSemidef) :
    0 ≤ b ∧ 0 ≤ a + b - c := by
  constructor
  · have h1 : 0 ≤ nodeForm a b c (Matrix.single 0 2 1) 1 1 := (h _).diag_nonneg
    rw [nodeForm_single_apply] at h1
    have h2 := Complex.zero_le_real.mp h1
    linarith
  · have h1 : 0 ≤ nodeForm a b c 1 0 0 := (h 1).diag_nonneg
    rw [nodeForm_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    exact Complex.zero_le_real.mp h1

/-! ### Recursion certificates -/

/-- A recursion certificate of the decomposable class at `η`: generators `(a_j, b_j, c_j)`
positive at the half-erasure node, weights `κ_j ≥ 0` with `Σ κ_j (a_j, b_j, c_j) = (1, 1, 2)`,
tables `ρ_ji` in both cones, the atom tables `μ_j` (of `S1 - S3`), `μ'_j` (of `S3`) in `SideP`
and `ν_j` (of `T2 - S4`), `ν'_j` (of `S4`) in `SideQ`, and the identities of the coefficients of
`S1`, `T2`, `S3`, `S4` in `Σ_i ρ_ji ⊗ (a_i S1 + b_i T2 - c_i S3) + μ_j ⊗ (S1 - S3) + μ'_j ⊗ S3 +
ν_j ⊗ (T2 - S4) + ν'_j ⊗ S4` and in the generator `j` with one more use. -/
structure RecursionCertificate (η : ℝ) where
  /-- The number of generators. -/
  K : ℕ
  /-- The coefficients of `S1`. -/
  a : Fin K → ℝ
  /-- The coefficients of `T2`. -/
  b : Fin K → ℝ
  /-- The coefficients of `-S3`. -/
  c : Fin K → ℝ
  /-- The weights of the generators in the Schwarz form. -/
  κ : Fin K → ℝ
  /-- The tables of the generators with one use less. -/
  ρ : Fin K → Fin K → Fin 5 → ℝ
  /-- The tables of the atoms `S1 - S3`. -/
  μ : Fin K → Fin 5 → ℝ
  /-- The tables of the atoms `S3`. -/
  μ' : Fin K → Fin 5 → ℝ
  /-- The tables of the atoms `T2 - S4`. -/
  ν : Fin K → Fin 5 → ℝ
  /-- The tables of the atoms `S4`. -/
  ν' : Fin K → Fin 5 → ℝ
  node : ∀ i L, (nodeForm (a i) (b i) (c i) L).PosSemidef
  κ_nonneg : ∀ j, 0 ≤ κ j
  sum_a : ∑ j, κ j * a j = 1
  sum_b : ∑ j, κ j * b j = 1
  sum_c : ∑ j, κ j * c j = 2
  ρ_mem : ∀ j i, SideP (ρ j i) ∧ SideQ (ρ j i)
  μ_mem : ∀ j, SideP (μ j)
  μ'_mem : ∀ j, SideP (μ' j)
  ν_mem : ∀ j, SideQ (ν j)
  ν'_mem : ∀ j, SideQ (ν' j)
  slot_one : ∀ j, a j • tableOne η = ∑ i, a i • ρ j i + μ j
  slot_two : ∀ j, b j • tableTwo η = ∑ i, b i • ρ j i + ν j
  slot_three : ∀ j, c j • tableThree η = ∑ i, c i • ρ j i + μ j - μ' j
  slot_four : ∀ j, ν' j = ν j

/-- There is no recursion certificate for `η > 2/3`, whatever the number of generators. -/
theorem false_of_recursionCertificate {η : ℝ} (hη : 2 / 3 < η) (R : RecursionCertificate η) :
    False := by
  have hnode : ∀ i, 0 ≤ R.b i ∧ 0 ≤ R.a i + R.b i - R.c i := fun i =>
    nonneg_of_nodeForm (R.node i)
  have m1 : ∀ j, R.a j = ∑ i, R.a i * mass (R.ρ j i) + mass (R.μ j) := by
    intro j
    have h := congrArg mass (R.slot_one j)
    simp only [map_add, map_sum, map_smul, smul_eq_mul, mass_tableOne, mul_one] at h
    exact h
  have m2 : ∀ j, R.b j = ∑ i, R.b i * mass (R.ρ j i) + mass (R.ν j) := by
    intro j
    have h := congrArg mass (R.slot_two j)
    simp only [map_add, map_sum, map_smul, smul_eq_mul, mass_tableTwo, mul_one] at h
    exact h
  have m3 : ∀ j, R.c j = ∑ i, R.c i * mass (R.ρ j i) + mass (R.μ j) - mass (R.μ' j) := by
    intro j
    have h := congrArg mass (R.slot_three j)
    simp only [map_sub, map_add, map_sum, map_smul, smul_eq_mul, mass_tableThree, mul_one] at h
    exact h
  have mn : ∀ j, R.a j + R.b j - R.c j =
      ∑ i, (R.a i + R.b i - R.c i) * mass (R.ρ j i) + mass (R.ν j) + mass (R.μ' j) := by
    intro j
    have e : ∑ i, (R.a i + R.b i - R.c i) * mass (R.ρ j i) =
        ∑ i, R.a i * mass (R.ρ j i) + ∑ i, R.b i * mass (R.ρ j i) -
          ∑ i, R.c i * mass (R.ρ j i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    linarith [m1 j, m2 j, m3 j]
  have sn : ∑ j, R.κ j * (R.a j + R.b j - R.c j) = 0 := by
    have e : ∑ j, R.κ j * (R.a j + R.b j - R.c j) =
        ∑ j, R.κ j * R.a j + ∑ j, R.κ j * R.b j - ∑ j, R.κ j * R.c j := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, R.sum_a, R.sum_b, R.sum_c]
    norm_num
  have split : ∑ j, R.κ j * (R.a j + R.b j - R.c j) =
      ∑ j, R.κ j * ∑ i, (R.a i + R.b i - R.c i) * mass (R.ρ j i) +
        ∑ j, R.κ j * mass (R.ν j) + ∑ j, R.κ j * mass (R.μ' j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by linear_combination R.κ j * mn j
  have t1 : 0 ≤ ∑ j, R.κ j * ∑ i, (R.a i + R.b i - R.c i) * mass (R.ρ j i) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (R.κ_nonneg j)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hnode i).2 (R.ρ_mem j i).1.mass_nonneg)
  have t2 : 0 ≤ ∑ j, R.κ j * mass (R.ν j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (R.κ_nonneg j) (R.ν_mem j).mass_nonneg
  have t3 : 0 ≤ ∑ j, R.κ j * mass (R.μ' j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (R.κ_nonneg j) (R.μ'_mem j).mass_nonneg
  have hν0 : ∑ j, R.κ j * mass (R.ν j) = 0 := by linarith
  have hν : ∀ j, ∃ B : Fin 5 → ℝ, SideP B ∧ R.ν j = siteGamma B := R.ν_mem
  choose B hB hBν using hν
  have hρ : ∀ j i, ∃ C : Fin 5 → ℝ, SideP C ∧ R.ρ j i = siteGamma C := fun j i =>
    (R.ρ_mem j i).2
  choose C hC hCρ using hρ
  have gB : siteGamma (∑ j, R.κ j • B j) = ∑ j, R.κ j • R.ν j := by
    simp only [map_sum, map_smul, hBν]
  have mB : mass (∑ j, R.κ j • B j) = 0 := by
    have h0 : mass (∑ j, R.κ j • R.ν j) = 0 := by
      simp only [map_sum, map_smul, smul_eq_mul]
      exact hν0
    have h := mass_siteGamma (∑ j, R.κ j • B j)
    rw [gB, h0] at h
    linarith
  have hX : SideP (∑ j, R.κ j • ∑ i, R.b i • C j i) :=
    sideP_sum _ _ _ (fun j _ => R.κ_nonneg j) fun j _ =>
      sideP_sum _ _ _ (fun i _ => (hnode i).1) fun i _ => hC j i
  have hY : SideP (∑ j, R.κ j • B j) :=
    sideP_sum _ _ _ (fun j _ => R.κ_nonneg j) fun j _ => hB j
  have hR : SideP (∑ j, R.κ j • ∑ i, R.b i • R.ρ j i) :=
    sideP_sum _ _ _ (fun j _ => R.κ_nonneg j) fun j _ =>
      sideP_sum _ _ _ (fun i _ => (hnode i).1) fun i _ => (R.ρ_mem j i).1
  have eR : ∑ j, R.κ j • ∑ i, R.b i • R.ρ j i =
      siteGamma (∑ j, R.κ j • ∑ i, R.b i • C j i) := by
    simp only [map_sum, map_smul, hCρ]
  have T : tableTwo η = siteGamma (∑ j, R.κ j • ∑ i, R.b i • C j i) +
      siteGamma (∑ j, R.κ j • B j) := by
    have h : ∑ j, R.κ j • (R.b j • tableTwo η) =
        ∑ j, R.κ j • (∑ i, R.b i • R.ρ j i + R.ν j) :=
      Finset.sum_congr rfl fun j _ => by rw [R.slot_two j]
    simp only [smul_smul, ← Finset.sum_smul, R.sum_b, one_smul] at h
    rw [h]
    simp only [map_sum, map_smul, smul_add, Finset.sum_add_distrib, hCρ, hBν]
  have f0 := congrFun T 0
  have f3 := congrFun T 3
  have f4 := congrFun T 4
  simp only [Pi.add_apply, tableTwo_apply_zero, siteGamma_apply_zero] at f0
  simp only [Pi.add_apply, tableTwo_apply_three, siteGamma_apply_three] at f3
  simp only [Pi.add_apply, tableTwo_apply_four, siteGamma_apply_four] at f4
  have r3 := hR.three_nonneg
  rw [eR, siteGamma_apply_three] at r3
  have x3 := hX.three_nonneg
  have y4 := hY.four_nonneg
  have yf := hY.form_nonneg 1 3
  rw [mass_apply] at mB
  linarith

/-- There is no recursion certificate at `η = 1 - 4p/3` for any `p < 1/4`. -/
theorem false_of_recursionCertificate_of_lt {p : ℝ} (hp : p < 1 / 4)
    (R : RecursionCertificate (1 - 4 * p / 3)) : False :=
  false_of_recursionCertificate (by linarith) R

/-- There is no recursion certificate at the positive root of `η³ + 3η² - η - 1`, the point
`p = 3(1 - η)/4` of the threshold of the half-erasure channel. -/
theorem false_of_recursionCertificate_of_cubic {η : ℝ} (h0 : 0 ≤ η)
    (hc : η ^ 3 + 3 * η ^ 2 - η - 1 = 0) (R : RecursionCertificate η) : False := by
  refine false_of_recursionCertificate ?_ R
  by_contra hle
  rw [not_lt] at hle
  nlinarith [mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 hle), mul_nonneg h0 (sub_nonneg.2 hle)]

end

end HalfErasure

end DepolarizingThreshold
