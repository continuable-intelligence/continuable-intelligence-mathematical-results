import DepolarizingThreshold.ErasureTwoUsesForm

/-! The Schwarz form of `D_p^{⊗2} ⊗ E` as a sum of weighted squares, from the site tables.

The kernel of `D_p^{⊗2} ⊗ E` at `p = 3(1 - η)/4` is the product of two qubit kernels
`(d₀ + η d₁)/2` and the half-erasure kernel `e/2` (`heisKernel_two_uses`). The site tables of
`ErasureTables` expand the three Kronecker forms of `schwarzForm_two_eq` in the product of the site
bases (`pairBasisC` on the two qubits, `flagBasisC` on the qutrit), so that
`23328 F = Σ_{g,h} c_{gh}(η) zᴴ (B_g ⊗ C_h) z` with `c_{gh} ∈ ℚ(η)` (`coef_combine_two`). The
exchange tables of the three sites split `c = p + Γ n / 2916` with `Γ = Γ_D ⊗ Γ_D ⊗ Γ_E`
(`gamma_split_two`), and each part is the Gram table of a list of weighted label vectors
(`weighted_squares_two`). The law `schwarz_identity_two_of` takes the lists and the tables as
hypotheses and gives `23328 F = Σ w(η) |M z|² + Σ w'(η) |M' z'|²`. The test is monotone in `p` on
`[0, 3/4]` for every number of uses next to a fixed channel (`schwarzTest_tensor_krausPow_mono`).

Tactic marks: `decide`: none; `fin_cases`: none; `omega`: none.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

namespace HalfErasure

/-! ### The site kernels -/

/-- The qubit kernel `(d₀ + η d₁)/2` of `D_p`, `η = 1 - 4p/3`. -/
noncomputable def qubitKernel (η : ℝ) (y y' a b : Fin 2) : ℂ :=
  ((((depKernelZero y y' a b : ℝ) + η * (depKernelOne y y' a b : ℝ)) / 2 : ℝ) : ℂ)

/-- The qutrit kernel `e/2` of the half-erasure channel. -/
noncomputable def flagKernel (j j' b b' : Fin 3) : ℂ :=
  (((erasureKernel j j' b b' : ℝ) / 2 : ℝ) : ℂ)

theorem qubitKernel_star (η : ℝ) (y y' a b : Fin 2) :
    star (qubitKernel η y y' a b) = qubitKernel η y y' a b :=
  Complex.conj_ofReal _

theorem flagKernel_star (j j' b b' : Fin 3) : star (flagKernel j j' b b') = flagKernel j j' b b' :=
  Complex.conj_ofReal _

theorem qubitKernel_eq (η : ℝ) (y y' a b : Fin 2) :
    qubitKernel η y y' a b = 2 * qubitFactor η y y' a b := by
  simp only [qubitKernel, qubitFactor]
  push_cast
  ring

theorem flagKernel_eq (j j' b b' : Fin 3) : flagKernel j j' b b' = flagFactor j j' b b' / 2 := by
  simp only [flagKernel, flagFactor]
  push_cast
  ring

/-- `18 S₁` of the qubit kernel in the basis. -/
theorem qubitKernel_siteOne (η : ℝ) (σ τ : DepPoint) :
    (18 : ℂ) * siteOne (qubitKernel η) σ τ =
      ∑ g, ((dOneZero g : ℂ) + η * (dOneOne g : ℂ)) * depBasisC 0 g σ τ := by
  rw [← qubit_siteOne η σ τ]
  simp only [siteOne, qubitKernel_eq]
  split_ifs <;> ring

/-- `18 S₂` of the qubit kernel in the basis. -/
theorem qubitKernel_siteTwo (η : ℝ) (σ τ : DepPoint) :
    (18 : ℂ) * siteTwo (qubitKernel η) σ τ =
      ∑ g, ((dTwoZero g : ℂ) + η * (dTwoOne g : ℂ)) * depBasisC 0 g σ τ := by
  rw [← qubit_siteTwo η σ τ]
  simp only [siteTwo, qubitKernel_eq]
  split_ifs <;> ring

/-- `4 S₃` of the qubit kernel in the basis. -/
theorem qubitKernel_siteThree (η : ℝ) (σ τ : DepPoint) :
    (4 : ℂ) * siteThree (qubitKernel η) (qubitKernel η) σ τ =
      ∑ g, ((dThreeZZ g : ℂ) + η * (dThreeZO g : ℂ) + η ^ 2 * (dThreeOO g : ℂ)) *
        depBasisC 0 g σ τ := by
  rw [← qubit_siteThree η σ τ]
  simp only [siteThree, qubitKernel_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- `8 S₁` of the qutrit kernel in the basis. -/
theorem flagKernel_siteOne (σ τ : FlagPoint) :
    (8 : ℂ) * siteOne flagKernel σ τ = ∑ h, (fOne h : ℂ) * flagBasisC 0 h σ τ := by
  rw [← flag_siteOneC σ τ]
  simp only [siteOne, flagKernel_eq]
  split_ifs <;> ring

/-- `72 S₂` of the qutrit kernel in the basis. -/
theorem flagKernel_siteTwo (σ τ : FlagPoint) :
    (72 : ℂ) * siteTwo flagKernel σ τ = ∑ h, (fTwo h : ℂ) * flagBasisC 0 h σ τ := by
  rw [← flag_siteTwoC σ τ]
  simp only [siteTwo, flagKernel_eq]
  split_ifs <;> ring

/-- `4 S₃` of the qutrit kernel in the basis. -/
theorem flagKernel_siteThree (σ τ : FlagPoint) :
    (4 : ℂ) * siteThree flagKernel flagKernel σ τ = ∑ h, (fThree h : ℂ) * flagBasisC 0 h σ τ := by
  rw [← flag_siteThreeC σ τ]
  simp only [siteThree, flagKernel_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-! ### The basis of the two qubit sites -/

/-- The product of two site expansions is an expansion in the product basis. -/
theorem pairMat_expand (c c' : ℂ) (S S' : DepPoint → DepPoint → ℂ) (u u' : Fin 5 → ℂ)
    (B : Fin 5 → DepPoint → DepPoint → ℂ) (hS : ∀ σ τ, c * S σ τ = ∑ g, u g * B g σ τ)
    (hS' : ∀ σ τ, c' * S' σ τ = ∑ g, u' g * B g σ τ) (σ τ : PairPoint) :
    c * c' * pairMat S S' σ τ =
      ∑ g : Fin 5 × Fin 5, u g.1 * u' g.2 * pairMat (B g.1) (B g.2) σ τ := by
  have e : c * c' * pairMat S S' σ τ = (c * S σ.1 τ.1) * (c' * S' σ.2 τ.2) := by
    simp only [pairMat]
    ring
  rw [e, hS, hS', Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
  simp only [pairMat]
  ring

/-- The product basis of the two qubit sites over `ℂ`. -/
noncomputable def pairBasisC (side : Fin 2) (g : Fin 5 × Fin 5) (σ τ : PairPoint) : ℂ :=
  pairMat (depBasisC side g.1) (depBasisC side g.2) σ τ

/-- `18² (S₁ ⊠ S₁)` of the qubit kernel in the product basis. -/
theorem pair_siteOne (η : ℝ) (σ τ : PairPoint) :
    (18 : ℂ) * 18 * pairMat (siteOne (qubitKernel η)) (siteOne (qubitKernel η)) σ τ =
      ∑ g : Fin 5 × Fin 5, ((dOneZero g.1 : ℂ) + η * (dOneOne g.1 : ℂ)) *
        ((dOneZero g.2 : ℂ) + η * (dOneOne g.2 : ℂ)) * pairBasisC 0 g σ τ :=
  pairMat_expand 18 18 _ _ _ _ (depBasisC 0) (qubitKernel_siteOne η) (qubitKernel_siteOne η) σ τ

/-- `18² (S₂ ⊠ S₂)` of the qubit kernel in the product basis. -/
theorem pair_siteTwo (η : ℝ) (σ τ : PairPoint) :
    (18 : ℂ) * 18 * pairMat (siteTwo (qubitKernel η)) (siteTwo (qubitKernel η)) σ τ =
      ∑ g : Fin 5 × Fin 5, ((dTwoZero g.1 : ℂ) + η * (dTwoOne g.1 : ℂ)) *
        ((dTwoZero g.2 : ℂ) + η * (dTwoOne g.2 : ℂ)) * pairBasisC 0 g σ τ :=
  pairMat_expand 18 18 _ _ _ _ (depBasisC 0) (qubitKernel_siteTwo η) (qubitKernel_siteTwo η) σ τ

/-- `4² (S₃ ⊠ S₃)` of the qubit kernel in the product basis. -/
theorem pair_siteThree (η : ℝ) (σ τ : PairPoint) :
    (4 : ℂ) * 4 * pairMat (siteThree (qubitKernel η) (qubitKernel η))
      (siteThree (qubitKernel η) (qubitKernel η)) σ τ =
      ∑ g : Fin 5 × Fin 5, ((dThreeZZ g.1 : ℂ) + η * (dThreeZO g.1 : ℂ) +
        η ^ 2 * (dThreeOO g.1 : ℂ)) * ((dThreeZZ g.2 : ℂ) + η * (dThreeZO g.2 : ℂ) +
          η ^ 2 * (dThreeOO g.2 : ℂ)) * pairBasisC 0 g σ τ :=
  pairMat_expand 4 4 _ _ _ _ (depBasisC 0) (qubitKernel_siteThree η) (qubitKernel_siteThree η) σ τ

/-- `81 Γ` of the product basis of the side `x ⊗ L`. -/
theorem pair_swapC (e : Fin 5 × Fin 5) (σ τ : PairPoint) :
    (9 : ℂ) * 9 * pairBasisC 1 e ((σ.1.1, τ.1.2), (σ.2.1, τ.2.2)) ((τ.1.1, σ.1.2), (τ.2.1, σ.2.2)) =
      ∑ g : Fin 5 × Fin 5, (gammaD e.1 g.1 : ℂ) * (gammaD e.2 g.2 : ℂ) * pairBasisC 0 g σ τ :=
  pairMat_expand 9 9 (fun σ τ => depBasisC 1 e.1 (σ.1, τ.2) (τ.1, σ.2))
    (fun σ τ => depBasisC 1 e.2 (σ.1, τ.2) (τ.1, σ.2)) _ _ (depBasisC 0) (dep_swapC e.1)
    (dep_swapC e.2) σ τ

/-! ### The coefficient table and its split -/

/-- The qubit coefficients of `S₁` in `ℚ(e)`. -/
def qOne (g : Fin 5) : CubicExt := ((dOneZero g : ℚ), (dOneOne g : ℚ), 0)

/-- The qubit coefficients of `S₂` in `ℚ(e)`. -/
def qTwo (g : Fin 5) : CubicExt := ((dTwoZero g : ℚ), (dTwoOne g : ℚ), 0)

/-- The qubit coefficients of `S₃` in `ℚ(e)`. -/
def qThree (g : Fin 5) : CubicExt := ((dThreeZZ g : ℚ), (dThreeZO g : ℚ), (dThreeOO g : ℚ))

/-- The coefficient table of `23328 F` on two qubits and the qutrit, in `ℚ(e)`. -/
def czTwo (g : Fin 5 × Fin 5) (h : Fin 33) : CubicExt :=
  cscale ((9 * fOne h : ℤ) : ℚ) (cmul (qOne g.1) (qOne g.2)) +
    cscale ((fTwo h : ℤ) : ℚ) (cmul (qTwo g.1) (qTwo g.2)) +
      cscale ((-729 * fThree h : ℤ) : ℚ) (cmul (qThree g.1) (qThree g.2))

theorem coef_combine_two {η : ℝ} (hη : η ^ 3 + 3 * η ^ 2 - η - 1 = 0)
    (K : Fin 5 × Fin 5 → Fin 33 → ℂ) :
    9 * ∑ g, ∑ h, ((dOneZero g.1 : ℂ) + η * (dOneOne g.1 : ℂ)) *
        ((dOneZero g.2 : ℂ) + η * (dOneOne g.2 : ℂ)) * (fOne h : ℂ) * K g h +
      ∑ g, ∑ h, ((dTwoZero g.1 : ℂ) + η * (dTwoOne g.1 : ℂ)) *
        ((dTwoZero g.2 : ℂ) + η * (dTwoOne g.2 : ℂ)) * (fTwo h : ℂ) * K g h -
      729 * ∑ g, ∑ h, ((dThreeZZ g.1 : ℂ) + η * (dThreeZO g.1 : ℂ) +
        η ^ 2 * (dThreeOO g.1 : ℂ)) * ((dThreeZZ g.2 : ℂ) + η * (dThreeZO g.2 : ℂ) +
          η ^ 2 * (dThreeOO g.2 : ℂ)) * (fThree h : ℂ) * K g h =
      ∑ g, ∑ h, ((ceval η (czTwo g h) : ℝ) : ℂ) * K g h := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e : ceval η (czTwo g h) = 9 * (fOne h : ℝ) * (ceval η (qOne g.1) * ceval η (qOne g.2)) +
      (fTwo h : ℝ) * (ceval η (qTwo g.1) * ceval η (qTwo g.2)) -
      729 * (fThree h : ℝ) * (ceval η (qThree g.1) * ceval η (qThree g.2)) := by
    simp only [czTwo, ceval_add, ceval_cscale, ceval_cmul hη]
    push_cast
    ring
  rw [e]
  simp only [ceval, qOne, qTwo, qThree]
  push_cast
  ring

/-- The exchange of the three sites in nested form. -/
theorem sum_gamma_nested (g : Fin 5 × Fin 5) (h : Fin 33) (N : Fin 5 × Fin 5 → Fin 33 → ℂ) :
    ∑ e, ∑ f, (gammaD e.1 g.1 : ℂ) * (gammaD e.2 g.2 : ℂ) * (gammaE f h : ℂ) * N e f =
      ∑ e₁, (gammaD e₁ g.1 : ℂ) * ∑ e₂, (gammaD e₂ g.2 : ℂ) *
        ∑ f, (gammaE f h : ℂ) * N (e₁, e₂) f := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

theorem gamma_split_two (η : ℝ) (pz nz : Fin 5 × Fin 5 → Fin 33 → CubicExt)
    (hC : ∀ g h, cscale 2916 (czTwo g h) = cscale 2916 (pz g h) +
      ∑ e₁, csparse (gammaD e₁ g.1) (∑ e₂, csparse (gammaD e₂ g.2)
        (∑ f, csparse (gammaE f h) (nz (e₁, e₂) f))))
    (K0 K1 : Fin 5 × Fin 5 → Fin 33 → ℂ)
    (hK1 : ∀ e f, 2916 * K1 e f = ∑ g, ∑ h, (gammaD e.1 g.1 : ℂ) * (gammaD e.2 g.2 : ℂ) *
      (gammaE f h : ℂ) * K0 g h) :
    ∑ g, ∑ h, ((ceval η (czTwo g h) : ℝ) : ℂ) * K0 g h =
      ∑ g, ∑ h, ((ceval η (pz g h) : ℝ) : ℂ) * K0 g h +
        ∑ e, ∑ f, ((ceval η (nz e f) : ℝ) : ℂ) * K1 e f := by
  have hc : ∀ g h, ((ceval η (czTwo g h) : ℝ) : ℂ) = ((ceval η (pz g h) : ℝ) : ℂ) +
      1 / 2916 * ∑ e, ∑ f, (gammaD e.1 g.1 : ℂ) * (gammaD e.2 g.2 : ℂ) * (gammaE f h : ℂ) *
        ((ceval η (nz e f) : ℝ) : ℂ) := by
    intro g h
    have h1 := congrArg (fun a : CubicExt => ((ceval η a : ℝ) : ℂ)) (hC g h)
    simp only [ceval_add, ceval_sum, ceval_cscale, csparse_eq] at h1
    push_cast at h1
    rw [sum_gamma_nested g h (fun e f => ((ceval η (nz e f) : ℝ) : ℂ))]
    linear_combination h1 / 2916
  have hK1' : ∀ e f, K1 e f = 1 / 2916 *
      ∑ g, ∑ h, (gammaD e.1 g.1 : ℂ) * (gammaD e.2 g.2 : ℂ) * (gammaE f h : ℂ) * K0 g h := by
    intro e f
    rw [← hK1 e f]
    ring
  have hN : ∑ e, ∑ f, ((ceval η (nz e f) : ℝ) : ℂ) * K1 e f =
      ∑ g, ∑ h, (1 / 2916 * ∑ e, ∑ f, (gammaD e.1 g.1 : ℂ) * (gammaD e.2 g.2 : ℂ) *
        (gammaE f h : ℂ) * ((ceval η (nz e f) : ℝ) : ℂ)) * K0 g h := by
    simp only [hK1', Finset.mul_sum, Finset.sum_mul]
    rw [sum_comm_four]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ =>
      Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    ring
  rw [hN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hc]
  ring

/-! ### Weighted squares of label vectors on the three sites -/

/-- A weighted square of a label vector on the three sites, with the block of its support. -/
structure PairSquare where
  /-- The type of the first qubit label. -/
  tA : Fin 2
  /-- The type of the second qubit label. -/
  tB : Fin 2
  /-- The type of the qutrit label. -/
  tE : Fin 7
  /-- The weight. -/
  w : CubicExt
  /-- The label vector. -/
  v : Fin 3 → Fin 3 → Fin 13 → CubicExt

/-- The label vector of a square vanishes outside its block. -/
def PairSquare.Supported (q : PairSquare) : Prop :=
  ∀ a₁ a₂ b, q.v a₁ a₂ b ≠ 0 → dType a₁ = q.tA ∧ dType a₂ = q.tB ∧ eType b = q.tE

/-- The label maps of the two qubit sites over `ℂ`. -/
noncomputable def pairMapC (side : Fin 2) (l : Fin 3 × Fin 3) (o : DepOut × DepOut)
    (σ : PairPoint) : ℂ :=
  depMapC side l.1 o.1 σ.1 * depMapC side l.2 o.2 σ.2

/-- The value of a label vector at a real point. -/
noncomputable def labValTwo (η : ℝ) (v : Fin 3 → Fin 3 → Fin 13 → CubicExt) (a : Fin 3 × Fin 3)
    (b : Fin 13) : ℂ :=
  ((ceval η (v a.1 a.2 b) : ℝ) : ℂ)

/-- The square `|M z|²` of the label combination `M = Σ_{a,b} v(a, b) V_a ⊗ W_b`. -/
noncomputable def squareOfTwo (side : Fin 2) (η : ℝ) (v : Fin 3 → Fin 3 → Fin 13 → CubicExt)
    (z : PairPoint × FlagPoint → ℂ) : ℂ :=
  star (labelMap (pairMapC side) (flagMapC side) (labValTwo η v) *ᵥ z) ⬝ᵥ
    (labelMap (pairMapC side) (flagMapC side) (labValTwo η v) *ᵥ z)

/-- One term of the Gram expansion of a square. -/
noncomputable def labTermTwo (side : Fin 2) (η : ℝ) (v : Fin 3 → Fin 3 → Fin 13 → CubicExt)
    (z : PairPoint × FlagPoint → ℂ) (a a' : Fin 3 × Fin 3) (b b' : Fin 13) : ℂ :=
  labValTwo η v a b * labValTwo η v a' b' *
    kronForm (fun σ τ => ∑ o, star (pairMapC side a o σ) * pairMapC side a' o τ)
      (fun σ τ => ∑ o, star (flagMapC side b o σ) * flagMapC side b' o τ) z

theorem labTermTwo_zero_left (side : Fin 2) (η : ℝ) (v : Fin 3 → Fin 3 → Fin 13 → CubicExt)
    (z : PairPoint × FlagPoint → ℂ) {a a' : Fin 3 × Fin 3} {b b' : Fin 13}
    (h : v a.1 a.2 b = 0) : labTermTwo side η v z a a' b b' = 0 := by
  simp [labTermTwo, labValTwo, h, ceval_zero]

theorem labTermTwo_zero_right (side : Fin 2) (η : ℝ) (v : Fin 3 → Fin 3 → Fin 13 → CubicExt)
    (z : PairPoint × FlagPoint → ℂ) {a a' : Fin 3 × Fin 3} {b b' : Fin 13}
    (h : v a'.1 a'.2 b' = 0) : labTermTwo side η v z a a' b b' = 0 := by
  simp [labTermTwo, labValTwo, h, ceval_zero]

theorem gram_pair (side : Fin 2) (g : Fin 5 × Fin 5) :
    (fun σ τ => ∑ o, star (pairMapC side (dPairOne g.1, dPairOne g.2) o σ) *
      pairMapC side (dPairTwo g.1, dPairTwo g.2) o τ) = pairBasisC side g := by
  funext σ τ
  show ∑ o, star (pairMapC side (dPairOne g.1, dPairOne g.2) o σ) *
    pairMapC side (dPairTwo g.1, dPairTwo g.2) o τ = pairBasisC side g σ τ
  have h1 : ∑ o, star (depMapC side (dPairOne g.1) o σ.1) * depMapC side (dPairTwo g.1) o τ.1 =
      depBasisC side g.1 σ.1 τ.1 := congrFun (congrFun (gram_dep side g.1) σ.1) τ.1
  have h2 : ∑ o, star (depMapC side (dPairOne g.2) o σ.2) * depMapC side (dPairTwo g.2) o τ.2 =
      depBasisC side g.2 σ.2 τ.2 := congrFun (congrFun (gram_dep side g.2) σ.2) τ.2
  have hsplit : ∀ F : DepOut × DepOut → ℂ, ∑ o, F o = ∑ o₁, ∑ o₂, F (o₁, o₂) :=
    fun F => Fintype.sum_prod_type F
  rw [hsplit, pairBasisC, pairMat, ← h1, ← h2, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun o₁ _ => Finset.sum_congr rfl fun o₂ _ => ?_
  simp only [pairMapC, star_mul']
  ring

/-- Collapse of a double sum over pairs of qubit labels on the pairs of one type at each site. -/
theorem sum_pair_collapse (F : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ℂ)
    (hF : ∀ a a', (dType a.1 ≠ dType a'.1 ∨ dType a.2 ≠ dType a'.2) → F a a' = 0) :
    ∑ a, ∑ a', F a a' =
      ∑ g : Fin 5 × Fin 5, F (dPairOne g.1, dPairOne g.2) (dPairTwo g.1, dPairTwo g.2) := by
  have hsplit : ∀ G : Fin 3 × Fin 3 → ℂ, ∑ a, G a = ∑ a₁, ∑ a₂, G (a₁, a₂) :=
    fun G => Fintype.sum_prod_type G
  calc ∑ a, ∑ a', F a a' = ∑ a₁, ∑ a₂, ∑ a₁', ∑ a₂', F (a₁, a₂) (a₁', a₂') := by
        simp only [hsplit]
    _ = ∑ a₁, ∑ a₁', ∑ a₂, ∑ a₂', F (a₁, a₂) (a₁', a₂') :=
        Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
    _ = ∑ a₁, ∑ a₁', ∑ g₂, F (a₁, dPairOne g₂) (a₁', dPairTwo g₂) :=
        Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₁' _ =>
          sum_sum_collapse dType dPairOne dPairTwo dPairIdx dPair_idx dPair_of_type dPair_type
            (fun a₂ a₂' => F (a₁, a₂) (a₁', a₂')) fun a₂ a₂' h => hF _ _ (Or.inr h)
    _ = ∑ g₁, ∑ g₂, F (dPairOne g₁, dPairOne g₂) (dPairTwo g₁, dPairTwo g₂) :=
        sum_sum_collapse dType dPairOne dPairTwo dPairIdx dPair_idx dPair_of_type dPair_type
          (fun a₁ a₁' => ∑ g₂, F (a₁, dPairOne g₂) (a₁', dPairTwo g₂))
          fun a₁ a₁' h => Finset.sum_eq_zero fun g₂ _ => hF _ _ (Or.inl h)
    _ = ∑ g : Fin 5 × Fin 5, F (dPairOne g.1, dPairOne g.2) (dPairTwo g.1, dPairTwo g.2) :=
        (Fintype.sum_prod_type (fun g : Fin 5 × Fin 5 =>
          F (dPairOne g.1, dPairOne g.2) (dPairTwo g.1, dPairTwo g.2))).symm

/-- A square of a label vector supported in one block, in the bases of the three sites. -/
theorem squareOfTwo_eq (side : Fin 2) (η : ℝ) (q : PairSquare) (hq : q.Supported)
    (z : PairPoint × FlagPoint → ℂ) :
    squareOfTwo side η q.v z = ∑ g : Fin 5 × Fin 5, ∑ h,
      labValTwo η q.v (dPairOne g.1, dPairOne g.2) (flagPairOne h) *
        labValTwo η q.v (dPairTwo g.1, dPairTwo g.2) (flagPairTwo h) *
          kronForm (pairBasisC side g) (flagBasisC side h) z := by
  have hstar : ∀ a b, star (labValTwo η q.v a b) = labValTwo η q.v a b :=
    fun a b => Complex.conj_ofReal _
  have h1 : squareOfTwo side η q.v z =
      ∑ a, ∑ a', ∑ b, ∑ b', labTermTwo side η q.v z a a' b b' := by
    rw [squareOfTwo, labelMap_gram]
    simp only [hstar]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h2 : ∀ a a', ∑ b, ∑ b', labTermTwo side η q.v z a a' b b' =
      ∑ h, labTermTwo side η q.v z a a' (flagPairOne h) (flagPairTwo h) := by
    intro a a'
    refine sum_sum_collapse eType flagPairOne flagPairTwo flagPairIdx flagPair_idx
      flagPair_of_type flagPair_type (labTermTwo side η q.v z a a') fun b b' hbb => ?_
    by_cases hb : q.v a.1 a.2 b = 0
    · exact labTermTwo_zero_left side η q.v z hb
    by_cases hb' : q.v a'.1 a'.2 b' = 0
    · exact labTermTwo_zero_right side η q.v z hb'
    exact absurd ((hq _ _ _ hb).2.2.trans (hq _ _ _ hb').2.2.symm) hbb
  have h3 : ∑ a, ∑ a', ∑ h, labTermTwo side η q.v z a a' (flagPairOne h) (flagPairTwo h) =
      ∑ g : Fin 5 × Fin 5, ∑ h, labTermTwo side η q.v z (dPairOne g.1, dPairOne g.2)
        (dPairTwo g.1, dPairTwo g.2) (flagPairOne h) (flagPairTwo h) := by
    refine sum_pair_collapse
      (fun a a' => ∑ h, labTermTwo side η q.v z a a' (flagPairOne h) (flagPairTwo h))
      fun a a' hne => Finset.sum_eq_zero fun h _ => ?_
    by_cases hb : q.v a.1 a.2 (flagPairOne h) = 0
    · exact labTermTwo_zero_left side η q.v z hb
    by_cases hb' : q.v a'.1 a'.2 (flagPairTwo h) = 0
    · exact labTermTwo_zero_right side η q.v z hb'
    obtain ⟨e1, e2, -⟩ := hq _ _ _ hb
    obtain ⟨e1', e2', -⟩ := hq _ _ _ hb'
    rcases hne with hne | hne
    · exact absurd (e1.trans e1'.symm) hne
    · exact absurd (e2.trans e2'.symm) hne
  rw [h1, Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => h2 a a', h3]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  rw [labTermTwo, gram_pair, gram_flag]

/-- The Gram term of one weighted square at a pair of basis indices. -/
def gramTerm (g : Fin 5 × Fin 5) (h : Fin 33) (q : PairSquare) : CubicExt :=
  cmul q.w (cmul (q.v (dPairOne g.1) (dPairOne g.2) (flagPairOne h))
    (q.v (dPairTwo g.1) (dPairTwo g.2) (flagPairTwo h)))

/-- A list of weighted squares of block label vectors equals the Kronecker form of its Gram
table. -/
theorem weighted_squares_two (side : Fin 2) {η : ℝ} (hη : η ^ 3 + 3 * η ^ 2 - η - 1 = 0)
    (cert : List PairSquare) (hv : ∀ q ∈ cert, q.Supported) (z : PairPoint × FlagPoint → ℂ) :
    (cert.map fun q => ((ceval η q.w : ℝ) : ℂ) * squareOfTwo side η q.v z).sum =
      ∑ g, ∑ h, ((ceval η ((cert.map (gramTerm g h)).sum) : ℝ) : ℂ) *
        kronForm (pairBasisC side g) (flagBasisC side h) z := by
  induction cert with
  | nil => simp [ceval_zero]
  | cons q rest ih =>
    have hq : q.Supported := hv q (by simp)
    have hrest : ∀ q' ∈ rest, q'.Supported := fun q' hq' => hv q' (by simp [hq'])
    simp only [List.map_cons, List.sum_cons]
    rw [ih hrest, squareOfTwo_eq side η q hq z, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ceval_add, Complex.ofReal_add, gramTerm, ceval_cmul hη, ceval_cmul hη]
    simp only [labValTwo]
    push_cast
    ring

/-! ### The identity -/

/-- `23328 F` in the product basis of the side `x ⊗ conj L`. -/
theorem schwarzForm_two_basis {η : ℝ} (hη : η ^ 3 + 3 * η ^ 2 - η - 1 = 0) {ι : Type*}
    [Fintype ι] (K : ι → Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ)
    (hK : ∀ y y' a b, heisKernel K y y' a b = tripleKernel (qubitKernel η) flagKernel y y' a b)
    (x : (Fin 2 → Fin 2) × Fin 3 → ℂ)
    (L : Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ) :
    (23328 : ℂ) * (star x ⬝ᵥ ((adjointMap K (L * Lᴴ + Lᴴ * L) -
        (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ)) *ᵥ x)) =
      ∑ g, ∑ h, ((ceval η (czTwo g h) : ℝ) : ℂ) *
        kronForm (pairBasisC 0 g) (flagBasisC 0 h) (liftConjTwo x L) := by
  rw [schwarzForm_two_eq K (qubitKernel η) flagKernel hK (qubitKernel_star η) flagKernel_star]
  have hr : ∀ a b c : ℂ, (23328 : ℂ) * (a + b - 2 * c) =
      9 * (18 * 18 * 8 * a) + 18 * 18 * 72 * b - 729 * (4 * 4 * 4 * c) := fun a b c => by ring
  rw [hr, kronForm_expand (18 * 18) 8 _ _ _ (pairBasisC 0) _ (flagBasisC 0) (pair_siteOne η)
      flagKernel_siteOne,
    kronForm_expand (18 * 18) 72 _ _ _ (pairBasisC 0) _ (flagBasisC 0) (pair_siteTwo η)
      flagKernel_siteTwo,
    kronForm_expand (4 * 4) 4 _ _ _ (pairBasisC 0) _ (flagBasisC 0) (pair_siteThree η)
      flagKernel_siteThree,
    coef_combine_two hη
      (fun g h => kronForm (pairBasisC 0 g) (flagBasisC 0 h) (liftConjTwo x L))]

/-- `2916` times a form of the side `x ⊗ L` in the basis of the side `x ⊗ conj L`. -/
theorem kronForm_gamma_two (x : (Fin 2 → Fin 2) × Fin 3 → ℂ)
    (L : Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ) (e : Fin 5 × Fin 5)
    (f : Fin 33) :
    (2916 : ℂ) * kronForm (pairBasisC 1 e) (flagBasisC 1 f) (liftPlainTwo x L) =
      ∑ g, ∑ h, (gammaD e.1 g.1 : ℂ) * (gammaD e.2 g.2 : ℂ) * (gammaE f h : ℂ) *
        kronForm (pairBasisC 0 g) (flagBasisC 0 h) (liftConjTwo x L) := by
  have hX : ∀ σ τ : PairPoint, (9 : ℂ) * 9 *
      pairBasisC 1 e ((σ.1.1, τ.1.2), (σ.2.1, τ.2.2)) ((τ.1.1, σ.1.2), (τ.2.1, σ.2.2)) =
      ∑ g : Fin 5 × Fin 5, (gammaD e.1 g.1 : ℂ) * (gammaD e.2 g.2 : ℂ) * pairBasisC 0 g σ τ :=
    pair_swapC e
  have h := kronForm_expand ((9 : ℂ) * 9) 36
    (fun σ τ : PairPoint =>
      pairBasisC 1 e ((σ.1.1, τ.1.2), (σ.2.1, τ.2.2)) ((τ.1.1, σ.1.2), (τ.2.1, σ.2.2)))
    (fun σ τ : FlagPoint => flagBasisC 1 f (σ.1, τ.2) (τ.1, σ.2))
    (fun g : Fin 5 × Fin 5 => (gammaD e.1 g.1 : ℂ) * (gammaD e.2 g.2 : ℂ)) (pairBasisC 0)
    (fun h : Fin 33 => (gammaE f h : ℂ)) (flagBasisC 0) hX (flag_swapC f) (liftConjTwo x L)
  rw [kronForm_swap_two, show (2916 : ℂ) = 9 * 9 * 36 by norm_num, h]

/-- The Schwarz form of a channel whose kernel is the product of two qubit kernels and the
half-erasure kernel, as weighted squares, from two lists of squares and their tables. -/
theorem schwarz_identity_two_of {η : ℝ} (hη : η ^ 3 + 3 * η ^ 2 - η - 1 = 0) {ι : Type*}
    [Fintype ι] (K : ι → Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ)
    (hK : ∀ y y' a b, heisKernel K y y' a b = tripleKernel (qubitKernel η) flagKernel y y' a b)
    (certP certN : List PairSquare) (hvP : ∀ q ∈ certP, q.Supported)
    (hvN : ∀ q ∈ certN, q.Supported) (pz nz : Fin 5 × Fin 5 → Fin 33 → CubicExt)
    (hP : ∀ g h, pz g h = (certP.map (gramTerm g h)).sum)
    (hN : ∀ g h, nz g h = (certN.map (gramTerm g h)).sum)
    (hC : ∀ g h, cscale 2916 (czTwo g h) = cscale 2916 (pz g h) +
      ∑ e₁, csparse (gammaD e₁ g.1) (∑ e₂, csparse (gammaD e₂ g.2)
        (∑ f, csparse (gammaE f h) (nz (e₁, e₂) f))))
    (x : (Fin 2 → Fin 2) × Fin 3 → ℂ)
    (L : Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ) :
    (23328 : ℂ) * (star x ⬝ᵥ ((adjointMap K (L * Lᴴ + Lᴴ * L) -
        (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ)) *ᵥ x)) =
      (certP.map fun q => ((ceval η q.w : ℝ) : ℂ) * squareOfTwo 0 η q.v (liftConjTwo x L)).sum +
        (certN.map fun q => ((ceval η q.w : ℝ) : ℂ) *
          squareOfTwo 1 η q.v (liftPlainTwo x L)).sum := by
  rw [schwarzForm_two_basis hη K hK x L,
    gamma_split_two η pz nz hC _ _ (kronForm_gamma_two x L),
    weighted_squares_two 0 hη certP hvP, weighted_squares_two 1 hη certN hvN]
  simp only [hP, hN]

/-! ### The kernel of two uses with the half-erasure channel -/

/-- The kernel of `D_p^{⊗2} ⊗ E` at `p = 3(1 - η)/4` is the product of the site kernels. -/
theorem heisKernel_two_uses {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (y y' a b : (Fin 2 → Fin 2) × Fin 3) :
    heisKernel (tensor (krausPow (depolarizing (3 * (1 - η) / 4)) 2) halfErasure) y y' a b =
      tripleKernel (qubitKernel η) flagKernel y y' a b := by
  rw [heisKernel_tensor, heisKernel_krausPow, Fin.prod_univ_two,
    heisKernel_depolarizing (by linarith) (by linarith),
    heisKernel_depolarizing (by linarith) (by linarith), heisKernel_halfErasure]
  have he : 1 - 4 * (3 * (1 - η) / 4) / 3 = η := by ring
  rw [he]
  simp only [tripleKernel, qubitKernel, flagKernel, scaleKernel, depKernelZero, depKernelOne]
  split_ifs <;> push_cast <;> ring

/-- The test on `m` uses next to a fixed channel is monotone in the noise on `[0, 3/4]`:
`D_{p'}^{⊗m} ⊗ E = (D_q^{⊗m} ⊗ 1) ∘ (D_p^{⊗m} ⊗ E)` with `η_q = η_{p'}/η_p`. -/
theorem schwarzTest_tensor_krausPow_mono {μ γ δ : Type*} [Fintype μ] [Fintype γ] [Fintype δ]
    {E : μ → Matrix δ γ ℂ} {p p' : ℝ} {m : ℕ} (h0 : 0 ≤ p) (hpp' : p ≤ p') (hp' : p' ≤ 3 / 4)
    (h : SchwarzTest (tensor (krausPow (depolarizing p) m) E)) :
    SchwarzTest (tensor (krausPow (depolarizing p') m) E) := by
  classical
  rcases eq_or_lt_of_le (le_trans hpp' hp') with hp | hp
  · have : p' = p := by linarith
    rw [this]
    exact h
  · have hη : 0 < 1 - 4 * p / 3 := by linarith
    set q := 3 / 4 * (1 - (1 - 4 * p' / 3) / (1 - 4 * p / 3)) with hq
    have hρ0 : 0 ≤ (1 - 4 * p' / 3) / (1 - 4 * p / 3) := div_nonneg (by linarith) hη.le
    have hρ1 : (1 - 4 * p' / 3) / (1 - 4 * p / 3) ≤ 1 := (div_le_one hη).mpr (by linarith)
    have hq0 : 0 ≤ q := by rw [hq]; linarith
    have hq1 : q ≤ 1 := by rw [hq]; linarith
    have hrel : 1 - 4 * p' / 3 = (1 - 4 * p / 3) * (1 - 4 * q / 3) := by
      have hc : (1 - 4 * p / 3) * ((1 - 4 * p' / 3) / (1 - 4 * p / 3)) = 1 - 4 * p' / 3 :=
        mul_div_cancel₀ _ hη.ne'
      rw [hq]
      linear_combination -hc
    have hD : heisKernel (comp (krausPow (depolarizing q) m) (krausPow (depolarizing p) m)) =
        heisKernel (krausPow (depolarizing p') m) :=
      heisKernel_eq_of_adjointMap fun X => by
        rw [adjointMap_comp, ← adjointMap_krausPow_comp]
        exact adjointMap_krausPow_congr (fun Y => adjointMap_depolarizing_comp h0 (by linarith)
          hq0 hq1 (by linarith) (by linarith) hrel Y) m X
    have hI : heisKernel (comp (idKraus (ξ := δ)) E) = heisKernel E :=
      heisKernel_eq_of_adjointMap fun X => by rw [adjointMap_comp, adjointMap_idKraus]
    have key : ∀ X, adjointMap (tensor (krausPow (depolarizing p') m) E) X =
        adjointMap (comp (tensor (krausPow (depolarizing q) m) (idKraus (ξ := δ)))
          (comp (tensor (krausPow (depolarizing p) m) E)
            (idKraus (ξ := (Fin m → Fin 2) × γ)))) X := fun X => by
      rw [adjointMap_comp, adjointMap_comp, adjointMap_idKraus, ← adjointMap_comp]
      refine adjointMap_congr_of_heisKernel ?_ X
      rw [heisKernel_comp_tensor]
      funext y y' a a'
      rw [heisKernel_tensor, heisKernel_tensor, hD, hI]
    rw [schwarzTest_congr key]
    exact schwarzTest_comp (isTracePreserving_tensor
      (isTracePreserving_krausPow (depolarizing_isTracePreserving hq0 hq1) m)
      isTracePreserving_idKraus) h isTracePreserving_idKraus

end HalfErasure

end DepolarizingThreshold
