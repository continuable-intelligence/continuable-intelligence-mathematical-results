import DepolarizingThreshold.ErasureTables

/-! The Schwarz form of `D_p ⊗ E` as a sum of weighted squares, from the site tables.

At a root `η` of `η³ + 3η² - η - 1` the kernel of `D_p ⊗ E` (`η = 1 - 4p/3`) is the product of the
qubit factor `(d₀ + η d₁)/4` and the erasure kernel (`heisKernel_eq_factor`). The site tables of
`ErasureTables` turn the Schwarz form into `1296 F = Σ_{g,h} c_{gh}(η) zᴴ (B_g ⊗ C_h) z` with
`c_{gh} ∈ ℚ(η)` (`coef_combine`), the exchange tables split `c = p + Γ n / 324` into a part on the
side `z = x ⊗ conj L` and a part on the side `z' = x ⊗ L` (`gamma_split`), and each part is a
Gram table of weighted label vectors (`weighted_squares`), so
`1296 F = Σ_k w_k(η) |M_k z|² + Σ_k w'_k(η) |M'_k z'|²` (`schwarz_identity_of`, a law in the tables
and the label data, which are its hypotheses).

The certificate is one fixed object in `ℚ(η)`: 22 + 23 weighted label vectors, each supported in one
block of the two commutants, with Gram tables `pz`, `nz`; the weights are positive on a rational
bracket `[etaLo, etaHi]` of width `10⁻¹²` of the root `η_E`. Consumers:
`schwarzTest_halfErasure_root` (the test at `p_E = 3(1 - η_E)/4`),
`schwarzTest_halfErasure_of_cubic` (every `p ≤ 3/4` with `y³ - 4y + 2 ≤ 0`, `y = 2 - 4p/3`, by
monotonicity in `p`) and
`schwarzTest_halfErasure_iff` (with `cubic_nonpos_of_schwarzTest_halfErasure`: the test holds on
`[0, 3/4]` exactly when `y³ - 4y + 2 ≤ 0`).

Tactic marks: `decide +kernel` 4 uses, each on one fixed table of the certificate (`pz_gram`,
`nz_gram`, `cz_split`, `weights_pos`); `fin_cases`: none; `omega`: none.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

namespace HalfErasure

/-! ### Complex lifts of the site tables -/

/-- The qubit label maps over `ℂ`. -/
noncomputable def depMapC (side : Fin 2) (l : Fin 3) (o : DepOut) (σ : DepPoint) : ℂ :=
  (depMap side l o σ : ℂ)

/-- The qutrit label maps over `ℂ`. -/
noncomputable def flagMapC (side : Fin 2) (l : Fin 13) (o : FlagOut) (σ : FlagPoint) : ℂ :=
  (flagMap side l o σ : ℂ)

/-- The qubit basis over `ℂ`. -/
noncomputable def depBasisC (side : Fin 2) (g : Fin 5) (σ τ : DepPoint) : ℂ :=
  (depBasis side g σ τ : ℂ)

/-- The qutrit basis over `ℂ`. -/
noncomputable def flagBasisC (side : Fin 2) (h : Fin 33) (σ τ : FlagPoint) : ℂ :=
  (flagBasis side h σ τ : ℂ)

/-- The qubit factor `(d₀ + η d₁)/4` of the kernel. -/
noncomputable def qubitFactor (η : ℝ) (y y' a b : Fin 2) : ℂ :=
  ((((depKernelZero y y' a b : ℝ) + η * (depKernelOne y y' a b : ℝ)) / 4 : ℝ) : ℂ)

/-- The qutrit factor of the kernel: the erasure kernel. -/
noncomputable def flagFactor (j j' b b' : Fin 3) : ℂ := (erasureKernel j j' b b' : ℂ)

theorem qubitFactor_star (η : ℝ) (y y' a b : Fin 2) :
    star (qubitFactor η y y' a b) = qubitFactor η y y' a b :=
  Complex.conj_ofReal _

theorem flagFactor_star (j j' b b' : Fin 3) : star (flagFactor j j' b b') = flagFactor j j' b b' :=
  star_intCast _

/-- `36 S₁` of the qubit factor in the basis. -/
theorem qubit_siteOne (η : ℝ) (σ τ : DepPoint) :
    (36 : ℂ) * siteOne (qubitFactor η) σ τ =
      ∑ g, ((dOneZero g : ℂ) + η * (dOneOne g : ℂ)) * depBasisC 0 g σ τ := by
  have h0 : (9 : ℂ) * ((siteOne depKernelZero σ τ : ℤ) : ℂ) =
      ∑ g, (dOneZero g : ℂ) * depBasisC 0 g σ τ := by
    simp only [depBasisC]
    exact_mod_cast dep_siteOne_zero σ τ
  have h1 : (9 : ℂ) * ((siteOne depKernelOne σ τ : ℤ) : ℂ) =
      ∑ g, (dOneOne g : ℂ) * depBasisC 0 g σ τ := by
    simp only [depBasisC]
    exact_mod_cast dep_siteOne_one σ τ
  have hs : siteOne (qubitFactor η) σ τ =
      (((siteOne depKernelZero σ τ : ℤ) : ℂ) + η * ((siteOne depKernelOne σ τ : ℤ) : ℂ)) / 4 := by
    simp only [siteOne, qubitFactor]
    split_ifs <;> push_cast <;> ring
  have hsum : ∑ g, ((dOneZero g : ℂ) + η * (dOneOne g : ℂ)) * depBasisC 0 g σ τ =
      ∑ g, (dOneZero g : ℂ) * depBasisC 0 g σ τ + η * ∑ g, (dOneOne g : ℂ) * depBasisC 0 g σ τ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [hs, hsum, ← h0, ← h1]
  ring

/-- `36 S₂` of the qubit factor in the basis. -/
theorem qubit_siteTwo (η : ℝ) (σ τ : DepPoint) :
    (36 : ℂ) * siteTwo (qubitFactor η) σ τ =
      ∑ g, ((dTwoZero g : ℂ) + η * (dTwoOne g : ℂ)) * depBasisC 0 g σ τ := by
  have h0 : (9 : ℂ) * ((siteTwo depKernelZero σ τ : ℤ) : ℂ) =
      ∑ g, (dTwoZero g : ℂ) * depBasisC 0 g σ τ := by
    simp only [depBasisC]
    exact_mod_cast dep_siteTwo_zero σ τ
  have h1 : (9 : ℂ) * ((siteTwo depKernelOne σ τ : ℤ) : ℂ) =
      ∑ g, (dTwoOne g : ℂ) * depBasisC 0 g σ τ := by
    simp only [depBasisC]
    exact_mod_cast dep_siteTwo_one σ τ
  have hs : siteTwo (qubitFactor η) σ τ =
      (((siteTwo depKernelZero σ τ : ℤ) : ℂ) + η * ((siteTwo depKernelOne σ τ : ℤ) : ℂ)) / 4 := by
    simp only [siteTwo, qubitFactor]
    split_ifs <;> push_cast <;> ring
  have hsum : ∑ g, ((dTwoZero g : ℂ) + η * (dTwoOne g : ℂ)) * depBasisC 0 g σ τ =
      ∑ g, (dTwoZero g : ℂ) * depBasisC 0 g σ τ + η * ∑ g, (dTwoOne g : ℂ) * depBasisC 0 g σ τ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [hs, hsum, ← h0, ← h1]
  ring

/-- `16 S₃` of the qubit factor in the basis. -/
theorem qubit_siteThree (η : ℝ) (σ τ : DepPoint) :
    (16 : ℂ) * siteThree (qubitFactor η) (qubitFactor η) σ τ =
      ∑ g, ((dThreeZZ g : ℂ) + η * (dThreeZO g : ℂ) + η ^ 2 * (dThreeOO g : ℂ)) *
        depBasisC 0 g σ τ := by
  have h0 : ((siteThree depKernelZero depKernelZero σ τ : ℤ) : ℂ) =
      ∑ g, (dThreeZZ g : ℂ) * depBasisC 0 g σ τ := by
    simp only [depBasisC]
    exact_mod_cast dep_siteThree_zz σ τ
  have h1 : ((siteThree depKernelZero depKernelOne σ τ +
      siteThree depKernelOne depKernelZero σ τ : ℤ) : ℂ) =
      ∑ g, (dThreeZO g : ℂ) * depBasisC 0 g σ τ := by
    simp only [depBasisC]
    exact_mod_cast dep_siteThree_zo σ τ
  have h2 : ((siteThree depKernelOne depKernelOne σ τ : ℤ) : ℂ) =
      ∑ g, (dThreeOO g : ℂ) * depBasisC 0 g σ τ := by
    simp only [depBasisC]
    exact_mod_cast dep_siteThree_oo σ τ
  have hs : (16 : ℂ) * siteThree (qubitFactor η) (qubitFactor η) σ τ =
      ((siteThree depKernelZero depKernelZero σ τ : ℤ) : ℂ) +
        η * ((siteThree depKernelZero depKernelOne σ τ +
          siteThree depKernelOne depKernelZero σ τ : ℤ) : ℂ) +
        η ^ 2 * ((siteThree depKernelOne depKernelOne σ τ : ℤ) : ℂ) := by
    simp only [siteThree, qubitFactor, Fin.sum_univ_two]
    push_cast
    ring
  have hsum : ∑ g, ((dThreeZZ g : ℂ) + η * (dThreeZO g : ℂ) + η ^ 2 * (dThreeOO g : ℂ)) *
        depBasisC 0 g σ τ =
      ∑ g, (dThreeZZ g : ℂ) * depBasisC 0 g σ τ + η * ∑ g, (dThreeZO g : ℂ) * depBasisC 0 g σ τ +
        η ^ 2 * ∑ g, (dThreeOO g : ℂ) * depBasisC 0 g σ τ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [hs, hsum, ← h0, ← h1, ← h2]

/-- `4 S₁` of the qutrit factor in the basis. -/
theorem flag_siteOneC (σ τ : FlagPoint) :
    (4 : ℂ) * siteOne flagFactor σ τ = ∑ h, (fOne h : ℂ) * flagBasisC 0 h σ τ := by
  have h := flag_siteOne σ τ
  simp only [sparseTerm_eq] at h
  have hs : siteOne flagFactor σ τ = ((siteOne erasureKernel σ τ : ℤ) : ℂ) := by
    simp only [siteOne, flagFactor]
    split_ifs <;> simp
  rw [hs]
  simp only [flagBasisC]
  exact_mod_cast h

/-- `36 S₂` of the qutrit factor in the basis. -/
theorem flag_siteTwoC (σ τ : FlagPoint) :
    (36 : ℂ) * siteTwo flagFactor σ τ = ∑ h, (fTwo h : ℂ) * flagBasisC 0 h σ τ := by
  have h := flag_siteTwo σ τ
  simp only [sparseTerm_eq] at h
  have hs : siteTwo flagFactor σ τ = ((siteTwo erasureKernel σ τ : ℤ) : ℂ) := by
    simp only [siteTwo, flagFactor]
    split_ifs <;> simp
  rw [hs]
  simp only [flagBasisC]
  exact_mod_cast h

/-- `S₃` of the qutrit factor in the basis. -/
theorem flag_siteThreeC (σ τ : FlagPoint) :
    (1 : ℂ) * siteThree flagFactor flagFactor σ τ = ∑ h, (fThree h : ℂ) * flagBasisC 0 h σ τ := by
  have h := flag_siteThree σ τ
  simp only [sparseTerm_eq] at h
  have hs : siteThree flagFactor flagFactor σ τ =
      ((siteThree erasureKernel erasureKernel σ τ : ℤ) : ℂ) := by
    simp only [siteThree, flagFactor]
    push_cast
    rfl
  rw [hs, one_mul]
  simp only [flagBasisC]
  exact_mod_cast h

/-- `9 Γ` of the qubit basis of the side `x ⊗ L` over `ℂ`. -/
theorem dep_swapC (e : Fin 5) (σ τ : DepPoint) :
    (9 : ℂ) * depBasisC 1 e (σ.1, τ.2) (τ.1, σ.2) = ∑ g, (gammaD e g : ℂ) * depBasisC 0 g σ τ := by
  simp only [depBasisC]
  exact_mod_cast dep_swap e σ τ

/-- `36 Γ` of the qutrit basis of the side `x ⊗ L` over `ℂ`. -/
theorem flag_swapC (f : Fin 33) (σ τ : FlagPoint) :
    (36 : ℂ) * flagBasisC 1 f (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, (gammaE f h : ℂ) * flagBasisC 0 h σ τ := by
  have h := flag_swap f σ τ
  simp only [sparseTerm_eq] at h
  simp only [flagBasisC]
  exact_mod_cast h

/-! ### The coefficient table and its split -/

/-- The coefficient table of `1296 F` in `ℚ(η)`. -/
def cz (g : Fin 5) (h : Fin 33) : CubicExt :=
  (((9 * dOneZero g * fOne h + dTwoZero g * fTwo h - 162 * dThreeZZ g * fThree h : ℤ) : ℚ),
    ((9 * dOneOne g * fOne h + dTwoOne g * fTwo h - 162 * dThreeZO g * fThree h : ℤ) : ℚ),
    ((-162 * dThreeOO g * fThree h : ℤ) : ℚ))

/-- A rational multiple skipped at a zero coefficient. -/
def csparse (c : ℤ) (a : CubicExt) : CubicExt := if c = 0 then 0 else cscale (c : ℚ) a

theorem csparse_eq (c : ℤ) (a : CubicExt) : csparse c a = cscale (c : ℚ) a := by
  unfold csparse
  split_ifs with h
  · simp only [h, cscale, Int.cast_zero, zero_mul]
    rfl
  · rfl

theorem coef_combine (η : ℝ) (K : Fin 5 → Fin 33 → ℂ) :
    9 * ∑ g, ∑ h, ((dOneZero g : ℂ) + η * (dOneOne g : ℂ)) * (fOne h : ℂ) * K g h +
      ∑ g, ∑ h, ((dTwoZero g : ℂ) + η * (dTwoOne g : ℂ)) * (fTwo h : ℂ) * K g h -
      162 * ∑ g, ∑ h, ((dThreeZZ g : ℂ) + η * (dThreeZO g : ℂ) + η ^ 2 * (dThreeOO g : ℂ)) *
        (fThree h : ℂ) * K g h =
      ∑ g, ∑ h, ((ceval η (cz g h) : ℝ) : ℂ) * K g h := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [cz, ceval]
  push_cast
  ring

theorem gamma_split (η : ℝ) (pz nz : Fin 5 → Fin 33 → CubicExt)
    (hC : ∀ g h, cscale 324 (cz g h) =
      cscale 324 (pz g h) + ∑ e, ∑ f, csparse (gammaD e g * gammaE f h) (nz e f))
    (K0 K1 : Fin 5 → Fin 33 → ℂ)
    (hK1 : ∀ e f, 324 * K1 e f = ∑ g, ∑ h, (gammaD e g : ℂ) * (gammaE f h : ℂ) * K0 g h) :
    ∑ g, ∑ h, ((ceval η (cz g h) : ℝ) : ℂ) * K0 g h =
      ∑ g, ∑ h, ((ceval η (pz g h) : ℝ) : ℂ) * K0 g h +
        ∑ e, ∑ f, ((ceval η (nz e f) : ℝ) : ℂ) * K1 e f := by
  have hc : ∀ g h, ((ceval η (cz g h) : ℝ) : ℂ) = ((ceval η (pz g h) : ℝ) : ℂ) +
      1 / 324 * ∑ e, ∑ f, (gammaD e g : ℂ) * (gammaE f h : ℂ) * ((ceval η (nz e f) : ℝ) : ℂ) := by
    intro g h
    have h1 := congrArg (fun a : CubicExt => ((ceval η a : ℝ) : ℂ)) (hC g h)
    simp only [ceval_add, ceval_sum, ceval_cscale, csparse_eq] at h1
    push_cast at h1
    linear_combination h1 / 324
  have hK1' : ∀ e f, K1 e f = 1 / 324 *
      ∑ g, ∑ h, (gammaD e g : ℂ) * (gammaE f h : ℂ) * K0 g h := by
    intro e f
    rw [← hK1 e f]
    ring
  have hN : ∑ e, ∑ f, ((ceval η (nz e f) : ℝ) : ℂ) * K1 e f =
      ∑ g, ∑ h, (1 / 324 * ∑ e, ∑ f, (gammaD e g : ℂ) * (gammaE f h : ℂ) *
        ((ceval η (nz e f) : ℝ) : ℂ)) * K0 g h := by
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

/-! ### Weighted squares of label vectors -/

/-- The value of a label vector at a real point. -/
noncomputable def labVal (η : ℝ) (v : Fin 3 → Fin 13 → CubicExt) (a : Fin 3) (b : Fin 13) : ℂ :=
  ((ceval η (v a b) : ℝ) : ℂ)

/-- The square `|M z|²` of the label combination `M = Σ_{a,b} v(a, b) V_a ⊗ W_b`. -/
noncomputable def squareOf (side : Fin 2) (η : ℝ) (v : Fin 3 → Fin 13 → CubicExt)
    (z : DepPoint × FlagPoint → ℂ) : ℂ :=
  star (labelMap (depMapC side) (flagMapC side) (labVal η v) *ᵥ z) ⬝ᵥ
    (labelMap (depMapC side) (flagMapC side) (labVal η v) *ᵥ z)

/-- One term of the Gram expansion of a square. -/
noncomputable def labTerm (side : Fin 2) (η : ℝ) (v : Fin 3 → Fin 13 → CubicExt)
    (z : DepPoint × FlagPoint → ℂ) (a a' : Fin 3) (b b' : Fin 13) : ℂ :=
  labVal η v a b * labVal η v a' b' *
    kronForm (fun σ τ => ∑ o, star (depMapC side a o σ) * depMapC side a' o τ)
      (fun σ τ => ∑ o, star (flagMapC side b o σ) * flagMapC side b' o τ) z

theorem labTerm_zero_left (side : Fin 2) (η : ℝ) (v : Fin 3 → Fin 13 → CubicExt)
    (z : DepPoint × FlagPoint → ℂ) {a a' : Fin 3} {b b' : Fin 13} (h : v a b = 0) :
    labTerm side η v z a a' b b' = 0 := by
  simp [labTerm, labVal, h, ceval_zero]

theorem labTerm_zero_right (side : Fin 2) (η : ℝ) (v : Fin 3 → Fin 13 → CubicExt)
    (z : DepPoint × FlagPoint → ℂ) {a a' : Fin 3} {b b' : Fin 13} (h : v a' b' = 0) :
    labTerm side η v z a a' b b' = 0 := by
  simp [labTerm, labVal, h, ceval_zero]

theorem gram_dep (side : Fin 2) (g : Fin 5) :
    (fun σ τ => ∑ o, star (depMapC side (dPairOne g) o σ) * depMapC side (dPairTwo g) o τ) =
      depBasisC side g := by
  funext σ τ
  simp only [depMapC, depBasisC, depBasis, star_intCast, Int.cast_sum, Int.cast_mul]

theorem gram_flag (side : Fin 2) (h : Fin 33) :
    (fun σ τ => ∑ o, star (flagMapC side (flagPairOne h) o σ) * flagMapC side (flagPairTwo h) o τ) =
      flagBasisC side h := by
  funext σ τ
  simp only [flagMapC, flagBasisC, flagBasis, star_intCast, Int.cast_sum, Int.cast_mul]

/-- A square of a label vector supported in one block, in the site bases. -/
theorem squareOf_eq (side : Fin 2) (η : ℝ) (v : Fin 3 → Fin 13 → CubicExt) (tD : Fin 2)
    (tE : Fin 7) (hv : ∀ a b, v a b ≠ 0 → dType a = tD ∧ eType b = tE)
    (z : DepPoint × FlagPoint → ℂ) :
    squareOf side η v z = ∑ g, ∑ h, labVal η v (dPairOne g) (flagPairOne h) *
      labVal η v (dPairTwo g) (flagPairTwo h) *
        kronForm (depBasisC side g) (flagBasisC side h) z := by
  have hstar : ∀ a b, star (labVal η v a b) = labVal η v a b := fun a b => Complex.conj_ofReal _
  have h1 : squareOf side η v z = ∑ a, ∑ a', ∑ b, ∑ b', labTerm side η v z a a' b b' := by
    rw [squareOf, labelMap_gram]
    simp only [hstar]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h2 : ∀ a a', ∑ b, ∑ b', labTerm side η v z a a' b b' =
      ∑ h, labTerm side η v z a a' (flagPairOne h) (flagPairTwo h) := by
    intro a a'
    refine sum_sum_collapse eType flagPairOne flagPairTwo flagPairIdx flagPair_idx flagPair_of_type
      flagPair_type (labTerm side η v z a a') fun b b' hbb => ?_
    by_cases hb : v a b = 0
    · exact labTerm_zero_left side η v z hb
    by_cases hb' : v a' b' = 0
    · exact labTerm_zero_right side η v z hb'
    exact absurd ((hv a b hb).2.trans (hv a' b' hb').2.symm) hbb
  have h3 : ∑ a, ∑ a', ∑ h, labTerm side η v z a a' (flagPairOne h) (flagPairTwo h) =
      ∑ g, ∑ h, labTerm side η v z (dPairOne g) (dPairTwo g) (flagPairOne h) (flagPairTwo h) := by
    refine sum_sum_collapse dType dPairOne dPairTwo dPairIdx dPair_idx dPair_of_type dPair_type
      (fun a a' => ∑ h, labTerm side η v z a a' (flagPairOne h) (flagPairTwo h))
      fun a a' haa => Finset.sum_eq_zero fun h _ => ?_
    by_cases hb : v a (flagPairOne h) = 0
    · exact labTerm_zero_left side η v z hb
    by_cases hb' : v a' (flagPairTwo h) = 0
    · exact labTerm_zero_right side η v z hb'
    exact absurd ((hv _ _ hb).1.trans (hv _ _ hb').1.symm) haa
  rw [h1, Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => h2 a a', h3]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  rw [labTerm, gram_dep, gram_flag]

/-- A weighted sum of squares of block label vectors equals the Kronecker form of its Gram
table. -/
theorem weighted_squares (side : Fin 2) {η : ℝ} (hη : η ^ 3 + 3 * η ^ 2 - η - 1 = 0) {n : ℕ}
    (w : Fin n → CubicExt) (v : Fin n → Fin 3 → Fin 13 → CubicExt) (tD : Fin n → Fin 2)
    (tE : Fin n → Fin 7) (hv : ∀ k a b, v k a b ≠ 0 → dType a = tD k ∧ eType b = tE k)
    (T : Fin 5 → Fin 33 → CubicExt)
    (hT : ∀ g h, T g h = ∑ k, cmul (w k)
      (cmul (v k (dPairOne g) (flagPairOne h)) (v k (dPairTwo g) (flagPairTwo h))))
    (z : DepPoint × FlagPoint → ℂ) :
    ∑ k, ((ceval η (w k) : ℝ) : ℂ) * squareOf side η (v k) z =
      ∑ g, ∑ h, ((ceval η (T g h) : ℝ) : ℂ) *
        kronForm (depBasisC side g) (flagBasisC side h) z := by
  simp only [fun k => squareOf_eq side η (v k) (tD k) (tE k) (hv k) z, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hT, ceval_sum, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ceval_cmul hη, ceval_cmul hη]
  simp only [labVal]
  push_cast
  ring

/-- The Schwarz form of a channel whose kernel is the product of the qubit factor and the erasure
kernel, as weighted squares, from the label data and its three tables. -/
theorem schwarz_identity_of {η : ℝ} (hη : η ^ 3 + 3 * η ^ 2 - η - 1 = 0) {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
    (hK : ∀ y y' a b, heisKernel K y y' a b =
      qubitFactor η y.1 y'.1 a.1 b.1 * flagFactor y.2 y'.2 a.2 b.2)
    {n m : ℕ} (wP : Fin n → CubicExt) (vP : Fin n → Fin 3 → Fin 13 → CubicExt)
    (tDP : Fin n → Fin 2) (tEP : Fin n → Fin 7)
    (hvP : ∀ k a b, vP k a b ≠ 0 → dType a = tDP k ∧ eType b = tEP k)
    (wN : Fin m → CubicExt) (vN : Fin m → Fin 3 → Fin 13 → CubicExt)
    (tDN : Fin m → Fin 2) (tEN : Fin m → Fin 7)
    (hvN : ∀ k a b, vN k a b ≠ 0 → dType a = tDN k ∧ eType b = tEN k)
    (pz nz : Fin 5 → Fin 33 → CubicExt)
    (hP : ∀ g h, pz g h = ∑ k, cmul (wP k)
      (cmul (vP k (dPairOne g) (flagPairOne h)) (vP k (dPairTwo g) (flagPairTwo h))))
    (hN : ∀ g h, nz g h = ∑ k, cmul (wN k)
      (cmul (vN k (dPairOne g) (flagPairOne h)) (vN k (dPairTwo g) (flagPairTwo h))))
    (hC : ∀ g h, cscale 324 (cz g h) =
      cscale 324 (pz g h) + ∑ e, ∑ f, csparse (gammaD e g * gammaE f h) (nz e f))
    (x : Fin 2 × Fin 3 → ℂ) (L : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) :
    (1296 : ℂ) * (star x ⬝ᵥ ((adjointMap K (L * Lᴴ + Lᴴ * L) -
        (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ)) *ᵥ x)) =
      ∑ k, ((ceval η (wP k) : ℝ) : ℂ) * squareOf 0 η (vP k) (liftConj x L) +
        ∑ k, ((ceval η (wN k) : ℝ) : ℂ) * squareOf 1 η (vN k) (liftPlain x L) := by
  rw [schwarzForm_eq K (qubitFactor η) flagFactor hK (qubitFactor_star η) flagFactor_star]
  have hr : ∀ a b c : ℂ, (1296 : ℂ) * (a + b - 2 * c) =
      9 * (36 * 4 * a) + 36 * 36 * b - 162 * (16 * 1 * c) := fun a b c => by ring
  rw [hr, kronForm_expand 36 4 _ _ _ (depBasisC 0) _ (flagBasisC 0) (qubit_siteOne η)
      flag_siteOneC,
    kronForm_expand 36 36 _ _ _ (depBasisC 0) _ (flagBasisC 0) (qubit_siteTwo η) flag_siteTwoC,
    kronForm_expand 16 1 _ _ _ (depBasisC 0) _ (flagBasisC 0) (qubit_siteThree η)
      flag_siteThreeC,
    coef_combine η (fun g h => kronForm (depBasisC 0 g) (flagBasisC 0 h) (liftConj x L))]
  have hK1 : ∀ e f, (324 : ℂ) * kronForm (depBasisC 1 e) (flagBasisC 1 f) (liftPlain x L) =
      ∑ g, ∑ h, (gammaD e g : ℂ) * (gammaE f h : ℂ) *
        kronForm (depBasisC 0 g) (flagBasisC 0 h) (liftConj x L) := by
    intro e f
    rw [kronForm_swap, show (324 : ℂ) = 9 * 36 by norm_num]
    exact kronForm_expand 9 36 _ _ (fun g => (gammaD e g : ℂ)) (depBasisC 0)
      (fun h => (gammaE f h : ℂ)) (flagBasisC 0) (dep_swapC e) (flag_swapC f) _
  rw [gamma_split η pz nz hC _ _ hK1, weighted_squares 0 hη wP vP tDP tEP hvP pz hP,
    weighted_squares 1 hη wN vN tDN tEN hvN nz hN]

/-! ### The certificate at the root of `η³ + 3η² - η - 1` -/

/-- The lower end of a rational bracket of the root. -/
def etaLo : ℚ := 337565435283 / 500000000000

/-- The upper end of a rational bracket of the root. -/
def etaHi : ℚ := 675130870567 / 1000000000000

/-- Weights of the squares on the side `x ⊗ conj L`. -/
def wP : Fin 22 → CubicExt :=
  ![(9684 / 25, 864, -648),
    (-9190110744 / 304870859, 33650989488 / 304870859, 5014710000 / 304870859),
    (100774297044 / 130756475, -4832990064 / 5230259, -1368260100 / 5230259),
    (8694 / 25, 216, -648),
    (-8249184909 / 153223190, 1571990328 / 15322319, 717225678 / 15322319),
    (494044509384 / 1789897535, -72566817840 / 357979507, -106207044696 / 357979507),
    (324, -432, 0),
    (-1738503 / 14375, 610416 / 2875, -117612 / 14375),
    (-963 / 25, 432, 0),
    (3337245385353 / 45990963925, -105361288164 / 1839638557, -34106702400 / 1839638557),
    (2214 / 5, 0, 0),
    (110646 / 5125, 134136 / 205, -38880 / 41),
    (15192 / 25, -864, 0),
    (-25320879936 / 86820775, 1596544992 / 3472831, -24640200 / 3472831),
    (1134, -1296, -486),
    (6588 / 25, -324, 0),
    (9639 / 25, -162, 0),
    (-222328832724 / 84670225, 10659729600 / 3386809, 4021002000 / 3386809),
    (-4374 / 25, 324, 0),
    (6291 / 25, -324, 0),
    (162 / 5, 0, 0),
    (-10584 / 25, 648, 0)]

/-- Qubit types of the squares on the side `x ⊗ conj L`. -/
def tDP : Fin 22 → Fin 2 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Qutrit types of the squares on the side `x ⊗ conj L`. -/
def tEP : Fin 22 → Fin 7 := ![0, 0, 0, 2, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 0, 0, 2, 2, 3, 4, 5, 6]

/-- Label vectors of the squares on the side `x ⊗ conj L`. -/
def vPData : Fin 22 → Fin 3 → Fin 13 → CubicExt :=
  ![![![(196479150 / 304870859, -126836700 / 304870859, -32922450 / 304870859), 0,
        (-683351700 / 304870859, 646631700 / 304870859, 290393400 / 304870859), (1, 0, 0), 0, 0,
        0, 0, 0, 0, 0, 0, 0],
      ![(-98239575 / 304870859, 63418350 / 304870859, 16461225 / 304870859), 0,
        (341675850 / 304870859, -323315850 / 304870859, -145196700 / 304870859),
        (117239072 / 304870859, -207327375 / 304870859, -87156675 / 304870859), 0, 0, 0, 0, 0,
        0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![(1, 1, 0), 0, (-2, 0, 0), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![(-1 / 2, -1 / 2, 0), 0, (1, 0, 0),
        (-26944353 / 10460518, 21204297 / 10460518, 5579325 / 5230259), 0, 0, 0, 0, 0, 0, 0, 0,
        0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, (1, 0, 0), 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, (1, 0, 0), 0,
        (29403700 / 15322319, -40060000 / 15322319, -12155300 / 15322319), 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, (-36723911 / 30644638, 17897025 / 15322319, 6724200 / 15322319), 0,
        (-14701850 / 15322319, 20030000 / 15322319, 6077650 / 15322319), 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0,
        (-3317728720 / 1073938521, 3603320000 / 1073938521, 902500560 / 357979507), 0, 0, 0, 0,
        0],
      ![0, 0, 0, 0, 0, (1, 0, 0), 0,
        (1658864360 / 1073938521, -1801660000 / 1073938521, -451250280 / 357979507), 0, 0, 0, 0,
        0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, (-2, 0, 0), 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, (1, 0, 0), 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, (1 / 2, 0, 0), 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, (-959 / 2300, 99 / 230, 66 / 575), 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, (1 / 2, 0, 0), 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1, 0, 0), 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        (-1187438810 / 1839638557, 1141014600 / 1839638557, 369360000 / 1839638557), 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1, 0, 0), 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1 / 2, 0, 0), 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-103 / 205, 30 / 41, 0), 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1 / 2, 0, 0), 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1, 0, 0)],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        (-2932934 / 3472831, 3249675 / 3472831, 877500 / 3472831)],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1, 0, 0)],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![(1 / 3, 1 / 3, 0), 0, (1 / 3, 0, 0), (1 / 3, 1 / 3, 0), 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, (1 / 3, 0, 0), 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, (1 / 3, 0, 0), 0,
        (7508300 / 10160427, -6413300 / 10160427, -2451100 / 10160427), 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, (1 / 3, 0, 0), 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, (1 / 6, 0, 0), 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1 / 3, 0, 0), 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1 / 6, 0, 0), 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1 / 3, 0, 0)]]]

/-- The label vectors restricted to their blocks. -/
def vP (k : Fin 22) (a : Fin 3) (b : Fin 13) : CubicExt :=
  if dType a = tDP k ∧ eType b = tEP k then vPData k a b else 0

/-- Weights of the squares on the side `x ⊗ L`. -/
def wN : Fin 23 → CubicExt :=
  ![(25272 / 25, 0, 0),
    (2658 / 13, -2508 / 13, -150 / 13),
    (-18963849276 / 35979191, 23893536168 / 35979191, 8703607788 / 35979191),
    (-477224703 / 5291525, 46464516 / 211661, -1026675 / 211661),
    (13284 / 25, 0, 0),
    (87804 / 1025, 0, 0),
    (142938 / 6775, 23850 / 271, 0),
    (972 / 25, 0, 0),
    (648 / 25, 0, 0),
    (7776 / 25, 0, 0),
    (918 / 25, 0, 0),
    (8424 / 25, 0, 0),
    (8262 / 325, 0, 0),
    (972 / 25, 0, 0),
    (972 / 25, 0, 0),
    (1134, -1296, -486),
    (-3564 / 25, 324, 0),
    (4212 / 25, 0, 0),
    (972 / 25, 16200 / 13, -24300 / 13),
    (1296 / 25, 0, 0),
    (972 / 25, 0, 0),
    (972 / 25, 0, 0),
    (324 / 5, 0, 0)]

/-- Qubit types of the squares on the side `x ⊗ L`. -/
def tDN : Fin 23 → Fin 2 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Qutrit types of the squares on the side `x ⊗ L`. -/
def tEN : Fin 23 → Fin 7 := ![0, 0, 0, 0, 2, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 0, 0, 2, 2, 3, 4, 5, 6]

/-- Label vectors of the squares on the side `x ⊗ L`. -/
def vNData : Fin 23 → Fin 3 → Fin 13 → CubicExt :=
  ![![![(25 / 117, 50 / 117, 0), 0, (-50 / 117, 50 / 117, 25 / 117), (1, 0, 0), 0, 0, 0, 0, 0, 0, 0,
        0, 0],
      ![(-25 / 234, 25 / 234, 0), 0, (25 / 117, -125 / 234, -25 / 234), (-1 / 13, 0, 0), 0, 0,
        0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![(-14909458 / 35979191, 8997600 / 35979191, -611250 / 35979191), 0,
        (-6285900 / 35979191, -122721406 / 35979191, -32530616 / 35979191), 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0],
      ![(1, 0, 0), 0, (-25381512 / 35979191, 56861903 / 35979191, 16570933 / 35979191),
        (36539775 / 35979191, -2070000 / 35979191, 140625 / 35979191), 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![(-1, -2, -1), 0, (-1, 2, 1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, (1, 0, 0), (-37319 / 423322, -99013 / 423322, 7531 / 423322), 0, 0, 0, 0, 0, 0, 0,
        0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, (1, 0, 0), 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, (1, 0, 0), 0, (-50 / 123, 200 / 123, 50 / 123), 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, (-4 / 41, 0, 0), 0, (25 / 123, -100 / 123, -25 / 123), 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, (275 / 271, -1100 / 271, -275 / 271), 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, (1, 0, 0), 0, (-275 / 542, 550 / 271, 275 / 542), 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, (-2, 0, 0), 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, (1, 0, 0), 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, (1 / 2, 0, 0), 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, (1 / 2, 0, 0), 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1, 0, 0), 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 / 12, 0, 0), 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1, 0, 0), 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1 / 2, 0, 0), 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 / 52, 0, 0), 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1 / 2, 0, 0), 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1, 0, 0)],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1, 0, 0)],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![(-1 / 3, -1 / 3, 0), 0, (1 / 3, 0, 0), (-1 / 3, -1 / 3, 0), 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, (1 / 3, 0, 0), 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, (1 / 3, 0, 0), 0, (-25 / 39, 25 / 39, 25 / 39), 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, (1 / 3, 0, 0), 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, (1 / 6, 0, 0), 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1 / 3, 0, 0), 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1 / 6, 0, 0), 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1 / 3, 0, 0)]]]

/-- The label vectors restricted to their blocks. -/
def vN (k : Fin 23) (a : Fin 3) (b : Fin 13) : CubicExt :=
  if dType a = tDN k ∧ eType b = tEN k then vNData k a b else 0

/-- The Gram table of the squares on the side `x ⊗ conj L`. -/
def pz : Fin 5 → Fin 33 → CubicExt :=
  ![![(216, 432, -648), 0, (432, -432, -864), (216, 432, -648), 0, 0, 0, 0, (432, -432, -864), 0,
      (-864, 1728, 0), (432, -432, -864), (216, 432, -648), 0, (432, -432, -864),
      (9684 / 25, 864, -648), 0, (8694 / 25, 216, -648), 0, (648, 0, -1512), 0, 0, 0,
      (648, 0, -1512), 0, (6048 / 5, 0, -2592), (81, -108, 0), 0, 0, 0, (-963 / 25, 432, 0),
      (1107 / 10, 0, 0), (15192 / 25, -864, 0)],
    ![(-108, -216, 324), 0, (-216, 216, 432), (-108, -216, 324), 0, 0, 0, 0, (-216, 216, 432),
      0, (432, -864, 0), (-216, 216, 432), (-108, -216, 324), 0, (-216, 216, 432),
      (-5328 / 25, -108, 324), 0, (-5643 / 25, 54, 324), 0, (-324, 0, 756), 0, 0, 0,
      (-324, 0, 756), 0, (-3024 / 5, 0, 1296), (-4617 / 50, 135, 0), 0, 0, 0,
      (558 / 5, -216, 0), (-2781 / 25, 162, 0), (-18288 / 25, 1080, 0)],
    ![(-108, -216, 324), 0, (-216, 216, 432), (-108, -216, 324), 0, 0, 0, 0, (-216, 216, 432),
      0, (432, -864, 0), (-216, 216, 432), (-108, -216, 324), 0, (-216, 216, 432),
      (-5328 / 25, -108, 324), 0, (-5643 / 25, 54, 324), 0, (-324, 0, 756), 0, 0, 0,
      (-324, 0, 756), 0, (-3024 / 5, 0, 1296), (-4617 / 50, 135, 0), 0, 0, 0,
      (558 / 5, -216, 0), (-2781 / 25, 162, 0), (-18288 / 25, 1080, 0)],
    ![(54, 108, -162), 0, (108, -108, -216), (54, 108, -162), 0, 0, 0, 0, (108, -108, -216), 0,
      (-216, 432, 0), (108, -108, -216), (54, 108, -162), 0, (108, -108, -216),
      (5742 / 25, -108, -162), 0, (4806 / 25, -108, -162), 0, (162, 0, -378), 0, 0, 0,
      (162, 0, -378), 0, (1512 / 5, 0, -648), (1944 / 25, -108, 0), 0, 0, 0,
      (-1071 / 25, 108, 0), (5859 / 50, -162, 0), (14976 / 25, -864, 0)],
    ![(36, -36, 0), 0, (72, -72, -36), (36, -36, 0), 0, 0, 0, 0, (72, -72, -36), 0,
      (126, -144, -54), (72, -72, -36), (36, -36, 0), 0, (72, -72, -36), (1632 / 25, -72, 0), 0,
      (1071 / 25, -18, 0), 0, (108, -108, -36), 0, 0, 0, (108, -108, -36), 0, (396 / 25, 0, 0),
      (-243 / 50, 9, 0), 0, 0, 0, (699 / 25, -36, 0), (9 / 10, 0, 0), (-1176 / 25, 72, 0)]]

/-- The Gram table of the squares on the side `x ⊗ L`. -/
def nz : Fin 5 → Fin 33 → CubicExt :=
  ![![(216, 432, 0), 0, (-432, 432, 216), (216, 432, 0), 0, 0, 0, 0, (-432, 432, 216), 0,
      (-864, 1728, 648), (-432, 432, 216), (216, 432, 0), 0, (-432, 432, 216),
      (25272 / 25, 0, 0), 0, (13284 / 25, 0, 0), 0, (-216, 864, 216), 0, 0, 0, (-216, 864, 216),
      0, (28512 / 25, 0, 0), (243 / 25, 0, 0), 0, 0, 0, (7776 / 25, 0, 0), (2106 / 25, 0, 0),
      (972 / 25, 0, 0)],
    ![(-108, 108, 0), 0, (216, -540, -108), (-108, 108, 0), 0, 0, 0, 0, (216, -540, -108), 0,
      (432, -540, -324), (216, -540, -108), (-108, 108, 0), 0, (216, -540, -108),
      (-1944 / 25, 0, 0), 0, (-1296 / 25, 0, 0), 0, (108, -432, -108), 0, 0, 0,
      (108, -432, -108), 0, (-14256 / 25, 0, 0), 0, 0, 0, 0, (-648 / 25, 0, 0),
      (-81 / 25, 0, 0), 0],
    ![(-108, 108, 0), 0, (216, -540, -108), (-108, 108, 0), 0, 0, 0, 0, (216, -540, -108), 0,
      (432, -540, -324), (216, -540, -108), (-108, 108, 0), 0, (216, -540, -108),
      (-1944 / 25, 0, 0), 0, (-1296 / 25, 0, 0), 0, (108, -432, -108), 0, 0, 0,
      (108, -432, -108), 0, (-14256 / 25, 0, 0), 0, 0, 0, 0, (-648 / 25, 0, 0),
      (-81 / 25, 0, 0), 0],
    ![(216, -216, 0), 0, (-270, 432, 54), (216, -216, 0), 0, 0, 0, 0, (-270, 432, 54), 0,
      (-54, 108, 162), (-270, 432, 54), (216, -216, 0), 0, (-270, 432, 54), (648 / 5, 0, 0), 0,
      (2268 / 25, 0, 0), 0, (-54, 216, 54), 0, 0, 0, (-54, 216, 54), 0, (7128 / 25, 0, 0),
      (162 / 25, 0, 0), 0, 0, 0, (972 / 25, 0, 0), (162 / 25, 0, 0), (972 / 25, 0, 0)],
    ![(36, -36, 0), 0, (-72, 72, 36), (36, -36, 0), 0, 0, 0, 0, (-72, 72, 36), 0,
      (126, -144, -54), (-72, 72, 36), (36, -36, 0), 0, (-72, 72, 36), (504 / 25, 0, 0), 0,
      (468 / 25, 0, 0), 0, (-36, 36, 36), 0, 0, 0, (-36, 36, 36), 0, (108 / 25, 0, 0),
      (36 / 25, 0, 0), 0, 0, 0, (108 / 25, 0, 0), (27 / 25, 0, 0), (36 / 5, 0, 0)]]

theorem vP_support : ∀ k a b, vP k a b ≠ 0 → dType a = tDP k ∧ eType b = tEP k := by
  intro k a b h
  unfold vP at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

theorem vN_support : ∀ k a b, vN k a b ≠ 0 → dType a = tDN k ∧ eType b = tEN k := by
  intro k a b h
  unfold vN at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

/-- The Gram table of the side `x ⊗ conj L` (fixed certificate). -/
theorem pz_gram : ∀ g h, pz g h = ∑ k, cmul (wP k)
    (cmul (vP k (dPairOne g) (flagPairOne h)) (vP k (dPairTwo g) (flagPairTwo h))) := by
  decide +kernel

/-- The Gram table of the side `x ⊗ L` (fixed certificate). -/
theorem nz_gram : ∀ g h, nz g h = ∑ k, cmul (wN k)
    (cmul (vN k (dPairOne g) (flagPairOne h)) (vN k (dPairTwo g) (flagPairTwo h))) := by
  decide +kernel

/-- The split `324 c = 324 p + Γ n` of the coefficient table (fixed certificate). -/
theorem cz_split : ∀ g h, cscale 324 (cz g h) =
    cscale 324 (pz g h) + ∑ e, ∑ f, csparse (gammaD e g * gammaE f h) (nz e f) := by
  decide +kernel

/-- The weights are positive on the bracket (fixed certificate). -/
theorem weights_pos :
    (∀ k, 0 < lowerBound etaLo etaHi (wP k)) ∧ ∀ k, 0 < lowerBound etaLo etaHi (wN k) := by
  decide +kernel

theorem bracket :
    etaLo ^ 3 + 3 * etaLo ^ 2 - etaLo - 1 < 0 ∧ 0 < etaHi ^ 3 + 3 * etaHi ^ 2 - etaHi - 1 := by
  norm_num [etaLo, etaHi]

/-- The root `η_E` of `η³ + 3η² - η - 1` in the bracket. -/
theorem exists_root : ∃ η : ℝ, η ^ 3 + 3 * η ^ 2 - η - 1 = 0 ∧ (etaLo : ℝ) ≤ η ∧ η ≤ etaHi := by
  have hlo : (etaLo : ℝ) ^ 3 + 3 * (etaLo : ℝ) ^ 2 - etaLo - 1 < 0 := by exact_mod_cast bracket.1
  have hhi : 0 < (etaHi : ℝ) ^ 3 + 3 * (etaHi : ℝ) ^ 2 - etaHi - 1 := by exact_mod_cast bracket.2
  have hle : (etaLo : ℝ) ≤ etaHi := by norm_num [etaLo, etaHi]
  have hc : ContinuousOn (fun η : ℝ => η ^ 3 + 3 * η ^ 2 - η - 1) (Set.Icc (etaLo : ℝ) etaHi) := by
    fun_prop
  obtain ⟨η, hη, he⟩ := intermediate_value_Icc hle hc ⟨hlo.le, hhi.le⟩
  exact ⟨η, he, hη.1, hη.2⟩

/-- The kernel of `D_p ⊗ E` at `p = 3(1 - η)/4` is the product of the two factors. -/
theorem heisKernel_eq_factor {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (y y' a b : Fin 2 × Fin 3) :
    heisKernel (tensor (depolarizing (3 * (1 - η) / 4)) halfErasure) y y' a b =
      qubitFactor η y.1 y'.1 a.1 b.1 * flagFactor y.2 y'.2 a.2 b.2 := by
  rw [heisKernel_tensor_halfErasure (by linarith) (by linarith)]
  have he : 1 - 4 * (3 * (1 - η) / 4) / 3 = η := by ring
  rw [he]
  simp only [erasurePartZero, erasurePartOne, qubitFactor, flagFactor, depKernelZero, depKernelOne]
  split_ifs <;> push_cast <;> ring

theorem nonneg_of_nonneg_mul_ofNat {F : ℂ} (h : 0 ≤ (1296 : ℂ) * F) : 0 ≤ F := by
  have e : F = ((1 / 1296 : ℝ) : ℂ) * ((1296 : ℂ) * F) := by
    push_cast
    ring
  rw [e]
  exact mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) h

/-- `D_p ⊗ E` passes the Schwarz test at `p_E = 3(1 - η_E)/4`, `η_E` the root in the bracket. -/
theorem schwarzTest_halfErasure_root {η : ℝ} (hη : η ^ 3 + 3 * η ^ 2 - η - 1 = 0)
    (hlo : (etaLo : ℝ) ≤ η) (hhi : η ≤ etaHi) :
    SchwarzTest (tensor (depolarizing (3 * (1 - η) / 4)) halfErasure) := by
  have hlo' : (0 : ℝ) ≤ η := le_trans (by norm_num [etaLo]) hlo
  have hhi' : η ≤ 1 := le_trans hhi (by norm_num [etaHi])
  have h0 : (0 : ℚ) ≤ etaLo := by norm_num [etaLo]
  intro L
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp only [IsHermitian, conjTranspose_sub, conjTranspose_smul, ← adjointMap_conjTranspose,
      conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, star_ofNat]
  · refine nonneg_of_nonneg_mul_ofNat ?_
    rw [schwarz_identity_of hη _ (heisKernel_eq_factor hlo' hhi') wP vP tDP tEP vP_support wN vN
      tDN tEN vN_support pz nz pz_gram nz_gram cz_split x L]
    refine add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg ?_ (dotProduct_star_self_nonneg _))
      (Finset.sum_nonneg fun k _ => mul_nonneg ?_ (dotProduct_star_self_nonneg _))
    · exact Complex.zero_le_real.mpr (ceval_pos_of_lowerBound h0 hlo hhi (weights_pos.1 k)).le
    · exact Complex.zero_le_real.mpr (ceval_pos_of_lowerBound h0 hlo hhi (weights_pos.2 k)).le

/-- The satisfaction side of the erasure threshold: `D_p ⊗ E` passes the Schwarz test whenever
`y³ - 4y + 2 ≤ 0`, `y = 2 - 4p/3`, and `p ≤ 3/4`. -/
theorem schwarzTest_halfErasure_of_cubic {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 3 / 4)
    (hc : (2 - 4 * p / 3) ^ 3 - 4 * (2 - 4 * p / 3) + 2 ≤ 0) :
    SchwarzTest (tensor (depolarizing p) halfErasure) := by
  obtain ⟨η, hη, hlo, hhi⟩ := exists_root
  have hlo' : (67 / 100 : ℝ) ≤ η := le_trans (by norm_num [etaLo]) hlo
  have hhi' : η ≤ 1 := le_trans hhi (by norm_num [etaHi])
  have hpE : 3 * (1 - η) / 4 ≤ p := by
    by_contra hlt
    have hlt' : p < 3 * (1 - η) / 4 := not_le.mp hlt
    have hu : η < 1 - 4 * p / 3 := by linarith
    have e : (2 - 4 * p / 3) ^ 3 - 4 * (2 - 4 * p / 3) + 2 =
        (1 - 4 * p / 3) ^ 3 + 3 * (1 - 4 * p / 3) ^ 2 - (1 - 4 * p / 3) - 1 := by ring
    have hfac : ((1 - 4 * p / 3) ^ 3 + 3 * (1 - 4 * p / 3) ^ 2 - (1 - 4 * p / 3) - 1) -
        (η ^ 3 + 3 * η ^ 2 - η - 1) = ((1 - 4 * p / 3) - η) * ((1 - 4 * p / 3) ^ 2 +
          (1 - 4 * p / 3) * η + η ^ 2 + 3 * (1 - 4 * p / 3) + 3 * η - 1) := by ring
    have hu0 : (0 : ℝ) < 1 - 4 * p / 3 := by linarith
    have hη0 : (0 : ℝ) < η := by linarith
    have hm : 0 < (1 - 4 * p / 3) * η := mul_pos hu0 hη0
    have hs1 := sq_nonneg (1 - 4 * p / 3)
    have hs2 := sq_nonneg η
    have hpos : 0 < ((1 - 4 * p / 3) - η) * ((1 - 4 * p / 3) ^ 2 + (1 - 4 * p / 3) * η + η ^ 2 +
        3 * (1 - 4 * p / 3) + 3 * η - 1) :=
      mul_pos (by linarith) (by linarith)
    linarith
  exact schwarzTest_tensor_depolarizing_mono (by linarith) hpE hp
    (schwarzTest_halfErasure_root hη hlo hhi)

/-- The erasure threshold in closed form: on `[0, 3/4]`, `D_p ⊗ E` passes the Schwarz test exactly
when `y³ - 4y + 2 ≤ 0`, `y = 2 - 4p/3`. -/
theorem schwarzTest_halfErasure_iff {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 3 / 4) :
    SchwarzTest (tensor (depolarizing p) halfErasure) ↔
      (2 - 4 * p / 3) ^ 3 - 4 * (2 - 4 * p / 3) + 2 ≤ 0 :=
  ⟨cubic_nonpos_of_schwarzTest_halfErasure h0 (by linarith),
    schwarzTest_halfErasure_of_cubic h0 hp⟩

end HalfErasure

end DepolarizingThreshold
