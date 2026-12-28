import DepolarizingThreshold.DecomposableNoise
import DepolarizingThreshold.SecondLevelFrame
import DepolarizingThreshold.ErasureValuedCone
import DepolarizingThreshold.ZeroSide
import DepolarizingThreshold.SchwarzThreeUsesFrontier

/-! The decomposable class gives the symmetrized Schwarz test, for every number of uses and every
noise level.

On `m` uses of `D_p` (`0 ≤ p ≤ 1`, `η = 1 - 4p/3`) the Schwarz form
`F(x, L) = xᴴ (Φ(L Lᴴ + Lᴴ L) - 2 Φ(L) Φ(L)ᴴ) x` is the Hermitian form `zᴴ W z` in
`z = x ⊗ conj L` with `W = w₁^{⊗m} + w₂^{⊗m} - 2 w₃^{⊗m}`, and the site matrices lie in the
commutant spanned by `B₀₀, B₀₁, B₁₀, B₁₁, 9 Π`: `9 w₁ = Σ_g c₁(η)_g C_g`, `9 w₂ = Σ_g c₂(η)_g C_g`,
`9 w₃ = Σ_g c₃(η)_g C_g` with the vectors `siteVecOne`, `siteVecTwo`, `siteVecThree` of
`DecomposableNoise`. Each site identity splits along the two tables of the site kernel
`χ_η = η [y = a][y' = b] + ((1 - η)/2) [y = y'][a = b]` (`scaleKernel_split`), so the dependence
on `η` is symbolic and only fixed integer tables are checked. Hence (`schwarz_form_expand`)
`9^m F(x, L) = Σ_f (∏ c₁ + ∏ c₂ - 2 ∏ c₃)(f) · S₀(f)`, with `S_side(f)` the form of the site
product of the basis strings `f : Fin m → Fin 5` (site products `sitePow` and the coordinate sums of
`SecondLevelFrame`).

Positivity of a label matrix makes the paired sum a Gram sum (`labelForm_nonneg`):
`Σ_f P(f) S(f) = Σ_{ι, ι'} P̂(ι, ι') ⟨u_ι, u_ι'⟩` with `u_ι = (⊗_i V_{ι_i}) z` and
`P̂ = labelMatrix P`, and a real positive semidefinite matrix pairs nonnegatively with every complex
Gram matrix (`real_form_nonneg`). The swap image is the form on the side `x ⊗ L` (`swapImage_form`):
`Σ_f (Γ^{⊗m} Q)(f) S₀(f) = 9^m Σ_g Q(g) S₁(g)`. So `DecomposableAt p m` gives
`SchwarzTest (krausPow (depolarizing p) m)` (`schwarzTest_of_decomposableAt`), uniformly in `m`.

Consequences: a noise level at which the class holds for every `m` has zero capacity, and so has
every level above it (`zeroCapacity_of_decomposableAt_le`); the class is empty for
`p ≤ 22139/100000` and `m ≥ 3` (`not_decomposableAt_of_le_frontier`); every tensor power of
`D_{1/4}` passes the test (`schwarzTest_quarter_pow`); a valued recursion certificate of the
half-erasure node at `p` gives zero capacity on `[p, 1]`
(`HalfErasure.ValuedRecursionCertificate.zeroCapacity_of_le`), and at `p < 1/4` it refutes
`Statement` (`HalfErasure.ValuedRecursionCertificate.not_statement`).

Tactic marks: `decide +kernel` 5 uses, each on one fixed integer table of site points
(`oneA_basis`, `nine_oneB`, `nine_twoA`, `twoB_eq_oneB`, `threeTables_basis`); no `fin_cases`.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

/-! ### Real positive semidefinite matrices on complex vectors -/

/-- A real positive semidefinite matrix has a nonnegative Hermitian form on complex vectors. -/
theorem real_form_nonneg {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (v : n → ℂ) : 0 ≤ ∑ i, ∑ j, star (v i) * (A i j : ℂ) * v j := by
  have hsym : ∀ i j, A j i = A i j := fun i j => by simpa using hA.1.apply i j
  have hterm : ∀ i j, star (v i) * (A i j : ℂ) * v j =
      (((v i).re * A i j * (v j).re + (v i).im * A i j * (v j).im : ℝ) : ℂ) +
        (((v i).re * A i j * (v j).im - (v i).im * A i j * (v j).re : ℝ) : ℂ) * Complex.I := by
    intro i j
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im]
    · simp [Complex.mul_re, Complex.mul_im]
      ring
  have ha : 0 ≤ ∑ i, ∑ j, (v i).re * (A i j * (v j).re) := by
    have h := hA.dotProduct_mulVec_nonneg fun i => (v i).re
    simpa [dotProduct, mulVec, Finset.mul_sum] using h
  have hb : 0 ≤ ∑ i, ∑ j, (v i).im * (A i j * (v j).im) := by
    have h := hA.dotProduct_mulVec_nonneg fun i => (v i).im
    simpa [dotProduct, mulVec, Finset.mul_sum] using h
  have hre : 0 ≤ ∑ i, ∑ j, ((v i).re * A i j * (v j).re + (v i).im * A i j * (v j).im) := by
    have e : ∑ i, ∑ j, ((v i).re * A i j * (v j).re + (v i).im * A i j * (v j).im) =
        (∑ i, ∑ j, (v i).re * (A i j * (v j).re)) + ∑ i, ∑ j, (v i).im * (A i j * (v j).im) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact add_nonneg ha hb
  have him : ∑ i, ∑ j, ((v i).re * A i j * (v j).im - (v i).im * A i j * (v j).re) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym]
    ring
  have hsum : ∑ i, ∑ j, star (v i) * (A i j : ℂ) * v j =
      ((∑ i, ∑ j, ((v i).re * A i j * (v j).re + (v i).im * A i j * (v j).im) : ℝ) : ℂ) +
        ((∑ i, ∑ j, ((v i).re * A i j * (v j).im - (v i).im * A i j * (v j).re) : ℝ) : ℂ) *
          Complex.I := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hterm i j
  rw [hsum, him, Complex.ofReal_zero, zero_mul, add_zero]
  exact Complex.zero_le_real.mpr hre

/-- A real positive semidefinite matrix pairs nonnegatively with a complex Gram matrix. -/
theorem gram_pairing_nonneg {n κ : Type*} [Fintype n] [Fintype κ] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (u : n → κ → ℂ) :
    0 ≤ ∑ ι, ∑ ι', (A ι ι' : ℂ) * (star (u ι) ⬝ᵥ u ι') := by
  have e : ∑ ι, ∑ ι', (A ι ι' : ℂ) * (star (u ι) ⬝ᵥ u ι') =
      ∑ o, ∑ ι, ∑ ι', star (u ι o) * (A ι ι' : ℂ) * u ι' o := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
    rw [sum_comm_three]
    exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun ι _ =>
      Finset.sum_congr rfl fun ι' _ => by ring
  rw [e]
  exact Finset.sum_nonneg fun o _ => real_form_nonneg hA fun ι => u ι o

/-! ### The label Gram law on `m` sites -/

section Labels

variable {m : ℕ}

/-- The coefficient at the label pair of a basis string. -/
theorem labelMatrix_pair (X : (Fin m → Fin 5) → ℝ) (g : Fin m → Fin 5) :
    labelMatrix X (fun i => pairOne (g i)) (fun i => pairTwo (g i)) = X g := by
  simp only [labelMatrix, of_apply]
  rw [Finset.sum_eq_single g]
  · simp
  · intro f _ hf
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hf (funext fun i => pair_ext _ _ (congrFun h1 i) (congrFun h2 i))
  · simp

/-- Collapse of the label sums on a basis string. -/
theorem sum_labels_collapse_pow (G : (Fin m → Fin 3) → (Fin m → Fin 3) → ℂ)
    (f : Fin m → Fin 5) :
    ∑ ι, ∑ ι', (∏ i, if pairOne (f i) = ι i ∧ pairTwo (f i) = ι' i then (1 : ℂ) else 0) *
        G ι ι' = G (fun i => pairOne (f i)) (fun i => pairTwo (f i)) := by
  rw [Finset.sum_eq_single (fun i => pairOne (f i)), Finset.sum_eq_single (fun i => pairTwo (f i))]
  · simp
  · intro ι' _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun hc => hi hc.2.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro ι _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine Finset.sum_eq_zero fun ι' _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun hc => hi hc.1.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The quadratic form of the basis string `f` on one side, on `m` sites. -/
noncomputable def basisFormPow (side : Fin 2) (z : (Fin m → SitePoint) → ℂ)
    (f : Fin m → Fin 5) : ℂ :=
  star z ⬝ᵥ (sitePow (fun i σ τ => (siteBasis side (f i) σ τ : ℂ)) *ᵥ z)

/-- The label vector `(⊗_i V_{ι_i}) z` on one side. -/
noncomputable def labelVec (side : Fin 2) (z : (Fin m → SitePoint) → ℂ) (ι : Fin m → Fin 3) :
    (Fin m → SiteOut) → ℂ :=
  sitePow (fun i => siteMapC side (ι i)) *ᵥ z

/-- The Gram matrices of the site maps, as site products of basis elements. -/
theorem sitePow_labelGram (side : Fin 2) (ι ι' : Fin m → Fin 3) :
    sitePow (fun i σ τ => ∑ o, star (siteMapC side (ι i) o σ) * siteMapC side (ι' i) o τ) =
      ∑ f : Fin m → Fin 5,
        (∏ i, if pairOne (f i) = ι i ∧ pairTwo (f i) = ι' i then (1 : ℂ) else 0) •
        sitePow fun i σ τ => (siteBasis side (f i) σ τ : ℂ) := by
  have h := sitePow_expand 1
    (fun i σ τ => ∑ o, star (siteMapC side (ι i) o σ) * siteMapC side (ι' i) o τ)
    (fun i g => if pairOne g = ι i ∧ pairTwo g = ι' i then (1 : ℂ) else 0)
    (fun g σ τ => (siteBasis side g σ τ : ℂ)) ?_
  · rwa [one_pow, one_smul] at h
  · intro i σ τ
    have e := congrArg (fun n : ℤ => (n : ℂ)) (siteGram_split side (ι i) (ι' i) σ τ)
    simp only [siteGram, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_zero] at e
    simp only [siteMapC, star_intCast, one_mul, e, ite_mul, zero_mul]

/-- The Gram entries of the label vectors are sums of basis forms. -/
theorem labelVec_gram (side : Fin 2) (z : (Fin m → SitePoint) → ℂ) (ι ι' : Fin m → Fin 3) :
    star (labelVec side z ι) ⬝ᵥ labelVec side z ι' =
      ∑ f : Fin m → Fin 5,
        (∏ i, if pairOne (f i) = ι i ∧ pairTwo (f i) = ι' i then (1 : ℂ) else 0) *
          basisFormPow side z f := by
  rw [labelVec, labelVec, star_mulVec_dot_mulVec, sitePow_conjTranspose_mul,
    sitePow_labelGram, dot_sum_smul_mulVec]
  rfl

/-- The paired sum of a coefficient function with the basis forms is the pairing of its label
matrix with the Gram matrix of the label vectors. -/
theorem labelForm_eq_gram (side : Fin 2) (z : (Fin m → SitePoint) → ℂ)
    (P : (Fin m → Fin 5) → ℝ) :
    ∑ f, (P f : ℂ) * basisFormPow side z f =
      ∑ ι, ∑ ι', (labelMatrix P ι ι' : ℂ) * (star (labelVec side z ι) ⬝ᵥ labelVec side z ι') := by
  simp only [labelVec_gram, Finset.mul_sum]
  rw [sum_comm_three]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hc :=
    sum_labels_collapse_pow (fun ι ι' => (labelMatrix P ι ι' : ℂ) * basisFormPow side z f) f
  simp only [labelMatrix_pair] at hc
  rw [← hc]
  exact Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun ι' _ => by ring

/-- A positive label matrix pairs nonnegatively with the basis forms of every vector. -/
theorem labelForm_nonneg (side : Fin 2) (z : (Fin m → SitePoint) → ℂ)
    {P : (Fin m → Fin 5) → ℝ} (hP : (labelMatrix P).PosSemidef) :
    0 ≤ ∑ f, (P f : ℂ) * basisFormPow side z f := by
  rw [labelForm_eq_gram]
  exact gram_pairing_nonneg hP (labelVec side z)

end Labels

/-! ### The two sides of a site and the swap -/

section Lifts

variable {m : ℕ}

/-- The vector `x ⊗ L` on `m` sites. -/
noncomputable def liftPlainPow (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (s : Fin m → SitePoint) : ℂ :=
  x (fun i => (s i).1) * L (fun i => (s i).2.1) (fun i => (s i).2.2)

/-- The involution `(s, t) ↦ ((a_s, (y, w)_t), (a_t, (y, w)_s))` of pairs of `m`-site points. -/
theorem sum_swap_sitePoints_pow (h : (Fin m → SitePoint) → (Fin m → SitePoint) → ℂ) :
    ∑ s, ∑ t, h s t = ∑ s : Fin m → SitePoint, ∑ t : Fin m → SitePoint,
      h (fun i => ((s i).1, (t i).2)) (fun i => ((t i).1, (s i).2)) := by
  let e : (Fin m → SitePoint) × (Fin m → SitePoint) ≃ (Fin m → SitePoint) × (Fin m → SitePoint) :=
    { toFun := fun p => (fun i => ((p.1 i).1, (p.2 i).2), fun i => ((p.2 i).1, (p.1 i).2))
      invFun := fun p => (fun i => ((p.1 i).1, (p.2 i).2), fun i => ((p.2 i).1, (p.1 i).2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- The form of `x ⊗ L` is the form of `x ⊗ conj L` with the site matrices exchanged. -/
theorem swap_form_pow (x : (Fin m → Fin 2) → ℂ) (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (M : Fin m → SitePoint → SitePoint → ℂ) :
    star (liftPlainPow x L) ⬝ᵥ (sitePow M *ᵥ liftPlainPow x L) =
      star (liftConjPow x L) ⬝ᵥ
        (sitePow (fun i σ τ => M i (σ.1, τ.2) (τ.1, σ.2)) *ᵥ liftConjPow x L) := by
  simp only [dotProduct, mulVec, sitePow, of_apply, Pi.star_apply, Finset.mul_sum]
  rw [sum_swap_sitePoints_pow]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [liftConjPow, liftPlainPow, star_mul', star_star]
  ring

/-- The basis forms of the side `x ⊗ L` in the basis forms of the side `x ⊗ conj L`. -/
theorem basisFormPow_swap (x : (Fin m → Fin 2) → ℂ) (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (e : Fin m → Fin 5) :
    (9 : ℂ) ^ m * basisFormPow 1 (liftPlainPow x L) e =
      ∑ f : Fin m → Fin 5,
        (∏ i, (gammaNine (e i) (f i) : ℂ)) * basisFormPow 0 (liftConjPow x L) f := by
  rw [basisFormPow, swap_form_pow]
  exact formPow_expand 9 _ (fun i g => (gammaNine (e i) g : ℂ))
    (fun g σ τ => (siteBasis 0 g σ τ : ℂ)) (fun i σ τ => by exact_mod_cast nine_swap (e i) σ τ) _

/-- The swap image pairs with the basis forms of `x ⊗ conj L` as `9^m` times the pairing of
`Q` with the basis forms of `x ⊗ L`. -/
theorem swapImage_form (Q : (Fin m → Fin 5) → ℝ) (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    ∑ f, (swapImage Q f : ℂ) * basisFormPow 0 (liftConjPow x L) f =
      (9 : ℂ) ^ m * ∑ g, (Q g : ℂ) * basisFormPow 1 (liftPlainPow x L) g := by
  have hcast : ∀ f, (swapImage Q f : ℂ) =
      ∑ g, (Q g : ℂ) * ∏ i, (gammaNine (g i) (f i) : ℂ) := fun f => by
    simp only [swapImage]
    push_cast
    rfl
  simp only [hcast]
  rw [← sum_mul_sum_comm (fun g => (Q g : ℂ)) (fun g f => ∏ i, (gammaNine (g i) (f i) : ℂ))
    (fun f => basisFormPow 0 (liftConjPow x L) f), Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  linear_combination (-(Q g : ℂ)) * basisFormPow_swap x L g

end Lifts

/-! ### The site kernel at a symbolic noise level -/

/-- The first table of the site kernel, `[y = a][y' = b]`. -/
def kernelA (y y' a b : Fin 2) : ℤ := if y = a ∧ y' = b then 1 else 0

/-- The second table of the site kernel, `[y = y'][a = b]`. -/
def kernelB (y y' a b : Fin 2) : ℤ := if y = y' ∧ a = b then 1 else 0

/-- The site kernel is linear in its two tables. -/
theorem scaleKernel_split (η : ℝ) (y y' a b : Fin 2) :
    scaleKernel η y y' a b =
      (η : ℂ) * (kernelA y y' a b : ℂ) + (((1 - η) / 2 : ℝ) : ℂ) * (kernelB y y' a b : ℂ) := by
  simp only [scaleKernel, kernelA, kernelB]
  split_ifs <;> simp

/-- The site kernel is real. -/
theorem star_scaleKernel (η : ℝ) (y y' a b : Fin 2) :
    star (scaleKernel η y y' a b) = scaleKernel η y y' a b := by
  rw [scaleKernel_split]
  simp [Complex.conj_ofReal]

/-- The table `[w = w'] [y = a][y' = b]` of the site matrix of `Φ(L Lᴴ)`. -/
def oneA (σ τ : SitePoint) : ℤ := if σ.2.2 = τ.2.2 then kernelA σ.2.1 τ.2.1 σ.1 τ.1 else 0

/-- The table `[w = w'] [y = y'][a = b]` of the site matrix of `Φ(L Lᴴ)`. -/
def oneB (σ τ : SitePoint) : ℤ := if σ.2.2 = τ.2.2 then kernelB σ.2.1 τ.2.1 σ.1 τ.1 else 0

/-- The table `[y = y'] [w' = a][w = b]` of the site matrix of `Φ(Lᴴ L)`. -/
def twoA (σ τ : SitePoint) : ℤ := if σ.2.1 = τ.2.1 then kernelA τ.2.2 σ.2.2 σ.1 τ.1 else 0

/-- The table `[y = y'] [w' = w][a = b]` of the site matrix of `Φ(Lᴴ L)`. -/
def twoB (σ τ : SitePoint) : ℤ := if σ.2.1 = τ.2.1 then kernelB τ.2.2 σ.2.2 σ.1 τ.1 else 0

/-- `oneA = B₀₀` (fixed table, `decide +kernel`). -/
theorem oneA_basis : ∀ σ τ : SitePoint, oneA σ τ = siteBasis 0 0 σ τ := by
  decide +kernel

/-- `9 oneB = 6 B₀₀ - 3 B₀₁ - 3 B₁₀ + 6 B₁₁ + 9 Π` (fixed table, `decide +kernel`). -/
theorem nine_oneB : ∀ σ τ : SitePoint, 9 * oneB σ τ =
    6 * siteBasis 0 0 σ τ - 3 * siteBasis 0 1 σ τ - 3 * siteBasis 0 2 σ τ +
      6 * siteBasis 0 3 σ τ + siteBasis 0 4 σ τ := by
  decide +kernel

/-- `9 twoA = -3 B₀₀ + 6 B₀₁ + 6 B₁₀ - 3 B₁₁ + 9 Π` (fixed table, `decide +kernel`). -/
theorem nine_twoA : ∀ σ τ : SitePoint, 9 * twoA σ τ =
    -3 * siteBasis 0 0 σ τ + 6 * siteBasis 0 1 σ τ + 6 * siteBasis 0 2 σ τ -
      3 * siteBasis 0 3 σ τ + siteBasis 0 4 σ τ := by
  decide +kernel

/-- `twoB = oneB` (fixed table, `decide +kernel`). -/
theorem twoB_eq_oneB : ∀ σ τ : SitePoint, twoB σ τ = oneB σ τ := by
  decide +kernel

/-- The four products of the kernel tables over the output index are `B₀₀, B₀₁, B₁₀, B₁₁`
(fixed table, `decide +kernel`). -/
theorem threeTables_basis : ∀ σ τ : SitePoint,
    (∑ c, kernelA σ.2.1 σ.2.2 σ.1 c * kernelA τ.2.1 τ.2.2 τ.1 c) = siteBasis 0 0 σ τ ∧
    (∑ c, kernelA σ.2.1 σ.2.2 σ.1 c * kernelB τ.2.1 τ.2.2 τ.1 c) = siteBasis 0 1 σ τ ∧
    (∑ c, kernelB σ.2.1 σ.2.2 σ.1 c * kernelA τ.2.1 τ.2.2 τ.1 c) = siteBasis 0 2 σ τ ∧
    (∑ c, kernelB σ.2.1 σ.2.2 σ.1 c * kernelB τ.2.1 τ.2.2 τ.1 c) = siteBasis 0 3 σ τ := by
  decide +kernel

/-- The site matrix of `x ⊗ conj L ↦ xᴴ Φ(L Lᴴ) x` at the noise level `η`. -/
noncomputable def noiseSiteOne (η : ℝ) (σ τ : SitePoint) : ℂ :=
  if σ.2.2 = τ.2.2 then scaleKernel η σ.2.1 τ.2.1 σ.1 τ.1 else 0

/-- The site matrix of `x ⊗ conj L ↦ xᴴ Φ(Lᴴ L) x` at the noise level `η`. -/
noncomputable def noiseSiteTwo (η : ℝ) (σ τ : SitePoint) : ℂ :=
  if σ.2.1 = τ.2.1 then scaleKernel η τ.2.2 σ.2.2 σ.1 τ.1 else 0

/-- The site matrix of `x ⊗ conj L ↦ |Φ(L)ᴴ x|²` at the noise level `η`. -/
noncomputable def noiseSiteThree (η : ℝ) (σ τ : SitePoint) : ℂ :=
  ∑ c, star (scaleKernel η σ.2.1 σ.2.2 σ.1 c) * scaleKernel η τ.2.1 τ.2.2 τ.1 c

/-- `9 w₁(η) = Σ_g c₁(η)_g C_g` on one site. -/
theorem nine_noiseSiteOne (η : ℝ) (σ τ : SitePoint) :
    9 * noiseSiteOne η σ τ = ∑ g, (siteVecOne η g : ℂ) * (siteBasis 0 g σ τ : ℂ) := by
  have hS : noiseSiteOne η σ τ =
      (η : ℂ) * (oneA σ τ : ℂ) + (((1 - η) / 2 : ℝ) : ℂ) * (oneB σ τ : ℂ) := by
    simp only [noiseSiteOne, oneA, oneB]
    split_ifs
    · exact scaleKernel_split _ _ _ _ _
    · simp
  have cA := congrArg (fun n : ℤ => (n : ℂ)) (oneA_basis σ τ)
  have cB := congrArg (fun n : ℤ => (n : ℂ)) (nine_oneB σ τ)
  push_cast at cA cB
  rw [hS, Fin.sum_univ_five]
  simp only [siteVecOne, Matrix.cons_val]
  push_cast
  linear_combination (9 * (η : ℂ)) * cA + ((1 - (η : ℂ)) / 2) * cB

/-- `9 w₂(η) = Σ_g c₂(η)_g C_g` on one site. -/
theorem nine_noiseSiteTwo (η : ℝ) (σ τ : SitePoint) :
    9 * noiseSiteTwo η σ τ = ∑ g, (siteVecTwo η g : ℂ) * (siteBasis 0 g σ τ : ℂ) := by
  have hS : noiseSiteTwo η σ τ =
      (η : ℂ) * (twoA σ τ : ℂ) + (((1 - η) / 2 : ℝ) : ℂ) * (twoB σ τ : ℂ) := by
    simp only [noiseSiteTwo, twoA, twoB]
    split_ifs
    · exact scaleKernel_split _ _ _ _ _
    · simp
  have cA := congrArg (fun n : ℤ => (n : ℂ)) (nine_twoA σ τ)
  have cB := congrArg (fun n : ℤ => (n : ℂ)) (nine_oneB σ τ)
  have cE := congrArg (fun n : ℤ => (n : ℂ)) (twoB_eq_oneB σ τ)
  push_cast at cA cB cE
  rw [hS, Fin.sum_univ_five, cE]
  simp only [siteVecTwo, Matrix.cons_val]
  push_cast
  linear_combination (η : ℂ) * cA + ((1 - (η : ℂ)) / 2) * cB

/-- `9 w₃(η) = Σ_g c₃(η)_g C_g` on one site. -/
theorem nine_noiseSiteThree (η : ℝ) (σ τ : SitePoint) :
    9 * noiseSiteThree η σ τ = ∑ g, (siteVecThree η g : ℂ) * (siteBasis 0 g σ τ : ℂ) := by
  obtain ⟨h1, h2, h3, h4⟩ := threeTables_basis σ τ
  have c1 := congrArg (fun n : ℤ => (n : ℂ)) h1
  have c2 := congrArg (fun n : ℤ => (n : ℂ)) h2
  have c3 := congrArg (fun n : ℤ => (n : ℂ)) h3
  have c4 := congrArg (fun n : ℤ => (n : ℂ)) h4
  push_cast at c1 c2 c3 c4
  have hS : noiseSiteThree η σ τ =
      (η : ℂ) ^ 2 * (siteBasis 0 0 σ τ : ℂ) +
        (η : ℂ) * ((1 - (η : ℂ)) / 2) * (siteBasis 0 1 σ τ : ℂ) +
        (η : ℂ) * ((1 - (η : ℂ)) / 2) * (siteBasis 0 2 σ τ : ℂ) +
        ((1 - (η : ℂ)) / 2) ^ 2 * (siteBasis 0 3 σ τ : ℂ) := by
    rw [← c1, ← c2, ← c3, ← c4]
    simp only [noiseSiteThree, star_scaleKernel]
    simp only [scaleKernel_split, Finset.mul_sum, ← Finset.sum_add_distrib]
    push_cast
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hS, Fin.sum_univ_five]
  simp only [siteVecThree, Matrix.cons_val]
  push_cast
  ring

/-! ### The Schwarz form of `m` uses as a form on `m` sites -/

section Forms

variable {m : ℕ}

/-- The quadratic form of `Φ(X)` for `m` uses of `D_p`, in kernel form. -/
theorem dot_adjointMap_noise {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (X : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (x : (Fin m → Fin 2) → ℂ) :
    star x ⬝ᵥ (adjointMap (krausPow (depolarizing p) m) X *ᵥ x) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * X y y' *
        ∏ i, scaleKernel (1 - 4 * p / 3) (y i) (y' i) (a i) (b i) := by
  simp only [dotProduct, mulVec, adjointMap_krausPow_apply, heisKernel_depolarizing h0 h1,
    Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- The form of `noiseSiteOne` is `xᴴ Φ(L Lᴴ) x`. -/
theorem form_noiseSiteOne {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    star (liftConjPow x L) ⬝ᵥ
        (sitePow (fun _ => noiseSiteOne (1 - 4 * p / 3)) *ᵥ liftConjPow x L) =
      star x ⬝ᵥ (adjointMap (krausPow (depolarizing p) m) (L * Lᴴ) *ᵥ x) := by
  rw [dot_adjointMap_noise h0 h1]
  have hp : ∀ a y w b y' w' : Fin m → Fin 2,
      ∏ i, noiseSiteOne (1 - 4 * p / 3) (a i, y i, w i) (b i, y' i, w' i) =
        if w = w' then ∏ i, scaleKernel (1 - 4 * p / 3) (y i) (y' i) (a i) (b i) else 0 := by
    intro a y w b y' w'
    simp only [noiseSiteOne, Fintype.prod_ite_zero, ← funext_iff]
  simp only [dotProduct, mulVec, sitePow, of_apply, Pi.star_apply, sum_sitePoints_pow,
    liftConjPow]
  simp only [hp, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_perm_one]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [star_mul', star_star]
  ring

/-- The form of `noiseSiteTwo` is `xᴴ Φ(Lᴴ L) x`. -/
theorem form_noiseSiteTwo {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    star (liftConjPow x L) ⬝ᵥ
        (sitePow (fun _ => noiseSiteTwo (1 - 4 * p / 3)) *ᵥ liftConjPow x L) =
      star x ⬝ᵥ (adjointMap (krausPow (depolarizing p) m) (Lᴴ * L) *ᵥ x) := by
  rw [dot_adjointMap_noise h0 h1]
  have hp : ∀ a y w b y' w' : Fin m → Fin 2,
      ∏ i, noiseSiteTwo (1 - 4 * p / 3) (a i, y i, w i) (b i, y' i, w' i) =
        if y = y' then ∏ i, scaleKernel (1 - 4 * p / 3) (w' i) (w i) (a i) (b i) else 0 := by
    intro a y w b y' w'
    simp only [noiseSiteTwo, Fintype.prod_ite_zero, ← funext_iff]
  simp only [dotProduct, mulVec, sitePow, of_apply, Pi.star_apply, sum_sitePoints_pow',
    liftConjPow]
  simp only [hp, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_perm_two]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w' _ =>
    Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [star_mul', star_star]
  ring

/-- The site product of the kernel of `D_p`, from site points to outputs. -/
noncomputable def noiseKernelMat (m : ℕ) (η : ℝ) : Matrix (Fin m → Fin 2) (Fin m → SitePoint) ℂ :=
  sitePow fun _ c σ => scaleKernel η σ.2.1 σ.2.2 σ.1 c

/-- `Φ(L)ᴴ x = noiseKernelMat (x ⊗ conj L)`. -/
theorem conjTranspose_adjointMap_noise {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (x : (Fin m → Fin 2) → ℂ) :
    (adjointMap (krausPow (depolarizing p) m) L)ᴴ *ᵥ x =
      noiseKernelMat m (1 - 4 * p / 3) *ᵥ liftConjPow x L := by
  funext c
  simp only [mulVec, dotProduct, conjTranspose_apply, adjointMap_krausPow_apply,
    heisKernel_depolarizing h0 h1, noiseKernelMat, sitePow, of_apply, sum_sitePoints_pow,
    liftConjPow, star_sum, star_mul', star_prod, star_scaleKernel, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun w _ => ?_
  ring

/-- The form of `noiseSiteThree` is `|Φ(L)ᴴ x|²`. -/
theorem form_noiseSiteThree {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (x : (Fin m → Fin 2) → ℂ) :
    star x ⬝ᵥ ((adjointMap (krausPow (depolarizing p) m) L *
        (adjointMap (krausPow (depolarizing p) m) L)ᴴ) *ᵥ x) =
      star (liftConjPow x L) ⬝ᵥ
        (sitePow (fun _ => noiseSiteThree (1 - 4 * p / 3)) *ᵥ liftConjPow x L) := by
  set M := adjointMap (krausPow (depolarizing p) m) L
  have e1 : star x ⬝ᵥ ((M * Mᴴ) *ᵥ x) = star (Mᴴ *ᵥ x) ⬝ᵥ (Mᴴ *ᵥ x) := by
    rw [star_mulVec_dot_mulVec, conjTranspose_conjTranspose]
  have e2 : (noiseKernelMat m (1 - 4 * p / 3))ᴴ * noiseKernelMat m (1 - 4 * p / 3) =
      sitePow (fun _ => noiseSiteThree (1 - 4 * p / 3)) := by
    rw [noiseKernelMat, sitePow_conjTranspose_mul]
    rfl
  rw [e1, conjTranspose_adjointMap_noise h0 h1, star_mulVec_dot_mulVec, e2]

/-- EXPAND: `9^m` times the Schwarz form of `m` uses of `D_p` is the pairing of the
coefficient function `∏ c₁ + ∏ c₂ - 2 ∏ c₃` with the basis forms of `x ⊗ conj L`. -/
theorem schwarz_form_expand {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (x : (Fin m → Fin 2) → ℂ) :
    (9 : ℂ) ^ m * (star x ⬝ᵥ
        ((adjointMap (krausPow (depolarizing p) m) (L * Lᴴ + Lᴴ * L) -
          (2 : ℂ) • (adjointMap (krausPow (depolarizing p) m) L *
            (adjointMap (krausPow (depolarizing p) m) L)ᴴ)) *ᵥ x)) =
      ∑ f : Fin m → Fin 5,
        (((∏ i, siteVecOne (1 - 4 * p / 3) (f i)) + (∏ i, siteVecTwo (1 - 4 * p / 3) (f i)) -
          2 * ∏ i, siteVecThree (1 - 4 * p / 3) (f i) : ℝ) : ℂ) *
          basisFormPow 0 (liftConjPow x L) f := by
  have e1 := formPow_expand 9 (fun _ => noiseSiteOne (1 - 4 * p / 3))
    (fun _ g => (siteVecOne (1 - 4 * p / 3) g : ℂ)) (fun g σ τ => (siteBasis 0 g σ τ : ℂ))
    (fun _ σ τ => nine_noiseSiteOne _ σ τ) (liftConjPow x L)
  have e2 := formPow_expand 9 (fun _ => noiseSiteTwo (1 - 4 * p / 3))
    (fun _ g => (siteVecTwo (1 - 4 * p / 3) g : ℂ)) (fun g σ τ => (siteBasis 0 g σ τ : ℂ))
    (fun _ σ τ => nine_noiseSiteTwo _ σ τ) (liftConjPow x L)
  have e3 := formPow_expand 9 (fun _ => noiseSiteThree (1 - 4 * p / 3))
    (fun _ g => (siteVecThree (1 - 4 * p / 3) g : ℂ)) (fun g σ τ => (siteBasis 0 g σ τ : ℂ))
    (fun _ σ τ => nine_noiseSiteThree _ σ τ) (liftConjPow x L)
  have hsum : ∑ f : Fin m → Fin 5,
        (((∏ i, siteVecOne (1 - 4 * p / 3) (f i)) + (∏ i, siteVecTwo (1 - 4 * p / 3) (f i)) -
          2 * ∏ i, siteVecThree (1 - 4 * p / 3) (f i) : ℝ) : ℂ) *
          basisFormPow 0 (liftConjPow x L) f =
      ∑ f : Fin m → Fin 5,
          (∏ i, (siteVecOne (1 - 4 * p / 3) (f i) : ℂ)) * basisFormPow 0 (liftConjPow x L) f +
        ∑ f : Fin m → Fin 5,
          (∏ i, (siteVecTwo (1 - 4 * p / 3) (f i) : ℂ)) * basisFormPow 0 (liftConjPow x L) f -
        2 * ∑ f : Fin m → Fin 5,
          (∏ i, (siteVecThree (1 - 4 * p / 3) (f i) : ℂ)) * basisFormPow 0 (liftConjPow x L) f := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    push_cast
    ring
  rw [hsum, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
    adjointMap_add, add_mulVec, dotProduct_add, ← form_noiseSiteOne h0 h1,
    ← form_noiseSiteTwo h0 h1, form_noiseSiteThree h0 h1]
  simp only [basisFormPow]
  linear_combination e1 + e2 - 2 * e3

end Forms

/-! ### The decomposable class gives the Schwarz test -/

/-- A complex number whose product with `9^m` is nonnegative is nonnegative. -/
theorem nonneg_of_nine_pow_mul {m : ℕ} {v : ℂ} (h : 0 ≤ (9 : ℂ) ^ m * v) : 0 ≤ v := by
  have h9' : (0 : ℂ) ≤ ((9 : ℂ) ^ m)⁻¹ := by
    simp
  have hne : (9 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  rw [← inv_mul_cancel_left₀ hne v]
  exact mul_nonneg h9' h

/-- The decomposable class of `m` uses at the noise level `p` gives the symmetrized Schwarz test
of `D_p^{⊗m}`, for every `m` and every `p ∈ [0, 1]`. -/
theorem schwarzTest_of_decomposableAt {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {m : ℕ}
    (h : DecomposableAt p m) : SchwarzTest (krausPow (depolarizing p) m) := by
  obtain ⟨P, Q, hP, hQ, hW⟩ := h
  intro L
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp only [IsHermitian, conjTranspose_sub, conjTranspose_smul, ← adjointMap_conjTranspose,
      conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, star_ofNat]
  · have key := schwarz_form_expand h0 h1 L x
    have hsplit : ∑ f : Fin m → Fin 5,
          (((∏ i, siteVecOne (1 - 4 * p / 3) (f i)) + (∏ i, siteVecTwo (1 - 4 * p / 3) (f i)) -
            2 * ∏ i, siteVecThree (1 - 4 * p / 3) (f i) : ℝ) : ℂ) *
            basisFormPow 0 (liftConjPow x L) f =
        ∑ f, (P f : ℂ) * basisFormPow 0 (liftConjPow x L) f +
          (9 : ℂ) ^ m * ∑ g, (Q g : ℂ) * basisFormPow 1 (liftPlainPow x L) g := by
      rw [← swapImage_form, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hW f]
      push_cast
      ring
    have h9 : (0 : ℂ) ≤ (9 : ℂ) ^ m := by
      simp
    refine nonneg_of_nine_pow_mul (m := m) ?_
    rw [key, hsplit]
    exact add_nonneg (labelForm_nonneg 0 (liftConjPow x L) hP)
      (mul_nonneg h9 (labelForm_nonneg 1 (liftPlainPow x L) hQ))

/-- A noise level at which the decomposable class holds for every number of uses has zero
capacity, and so has every level above it: the threshold is at most that level. -/
theorem zeroCapacity_of_decomposableAt_le {p : ℝ} (h0 : 0 ≤ p) (h : ∀ m, DecomposableAt p m)
    {p' : ℝ} (hpp' : p ≤ p') (hp' : p' ≤ 1) : ZeroCapacity p' := by
  rcases le_or_gt p' (3 / 4) with h34 | h34
  · exact zeroCapacity_of_schwarzTest (by linarith) hp' fun m =>
      schwarzTest_of_decomposableAt (by linarith) hp' (decomposableAt_mono hpp' h34 (h m))
  · exact zeroCapacity_of_quarter_le p' (by linarith) hp'

/-- The decomposable class is empty for `p ≤ 22139/100000` and `m ≥ 3`. -/
theorem not_decomposableAt_of_le_frontier {p : ℝ} {m : ℕ} (h0 : 0 ≤ p)
    (hp : p ≤ 22139 / 100000) (hm : 3 ≤ m) : ¬ DecomposableAt p m := fun h =>
  not_schwarzTest_of_le_frontier h0 hp hm (schwarzTest_of_decomposableAt h0 (by linarith) h)

/-- Every tensor power of `D_{1/4}` passes the symmetrized Schwarz test. -/
theorem schwarzTest_quarter_pow (m : ℕ) : SchwarzTest (krausPow (depolarizing (1 / 4)) m) :=
  schwarzTest_of_decomposableAt (by norm_num) (by norm_num) (decomposableAt_quarter m)

namespace HalfErasure

/-- A valued recursion certificate of the half-erasure node at `p ∈ [0, 1]` gives zero capacity at
every `p' ∈ [p, 1]`. -/
theorem ValuedRecursionCertificate.zeroCapacity_of_le {p p' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * p / 3))
    (hpp' : p ≤ p') (hp' : p' ≤ 1) : ZeroCapacity p' :=
  zeroCapacity_of_decomposableAt_le hp0 (ValuedRecursionCertificate.decomposableAt hp0 hp1 C)
    hpp' hp'

/-- A valued recursion certificate of the half-erasure node at one `p ∈ [0, 1/4)` refutes
`Statement`. -/
theorem ValuedRecursionCertificate.not_statement {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 4)
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * p / 3)) :
    ¬ Statement :=
  not_statement_of_zeroCapacity hp0 hp
    (ValuedRecursionCertificate.zeroCapacity_of_le hp0 (by linarith) C le_rfl (by linarith))

end HalfErasure

end DepolarizingThreshold
