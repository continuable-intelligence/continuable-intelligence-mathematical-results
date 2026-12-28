import DepolarizingThreshold.ThreeUsesDecomposable

/-! The frame of the second level of the Schwarz test for every number `m` of uses of `D_{47/200}`.

Per site the sixteen points `(a', a, y, w)`: an index of a second copy of the input, an input
index and the row and column indices of a matrix entry. The vector is `Z = x ⊗ (x ⊗ conj L)`
(`secondVec`), and `‖x‖² F(x, L)`, with `F` the Schwarz form of `m` uses, is the form of
`(1 ⊗ w₁)^{⊗m} + (1 ⊗ w₂)^{⊗m} - 2 (1 ⊗ w₃)^{⊗m}` at `Z` (`form_liftOne`: the identity on the
second copy carries the factor `‖x‖²`). Each site matrix `1 ⊗ w_k` is a rational combination of
the fourteen basis matrices `basisP` of the commutant `M₂ ⊕ M₃ ⊕ M₁` of the site (times `48`;
one fixed table each, `site_liftOne_basis`, `site_liftTwo_basis`, `site_liftThree_basis`), so
`(48 · 10125000)^m ‖x‖² F(x, L) = Σ_f cW(f) Z_f` over the label strings `f : Fin m → Fin 14`
(`secondLevel_frame`), with `cW(f) = ∏ wOneP + ∏ wTwoP - 2 ∏ wThreeP` and `Z_f` the form of the
basis string `f` at `Z`.

The parts for `m` sites are the forms of `ThreeUsesDecomposable` written for every `m`: the
site product `sitePow`, its expansion `formPow_expand`, the kernel of `m` uses
(`dot_adjointMap_midpoint_pow`) and the three site forms (`form_siteOne_pow`,
`form_siteTwo_pow`, `form_siteThree_pow`).

Tactic marks: `decide +kernel` 3 uses, each on one fixed table of the site (`256` entries, `14`
terms); `fin_cases`: none; `omega` 1 use (`pointIndex`, the bound of the index).
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

section SitePower

/-- The site product `⊗_i M_i` on `m` sites. -/
noncomputable def sitePow {m : ℕ} {α β : Type*} (M : Fin m → α → β → ℂ) :
    Matrix (Fin m → α) (Fin m → β) ℂ :=
  of fun s t => ∏ i, M i (s i) (t i)

/-- Multilinearity of the site product on `m` sites. -/
theorem sitePow_expand {m : ℕ} {α β ι : Type*} [Fintype ι] (lam : ℂ) (M : Fin m → α → β → ℂ)
    (c : Fin m → ι → ℂ) (N : ι → α → β → ℂ)
    (hM : ∀ i σ τ, lam * M i σ τ = ∑ g, c i g * N g σ τ) :
    lam ^ m • sitePow M = ∑ f : Fin m → ι, (∏ i, c i (f i)) • sitePow fun i => N (f i) := by
  ext s t
  have h3 : lam ^ m * ∏ i, M i (s i) (t i) = ∏ i, (lam * M i (s i) (t i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [sitePow, Matrix.smul_apply, of_apply, Matrix.sum_apply, smul_eq_mul, h3, hM]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib

/-- The quadratic form of a scaled site product on `m` sites. -/
theorem formPow_expand {m : ℕ} {α ι : Type*} [Fintype α] [Fintype ι] (lam : ℂ)
    (M : Fin m → α → α → ℂ) (c : Fin m → ι → ℂ) (N : ι → α → α → ℂ)
    (hM : ∀ i σ τ, lam * M i σ τ = ∑ g, c i g * N g σ τ) (z : (Fin m → α) → ℂ) :
    lam ^ m * (star z ⬝ᵥ (sitePow M *ᵥ z)) =
      ∑ f : Fin m → ι, (∏ i, c i (f i)) * (star z ⬝ᵥ (sitePow (fun i => N (f i)) *ᵥ z)) := by
  rw [← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, sitePow_expand lam M c N hM,
    dot_sum_smul_mulVec]

/-- `(⊗_i A_i)ᴴ (⊗_i B_i) = ⊗_i (A_iᴴ B_i)` on `m` sites. -/
theorem sitePow_conjTranspose_mul {m : ℕ} {γ α β : Type*} [Fintype γ] (A : Fin m → γ → α → ℂ)
    (B : Fin m → γ → β → ℂ) :
    (sitePow A)ᴴ * sitePow B = sitePow fun i σ τ => ∑ o, star (A i o σ) * B i o τ := by
  ext s t
  simp only [sitePow, mul_apply, conjTranspose_apply, of_apply, star_prod]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib.symm

end SitePower

section LiftOne

/-- The site matrix `1 ⊗ W` on `Fin 2 × α`: the first index is carried by the identity. -/
noncomputable def liftOne {α : Type*} (W : α → α → ℂ) (σ τ : Fin 2 × α) : ℂ :=
  if σ.1 = τ.1 then W σ.2 τ.2 else 0

/-- The vector `u ⊗ v` on the strings of `Fin 2 × α`. -/
noncomputable def pairVec {m : ℕ} {α : Type*} (u : (Fin m → Fin 2) → ℂ) (v : (Fin m → α) → ℂ)
    (s : Fin m → Fin 2 × α) : ℂ :=
  u (fun i => (s i).1) * v (fun i => (s i).2)

/-- A sum over strings of pairs as a double sum over the two coordinate strings. -/
theorem sum_pairStrings {m : ℕ} {α : Type*} [Fintype α] (h : (Fin m → Fin 2 × α) → ℂ) :
    ∑ s, h s = ∑ a : Fin m → Fin 2, ∑ w : Fin m → α, h fun i => (a i, w i) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun _ => rfl

/-- The identity on the first index carries the norm of the first factor:
`(u ⊗ v)ᴴ (1 ⊗ W)^{⊗m} (u ⊗ v) = (uᴴ u) (vᴴ W^{⊗m} v)`. -/
theorem form_liftOne {m : ℕ} {α : Type*} [Fintype α] (W : α → α → ℂ)
    (u : (Fin m → Fin 2) → ℂ) (v : (Fin m → α) → ℂ) :
    star (pairVec u v) ⬝ᵥ (sitePow (fun _ => liftOne W) *ᵥ pairVec u v) =
      (star u ⬝ᵥ u) * (star v ⬝ᵥ (sitePow (fun _ => W) *ᵥ v)) := by
  have hp : ∀ (a b : Fin m → Fin 2) (s t : Fin m → α),
      ∏ i, liftOne W (a i, s i) (b i, t i) = if a = b then ∏ i, W (s i) (t i) else 0 := by
    intro a b s t
    simp only [liftOne, Fintype.prod_ite_zero, ← funext_iff]
  have key : ∀ (a : Fin m → Fin 2) (s : Fin m → α),
      (sitePow (fun _ => liftOne W) *ᵥ pairVec u v) (fun i => (a i, s i)) =
        u a * (sitePow (fun _ => W) *ᵥ v) s := by
    intro a s
    simp only [mulVec, dotProduct, sitePow, of_apply, pairVec, sum_pairStrings, hp, ite_mul,
      zero_mul]
    rw [Finset.sum_eq_single a]
    · simp only [if_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    · intro b _ hb
      simp only [if_neg (Ne.symm hb), Finset.sum_const_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h
  rw [dotProduct, sum_pairStrings]
  simp only [key, Pi.star_apply, pairVec, star_mul', dotProduct, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
  ring

end LiftOne

section KernelPow

/-- The kernel of `m` uses of `D_{47/200}`. -/
theorem prod_heisKernel_midpoint_pow {m : ℕ} (y y' a b : Fin m → Fin 2) :
    ∏ i, heisKernel (depolarizing (47 / 200)) (y i) (y' i) (a i) (b i) =
      (∏ i, (midKernel (y i) (y' i) (a i) (b i) : ℂ)) / 300 ^ m := by
  simp only [heisKernel_depolarizing (show (0 : ℝ) ≤ 47 / 200 by norm_num)
    (show (47 / 200 : ℝ) ≤ 1 by norm_num), scaleKernel_midpoint, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The quadratic form of `Φ(X)` for `m` uses of `D_{47/200}`, in kernel form. -/
theorem dot_adjointMap_midpoint_pow {m : ℕ} (X : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (x : (Fin m → Fin 2) → ℂ) :
    (300 : ℂ) ^ m * (star x ⬝ᵥ (adjointMap (krausPow (depolarizing (47 / 200)) m) X *ᵥ x)) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * X y y' *
        ∏ i, (midKernel (y i) (y' i) (a i) (b i) : ℂ) := by
  simp only [dotProduct, mulVec, adjointMap_krausPow_apply, prod_heisKernel_midpoint_pow,
    Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  field_simp

/-- The vector `x ⊗ conj L` on `m` sites. -/
noncomputable def liftConjPow {m : ℕ} (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (s : Fin m → SitePoint) : ℂ :=
  x (fun i => (s i).1) * star (L (fun i => (s i).2.1) (fun i => (s i).2.2))

/-- A sum over site-point strings as a sum over its three coordinate strings. -/
theorem sum_sitePoints_pow {m : ℕ} (h : (Fin m → SitePoint) → ℂ) :
    ∑ s, h s = ∑ a : Fin m → Fin 2, ∑ y : Fin m → Fin 2, ∑ w : Fin m → Fin 2,
      h fun i => (a i, y i, w i) := by
  let e : (Fin m → SitePoint) ≃ (Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2) :=
    { toFun := fun s => (fun i => (s i).1, fun i => (s i).2.1, fun i => (s i).2.2)
      invFun := fun p i => (p.1 i, p.2.1 i, p.2.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e h (fun p => h fun i => (p.1 i, p.2.1 i, p.2.2 i)) fun _ => rfl,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _

/-- The same with the last two coordinate strings exchanged. -/
theorem sum_sitePoints_pow' {m : ℕ} (h : (Fin m → SitePoint) → ℂ) :
    ∑ s, h s = ∑ a : Fin m → Fin 2, ∑ w : Fin m → Fin 2, ∑ y : Fin m → Fin 2,
      h fun i => (a i, y i, w i) := by
  rw [sum_sitePoints_pow]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The form of `siteOne` on `m` sites is `300^m xᴴ Φ(L Lᴴ) x` in kernel form. -/
theorem form_siteOne_pow {m : ℕ} (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    star (liftConjPow x L) ⬝ᵥ (sitePow (fun _ σ τ => (siteOne σ τ : ℂ)) *ᵥ liftConjPow x L) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * (L * Lᴴ) y y' *
        ∏ i, (midKernel (y i) (y' i) (a i) (b i) : ℂ) := by
  have hp : ∀ a y w b y' w' : Fin m → Fin 2,
      ∏ i, (siteOne (a i, y i, w i) (b i, y' i, w' i) : ℂ) =
        if w = w' then ∏ i, (midKernel (y i) (y' i) (a i) (b i) : ℂ) else 0 := by
    intro a y w b y' w'
    simp only [siteOne, Int.cast_ite, Int.cast_zero, Fintype.prod_ite_zero, ← funext_iff]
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

/-- The form of `siteTwo` on `m` sites is `300^m xᴴ Φ(Lᴴ L) x` in kernel form. -/
theorem form_siteTwo_pow {m : ℕ} (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    star (liftConjPow x L) ⬝ᵥ (sitePow (fun _ σ τ => (siteTwo σ τ : ℂ)) *ᵥ liftConjPow x L) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * (Lᴴ * L) y y' *
        ∏ i, (midKernel (y i) (y' i) (a i) (b i) : ℂ) := by
  have hp : ∀ a y w b y' w' : Fin m → Fin 2,
      ∏ i, (siteTwo (a i, y i, w i) (b i, y' i, w' i) : ℂ) =
        if y = y' then ∏ i, (midKernel (w' i) (w i) (a i) (b i) : ℂ) else 0 := by
    intro a y w b y' w'
    simp only [siteTwo, Int.cast_ite, Int.cast_zero, Fintype.prod_ite_zero, ← funext_iff]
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

/-- The site product of the kernel of `D_{47/200}` on `m` sites (times `300^m`). -/
noncomputable def kernelMatPow (m : ℕ) : Matrix (Fin m → Fin 2) (Fin m → SitePoint) ℂ :=
  sitePow fun _ c σ => (midKernel σ.2.1 σ.2.2 σ.1 c : ℂ)

/-- `300^m Φ(L)ᴴ x = kernelMatPow (x ⊗ conj L)`. -/
theorem conjTranspose_adjointMap_mulVec_pow {m : ℕ}
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (x : (Fin m → Fin 2) → ℂ) :
    (300 : ℂ) ^ m • ((adjointMap (krausPow (depolarizing (47 / 200)) m) L)ᴴ *ᵥ x) =
      kernelMatPow m *ᵥ liftConjPow x L := by
  funext c
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, conjTranspose_apply,
    adjointMap_krausPow_apply, prod_heisKernel_midpoint_pow, kernelMatPow, sitePow, of_apply,
    sum_sitePoints_pow, liftConjPow, star_sum, star_mul', star_div₀, star_prod, star_intCast,
    star_pow, star_ofNat, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun w _ => ?_
  field_simp

/-- The form of `siteThree` on `m` sites is `300^(2m) |Φ(L)ᴴ x|²`. -/
theorem form_siteThree_pow {m : ℕ} (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (x : (Fin m → Fin 2) → ℂ) :
    (300 : ℂ) ^ (2 * m) * (star x ⬝ᵥ ((adjointMap (krausPow (depolarizing (47 / 200)) m) L *
        (adjointMap (krausPow (depolarizing (47 / 200)) m) L)ᴴ) *ᵥ x)) =
      star (liftConjPow x L) ⬝ᵥ
        (sitePow (fun _ σ τ => (siteThree σ τ : ℂ)) *ᵥ liftConjPow x L) := by
  set M := adjointMap (krausPow (depolarizing (47 / 200)) m) L
  have h1 : star x ⬝ᵥ ((M * Mᴴ) *ᵥ x) = star (Mᴴ *ᵥ x) ⬝ᵥ (Mᴴ *ᵥ x) := by
    rw [star_mulVec_dot_mulVec, conjTranspose_conjTranspose]
  have h2 : (kernelMatPow m)ᴴ * kernelMatPow m =
      sitePow (fun _ σ τ => (siteThree σ τ : ℂ)) := by
    rw [kernelMatPow, sitePow_conjTranspose_mul]
    congr 1
    funext i σ τ
    simp [siteThree, star_intCast]
  rw [h1, ← h2, ← star_mulVec_dot_mulVec, ← conjTranspose_adjointMap_mulVec_pow]
  simp only [star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, star_pow, star_ofNat]
  ring

end KernelPow

section Basis

/-- The index `8 a + 4 a' + 2 y + w` of a site point `(a', a, y, w)` in the tables. -/
def pointIndex (σ : Fin 2 × SitePoint) : Fin 16 :=
  ⟨8 * σ.2.1.val + 4 * σ.1.val + 2 * σ.2.2.1.val + σ.2.2.2.val, by
    have := σ.1.isLt; have := σ.2.1.isLt; have := σ.2.2.1.isLt; have := σ.2.2.2.isLt; omega⟩

/-- The fourteen basis matrices of the commutant of the site, times `48` (fixed table; labels
`(j, r, c)` in the order `j = 0, 1, 2`, then `(r, c)`). -/
def basisP : Fin 14 → Fin 16 → Fin 16 → ℤ :=
  ![![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 12, 0, 0, 12, -12, 0, 0, -12, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 12, 0, 0, 12, -12, 0, 0, -12, 0, 0, 0, 0],
    ![0, 0, 0, 0, -12, 0, 0, -12, 12, 0, 0, 12, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -12, 0, 0, -12, 12, 0, 0, 12, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -36, 0, 0, 18, 0, 0, -18, 18, 0, 0, -18, 0, 0, 36, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -36, 0, 0, 18, 0, 0, -18, 18, 0, 0, -18, 0, 0, 36, 0],
    ![0, 36, 0, 0, -18, 0, 0, 18, -18, 0, 0, 18, 0, 0, -36, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 36, 0, 0, -18, 0, 0, 18, -18, 0, 0, 18, 0, 0, -36, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -36, 0, 0, -36, 36, 0, 0, 36, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 18, 0, 0, 18, -18, 0, 0, -18, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -18, 0, 0, -18, 18, 0, 0, 18, 0, 0, 0, 0],
    ![0, 0, 0, 0, 18, 0, 0, 18, -18, 0, 0, -18, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -18, 0, 0, -18, 18, 0, 0, 18, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 36, 0, 0, 36, -36, 0, 0, -36, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 108, 0, 0, -54, 0, 0, 54, -54, 0, 0, 54, 0, 0, -108, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -54, 0, 0, 27, 0, 0, -27, 27, 0, 0, -27, 0, 0, 54, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 54, 0, 0, -27, 0, 0, 27, -27, 0, 0, 27, 0, 0, -54, 0],
    ![0, -54, 0, 0, 27, 0, 0, -27, 27, 0, 0, -27, 0, 0, 54, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 54, 0, 0, -27, 0, 0, 27, -27, 0, 0, 27, 0, 0, -54, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -108, 0, 0, 54, 0, 0, -54, 54, 0, 0, -54, 0, 0, 108, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 12, 0, 0, -12, -12, 0, 0, 12, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 24, 0, 0, 0, -24, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 24, 0, 0, 0, -24, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -12, 0, 0, 12, 12, 0, 0, -12, 0, 0, 0, 0],
    ![0, 0, 0, 0, -12, 0, 0, 12, 12, 0, 0, -12, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -24, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -24, 0, 0, 0, 24, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 12, 0, 0, -12, -12, 0, 0, 12, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 18, 0, 0, 18, 18, 0, 0, 18, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 36],
    ![-36, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -18, 0, 0, -18, -18, 0, 0, -18, 0, 0, 0, 0],
    ![0, 0, 0, 0, -18, 0, 0, -18, -18, 0, 0, -18, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -36, 0, 0, -36],
    ![36, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 18, 0, 0, 18, 18, 0, 0, 18, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -60, 0],
    ![0, 0, 0, 0, 0, -60, 0, 0, 0, -60, 0, 0, 60, 0, 0, -60],
    ![60, 0, 0, -60, 0, 0, 60, 0, 0, 0, 60, 0, 0, 0, 0, 0],
    ![0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0],
    ![0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0],
    ![0, 0, 0, 0, 0, 60, 0, 0, 0, 60, 0, 0, -60, 0, 0, 60],
    ![-60, 0, 0, 60, 0, 0, -60, 0, 0, 0, -60, 0, 0, 0, 0, 0],
    ![0, -60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -60, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, -36, 0, 0, 0, 36, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -36, 0, 0, 0, 36, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 18, 0, 0, -18, -18, 0, 0, 18, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 18, 0, 0, -18, -18, 0, 0, 18, 0, 0, 0, 0],
    ![0, 0, 0, 0, 18, 0, 0, -18, -18, 0, 0, 18, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 18, 0, 0, -18, -18, 0, 0, 18, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 36, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 36, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0]],
  ![![54, 0, 0, 54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![54, 0, 0, 54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 27, 0, 0, 27, 27, 0, 0, 27, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 27, 0, 0, 27, 27, 0, 0, 27, 0, 0, 0, 0],
    ![0, 0, 0, 0, 27, 0, 0, 27, 27, 0, 0, 27, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 27, 0, 0, 27, 27, 0, 0, 27, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54, 0, 0, 54],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54, 0, 0, 54]],
  ![![-90, 0, 0, 90, 0, 0, -90, 0, 0, 0, -90, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-90, 0, 0, 90, 0, 0, -90, 0, 0, 0, -90, 0, 0, 0, 0, 0],
    ![0, -90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -90, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -90, 0],
    ![0, -90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -90, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -90, 0],
    ![0, 0, 0, 0, 0, -90, 0, 0, 0, -90, 0, 0, 90, 0, 0, -90],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -90, 0, 0, 0, -90, 0, 0, 90, 0, 0, -90]],
  ![![0, 0, 0, 0, 0, 0, 60, 0, 0, 0, -60, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -60, 0, 0, 60, 60, 0, 0, -60, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -60, 0, 0, 0, 60, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -60, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 60, 0, 0, 0, -60, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -60, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 60, 0, 0, 0, -60, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 60, 0, 0, 0, -60, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -60, 0, 0, 60, 60, 0, 0, -60, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -60, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0]],
  ![![-90, 0, 0, -90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -90, 0, 0, -90, -90, 0, 0, -90, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![90, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -90, 0, 0, -90],
    ![-90, 0, 0, -90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -90, 0, 0, -90],
    ![-90, 0, 0, -90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 0, 0, 90],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -90, 0, 0, -90, -90, 0, 0, -90, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -90, 0, 0, -90]],
  ![![150, 0, 0, -150, 0, 0, 150, 0, 0, 0, 150, 0, 0, 0, 0, 0],
    ![0, 300, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 300, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-150, 0, 0, 150, 0, 0, -150, 0, 0, 0, -150, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 150, 0, 0, 0, 150, 0, 0, -150, 0, 0, 150],
    ![150, 0, 0, -150, 0, 0, 150, 0, 0, 0, 150, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 150, 0, 0, 0, 150, 0, 0, -150, 0, 0, 150],
    ![150, 0, 0, -150, 0, 0, 150, 0, 0, 0, 150, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -150, 0, 0, 0, -150, 0, 0, 150, 0, 0, -150],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 300, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 300, 0],
    ![0, 0, 0, 0, 0, 150, 0, 0, 0, 150, 0, 0, -150, 0, 0, 150]],
  ![![12, 0, 0, -12, 0, 0, -12, 0, 0, 0, -12, 0, 0, 0, 0, 0],
    ![0, 8, 0, 0, 8, 0, 0, -8, 8, 0, 0, -8, 0, 0, -8, 0],
    ![0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-12, 0, 0, 12, 0, 0, 12, 0, 0, 0, 12, 0, 0, 0, 0, 0],
    ![0, 8, 0, 0, 8, 0, 0, -8, 8, 0, 0, -8, 0, 0, -8, 0],
    ![0, 0, 0, 0, 0, 12, 0, 0, 0, 12, 0, 0, 12, 0, 0, -12],
    ![-12, 0, 0, 12, 0, 0, 12, 0, 0, 0, 12, 0, 0, 0, 0, 0],
    ![0, -8, 0, 0, -8, 0, 0, 8, -8, 0, 0, 8, 0, 0, 8, 0],
    ![0, 8, 0, 0, 8, 0, 0, -8, 8, 0, 0, -8, 0, 0, -8, 0],
    ![0, 0, 0, 0, 0, 12, 0, 0, 0, 12, 0, 0, 12, 0, 0, -12],
    ![-12, 0, 0, 12, 0, 0, 12, 0, 0, 0, 12, 0, 0, 0, 0, 0],
    ![0, -8, 0, 0, -8, 0, 0, 8, -8, 0, 0, 8, 0, 0, 8, 0],
    ![0, 0, 0, 0, 0, 12, 0, 0, 0, 12, 0, 0, 12, 0, 0, -12],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0],
    ![0, -8, 0, 0, -8, 0, 0, 8, -8, 0, 0, 8, 0, 0, 8, 0],
    ![0, 0, 0, 0, 0, -12, 0, 0, 0, -12, 0, 0, -12, 0, 0, 12]]]
/-- The weights of `1 ⊗ w₁` in the basis, times `10125000`. -/
def wOneP : Fin 14 → ℤ := 
  ![5062500, 2317500, 2317500, 1780000, 5062500, 2317500, -1390500,
    2317500, 2250000, -927000, -1390500, -927000, 683100, 1586250]
/-- The weights of `1 ⊗ w₂` in the basis, times `10125000`. -/
def wTwoP : Fin 14 → ℤ := 
  ![5062500, 2317500, 2317500, -280000, 5062500, 2317500, 1390500,
    2317500, 2250000, -927000, 1390500, -927000, 126900, 8538750]
/-- The weights of `1 ⊗ w₃` in the basis, times `10125000`. -/
def wThreeP : Fin 14 → ℤ := 
  ![5062500, 2317500, 2317500, 1060900, 2387025, 2317500, -954810,
    2317500, 2250000, -927000, -954810, -927000, 381924, 0]

/-- The basis matrix of a label at two site points. -/
def basisAt (l : Fin 14) (σ τ : Fin 2 × SitePoint) : ℤ := basisP l (pointIndex σ) (pointIndex τ)

/-- `1 ⊗ w₁` in the basis (fixed table, `decide +kernel`). -/
theorem site_liftOne_basis : ∀ σ τ : Fin 2 × SitePoint,
    48 * 10125000 * (if σ.1 = τ.1 then siteOne σ.2 τ.2 else 0) =
      ∑ l, 300 * wOneP l * basisAt l σ τ := by
  decide +kernel

/-- `1 ⊗ w₂` in the basis (fixed table, `decide +kernel`). -/
theorem site_liftTwo_basis : ∀ σ τ : Fin 2 × SitePoint,
    48 * 10125000 * (if σ.1 = τ.1 then siteTwo σ.2 τ.2 else 0) =
      ∑ l, 300 * wTwoP l * basisAt l σ τ := by
  decide +kernel

/-- `1 ⊗ w₃` in the basis (fixed table, `decide +kernel`). -/
theorem site_liftThree_basis : ∀ σ τ : Fin 2 × SitePoint,
    48 * 10125000 * (if σ.1 = τ.1 then siteThree σ.2 τ.2 else 0) =
      ∑ l, 300 ^ 2 * wThreeP l * basisAt l σ τ := by
  decide +kernel

/-- `1 ⊗ w₁` in the basis, over `ℂ`. -/
theorem liftOne_siteOne_basis (σ τ : Fin 2 × SitePoint) :
    (48 * 10125000 : ℂ) * liftOne (fun σ τ => (siteOne σ τ : ℂ)) σ τ =
      ∑ l, 300 * (wOneP l : ℂ) * (basisAt l σ τ : ℂ) := by
  simp only [liftOne]
  exact_mod_cast site_liftOne_basis σ τ

/-- `1 ⊗ w₂` in the basis, over `ℂ`. -/
theorem liftOne_siteTwo_basis (σ τ : Fin 2 × SitePoint) :
    (48 * 10125000 : ℂ) * liftOne (fun σ τ => (siteTwo σ τ : ℂ)) σ τ =
      ∑ l, 300 * (wTwoP l : ℂ) * (basisAt l σ τ : ℂ) := by
  simp only [liftOne]
  exact_mod_cast site_liftTwo_basis σ τ

/-- `1 ⊗ w₃` in the basis, over `ℂ`. -/
theorem liftOne_siteThree_basis (σ τ : Fin 2 × SitePoint) :
    (48 * 10125000 : ℂ) * liftOne (fun σ τ => (siteThree σ τ : ℂ)) σ τ =
      ∑ l, 300 ^ 2 * (wThreeP l : ℂ) * (basisAt l σ τ : ℂ) := by
  simp only [liftOne]
  exact_mod_cast site_liftThree_basis σ τ

end Basis

section Frame

/-- The vector `Z = x ⊗ (x ⊗ conj L)` of the second level on `m` sites. -/
noncomputable def secondLevelVec {m : ℕ} (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) : (Fin m → Fin 2 × SitePoint) → ℂ :=
  pairVec x (liftConjPow x L)

/-- The weight of a label string: `∏ wOneP + ∏ wTwoP - 2 ∏ wThreeP`. -/
def frameWeight {m : ℕ} (f : Fin m → Fin 14) : ℤ :=
  ∏ i, wOneP (f i) + ∏ i, wTwoP (f i) - 2 * ∏ i, wThreeP (f i)

/-- The form of the basis string `f` at a vector `z`. -/
noncomputable def stringForm {m : ℕ} (f : Fin m → Fin 14) (z : (Fin m → Fin 2 × SitePoint) → ℂ) :
    ℂ :=
  star z ⬝ᵥ (sitePow (fun i σ τ => (basisAt (f i) σ τ : ℂ)) *ᵥ z)

/-- A product of scaled factors. -/
theorem prod_const_mul_fin {m : ℕ} (a : ℂ) (g : Fin m → ℂ) :
    ∏ i, (a * g i) = a ^ m * ∏ i, g i := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- One lifted site form expanded in the basis strings. -/
theorem liftForm_expand {m : ℕ} (W : SitePoint → SitePoint → ℂ) (a : ℂ) (w : Fin 14 → ℤ)
    (hW : ∀ σ τ, (48 * 10125000 : ℂ) * liftOne W σ τ = ∑ l, a * (w l : ℂ) * (basisAt l σ τ : ℂ))
    (x : (Fin m → Fin 2) → ℂ) (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    (48 * 10125000 : ℂ) ^ m * ((star x ⬝ᵥ x) *
        (star (liftConjPow x L) ⬝ᵥ (sitePow (fun _ => W) *ᵥ liftConjPow x L))) =
      a ^ m * ∑ f : Fin m → Fin 14, (∏ i, (w (f i) : ℂ)) * stringForm f (secondLevelVec x L) := by
  have e := formPow_expand (48 * 10125000 : ℂ) (fun _ => liftOne W) (fun _ l => a * (w l : ℂ))
    (fun l σ τ => (basisAt l σ τ : ℂ)) (fun _ σ τ => hW σ τ) (secondLevelVec x L)
  rw [secondLevelVec, form_liftOne] at e
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [prod_const_mul_fin, stringForm, secondLevelVec, mul_assoc]

/-- The frame of the second level: `(48 · 10125000)^m ‖x‖² F(x, L) = Σ_f cW(f) Z_f`, with `F` the
Schwarz form of `m` uses of `D_{47/200}` and `Z_f` the form of the basis string `f` at
`Z = x ⊗ (x ⊗ conj L)`. -/
theorem secondLevel_frame {m : ℕ} (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    (48 * 10125000 : ℂ) ^ m * ((star x ⬝ᵥ x) *
      (star x ⬝ᵥ ((adjointMap (krausPow (depolarizing (47 / 200)) m) (L * Lᴴ + Lᴴ * L) -
        (2 : ℂ) • (adjointMap (krausPow (depolarizing (47 / 200)) m) L *
          (adjointMap (krausPow (depolarizing (47 / 200)) m) L)ᴴ)) *ᵥ x))) =
      ∑ f : Fin m → Fin 14, (frameWeight f : ℂ) * stringForm f (secondLevelVec x L) := by
  set Φ := adjointMap (krausPow (depolarizing (47 / 200)) m) with hΦ
  set q : ℂ := 300 ^ m with hq
  have hq2 : (300 : ℂ) ^ (2 * m) = q * q := by rw [hq, pow_mul', sq]
  have hF : star x ⬝ᵥ ((Φ (L * Lᴴ + Lᴴ * L) - (2 : ℂ) • (Φ L * (Φ L)ᴴ)) *ᵥ x) =
      star x ⬝ᵥ (Φ (L * Lᴴ) *ᵥ x) + star x ⬝ᵥ (Φ (Lᴴ * L) *ᵥ x) -
        2 * (star x ⬝ᵥ ((Φ L * (Φ L)ᴴ) *ᵥ x)) := by
    rw [hΦ, adjointMap_add, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  have k1 := (dot_adjointMap_midpoint_pow (L * Lᴴ) x).trans (form_siteOne_pow x L).symm
  have k2 := (dot_adjointMap_midpoint_pow (Lᴴ * L) x).trans (form_siteTwo_pow x L).symm
  have k3 := form_siteThree_pow L x
  have l1 := liftForm_expand _ 300 wOneP liftOne_siteOne_basis x L
  have l2 := liftForm_expand _ 300 wTwoP liftOne_siteTwo_basis x L
  have l3 := liftForm_expand _ (300 ^ 2) wThreeP liftOne_siteThree_basis x L
  rw [← pow_mul] at l3
  rw [← hΦ] at k1 k2 k3
  rw [← hq] at k1 k2 l1 l2
  rw [hq2] at k3 l3
  have hS : ∑ f : Fin m → Fin 14, (frameWeight f : ℂ) * stringForm f (secondLevelVec x L) =
      ∑ f : Fin m → Fin 14, (∏ i, (wOneP (f i) : ℂ)) * stringForm f (secondLevelVec x L) +
        ∑ f : Fin m → Fin 14, (∏ i, (wTwoP (f i) : ℂ)) * stringForm f (secondLevelVec x L) -
          2 * ∑ f : Fin m → Fin 14, (∏ i, (wThreeP (f i) : ℂ)) *
            stringForm f (secondLevelVec x L) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [frameWeight, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_prod,
      Int.cast_ofNat]
    ring
  have hne : q * q ≠ 0 := by rw [← hq2]; exact pow_ne_zero _ (by norm_num)
  rw [hF, hS]
  apply mul_left_cancel₀ hne
  linear_combination (q * (48 * 10125000) ^ m * (star x ⬝ᵥ x)) * k1 +
    (q * (48 * 10125000) ^ m * (star x ⬝ᵥ x)) * k2 -
    (2 * (48 * 10125000) ^ m * (star x ⬝ᵥ x)) * k3 + q * l1 + q * l2 - 2 * l3

end Frame

end DepolarizingThreshold
