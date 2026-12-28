import DepolarizingThreshold.DualSixLaw
import DepolarizingThreshold.ThreeUsesLowPoint

/-! The frame of the second level at the noise `23/100` on `m` sites.

The kernel of `m` uses of `D_{23/100}` is `∏ lowKernel / 300^m`; the three lifted site matrices
`1 ⊗ lowSiteOne`, `1 ⊗ lowSiteTwo`, `1 ⊗ lowSiteThree` have the coordinates `lowWOneN`,
`lowWTwoN`, `lowWThreeN` in the label basis (fixed tables); so `(48 · 10125000)^m ‖x‖² F(x, L)`
is `Σ_f lowFrameWeight f · Z_f`, with `F` the Schwarz form of `m` uses of `D_{23/100}` and `Z_f`
the form of the label string `f` at `x ⊗ x ⊗ conj L` (`lowSecondLevel_frame`).
-/

set_option autoImplicit false

namespace DepolarizingThreshold

open Matrix

section LowKernelPow

variable {m : ℕ}

/-- The kernel of `m` uses of `D_{23/100}`. -/
theorem prod_heisKernel_lowPoint_pow (y y' a b : Fin m → Fin 2) :
    ∏ i, heisKernel (depolarizing (23 / 100)) (y i) (y' i) (a i) (b i) =
      (∏ i, (lowKernel (y i) (y' i) (a i) (b i) : ℂ)) / 300 ^ m := by
  simp only [heisKernel_depolarizing (show (0 : ℝ) ≤ 23 / 100 by norm_num)
    (show (23 / 100 : ℝ) ≤ 1 by norm_num), scaleKernel_lowPoint, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The quadratic form of `Φ(X)` for `m` uses of `D_{23/100}`, in kernel form. -/
theorem dot_adjointMap_lowPoint_pow (X : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (x : (Fin m → Fin 2) → ℂ) :
    (300 : ℂ) ^ m * (star x ⬝ᵥ (adjointMap (krausPow (depolarizing (23 / 100)) m) X *ᵥ x)) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * X y y' *
        ∏ i, (lowKernel (y i) (y' i) (a i) (b i) : ℂ) := by
  simp only [dotProduct, mulVec, adjointMap_krausPow_apply, prod_heisKernel_lowPoint_pow,
    Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  field_simp

/-- The form of `lowSiteOne` on `m` sites is `300^m xᴴ Φ(L Lᴴ) x` in kernel form. -/
theorem form_lowSiteOne_pow (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    star (liftConjPow x L) ⬝ᵥ (sitePow (fun _ σ τ => (lowSiteOne σ τ : ℂ)) *ᵥ liftConjPow x L) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * (L * Lᴴ) y y' *
        ∏ i, (lowKernel (y i) (y' i) (a i) (b i) : ℂ) := by
  have hp : ∀ a y w b y' w' : Fin m → Fin 2,
      ∏ i, (lowSiteOne (a i, y i, w i) (b i, y' i, w' i) : ℂ) =
        if w = w' then ∏ i, (lowKernel (y i) (y' i) (a i) (b i) : ℂ) else 0 := by
    intro a y w b y' w'
    simp only [lowSiteOne, Int.cast_ite, Int.cast_zero, Fintype.prod_ite_zero, ← funext_iff]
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

/-- The form of `lowSiteTwo` on `m` sites is `300^m xᴴ Φ(Lᴴ L) x` in kernel form. -/
theorem form_lowSiteTwo_pow (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    star (liftConjPow x L) ⬝ᵥ (sitePow (fun _ σ τ => (lowSiteTwo σ τ : ℂ)) *ᵥ liftConjPow x L) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * (Lᴴ * L) y y' *
        ∏ i, (lowKernel (y i) (y' i) (a i) (b i) : ℂ) := by
  have hp : ∀ a y w b y' w' : Fin m → Fin 2,
      ∏ i, (lowSiteTwo (a i, y i, w i) (b i, y' i, w' i) : ℂ) =
        if y = y' then ∏ i, (lowKernel (w' i) (w i) (a i) (b i) : ℂ) else 0 := by
    intro a y w b y' w'
    simp only [lowSiteTwo, Int.cast_ite, Int.cast_zero, Fintype.prod_ite_zero, ← funext_iff]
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

/-- The site product of the kernel of `D_{23/100}` on `m` sites (times `300^m`). -/
noncomputable def lowKernelMatPow (m : ℕ) : Matrix (Fin m → Fin 2) (Fin m → SitePoint) ℂ :=
  sitePow fun _ c σ => (lowKernel σ.2.1 σ.2.2 σ.1 c : ℂ)

/-- `300^m Φ(L)ᴴ x = lowKernelMatPow (x ⊗ conj L)`. -/
theorem conjTranspose_adjointMap_mulVec_lowPow
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (x : (Fin m → Fin 2) → ℂ) :
    (300 : ℂ) ^ m • ((adjointMap (krausPow (depolarizing (23 / 100)) m) L)ᴴ *ᵥ x) =
      lowKernelMatPow m *ᵥ liftConjPow x L := by
  funext c
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, conjTranspose_apply,
    adjointMap_krausPow_apply, prod_heisKernel_lowPoint_pow, lowKernelMatPow, sitePow, of_apply,
    sum_sitePoints_pow, liftConjPow, star_sum, star_mul', star_div₀, star_prod, star_intCast,
    star_pow, star_ofNat, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun w _ => ?_
  field_simp

/-- The form of `lowSiteThree` on `m` sites is `300^(2m) |Φ(L)ᴴ x|²`. -/
theorem form_lowSiteThree_pow (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (x : (Fin m → Fin 2) → ℂ) :
    (300 : ℂ) ^ (2 * m) * (star x ⬝ᵥ ((adjointMap (krausPow (depolarizing (23 / 100)) m) L *
        (adjointMap (krausPow (depolarizing (23 / 100)) m) L)ᴴ) *ᵥ x)) =
      star (liftConjPow x L) ⬝ᵥ
        (sitePow (fun _ σ τ => (lowSiteThree σ τ : ℂ)) *ᵥ liftConjPow x L) := by
  set M := adjointMap (krausPow (depolarizing (23 / 100)) m) L
  have h1 : star x ⬝ᵥ ((M * Mᴴ) *ᵥ x) = star (Mᴴ *ᵥ x) ⬝ᵥ (Mᴴ *ᵥ x) := by
    rw [star_mulVec_dot_mulVec, conjTranspose_conjTranspose]
  have h2 : (lowKernelMatPow m)ᴴ * lowKernelMatPow m =
      sitePow (fun _ σ τ => (lowSiteThree σ τ : ℂ)) := by
    rw [lowKernelMatPow, sitePow_conjTranspose_mul]
    congr 1
    funext i σ τ
    simp [lowSiteThree, star_intCast]
  rw [h1, ← h2, ← star_mulVec_dot_mulVec, ← conjTranspose_adjointMap_mulVec_lowPow]
  simp only [star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, star_pow, star_ofNat]
  ring

end LowKernelPow

section LowBasis

/-- The site weights of `1 ⊗ w₁` at `23/100` on the labels, times `10125000`. -/
def lowWOneP (l : Fin 14) : ℤ := lowWOneN l

/-- The site weights of `1 ⊗ w₂` at `23/100` on the labels, times `10125000`. -/
def lowWTwoP (l : Fin 14) : ℤ := lowWTwoN l

/-- The site weights of `1 ⊗ w₃` at `23/100` on the labels, times `10125000`. -/
def lowWThreeP (l : Fin 14) : ℤ := lowWThreeN l

/-- `1 ⊗ w₁` at `23/100` in the basis (fixed table, `decide +kernel`). -/
theorem site_liftLowOne_basis : ∀ σ τ : Fin 2 × SitePoint,
    48 * 10125000 * (if σ.1 = τ.1 then lowSiteOne σ.2 τ.2 else 0) =
      ∑ l, 300 * lowWOneP l * basisAt l σ τ := by
  decide +kernel

/-- `1 ⊗ w₂` at `23/100` in the basis (fixed table, `decide +kernel`). -/
theorem site_liftLowTwo_basis : ∀ σ τ : Fin 2 × SitePoint,
    48 * 10125000 * (if σ.1 = τ.1 then lowSiteTwo σ.2 τ.2 else 0) =
      ∑ l, 300 * lowWTwoP l * basisAt l σ τ := by
  decide +kernel

/-- `1 ⊗ w₃` at `23/100` in the basis (fixed table, `decide +kernel`). -/
theorem site_liftLowThree_basis : ∀ σ τ : Fin 2 × SitePoint,
    48 * 10125000 * (if σ.1 = τ.1 then lowSiteThree σ.2 τ.2 else 0) =
      ∑ l, 300 ^ 2 * lowWThreeP l * basisAt l σ τ := by
  decide +kernel

theorem liftOne_lowSiteOne_basis (σ τ : Fin 2 × SitePoint) :
    (48 * 10125000 : ℂ) * liftOne (fun σ τ => (lowSiteOne σ τ : ℂ)) σ τ =
      ∑ l, 300 * (lowWOneP l : ℂ) * (basisAt l σ τ : ℂ) := by
  simp only [liftOne]
  exact_mod_cast site_liftLowOne_basis σ τ

theorem liftOne_lowSiteTwo_basis (σ τ : Fin 2 × SitePoint) :
    (48 * 10125000 : ℂ) * liftOne (fun σ τ => (lowSiteTwo σ τ : ℂ)) σ τ =
      ∑ l, 300 * (lowWTwoP l : ℂ) * (basisAt l σ τ : ℂ) := by
  simp only [liftOne]
  exact_mod_cast site_liftLowTwo_basis σ τ

theorem liftOne_lowSiteThree_basis (σ τ : Fin 2 × SitePoint) :
    (48 * 10125000 : ℂ) * liftOne (fun σ τ => (lowSiteThree σ τ : ℂ)) σ τ =
      ∑ l, 300 ^ 2 * (lowWThreeP l : ℂ) * (basisAt l σ τ : ℂ) := by
  simp only [liftOne]
  exact_mod_cast site_liftLowThree_basis σ τ

end LowBasis

section LowFrame

variable {m : ℕ}

/-- The frame of the second level at `23/100`: `(48 · 10125000)^m ‖x‖² F(x, L) =
Σ_f lowFrameWeight f · Z_f`, with `F` the Schwarz form of `m` uses of `D_{23/100}` and `Z_f` the
form of the label string `f` at `x ⊗ x ⊗ conj L`. -/
theorem lowSecondLevel_frame (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    (48 * 10125000 : ℂ) ^ m * ((star x ⬝ᵥ x) *
      (star x ⬝ᵥ ((adjointMap (krausPow (depolarizing (23 / 100)) m) (L * Lᴴ + Lᴴ * L) -
        (2 : ℂ) • (adjointMap (krausPow (depolarizing (23 / 100)) m) L *
          (adjointMap (krausPow (depolarizing (23 / 100)) m) L)ᴴ)) *ᵥ x))) =
      ∑ f : Fin m → Fin 14, (lowFrameWeight f : ℂ) * stringForm f (secondLevelVec x L) := by
  set Φ := adjointMap (krausPow (depolarizing (23 / 100)) m) with hΦ
  set q : ℂ := 300 ^ m with hq
  have hq2 : (300 : ℂ) ^ (2 * m) = q * q := by rw [hq, pow_mul', sq]
  have hF : star x ⬝ᵥ ((Φ (L * Lᴴ + Lᴴ * L) - (2 : ℂ) • (Φ L * (Φ L)ᴴ)) *ᵥ x) =
      star x ⬝ᵥ (Φ (L * Lᴴ) *ᵥ x) + star x ⬝ᵥ (Φ (Lᴴ * L) *ᵥ x) -
        2 * (star x ⬝ᵥ ((Φ L * (Φ L)ᴴ) *ᵥ x)) := by
    rw [hΦ, adjointMap_add, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  have k1 := (dot_adjointMap_lowPoint_pow (L * Lᴴ) x).trans (form_lowSiteOne_pow x L).symm
  have k2 := (dot_adjointMap_lowPoint_pow (Lᴴ * L) x).trans (form_lowSiteTwo_pow x L).symm
  have k3 := form_lowSiteThree_pow L x
  have l1 := liftForm_expand _ 300 lowWOneP liftOne_lowSiteOne_basis x L
  have l2 := liftForm_expand _ 300 lowWTwoP liftOne_lowSiteTwo_basis x L
  have l3 := liftForm_expand _ (300 ^ 2) lowWThreeP liftOne_lowSiteThree_basis x L
  rw [← pow_mul] at l3
  rw [← hΦ] at k1 k2 k3
  rw [← hq] at k1 k2 l1 l2
  rw [hq2] at k3 l3
  have hS : ∑ f : Fin m → Fin 14, (lowFrameWeight f : ℂ) * stringForm f (secondLevelVec x L) =
      ∑ f : Fin m → Fin 14, (∏ i, (lowWOneP (f i) : ℂ)) * stringForm f (secondLevelVec x L) +
        ∑ f : Fin m → Fin 14, (∏ i, (lowWTwoP (f i) : ℂ)) * stringForm f (secondLevelVec x L) -
          2 * ∑ f : Fin m → Fin 14, (∏ i, (lowWThreeP (f i) : ℂ)) *
            stringForm f (secondLevelVec x L) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [lowFrameWeight, lowWOneP, lowWTwoP, lowWThreeP, Int.cast_sub, Int.cast_add,
      Int.cast_mul, Int.cast_prod, Int.cast_ofNat]
    ring
  have hne : q * q ≠ 0 := by rw [← hq2]; exact pow_ne_zero _ (by norm_num)
  rw [hF, hS]
  apply mul_left_cancel₀ hne
  linear_combination (q * (48 * 10125000) ^ m * (star x ⬝ᵥ x)) * k1 +
    (q * (48 * 10125000) ^ m * (star x ⬝ᵥ x)) * k2 -
    (2 * (48 * 10125000) ^ m * (star x ⬝ᵥ x)) * k3 + q * l1 + q * l2 - 2 * l3

end LowFrame

end DepolarizingThreshold
