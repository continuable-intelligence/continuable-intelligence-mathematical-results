import DepolarizingThreshold.ErasureCertificate

/-! The Schwarz form of a channel on two qubits and a qutrit whose kernel is a product of three
site kernels, as Kronecker forms on the points of the three sites.

For a Kraus family `K` on `(Fin 2 → Fin 2) × Fin 3` whose kernel is the product
`κ_D(y₀, y₀', a₀, b₀) κ_D(y₁, y₁', a₁, b₁) κ_E(y₂, y₂', a₂, b₂)` of real site kernels
(`tripleKernel`), the Schwarz form `F(x, L) = xᴴ (Φ(L Lᴴ + Lᴴ L) - 2 Φ(L) Φ(L)ᴴ) x` is a Hermitian
form in `z = x ⊗ conj L` on `(DepPoint × DepPoint) × FlagPoint`:
`F = zᴴ ((S₁ ⊠ S₁) ⊗ S₁) z + zᴴ ((S₂ ⊠ S₂) ⊗ S₂) z - 2 zᴴ ((S₃ ⊠ S₃) ⊗ S₃) z`
(`schwarzForm_two_eq`), where `(X ⊠ Y)(σ, τ) = X(σ₀, τ₀) Y(σ₁, τ₁)` (`pairMat`) and `S₁, S₂, S₃`
are the site matrices of `ErasureKronecker`. The form on the side `x ⊗ L` is the form on the side
`x ⊗ conj L` with the site matrices exchanged (`kronForm_swap_two`).

Tactic marks: `decide`: none; `fin_cases`: 1 (`pairFun_eta`, the two points of `Fin 2`);
`omega`: none.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

namespace HalfErasure

/-- A point of the two qubit sites. -/
abbrev PairPoint := DepPoint × DepPoint

/-- The pair `(u₀, u₁)` as a function on `Fin 2`. -/
def pairFun {γ : Type*} (u₀ u₁ : γ) : Fin 2 → γ := ![u₀, u₁]

theorem pairFun_zero {γ : Type*} (u₀ u₁ : γ) : pairFun u₀ u₁ 0 = u₀ := rfl

theorem pairFun_one {γ : Type*} (u₀ u₁ : γ) : pairFun u₀ u₁ 1 = u₁ := rfl

theorem pairFun_eta {γ : Type*} (f : Fin 2 → γ) : pairFun (f 0) (f 1) = f := by
  funext i
  fin_cases i <;> rfl

/-- The vector `x ⊗ conj L` on the product of the site points. -/
noncomputable def liftConjTwo (x : (Fin 2 → Fin 2) × Fin 3 → ℂ)
    (L : Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ)
    (s : PairPoint × FlagPoint) : ℂ :=
  x (pairFun s.1.1.1 s.1.2.1, s.2.1) *
    star (L (pairFun s.1.1.2.1 s.1.2.2.1, s.2.2.1) (pairFun s.1.1.2.2 s.1.2.2.2, s.2.2.2))

/-- The vector `x ⊗ L` on the product of the site points. -/
noncomputable def liftPlainTwo (x : (Fin 2 → Fin 2) × Fin 3 → ℂ)
    (L : Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ)
    (s : PairPoint × FlagPoint) : ℂ :=
  x (pairFun s.1.1.1 s.1.2.1, s.2.1) *
    L (pairFun s.1.1.2.1 s.1.2.2.1, s.2.2.1) (pairFun s.1.1.2.2 s.1.2.2.2, s.2.2.2)

/-- `(X ⊠ Y)(σ, τ) = X(σ₀, τ₀) Y(σ₁, τ₁)` on the two qubit sites. -/
def pairMat {R : Type*} [Mul R] (X Y : DepPoint → DepPoint → R) (σ τ : PairPoint) : R :=
  X σ.1 τ.1 * Y σ.2 τ.2

/-- The point of the three sites with coordinates `(a, y, w)`. -/
def pairPointOf (a y w : (Fin 2 → Fin 2) × Fin 3) : PairPoint × FlagPoint :=
  (((a.1 0, y.1 0, w.1 0), (a.1 1, y.1 1, w.1 1)), (a.2, y.2, w.2))

theorem liftConjTwo_pointOf (x : (Fin 2 → Fin 2) × Fin 3 → ℂ)
    (L : Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ)
    (a y w : (Fin 2 → Fin 2) × Fin 3) :
    liftConjTwo x L (pairPointOf a y w) = x a * star (L y w) := by
  simp only [liftConjTwo, pairPointOf, pairFun_eta, Prod.mk.eta]

theorem liftPlainTwo_pointOf (x : (Fin 2 → Fin 2) × Fin 3 → ℂ)
    (L : Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ)
    (a y w : (Fin 2 → Fin 2) × Fin 3) :
    liftPlainTwo x L (pairPointOf a y w) = x a * L y w := by
  simp only [liftPlainTwo, pairPointOf, pairFun_eta, Prod.mk.eta]

/-- A sum over the points of the three sites as a sum over the three coordinates `(a, y, w)`. -/
theorem sum_points_two (h : PairPoint × FlagPoint → ℂ) :
    ∑ s, h s = ∑ a : (Fin 2 → Fin 2) × Fin 3, ∑ y : (Fin 2 → Fin 2) × Fin 3,
      ∑ w : (Fin 2 → Fin 2) × Fin 3, h (pairPointOf a y w) := by
  let e : PairPoint × FlagPoint ≃
      ((Fin 2 → Fin 2) × Fin 3) × ((Fin 2 → Fin 2) × Fin 3) × ((Fin 2 → Fin 2) × Fin 3) :=
    { toFun := fun s => ((pairFun s.1.1.1 s.1.2.1, s.2.1), (pairFun s.1.1.2.1 s.1.2.2.1, s.2.2.1),
        (pairFun s.1.1.2.2 s.1.2.2.2, s.2.2.2))
      invFun := fun p => pairPointOf p.1 p.2.1 p.2.2
      left_inv := fun _ => rfl
      right_inv := fun p => by simp only [pairPointOf, pairFun_eta, Prod.mk.eta] }
  rw [Fintype.sum_equiv e h (fun p => h (pairPointOf p.1 p.2.1 p.2.2)) fun _ => rfl,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _

/-- The same with the last two coordinates exchanged. -/
theorem sum_points_two' (h : PairPoint × FlagPoint → ℂ) :
    ∑ s, h s = ∑ a : (Fin 2 → Fin 2) × Fin 3, ∑ w : (Fin 2 → Fin 2) × Fin 3,
      ∑ y : (Fin 2 → Fin 2) × Fin 3, h (pairPointOf a y w) := by
  rw [sum_points_two]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- A sum over an output `(c, c₂)` as a sum over its three coordinates. -/
theorem sum_out_two (f : (Fin 2 → Fin 2) × Fin 3 → ℂ) :
    ∑ c, f c = ∑ c₀ : Fin 2, ∑ c₁ : Fin 2, ∑ c₂ : Fin 3, f (pairFun c₀ c₁, c₂) := by
  let e : (Fin 2 → Fin 2) × Fin 3 ≃ Fin 2 × Fin 2 × Fin 3 :=
    { toFun := fun c => (c.1 0, c.1 1, c.2)
      invFun := fun p => (pairFun p.1 p.2.1, p.2.2)
      left_inv := fun c => by simp only [pairFun_eta, Prod.mk.eta]
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e f (fun p => f (pairFun p.1 p.2.1, p.2.2))
    fun c => congrArg f (e.symm_apply_apply c).symm, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun c₀ _ => Fintype.sum_prod_type _

/-- The product of three sums as a triple sum. -/
theorem prod_three_sums {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → ℂ)
    (g : B → ℂ) (k : C → ℂ) :
    (∑ i, f i) * (∑ j, g j) * (∑ l, k l) = ∑ i, ∑ j, ∑ l, f i * g j * k l := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

/-- The involution `(s, t) ↦ ((a_s, (y, w)_t), (a_t, (y, w)_s))` on the three sites at once. -/
theorem sum_swap_points_two (h : PairPoint × FlagPoint → PairPoint × FlagPoint → ℂ) :
    ∑ s, ∑ t, h s t = ∑ s : PairPoint × FlagPoint, ∑ t : PairPoint × FlagPoint,
      h (((s.1.1.1, t.1.1.2), (s.1.2.1, t.1.2.2)), (s.2.1, t.2.2))
        (((t.1.1.1, s.1.1.2), (t.1.2.1, s.1.2.2)), (t.2.1, s.2.2)) := by
  let e : (PairPoint × FlagPoint) × (PairPoint × FlagPoint) ≃
      (PairPoint × FlagPoint) × (PairPoint × FlagPoint) :=
    { toFun := fun p => ((((p.1.1.1.1, p.2.1.1.2), (p.1.1.2.1, p.2.1.2.2)), (p.1.2.1, p.2.2.2)),
        (((p.2.1.1.1, p.1.1.1.2), (p.2.1.2.1, p.1.1.2.2)), (p.2.2.1, p.1.2.2)))
      invFun := fun p => ((((p.1.1.1.1, p.2.1.1.2), (p.1.1.2.1, p.2.1.2.2)), (p.1.2.1, p.2.2.2)),
        (((p.2.1.1.1, p.1.1.1.2), (p.2.1.2.1, p.1.1.2.2)), (p.2.2.1, p.1.2.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- The form on the side `x ⊗ L` is the form on the side `x ⊗ conj L` with the site matrices
exchanged. -/
theorem kronForm_swap_two (x : (Fin 2 → Fin 2) × Fin 3 → ℂ)
    (L : Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ)
    (X : PairPoint → PairPoint → ℂ) (Y : FlagPoint → FlagPoint → ℂ) :
    kronForm X Y (liftPlainTwo x L) =
      kronForm (fun σ τ => X ((σ.1.1, τ.1.2), (σ.2.1, τ.2.2)) ((τ.1.1, σ.1.2), (τ.2.1, σ.2.2)))
        (fun σ τ => Y (σ.1, τ.2) (τ.1, σ.2)) (liftConjTwo x L) := by
  rw [kronForm_eq, kronForm_eq, sum_swap_points_two]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [liftConjTwo, liftPlainTwo, star_mul', star_star]
  ring

/-! ### The Schwarz form of a product kernel on three sites -/

section ProductKernelTwo

variable {ι : Type*} [Fintype ι]
  (K : ι → Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ)

/-- The quadratic form of `Φ(X)` in kernel form. -/
theorem dot_adjointMap_two (X : Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ)
    (x : (Fin 2 → Fin 2) × Fin 3 → ℂ) :
    star x ⬝ᵥ (adjointMap K X *ᵥ x) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * X y y' * heisKernel K y y' a b := by
  simp only [dotProduct, mulVec, adjointMap_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

variable (κD : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) (κE : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ)

/-- The product kernel of the three sites. -/
def tripleKernel (y y' a b : (Fin 2 → Fin 2) × Fin 3) : ℂ :=
  κD (y.1 0) (y'.1 0) (a.1 0) (b.1 0) * κD (y.1 1) (y'.1 1) (a.1 1) (b.1 1) * κE y.2 y'.2 a.2 b.2

/-- The product kernel from a point of the three sites to an output `c`. -/
def pointKernelTwo (s : PairPoint × FlagPoint) (c : (Fin 2 → Fin 2) × Fin 3) : ℂ :=
  κD s.1.1.2.1 s.1.1.2.2 s.1.1.1 (c.1 0) * κD s.1.2.2.1 s.1.2.2.2 s.1.2.1 (c.1 1) *
    κE s.2.2.1 s.2.2.2 s.2.1 c.2

theorem pointKernelTwo_pointOf (a y w c : (Fin 2 → Fin 2) × Fin 3) :
    pointKernelTwo κD κE (pairPointOf a y w) c = tripleKernel κD κE y w a c := rfl

/-- The form of `(S₁ ⊠ S₁) ⊗ S₁` is `xᴴ Φ(L Lᴴ) x` for the product kernel, in kernel form. -/
theorem form_pairOne (x : (Fin 2 → Fin 2) × Fin 3 → ℂ)
    (L : Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ) :
    kronForm (pairMat (siteOne κD) (siteOne κD)) (siteOne κE) (liftConjTwo x L) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * (L * Lᴴ) y y' * tripleKernel κD κE y y' a b := by
  have hw : ∀ w w' : (Fin 2 → Fin 2) × Fin 3,
      w = w' ↔ w.1 0 = w'.1 0 ∧ w.1 1 = w'.1 1 ∧ w.2 = w'.2 := by
    intro w w'
    simp only [Prod.ext_iff, funext_iff, Fin.forall_fin_two, and_assoc]
  have hp : ∀ a y w b y' w' : (Fin 2 → Fin 2) × Fin 3,
      pairMat (siteOne κD) (siteOne κD) (pairPointOf a y w).1 (pairPointOf b y' w').1 *
          siteOne κE (pairPointOf a y w).2 (pairPointOf b y' w').2 =
        if w = w' then tripleKernel κD κE y y' a b else 0 := by
    intro a y w b y' w'
    simp only [pairMat, siteOne, pairPointOf, tripleKernel, hw]
    by_cases h1 : w.1 0 = w'.1 0 <;> by_cases h2 : w.1 1 = w'.1 1 <;>
      by_cases h3 : w.2 = w'.2 <;> simp [h1, h2, h3]
  simp only [kronForm_eq, sum_points_two, liftConjTwo_pointOf, hp]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_perm_one]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [star_mul', star_star]
  ring

/-- The form of `(S₂ ⊠ S₂) ⊗ S₂` is `xᴴ Φ(Lᴴ L) x` for the product kernel, in kernel form. -/
theorem form_pairTwo (x : (Fin 2 → Fin 2) × Fin 3 → ℂ)
    (L : Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ) :
    kronForm (pairMat (siteTwo κD) (siteTwo κD)) (siteTwo κE) (liftConjTwo x L) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * (Lᴴ * L) y y' * tripleKernel κD κE y y' a b := by
  have hy : ∀ y y' : (Fin 2 → Fin 2) × Fin 3,
      y = y' ↔ y.1 0 = y'.1 0 ∧ y.1 1 = y'.1 1 ∧ y.2 = y'.2 := by
    intro y y'
    simp only [Prod.ext_iff, funext_iff, Fin.forall_fin_two, and_assoc]
  have hp : ∀ a y w b y' w' : (Fin 2 → Fin 2) × Fin 3,
      pairMat (siteTwo κD) (siteTwo κD) (pairPointOf a y w).1 (pairPointOf b y' w').1 *
          siteTwo κE (pairPointOf a y w).2 (pairPointOf b y' w').2 =
        if y = y' then tripleKernel κD κE w' w a b else 0 := by
    intro a y w b y' w'
    simp only [pairMat, siteTwo, pairPointOf, tripleKernel, hy]
    by_cases h1 : y.1 0 = y'.1 0 <;> by_cases h2 : y.1 1 = y'.1 1 <;>
      by_cases h3 : y.2 = y'.2 <;> simp [h1, h2, h3]
  simp only [kronForm_eq, sum_points_two', liftConjTwo_pointOf, hp]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_perm_two]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w' _ =>
    Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [star_mul', star_star]
  ring

/-- The form of `(S₃ ⊠ S₃) ⊗ S₃` is `Σ_c |Σ_s z_s k(s, c)|²` for real kernels. -/
theorem form_pairThree (hD : ∀ y y' a b, star (κD y y' a b) = κD y y' a b)
    (hE : ∀ y y' a b, star (κE y y' a b) = κE y y' a b) (z : PairPoint × FlagPoint → ℂ) :
    kronForm (pairMat (siteThree κD κD) (siteThree κD κD)) (siteThree κE κE) z =
      ∑ c, star (∑ s, z s * pointKernelTwo κD κE s c) * ∑ t, z t * pointKernelTwo κD κE t c := by
  have hk : ∀ s t : PairPoint × FlagPoint,
      pairMat (siteThree κD κD) (siteThree κD κD) s.1 t.1 * siteThree κE κE s.2 t.2 =
        ∑ c, pointKernelTwo κD κE s c * pointKernelTwo κD κE t c := by
    intro s t
    rw [sum_out_two]
    simp only [pairMat, siteThree]
    rw [prod_three_sums]
    refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun c₁ _ =>
      Finset.sum_congr rfl fun c₂ _ => ?_
    simp only [pointKernelTwo, pairFun_zero, pairFun_one]
    ring
  have hs : ∀ s c, star (pointKernelTwo κD κE s c) = pointKernelTwo κD κE s c := by
    intro s c
    simp only [pointKernelTwo, star_mul', hD, hE]
  have hr : ∀ c, star (∑ s, z s * pointKernelTwo κD κE s c) *
      ∑ t, z t * pointKernelTwo κD κE t c =
      ∑ s, ∑ t, star (z s) * (pointKernelTwo κD κE s c * pointKernelTwo κD κE t c) * z t := by
    intro c
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [star_mul', hs]
    ring
  simp only [hr]
  simp only [kronForm_eq, hk, Finset.mul_sum, Finset.sum_mul]
  calc ∑ s, ∑ t, ∑ c, star (z s) * (pointKernelTwo κD κE s c * pointKernelTwo κD κE t c) * z t =
        ∑ s, ∑ c, ∑ t, star (z s) * (pointKernelTwo κD κE s c * pointKernelTwo κD κE t c) *
          z t :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- `Φ(L)ᴴ x = Σ_s z_s k(s, ·)` for a real product kernel on three sites. -/
theorem conjTranspose_adjointMap_mulVec_two
    (hK : ∀ y y' a b, heisKernel K y y' a b = tripleKernel κD κE y y' a b)
    (hD : ∀ y y' a b, star (κD y y' a b) = κD y y' a b)
    (hE : ∀ y y' a b, star (κE y y' a b) = κE y y' a b)
    (x : (Fin 2 → Fin 2) × Fin 3 → ℂ)
    (L : Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ)
    (c : (Fin 2 → Fin 2) × Fin 3) :
    ((adjointMap K L)ᴴ *ᵥ x) c = ∑ s, liftConjTwo x L s * pointKernelTwo κD κE s c := by
  rw [sum_points_two]
  simp only [mulVec, dotProduct, conjTranspose_apply, adjointMap_apply, hK, star_sum, star_mul',
    Finset.sum_mul, liftConjTwo_pointOf, pointKernelTwo_pointOf, tripleKernel, hD, hE]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun w _ => ?_
  ring

/-- The Schwarz form of a channel with a real product kernel on three sites as a combination of
Kronecker forms in `x ⊗ conj L`. -/
theorem schwarzForm_two_eq
    (hK : ∀ y y' a b, heisKernel K y y' a b = tripleKernel κD κE y y' a b)
    (hD : ∀ y y' a b, star (κD y y' a b) = κD y y' a b)
    (hE : ∀ y y' a b, star (κE y y' a b) = κE y y' a b)
    (x : (Fin 2 → Fin 2) × Fin 3 → ℂ)
    (L : Matrix ((Fin 2 → Fin 2) × Fin 3) ((Fin 2 → Fin 2) × Fin 3) ℂ) :
    star x ⬝ᵥ ((adjointMap K (L * Lᴴ + Lᴴ * L) -
        (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ)) *ᵥ x) =
      kronForm (pairMat (siteOne κD) (siteOne κD)) (siteOne κE) (liftConjTwo x L) +
        kronForm (pairMat (siteTwo κD) (siteTwo κD)) (siteTwo κE) (liftConjTwo x L) -
          2 * kronForm (pairMat (siteThree κD κD) (siteThree κD κD)) (siteThree κE κE)
            (liftConjTwo x L) := by
  have e3 : star x ⬝ᵥ ((adjointMap K L * (adjointMap K L)ᴴ) *ᵥ x) =
      star ((adjointMap K L)ᴴ *ᵥ x) ⬝ᵥ ((adjointMap K L)ᴴ *ᵥ x) := by
    rw [star_mulVec_dot_mulVec', conjTranspose_conjTranspose]
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, adjointMap_add, add_mulVec,
    dotProduct_add, e3, dot_adjointMap_two, dot_adjointMap_two, form_pairOne, form_pairTwo,
    form_pairThree κD κE hD hE]
  simp only [hK, dotProduct, Pi.star_apply,
    conjTranspose_adjointMap_mulVec_two K κD κE hK hD hE, smul_eq_mul]

end ProductKernelTwo

end HalfErasure

end DepolarizingThreshold
