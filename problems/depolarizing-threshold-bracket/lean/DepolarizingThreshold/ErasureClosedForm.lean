import DepolarizingThreshold.ErasureAssisted

/-! The exact violation side of the Schwarz test of one depolarizing use beside the half erasure.

Write `η = 1 - 4p/3`. The kernel of `D_p ⊗ E` times `4` is `k₀ + η k₁` with the integer kernels
`erasurePartZero` and `erasurePartOne`, so every bilinear value `xᴴ Φ(X) w` with integer `x`, `w`
and `X = ∑ η^d X_d` is a polynomial in `η` whose coefficients are fixed integer sums.

Law. For the Bell input `x = |0,0⟩ + |1,1⟩` and the direction `v = |1,0⟩` the matrix
`L = L₀ + η L₁ + η² L₂` is `2(1 + η)` times the solution of `ρ L + L ρ = (D_p ⊗ E)(x vᴴ)`,
`ρ = (D_p ⊗ E)(x xᴴ)`; then `A = xᴴ Φ(L) v = (η³ + 3η² + η + 1)/2`,
`B = xᴴ Φ(L Lᴴ + Lᴴ L) x = (1 + η)(η³ + 3η² + η + 1)`, and
`2A² - B = (η³ + 3η² - η - 1)(η³ + 3η² + η + 1)/2`. With `y = 1 + η = 2 - 4p/3` the first factor
is `y³ - 4y + 2`, so the test fails for every `p ∈ [0, 1]` with `y³ - 4y + 2 > 0`, that is for every
`p < p_E = 3(2 - y_E)/4 = 0.24365…`, `y_E` the largest root of `y³ - 4y + 2`.

Tactic marks: `decide +kernel` 2 uses, each on one fixed table of integer coefficients
(`bellCoeff_A`, `bellCoeff_B`); `split_ifs` 1 site (`heisKernel_tensor_halfErasure`).
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

/-! ### The kernel of `D_p ⊗ E` as a polynomial in `η` -/

/-- The part `[y₁ = y₁'][a₁ = a₁'] e` of `4 χ` for `D_p ⊗ E`, `e` the erasure kernel times `2`. -/
def erasurePartZero (y y' a a' : Fin 2 × Fin 3) : ℤ :=
  (if y.1 = y'.1 ∧ a.1 = a'.1 then 1 else 0) * erasureKernel y.2 y'.2 a.2 a'.2

/-- The part `(2 [y₁ = a₁][y₁' = a₁'] - [y₁ = y₁'][a₁ = a₁']) e` of `4 χ`, the coefficient
of `η`. -/
def erasurePartOne (y y' a a' : Fin 2 × Fin 3) : ℤ :=
  ((if y.1 = a.1 ∧ y'.1 = a'.1 then 2 else 0) - (if y.1 = y'.1 ∧ a.1 = a'.1 then 1 else 0)) *
    erasureKernel y.2 y'.2 a.2 a'.2

/-- `4 χ = k₀ + η k₁` for `D_p ⊗ E`, `η = 1 - 4p/3`. -/
theorem heisKernel_tensor_halfErasure {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (y y' a a' : Fin 2 × Fin 3) :
    heisKernel (tensor (depolarizing p) halfErasure) y y' a a' =
      ((((erasurePartZero y y' a a' : ℝ) +
        (1 - 4 * p / 3) * (erasurePartOne y y' a a' : ℝ)) / 4 : ℝ) : ℂ) := by
  rw [heisKernel_tensor, heisKernel_depolarizing h0 h1, heisKernel_halfErasure]
  simp only [scaleKernel, erasurePartZero, erasurePartOne]
  split_ifs <;> push_cast <;> ring

/-- The real form `∑_{y,y'} X(y,y') ∑_{a,b} x(a) w(b) (k₀ + η k₁)(y,y',a,b)/4`. -/
noncomputable def erasureForm (η : ℝ) (X : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℝ)
    (xd wd : Fin 2 × Fin 3 → ℤ) : ℝ :=
  ∑ y, ∑ y', X y y' * ∑ a, ∑ b, (xd a : ℝ) * wd b *
    (((erasurePartZero y y' a b : ℝ) + η * (erasurePartOne y y' a b : ℝ)) / 4)

/-- The integer value `∑_{y,y'} X(y,y') ∑_{a,b} x(a) w(b) k(y,y',a,b)`. -/
def partBilinear (k : Fin 2 × Fin 3 → Fin 2 × Fin 3 → Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℤ)
    (X : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℤ) (xd wd : Fin 2 × Fin 3 → ℤ) : ℤ :=
  ∑ y, ∑ y', X y y' * ∑ a, ∑ b, xd a * wd b * k y y' a b

/-- A fourfold sum with its two outer and two inner indices exchanged. -/
theorem sum_four_comm {M ι : Type*} [AddCommMonoid M] [Fintype ι] (f : ι → ι → ι → ι → M) :
    ∑ a, ∑ b, ∑ y, ∑ y', f a b y y' = ∑ y, ∑ y', ∑ a, ∑ b, f a b y y' := by
  calc ∑ a, ∑ b, ∑ y, ∑ y', f a b y y' = ∑ a, ∑ y, ∑ b, ∑ y', f a b y y' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ y, ∑ y', ∑ b, f a b y y' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y, ∑ a, ∑ y', ∑ b, f a b y y' := Finset.sum_comm
    _ = ∑ y, ∑ y', ∑ a, ∑ b, f a b y y' := Finset.sum_congr rfl fun y _ => Finset.sum_comm

/-- The bilinear value of `D_p ⊗ E` on a real matrix and integer vectors is the real form. -/
theorem dot_adjointMap_tensor_halfErasure {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (X : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℝ) (xd wd : Fin 2 × Fin 3 → ℤ) :
    star (fun s => (xd s : ℂ)) ⬝ᵥ
        (adjointMap (tensor (depolarizing p) halfErasure) (of fun y y' => (X y y' : ℂ)) *ᵥ
          fun s => (wd s : ℂ)) =
      ((erasureForm (1 - 4 * p / 3) X xd wd : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec, adjointMap_apply, of_apply, Pi.star_apply, star_intCast,
    heisKernel_tensor_halfErasure h0 h1, erasureForm]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine (sum_four_comm _).trans ?_
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem erasureForm_add (η : ℝ) (X Y : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℝ)
    (xd wd : Fin 2 × Fin 3 → ℤ) :
    erasureForm η (fun y y' => X y y' + Y y y') xd wd =
      erasureForm η X xd wd + erasureForm η Y xd wd := by
  unfold erasureForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y' _ => ?_
  ring

theorem erasureForm_mul (η c : ℝ) (X : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℝ)
    (xd wd : Fin 2 × Fin 3 → ℤ) :
    erasureForm η (fun y y' => c * X y y') xd wd = c * erasureForm η X xd wd := by
  unfold erasureForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- On integer data the real form is `(b₀ + η b₁)/4` with the two integer values. -/
theorem erasureForm_intCast (η : ℝ) (P : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℤ)
    (xd wd : Fin 2 × Fin 3 → ℤ) :
    erasureForm η (fun y y' => (P y y' : ℝ)) xd wd =
      ((partBilinear erasurePartZero P xd wd : ℝ) +
        η * (partBilinear erasurePartOne P xd wd : ℝ)) / 4 := by
  unfold erasureForm partBilinear
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, add_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-! ### The Bell certificate as a polynomial in `η` -/

/-- The part of degree `0` of `L`. -/
def bellL0 (y y' : Fin 2 × Fin 3) : ℤ :=
  (if y = (0, 1) ∧ y' = (0, 0) then 1 else 0) + (if y = (1, 1) ∧ y' = (1, 0) then 1 else 0)

/-- The part of degree `1` of `L`. -/
def bellL1 (y y' : Fin 2 × Fin 3) : ℤ :=
  (if y = (0, 0) ∧ y' = (1, 0) then 1 else 0) - (if y = (0, 1) ∧ y' = (1, 1) then 1 else 0) +
    (if y = (0, 2) ∧ y' = (1, 2) then 1 else 0) + (if y = (1, 1) ∧ y' = (1, 0) then 2 else 0)

/-- The part of degree `2` of `L`. -/
def bellL2 (y y' : Fin 2 × Fin 3) : ℤ :=
  if y = (0, 2) ∧ y' = (1, 2) then 1 else 0

/-- `L = L₀ + η L₁ + η² L₂`. -/
noncomputable def bellReal (η : ℝ) (y y' : Fin 2 × Fin 3) : ℝ :=
  (bellL0 y y' : ℝ) + (η * (bellL1 y y' : ℝ) + η ^ 2 * (bellL2 y y' : ℝ))

/-- The matrix `L` over `ℂ`. -/
noncomputable def bellMat (η : ℝ) : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
  of fun y y' => ((bellReal η y y' : ℝ) : ℂ)

/-- `(P Qᵀ + Pᵀ Q)(y, y')` for integer matrices. -/
def symProd (P Q : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℤ) (y y' : Fin 2 × Fin 3) : ℤ :=
  ∑ k, (P y k * Q y' k + P k y * Q k y')

/-- The part of degree `0` of `L Lᴴ + Lᴴ L`. -/
def bellM0 (y y' : Fin 2 × Fin 3) : ℤ := symProd bellL0 bellL0 y y'

/-- The part of degree `1` of `L Lᴴ + Lᴴ L`. -/
def bellM1 (y y' : Fin 2 × Fin 3) : ℤ :=
  symProd bellL0 bellL1 y y' + symProd bellL1 bellL0 y y'

/-- The part of degree `2` of `L Lᴴ + Lᴴ L`. -/
def bellM2 (y y' : Fin 2 × Fin 3) : ℤ :=
  symProd bellL0 bellL2 y y' + symProd bellL1 bellL1 y y' + symProd bellL2 bellL0 y y'

/-- The part of degree `3` of `L Lᴴ + Lᴴ L`. -/
def bellM3 (y y' : Fin 2 × Fin 3) : ℤ :=
  symProd bellL1 bellL2 y y' + symProd bellL2 bellL1 y y'

/-- The part of degree `4` of `L Lᴴ + Lᴴ L`. -/
def bellM4 (y y' : Fin 2 × Fin 3) : ℤ := symProd bellL2 bellL2 y y'

/-- `L Lᴴ + Lᴴ L = M₀ + η M₁ + η² M₂ + η³ M₃ + η⁴ M₄`. -/
noncomputable def bellMReal (η : ℝ) (y y' : Fin 2 × Fin 3) : ℝ :=
  (bellM0 y y' : ℝ) + (η * (bellM1 y y' : ℝ) + (η ^ 2 * (bellM2 y y' : ℝ) +
    (η ^ 3 * (bellM3 y y' : ℝ) + η ^ 4 * (bellM4 y y' : ℝ))))

theorem bellMat_mul_conjTranspose (η : ℝ) :
    bellMat η * (bellMat η)ᴴ + (bellMat η)ᴴ * bellMat η =
      of fun y y' => ((bellMReal η y y' : ℝ) : ℂ) := by
  have hM : ∀ y y', ∑ k, bellReal η y k * bellReal η y' k +
      ∑ k, bellReal η k y * bellReal η k y' = bellMReal η y y' := by
    intro y y'
    simp only [bellReal, bellMReal, bellM0, bellM1, bellM2, bellM3, bellM4, symProd]
    push_cast
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  ext y y'
  simp only [Matrix.add_apply, mul_apply, conjTranspose_apply, bellMat, of_apply,
    Complex.star_def, Complex.conj_ofReal]
  rw [← hM y y']
  push_cast
  rfl

/-- The six integer coefficients of `A` (fixed table, `decide +kernel`). -/
theorem bellCoeff_A :
    partBilinear erasurePartZero bellL0 assistedX assistedV = 2 ∧
    partBilinear erasurePartOne bellL0 assistedX assistedV = 0 ∧
    partBilinear erasurePartZero bellL1 assistedX assistedV = 2 ∧
    partBilinear erasurePartOne bellL1 assistedX assistedV = 6 ∧
    partBilinear erasurePartZero bellL2 assistedX assistedV = 0 ∧
    partBilinear erasurePartOne bellL2 assistedX assistedV = 2 := by
  decide +kernel

/-- The ten integer coefficients of `B` (fixed table, `decide +kernel`). -/
theorem bellCoeff_B :
    partBilinear erasurePartZero bellM0 assistedX assistedX = 4 ∧
    partBilinear erasurePartOne bellM0 assistedX assistedX = 0 ∧
    partBilinear erasurePartZero bellM1 assistedX assistedX = 8 ∧
    partBilinear erasurePartOne bellM1 assistedX assistedX = 0 ∧
    partBilinear erasurePartZero bellM2 assistedX assistedX = 16 ∧
    partBilinear erasurePartOne bellM2 assistedX assistedX = 8 ∧
    partBilinear erasurePartZero bellM3 assistedX assistedX = 8 ∧
    partBilinear erasurePartOne bellM3 assistedX assistedX = 0 ∧
    partBilinear erasurePartZero bellM4 assistedX assistedX = 4 ∧
    partBilinear erasurePartOne bellM4 assistedX assistedX = 0 := by
  decide +kernel

/-- `A = (η³ + 3η² + η + 1)/2`. -/
theorem erasureForm_bellReal (η : ℝ) :
    erasureForm η (bellReal η) assistedX assistedV = (η ^ 3 + 3 * η ^ 2 + η + 1) / 2 := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := bellCoeff_A
  change erasureForm η (fun y y' => (bellL0 y y' : ℝ) + (η * (bellL1 y y' : ℝ) +
    η ^ 2 * (bellL2 y y' : ℝ))) assistedX assistedV = _
  rw [erasureForm_add, erasureForm_add, erasureForm_mul, erasureForm_mul, erasureForm_intCast,
    erasureForm_intCast, erasureForm_intCast, a0, a1, a2, a3, a4, a5]
  push_cast
  ring

/-- `B = (1 + η)(η³ + 3η² + η + 1)`. -/
theorem erasureForm_bellMReal (η : ℝ) :
    erasureForm η (bellMReal η) assistedX assistedX = (1 + η) * (η ^ 3 + 3 * η ^ 2 + η + 1) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := bellCoeff_B
  change erasureForm η (fun y y' => (bellM0 y y' : ℝ) + (η * (bellM1 y y' : ℝ) +
    (η ^ 2 * (bellM2 y y' : ℝ) + (η ^ 3 * (bellM3 y y' : ℝ) + η ^ 4 * (bellM4 y y' : ℝ)))))
    assistedX assistedX = _
  rw [erasureForm_add, erasureForm_add, erasureForm_add, erasureForm_add, erasureForm_mul,
    erasureForm_mul, erasureForm_mul, erasureForm_mul, erasureForm_intCast, erasureForm_intCast,
    erasureForm_intCast, erasureForm_intCast, erasureForm_intCast, b0, b1, b2, b3, b4, b5, b6, b7,
    b8, b9]
  push_cast
  ring

/-! ### The violation side in closed form -/

/-- One use of `D_p` beside the half-erasure channel fails the symmetrized Schwarz test whenever
`y³ - 4y + 2 > 0` for `y = 2 - 4p/3`, that is for every `p < p_E`. -/
theorem not_schwarzTest_halfErasure_of_cubic {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hc : 0 < (2 - 4 * p / 3) ^ 3 - 4 * (2 - 4 * p / 3) + 2) :
    ¬ SchwarzTest (tensor (depolarizing p) halfErasure) := by
  intro hT
  have H := schwarzTest_dot_le hT (bellMat (1 - 4 * p / 3)) (fun s => (assistedX s : ℂ))
    (fun s => (assistedV s : ℂ))
    (((1 - 4 * p / 3) ^ 3 + 3 * (1 - 4 * p / 3) ^ 2 + (1 - 4 * p / 3) + 1) / 2)
  have hV : star (fun s => (assistedV s : ℂ)) ⬝ᵥ (fun s => (assistedV s : ℂ)) =
      ((1 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, star_intCast]
    exact_mod_cast assistedV_normSq
  rw [bellMat_mul_conjTranspose, bellMat, dot_adjointMap_tensor_halfErasure h0 h1,
    dot_adjointMap_tensor_halfErasure h0 h1, hV, erasureForm_bellReal, erasureForm_bellMReal]
    at H
  simp only [Complex.ofReal_re] at H
  set η := 1 - 4 * p / 3 with hη
  have hy : 2 - 4 * p / 3 = η + 1 := by rw [hη]; ring
  rw [hy] at hc
  have hcub : 0 < η ^ 3 + 3 * η ^ 2 - η - 1 := by nlinarith [hc]
  have hη1 : -1 / 3 ≤ η := by rw [hη]; linarith
  have hpos : 0 < η ^ 3 + 3 * η ^ 2 + η + 1 := by nlinarith [sq_nonneg η, sq_nonneg (η + 1)]
  nlinarith [mul_pos hcub hpos]

/-- Frontier form: the test beside the half-erasure channel forces `y³ - 4y + 2 ≤ 0`,
`y = 2 - 4p/3`. -/
theorem cubic_nonpos_of_schwarzTest_halfErasure {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (h : SchwarzTest (tensor (depolarizing p) halfErasure)) :
    (2 - 4 * p / 3) ^ 3 - 4 * (2 - 4 * p / 3) + 2 ≤ 0 := by
  by_contra hc
  exact not_schwarzTest_halfErasure_of_cubic h0 h1 (not_le.mp hc) h

/-- The erasure value of a max-law invariant at the exact threshold: an invariant with the max
law that certifies the test and is at most `1/2` at `D_p` with `y³ - 4y + 2 > 0`,
`y = 2 - 4p/3`, exceeds `1/2` at the half-erasure channel. -/
theorem half_lt_erasure_value_of_cubic {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hc : 0 < (2 - 4 * p / 3) ^ 3 - 4 * (2 - 4 * p / 3) + 2)
    (Λ : ∀ {κ α : Type} [Fintype κ] [Fintype α], (κ → Matrix α α ℂ) → ℝ)
    (hten : ∀ {κ α μ β : Type} [Fintype κ] [Fintype α] [Fintype μ] [Fintype β]
        (K : κ → Matrix α α ℂ) (L : μ → Matrix β β ℂ), Λ (tensor K L) ≤ max (Λ K) (Λ L))
    (hts : ∀ {κ α : Type} [Fintype κ] [Fintype α] (K : κ → Matrix α α ℂ),
        Λ K ≤ 1 / 2 → SchwarzTest K)
    (hD : Λ (depolarizing p) ≤ 1 / 2) : 1 / 2 < Λ halfErasure := by
  by_contra hE
  exact not_schwarzTest_halfErasure_of_cubic h0 h1 hc
    (hts _ ((hten _ _).trans (max_le hD (not_lt.mp hE))))

end DepolarizingThreshold
