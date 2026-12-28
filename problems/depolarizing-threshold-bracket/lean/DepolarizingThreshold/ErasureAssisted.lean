import DepolarizingThreshold.MaxLawFrontier
import DepolarizingThreshold.ConcatKernel
import DepolarizingThreshold.Extension

/-! The half-erasure channel beside one use of the depolarizing channel.

`halfErasure` is the 50% erasure channel on `ℂ³` with its flag `|2⟩` inside the input space,
`E(ρ) = ρ/2 + (tr ρ) |2⟩⟨2|/2`; its Kraus operators are `(1/2) 1` and `(1/2) |2⟩⟨j|`, each twice,
and its Heisenberg kernel is `([j = b][j' = b'] + [j = 2][j' = 2][b = b'])/2`.

Law. For the Bell input `x = |0,0⟩ + |1,1⟩` (depolarizing input first) and the direction
`v = |1,0⟩` the symmetrized Schwarz ratio of `D_p ⊗ E` is `(1 + η + 2η²)/(2(1 + η)) + η²/2`,
which exceeds `1` exactly when `η³ + 3η² - η - 1 > 0`, that is `p < p_E = 3(2 - y)/4 = 0.24365…`
with `y` the largest root of `y³ - 4y + 2`. At `p₁ = 4873/20000 = ⌊10⁵ p_E⌋/10⁵`
(`η = 10127/15000`) the certificate is one fixed integer object: `x`, `v` and the integer
matrix `L`, the exact solution of `ρ L + L ρ = (D ⊗ E)(x vᴴ)` with `ρ = (D ⊗ E)(x xᴴ)`,
scaled to integers. The product kernel is `k / 60000` with integer `k`, and
`2 A² > 60000 V B` (margin `1.0000032`) contradicts `schwarzTest_dot_le`.

The test of `D_p ⊗ E` is monotone in `p` (`D_{p'} = D_q ∘ D_p`, closure under channels), so it fails
for every `p ≤ p₁`. Consumer: `half_lt_erasure_value`: an invariant with the max law that
certifies the test and is at most `1/2` at `D_p`, `p ≤ p₁`, exceeds `1/2` at `E`.

Tactic marks: `decide +kernel` 3 uses on the fixed integer certificate
(`assistedBilinear_L`, `assistedBilinear_LL`, `assistedV_normSq`); `fin_cases` 3 sites
(`heisKernel_halfErasure`: 81 cases, `isTracePreserving_halfErasure`: 9 cases,
`scaleKernel_assisted`: 16 cases, each one fixed identity); `omega`: none.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-! ### Kernels of tensor products -/

section TensorKernel

variable {κ μ α β γ δ : Type*} [Fintype κ] [Fintype μ]

/-- The kernel of a tensor product is the product of the kernels. -/
theorem heisKernel_tensor (K : κ → Matrix β α ℂ) (L : μ → Matrix δ γ ℂ) (y y' : β × δ)
    (a a' : α × γ) :
    heisKernel (tensor K L) y y' a a' =
      heisKernel K y.1 y'.1 a.1 a'.1 * heisKernel L y.2 y'.2 a.2 a'.2 := by
  simp only [heisKernel, tensor, kroneckerMap_apply, Fintype.sum_prod_type, star_mul',
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Two families with the same kernel have the same Heisenberg-picture map. -/
theorem adjointMap_congr_of_heisKernel [Fintype β] {K : κ → Matrix β α ℂ}
    {K' : μ → Matrix β α ℂ} (h : heisKernel K = heisKernel K') (X : Matrix β β ℂ) :
    adjointMap K X = adjointMap K' X := by
  ext a b
  simp only [adjointMap_apply, h]

/-- The kernel of a composition of tensor products is the kernel of the tensor product of the
compositions. -/
theorem heisKernel_comp_tensor {ν ξ ε ζ : Type*} [Fintype ν] [Fintype ξ] [Fintype β] [Fintype δ]
    [Finite ε] [Finite ζ] (K₁ : ν → Matrix ε β ℂ) (K₂ : ξ → Matrix ζ δ ℂ)
    (L₁ : κ → Matrix β α ℂ) (L₂ : μ → Matrix δ γ ℂ) :
    heisKernel (comp (tensor K₁ K₂) (tensor L₁ L₂)) =
      heisKernel (tensor (comp K₁ L₁) (comp K₂ L₂)) := by
  funext y y' a a'
  simp only [heisKernel_comp, heisKernel_tensor, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
    Finset.sum_congr rfl fun z₁' _ => Finset.sum_congr rfl fun z₂' _ => ?_
  ring

/-- A tensor product of trace-preserving families is trace preserving. -/
theorem isTracePreserving_tensor [Fintype β] [Fintype δ] [DecidableEq α] [DecidableEq γ]
    {K : κ → Matrix β α ℂ} {L : μ → Matrix δ γ ℂ} (hK : IsTracePreserving K)
    (hL : IsTracePreserving L) : IsTracePreserving (tensor K L) := by
  unfold IsTracePreserving at hK hL ⊢
  ext ⟨a, c⟩ ⟨b, d⟩
  have e1 := congrFun (congrFun hK a) b
  have e2 := congrFun (congrFun hL c) d
  simp only [Matrix.sum_apply] at e1 e2
  simp only [tensor, Matrix.sum_apply, Fintype.sum_prod_type, conjTranspose_kronecker,
    ← mul_kronecker_mul, kroneckerMap_apply]
  rw [← Finset.sum_mul_sum, e1, e2]
  simp only [one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

end TensorKernel

/-! ### Monotonicity in the noise beside a fixed channel -/

/-- The test of `D_p ⊗ E` is monotone in the noise on `[0, 3/4]`: `D_{p'} = D_q ∘ D_p`, and the
test is closed under channels. -/
theorem schwarzTest_tensor_depolarizing_mono {μ γ δ : Type*} [Fintype μ] [Fintype γ]
    [Fintype δ] {E : μ → Matrix δ γ ℂ} {p p' : ℝ}
    (h0 : 0 ≤ p) (hpp' : p ≤ p') (hp' : p' ≤ 3 / 4)
    (h : SchwarzTest (tensor (depolarizing p) E)) : SchwarzTest (tensor (depolarizing p') E) := by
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
    have hD : heisKernel (comp (depolarizing q) (depolarizing p)) =
        heisKernel (depolarizing p') :=
      heisKernel_eq_of_adjointMap fun X => adjointMap_depolarizing_comp h0 (by linarith) hq0 hq1
        (by linarith) (by linarith) hrel X
    have hI : heisKernel (comp (idKraus (ξ := δ)) E) = heisKernel E :=
      heisKernel_eq_of_adjointMap fun X => by rw [adjointMap_comp, adjointMap_idKraus]
    have key : ∀ X, adjointMap (tensor (depolarizing p') E) X =
        adjointMap (comp (tensor (depolarizing q) (idKraus (ξ := δ)))
          (comp (tensor (depolarizing p) E) (idKraus (ξ := Fin 2 × γ)))) X := fun X => by
      rw [adjointMap_comp, adjointMap_comp, adjointMap_idKraus, ← adjointMap_comp]
      refine adjointMap_congr_of_heisKernel ?_ X
      rw [heisKernel_comp_tensor]
      funext y y' a a'
      rw [heisKernel_tensor, heisKernel_tensor, hD, hI]
    rw [schwarzTest_congr key]
    exact schwarzTest_comp (isTracePreserving_tensor (depolarizing_isTracePreserving hq0 hq1)
      isTracePreserving_idKraus) h isTracePreserving_idKraus

/-! ### The half-erasure channel -/

/-- The 50% erasure channel on `ℂ³` with its flag `|2⟩` inside the input space: the operator of
`k` is `(1/2) 1` for `k.2 = 0` and `(1/2) |2⟩⟨j|` for `k.2 = j + 1`, for both values of `k.1`. -/
noncomputable def halfErasure : Fin 2 × Fin 4 → Matrix (Fin 3) (Fin 3) ℂ := fun k =>
  of fun y a => if k.2 = 0 then (if y = a then 1 / 2 else 0)
    else (if y = 2 ∧ a.val + 1 = k.2.val then 1 / 2 else 0)

/-- The kernel of the half-erasure channel times `2`. -/
def erasureKernel (j j' b b' : Fin 3) : ℤ :=
  (if j = b ∧ j' = b' then 1 else 0) + (if j = 2 ∧ j' = 2 ∧ b = b' then 1 else 0)

/-- `χ_E = k / 2`, one fixed identity on `Fin 3⁴` (81 cases). -/
theorem heisKernel_halfErasure (j j' b b' : Fin 3) :
    heisKernel halfErasure j j' b b' = (erasureKernel j j' b b' : ℂ) / 2 := by
  simp only [heisKernel, halfErasure, of_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_four]
  fin_cases j <;> fin_cases j' <;> fin_cases b <;> fin_cases b' <;>
    simp [erasureKernel] <;> norm_num

/-- The half-erasure channel is trace preserving (9 cases of one fixed identity). -/
theorem isTracePreserving_halfErasure : IsTracePreserving halfErasure := by
  unfold IsTracePreserving
  ext i j
  simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, halfErasure, of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-! ### The certificate at `p₁ = 4873/20000` -/

/-- The site kernel of `D_{4873/20000}` times `30000`:
`20254 [y = a][y' = b] + 4873 [y = y'][a = b]`. -/
def assistedSiteKernel (y y' a b : Fin 2) : ℤ :=
  (if y = a ∧ y' = b then 20254 else 0) + (if y = y' ∧ a = b then 4873 else 0)

/-- `χ_{10127/15000} = k / 30000`, one fixed identity on `Fin 2⁴` (16 cases). -/
theorem scaleKernel_assisted (y y' a b : Fin 2) :
    scaleKernel (1 - 4 * (4873 / 20000) / 3) y y' a b =
      (assistedSiteKernel y y' a b : ℂ) / 30000 := by
  fin_cases y <;> fin_cases y' <;> fin_cases a <;> fin_cases b <;>
    simp [scaleKernel, assistedSiteKernel] <;> norm_num

/-- The kernel of `D_{p₁} ⊗ E` times `60000`. -/
def assistedKernel (y y' a a' : Fin 2 × Fin 3) : ℤ :=
  assistedSiteKernel y.1 y'.1 a.1 a'.1 * erasureKernel y.2 y'.2 a.2 a'.2

theorem heisKernel_assisted (y y' a a' : Fin 2 × Fin 3) :
    heisKernel (tensor (depolarizing (4873 / 20000)) halfErasure) y y' a a' =
      (assistedKernel y y' a a' : ℂ) / 60000 := by
  rw [heisKernel_tensor, heisKernel_depolarizing (by norm_num) (by norm_num),
    scaleKernel_assisted, heisKernel_halfErasure, assistedKernel]
  push_cast
  ring

/-- The integer bilinear value `60000 xᴴ Φ(X) w` of `D_{p₁} ⊗ E`. -/
def assistedBilinear (Xd : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℤ) (xd wd : Fin 2 × Fin 3 → ℤ) : ℤ :=
  ∑ a, ∑ b, ∑ y, ∑ y', Xd y y' * xd a * wd b * assistedKernel y y' a b

theorem assistedBilinear_eq (Xd : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℤ)
    (xd wd : Fin 2 × Fin 3 → ℤ) :
    star (fun s => (xd s : ℂ)) ⬝ᵥ
        (adjointMap (tensor (depolarizing (4873 / 20000)) halfErasure)
          (of fun y y' => (Xd y y' : ℂ)) *ᵥ fun s => (wd s : ℂ)) =
      (((assistedBilinear Xd xd wd : ℝ) / 60000 : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec, adjointMap_apply, of_apply, Pi.star_apply, star_intCast,
    heisKernel_assisted, assistedBilinear]
  push_cast
  simp only [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- The Bell input `x = |0,0⟩ + |1,1⟩` (depolarizing input first). -/
def assistedX (s : Fin 2 × Fin 3) : ℤ := if s = (0, 0) ∨ s = (1, 1) then 1 else 0

/-- The direction `v = |1,0⟩`. -/
def assistedV (s : Fin 2 × Fin 3) : ℤ := if s = (1, 0) then 1 else 0

/-- The integer matrix `L`: the exact solution of `ρ L + L ρ = (D ⊗ E)(x vᴴ)` at `p₁`, times
`753810000`. -/
def assistedL (y y' : Fin 2 × Fin 3) : ℤ :=
  if y = (0, 0) ∧ y' = (1, 0) then 151905000
  else if y = (0, 1) ∧ y' = (0, 0) then 225000000
  else if y = (0, 1) ∧ y' = (1, 1) then -151905000
  else if y = (0, 2) ∧ y' = (1, 2) then 254461129
  else if y = (1, 1) ∧ y' = (1, 0) then 528810000
  else 0

/-- The entries of `L Lᴴ + Lᴴ L`. -/
def assistedLL (y y' : Fin 2 × Fin 3) : ℤ :=
  ∑ k, (assistedL y k * assistedL y' k + assistedL k y * assistedL k y')

/-- `60000 A` (fixed certificate, `decide +kernel`). -/
theorem assistedBilinear_L : assistedBilinear assistedL assistedX assistedV = 22614373446766 := by
  decide +kernel

/-- `60000 B` (fixed certificate, `decide +kernel`). -/
theorem assistedBilinear_LL :
    assistedBilinear assistedLL assistedX assistedX = 17046940847906678460000 := by
  decide +kernel

/-- `V = |v|² = 1` (fixed certificate, `decide +kernel`). -/
theorem assistedV_normSq : ∑ s, assistedV s * assistedV s = 1 := by
  decide +kernel

/-- One use of `D_{4873/20000}` beside the half-erasure channel fails the symmetrized Schwarz
test. -/
theorem not_schwarzTest_halfErasure :
    ¬ SchwarzTest (tensor (depolarizing (4873 / 20000)) halfErasure) := by
  intro hT
  set L : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := of fun y y' => (assistedL y y' : ℂ)
  have hY : L * Lᴴ + Lᴴ * L = of fun y y' => (assistedLL y y' : ℂ) := by
    ext y y'
    simp only [L, Matrix.add_apply, mul_apply, conjTranspose_apply, of_apply, star_intCast,
      assistedLL, Finset.sum_add_distrib]
    push_cast
    rfl
  have hV : star (fun s => (assistedV s : ℂ)) ⬝ᵥ (fun s => (assistedV s : ℂ)) =
      ((1 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, star_intCast]
    exact_mod_cast assistedV_normSq
  have H := schwarzTest_dot_le hT L (fun s => (assistedX s : ℂ))
    (fun s => (assistedV s : ℂ)) (22614373446766 / 60000)
  rw [hY, assistedBilinear_eq, assistedBilinear_eq, hV, assistedBilinear_L,
    assistedBilinear_LL] at H
  simp only [Complex.ofReal_re] at H
  norm_num at H

/-- No `p ≤ 4873/20000` passes the test beside the half-erasure channel. -/
theorem not_schwarzTest_halfErasure_of_le {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 4873 / 20000) :
    ¬ SchwarzTest (tensor (depolarizing p) halfErasure) := fun h =>
  not_schwarzTest_halfErasure (schwarzTest_tensor_depolarizing_mono h0 hp (by norm_num) h)

/-- Frontier: every `p` with the test beside the half-erasure channel exceeds `4873/20000`. -/
theorem lt_of_schwarzTest_halfErasure {p : ℝ} (h0 : 0 ≤ p)
    (h : SchwarzTest (tensor (depolarizing p) halfErasure)) : 4873 / 20000 < p := by
  by_contra hp
  exact not_schwarzTest_halfErasure_of_le h0 (not_lt.mp hp) h

/-- The erasure value of a max-law invariant: an invariant with the max law that certifies the
test and is at most `1/2` at `D_p`, `p ≤ 4873/20000`, exceeds `1/2` at the half-erasure channel. -/
theorem half_lt_erasure_value {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 4873 / 20000)
    (Λ : ∀ {κ α : Type} [Fintype κ] [Fintype α], (κ → Matrix α α ℂ) → ℝ)
    (hten : ∀ {κ α μ β : Type} [Fintype κ] [Fintype α] [Fintype μ] [Fintype β]
        (K : κ → Matrix α α ℂ) (L : μ → Matrix β β ℂ), Λ (tensor K L) ≤ max (Λ K) (Λ L))
    (hts : ∀ {κ α : Type} [Fintype κ] [Fintype α] (K : κ → Matrix α α ℂ),
        Λ K ≤ 1 / 2 → SchwarzTest K)
    (hD : Λ (depolarizing p) ≤ 1 / 2) : 1 / 2 < Λ halfErasure := by
  by_contra hE
  exact not_schwarzTest_halfErasure_of_le h0 hp
    (hts _ ((hten _ _).trans (max_le hD (not_lt.mp hE))))

end DepolarizingThreshold
