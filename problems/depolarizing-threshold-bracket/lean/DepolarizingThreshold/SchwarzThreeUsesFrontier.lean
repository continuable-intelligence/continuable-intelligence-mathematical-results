import DepolarizingThreshold.MaxLawFrontier

/-! Three uses of the depolarizing channel fail the symmetrized Schwarz test at
`p₁ = 22139/100000`.

At `p₁` the site kernel of `D_{p₁}` is `k/150000` with `k ∈ {0, 22139, 105722, 127861}`
(`η = 105722/150000`, `(1 - η)/2 = 22139/150000`). The certificate is one fixed integer object built
by a law: `x = 10 (|001⟩ + |010⟩ + |100⟩) + |111⟩` and `v = 7 |000⟩ - 100 (|011⟩ + |101⟩ + |110⟩)`
are the stationary pair of the three-use ratio `2 Q_ρ(N(x vᵀ)) / |v|²` of the W-pair class
(`ρ = N(x xᵀ)`, `N = D_{p₁}^{⊗3}`, `Q_ρ` the SLD form), written with integers, and the integer
`8 × 8` matrix `L` is the SLD solution `J_ρ⁻¹ (N(x vᵀ))` (`J_ρ L = ρ L + L ρ`, entries
`M_kl / (r_k + r_l)` in the eigenbasis of `ρ`), scaled to `max |L_ij| = 1000` and rounded. With
`A = xᵀ Φ(L) v`, `B = xᵀ Φ(L Lᵀ + Lᵀ L) x`, `V = |v|²`, the test gives `2 A² ≤ V B`
(`schwarzTest_dot_le` at `t = A / V`), false for these integers (ratio `2 A² / (V B) = 1.0000073…`).

Consumers: `not_schwarzTest_of_le_frontier` (no `p ≤ p₁` passes the test on `m ≥ 3` uses),
`frontier_lt_of_maxLaw` (every max-law point exceeds `p₁`), `not_maxLaw_of_le_frontier`. The
window `(11/50, 1/4)` of `MaxLaw` shrinks to `(p₁, 1/4)`. Agrees with the three-use value
`q₃ = 0.2213922…` claimed by Aharodni and Goel (`p₁ < q₃`); credit.

Tactic marks: `decide` 3 uses, all `decide +kernel` on the fixed integer certificate
(`frontierBilinear_L`, `frontierBilinear_LL`, `frontierV_normSq`); `fin_cases` 1 site
(`scaleKernel_frontier`: 4 nested `fin_cases` on `Fin 2`, 16 cases of one fixed identity);
`omega`: none.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

/-- The site kernel of `D_{22139/100000}` times `150000`:
`105722 [y = a][y' = b] + 22139 [y = y'][a = b]`. -/
def frontierKernel (y y' a b : Fin 2) : ℤ :=
  (if y = a ∧ y' = b then 105722 else 0) + (if y = y' ∧ a = b then 22139 else 0)

/-- `χ_η = k / 150000` at `p = 22139/100000`, one fixed identity on `Fin 2⁴` (16 cases). -/
theorem scaleKernel_frontier (y y' a b : Fin 2) :
    scaleKernel (1 - 4 * (22139 / 100000) / 3) y y' a b =
      (frontierKernel y y' a b : ℂ) / 150000 := by
  fin_cases y <;> fin_cases y' <;> fin_cases a <;> fin_cases b <;>
    simp [scaleKernel, frontierKernel] <;> norm_num

/-- The integer bilinear value `150000³ xᵀ Φ(X) w` on three uses at `p = 22139/100000`. -/
def frontierBilinear (Xd : (Fin 3 → Fin 2) → (Fin 3 → Fin 2) → ℤ)
    (xd wd : (Fin 3 → Fin 2) → ℤ) : ℤ :=
  ∑ a, ∑ b, ∑ y, ∑ y', Xd y y' * xd a * wd b * ∏ i, frontierKernel (y i) (y' i) (a i) (b i)

theorem frontierBilinear_eq (Xd : (Fin 3 → Fin 2) → (Fin 3 → Fin 2) → ℤ)
    (xd wd : (Fin 3 → Fin 2) → ℤ) :
    star (fun s => (xd s : ℂ)) ⬝ᵥ
        (adjointMap (krausPow (depolarizing (22139 / 100000)) 3) (of fun y y' => (Xd y y' : ℂ)) *ᵥ
          fun s => (wd s : ℂ)) =
      (((frontierBilinear Xd xd wd : ℝ) / 150000 ^ 3 : ℝ) : ℂ) := by
  have hk : ∀ y y' a b : Fin 3 → Fin 2,
      ∏ i, heisKernel (depolarizing (22139 / 100000)) (y i) (y' i) (a i) (b i) =
        ((∏ i, frontierKernel (y i) (y' i) (a i) (b i) : ℤ) : ℂ) / 150000 ^ 3 := by
    intro y y' a b
    simp only [heisKernel_depolarizing (show (0 : ℝ) ≤ 22139 / 100000 by norm_num)
      (show (22139 / 100000 : ℝ) ≤ 1 by norm_num), scaleKernel_frontier,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl
  simp only [dotProduct, mulVec, adjointMap_krausPow_apply, of_apply, Pi.star_apply,
    star_intCast, hk, frontierBilinear]
  push_cast
  simp only [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- `x = 10 (|001⟩ + |010⟩ + |100⟩) + |111⟩` (first bit most significant). -/
def frontierX (s : Fin 3 → Fin 2) : ℤ :=
  ![![![0, 10], ![10, 0]], ![![10, 0], ![0, 1]]] (s 0) (s 1) (s 2)

/-- `v = 7 |000⟩ - 100 (|011⟩ + |101⟩ + |110⟩)`. -/
def frontierV (s : Fin 3 → Fin 2) : ℤ :=
  ![![![7, 0], ![0, -100]], ![![0, -100], ![-100, 0]]] (s 0) (s 1) (s 2)

/-- The integer matrix `L` of the certificate, rows and columns by `threeUseIndex`. -/
def frontierZ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, -235, -235, 0, -235, 0, 0, 135;
    52, 0, 0, -969, 0, -969, 149, 0;
    52, 0, 0, -969, 0, 149, -969, 0;
    0, 16, 16, 0, 32, 0, 0, -1000;
    52, 0, 0, 149, 0, -969, -969, 0;
    0, 16, 32, 0, 16, 0, 0, -1000;
    0, 32, 16, 0, 16, 0, 0, -1000;
    4, 0, 0, -103, 0, -103, -103, 0]

/-- The entries of `L`. -/
def frontierL (y y' : Fin 3 → Fin 2) : ℤ := frontierZ (threeUseIndex y) (threeUseIndex y')

/-- The entries of `L Lᵀ + Lᵀ L`. -/
def frontierLL (y y' : Fin 3 → Fin 2) : ℤ :=
  ∑ k, (frontierL y k * frontierL y' k + frontierL k y * frontierL k y')

/-- `150000³ A` (fixed certificate, `decide +kernel`). -/
theorem frontierBilinear_L :
    frontierBilinear frontierL frontierX frontierV = 12109024433827229329484 := by
  decide +kernel

/-- `150000³ B` (fixed certificate, `decide +kernel`). -/
theorem frontierBilinear_LL :
    frontierBilinear frontierLL frontierX frontierX = 2891620565508567602119200 := by
  decide +kernel

/-- `V = |v|² = 30049` (fixed certificate, `decide +kernel`). -/
theorem frontierV_normSq : ∑ s, frontierV s * frontierV s = 30049 := by
  decide +kernel

/-- Three uses of `D_{22139/100000}` fail the symmetrized Schwarz test. -/
theorem not_schwarzTest_three_frontier :
    ¬ SchwarzTest (krausPow (depolarizing (22139 / 100000)) 3) := by
  intro hT
  set L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ := of fun y y' => (frontierL y y' : ℂ)
  have hY : L * Lᴴ + Lᴴ * L = of fun y y' => (frontierLL y y' : ℂ) := by
    ext y y'
    simp only [L, Matrix.add_apply, mul_apply, conjTranspose_apply, of_apply, star_intCast,
      frontierLL, Finset.sum_add_distrib]
    push_cast
    rfl
  have hV : star (fun s => (frontierV s : ℂ)) ⬝ᵥ (fun s => (frontierV s : ℂ)) =
      ((30049 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, star_intCast]
    exact_mod_cast frontierV_normSq
  have H := schwarzTest_dot_le hT L (fun s => (frontierX s : ℂ))
    (fun s => (frontierV s : ℂ)) (12109024433827229329484 / 150000 ^ 3 / 30049)
  rw [hY, frontierBilinear_eq, frontierBilinear_eq, hV, frontierBilinear_L,
    frontierBilinear_LL] at H
  simp only [Complex.ofReal_re] at H
  norm_num at H

/-- No `p ≤ 22139/100000` passes the test on `m ≥ 3` uses (monotonicity in `p` and in `m`). -/
theorem not_schwarzTest_of_le_frontier {p : ℝ} {m : ℕ} (h0 : 0 ≤ p) (hp : p ≤ 22139 / 100000)
    (hm : 3 ≤ m) : ¬ SchwarzTest (krausPow (depolarizing p) m) := fun h =>
  not_schwarzTest_three_frontier (schwarzTest_depolarizing_mono h0 hp (by norm_num)
    (schwarzTest_krausPow_mono (depolarizing_isTracePreserving h0 (by linarith)) hm h))

/-- Every `p₀` with the test at all `m` exceeds `22139/100000`. -/
theorem frontier_lt_of_forall_schwarzTest {p : ℝ} (h0 : 0 ≤ p)
    (hT : ∀ m : ℕ, SchwarzTest (krausPow (depolarizing p) m)) : 22139 / 100000 < p := by
  by_contra hp
  exact not_schwarzTest_of_le_frontier h0 (not_lt.mp hp) le_rfl (hT 3)

/-- The frontier of the max-law class: every `p₀` with `MaxLaw p₀` exceeds `22139/100000`. -/
theorem frontier_lt_of_maxLaw {p₀ : ℝ} (h0 : 0 ≤ p₀) (h : MaxLaw p₀) : 22139 / 100000 < p₀ := by
  by_contra hp
  exact not_schwarzTest_of_le_frontier h0 (not_lt.mp hp) le_rfl
    (schwarzTest_of_maxLaw h (by norm_num))

/-- The max law fails at every `p ∈ [0, 22139/100000]`. -/
theorem not_maxLaw_of_le_frontier {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 22139 / 100000) :
    ¬ MaxLaw p := fun h =>
  absurd (frontier_lt_of_maxLaw h0 h) (not_lt.mpr hp)

end DepolarizingThreshold
