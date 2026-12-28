import DepolarizingThreshold.NearQuarter
import DepolarizingThreshold.Bracket

/-! Three uses of the depolarizing channel fail the symmetrized Schwarz test at `p = 11/50`.

At `p = 11/50` (`η = 53/75`, `2 η² = 5618/5625 ≤ 1`) one use of `D_p` passes the symmetrized
Schwarz test, while three uses fail it. The certificate is one fixed integer object:
`x = 8 (|001⟩ + |010⟩ + |100⟩) + |111⟩`, `v = -|000⟩ + 10 (|011⟩ + |101⟩ + |110⟩)` and the
integer `8 × 8` matrix `L` below. The test gives `2 (2 t A - t² V) ≤ B` for every real `t`
(`schwarzTest_dot_le`, Cauchy-Schwarz in linear form) with `A = xᵀ Φ(L) v`,
`B = xᵀ Φ(L Lᵀ + Lᵀ L) x`, `V = |v|²`; the site kernel of `D_{11/50}` is `k/75` with
`k ∈ {0, 11, 53, 64}`, so `75³ A`, `75³ B` and `V` are integers, and `t = A / V` gives
`2 A² ≤ V B`, false for these integers.

Consumers: `not_schwarzTest_of_le_elevenFiftieths` (no `p ≤ 11/50` passes the test on `m ≥ 3`
uses), `elevenFiftieths_lt_of_forall_schwarzTest` (every `p₀` with the test on all powers
exceeds `11/50`), `not_schwarzTest_productLaw` (the plain product law of the test is false at
`11/50`; satisfiable at `1/4`, `schwarzTest_productLaw_quarter`) and
`not_oneUse_schwarzTest_tensorizes`. A check of the claims of Aharodni and Goel (violation below
`q₃ = 0.2213922…`); credit.

Tactic marks: `decide` 3 uses, all `decide +kernel` on the fixed integer certificate
(`threeUseBilinear_L`, `threeUseBilinear_LL`, `threeUseV_normSq`); `fin_cases` 1 site
(`scaleKernel_elevenFiftieths`: 4 nested `fin_cases` on `Fin 2`, 16 cases of one fixed identity);
`omega`: none.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

section Dot

variable {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]

/-- The symmetrized Schwarz test in linear form: for all vectors `x, v` and real `t`,
`2 (2 t Re(xᴴ Φ(L) v) - t² |v|²) ≤ Re(xᴴ Φ(L Lᴴ + Lᴴ L) x)`. -/
theorem schwarzTest_dot_le {K : κ → Matrix β α ℂ} (hT : SchwarzTest K) (L : Matrix β β ℂ)
    (x v : α → ℂ) (t : ℝ) :
    2 * (2 * t * (star x ⬝ᵥ (adjointMap K L *ᵥ v)).re - t ^ 2 * (star v ⬝ᵥ v).re) ≤
      (star x ⬝ᵥ (adjointMap K (L * Lᴴ + Lᴴ * L) *ᵥ x)).re := by
  have h1 := (hT L).dotProduct_mulVec_nonneg x
  generalize adjointMap K L = M at h1 ⊢
  have hw : star (Mᴴ *ᵥ x) = star x ᵥ* M := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  have e1 : star x ⬝ᵥ (M * Mᴴ) *ᵥ x = star (Mᴴ *ᵥ x) ⬝ᵥ (Mᴴ *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, hw]
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, e1] at h1
  have hA : star x ⬝ᵥ (M *ᵥ v) = star (Mᴴ *ᵥ x) ⬝ᵥ v := by rw [dotProduct_mulVec, hw]
  set w := Mᴴ *ᵥ x
  have h2 := dotProduct_star_self_nonneg (w - (t : ℂ) • v)
  have hre : (star v ⬝ᵥ w).re = (star w ⬝ᵥ v).re := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul] at h2
  rw [hA]
  have h1' := (Complex.nonneg_iff.mp h1).1
  have h2' := (Complex.nonneg_iff.mp h2).1
  simp only [Complex.sub_re, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] at h1' h2'
  rw [hre] at h2'
  have hww := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg w)).2
  have hvv := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).2
  nlinarith [hre]

end Dot

/-- The site kernel of `D_{11/50}` times `75`: `53 [y = a][y' = b] + 11 [y = y'][a = b]`. -/
def elevenFiftiethsKernel (y y' a b : Fin 2) : ℤ :=
  (if y = a ∧ y' = b then 53 else 0) + (if y = y' ∧ a = b then 11 else 0)

/-- `χ_{53/75} = kt / 75`, one fixed identity on `Fin 2⁴` (16 cases). -/
theorem scaleKernel_elevenFiftieths (y y' a b : Fin 2) :
    scaleKernel (1 - 4 * (11 / 50) / 3) y y' a b = (elevenFiftiethsKernel y y' a b : ℂ) / 75 := by
  fin_cases y <;> fin_cases y' <;> fin_cases a <;> fin_cases b <;>
    simp [scaleKernel, elevenFiftiethsKernel] <;> norm_num

/-- The integer bilinear value `75³ xᵀ Φ(X) w` on three uses at `p = 11/50`. -/
def threeUseBilinear (Xd : (Fin 3 → Fin 2) → (Fin 3 → Fin 2) → ℤ)
    (xd wd : (Fin 3 → Fin 2) → ℤ) : ℤ :=
  ∑ a, ∑ b, ∑ y, ∑ y', Xd y y' * xd a * wd b * ∏ i, elevenFiftiethsKernel (y i) (y' i) (a i) (b i)

theorem threeUseBilinear_eq (Xd : (Fin 3 → Fin 2) → (Fin 3 → Fin 2) → ℤ)
    (xd wd : (Fin 3 → Fin 2) → ℤ) :
    star (fun s => (xd s : ℂ)) ⬝ᵥ
        (adjointMap (krausPow (depolarizing (11 / 50)) 3) (of fun y y' => (Xd y y' : ℂ)) *ᵥ
          fun s => (wd s : ℂ)) =
      (((threeUseBilinear Xd xd wd : ℝ) / 75 ^ 3 : ℝ) : ℂ) := by
  have hk : ∀ y y' a b : Fin 3 → Fin 2,
      ∏ i, heisKernel (depolarizing (11 / 50)) (y i) (y' i) (a i) (b i) =
        ((∏ i, elevenFiftiethsKernel (y i) (y' i) (a i) (b i) : ℤ) : ℂ) / 75 ^ 3 := by
    intro y y' a b
    simp only [heisKernel_depolarizing (show (0 : ℝ) ≤ 11 / 50 by norm_num)
      (show (11 / 50 : ℝ) ≤ 1 by norm_num), scaleKernel_elevenFiftieths, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl
  simp only [dotProduct, mulVec, adjointMap_krausPow_apply, of_apply, Pi.star_apply,
    star_intCast, hk, threeUseBilinear]
  push_cast
  simp only [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- `x = 8 (|001⟩ + |010⟩ + |100⟩) + |111⟩` (first bit most significant). -/
def threeUseX (s : Fin 3 → Fin 2) : ℤ :=
  ![![![0, 8], ![8, 0]], ![![8, 0], ![0, 1]]] (s 0) (s 1) (s 2)

/-- `v = -|000⟩ + 10 (|011⟩ + |101⟩ + |110⟩)`. -/
def threeUseV (s : Fin 3 → Fin 2) : ℤ :=
  ![![![-1, 0], ![0, 10]], ![![0, 10], ![10, 0]]] (s 0) (s 1) (s 2)

/-- The basis index `4 s₀ + 2 s₁ + s₂`. -/
def threeUseIndex (s : Fin 3 → Fin 2) : Fin 8 :=
  Fin.ofNat 8 (4 * (s 0).val + 2 * (s 1).val + (s 2).val)

/-- The integer matrix `Z` of the certificate (`L = Zᵀ`), rows and columns by `threeUseIndex`. -/
def threeUseZ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, -3, -3, 0, -3, 0, 0, 0;
    10, 0, 0, -1, 0, -1, -2, 0;
    10, 0, 0, -1, 0, -2, -1, 0;
    0, 41, 41, 0, -6, 0, 0, 5;
    10, 0, 0, -2, 0, -1, -1, 0;
    0, 41, -6, 0, 41, 0, 0, 5;
    0, -6, 41, 0, 41, 0, 0, 5;
    -7, 0, 0, 42, 0, 42, 42, 0]

/-- The entries of `L`. -/
def threeUseL (y y' : Fin 3 → Fin 2) : ℤ := threeUseZ (threeUseIndex y') (threeUseIndex y)

/-- The entries of `L Lᵀ + Lᵀ L`. -/
def threeUseLL (y y' : Fin 3 → Fin 2) : ℤ :=
  ∑ k, (threeUseL y k * threeUseL y' k + threeUseL k y * threeUseL k y')

/-- `75³ A` (fixed certificate, `decide +kernel`). -/
theorem threeUseBilinear_L : threeUseBilinear threeUseL threeUseX threeUseV = 5161823382 := by
  decide +kernel

/-- `75³ B` (fixed certificate, `decide +kernel`). -/
theorem threeUseBilinear_LL : threeUseBilinear threeUseLL threeUseX threeUseX = 417681772872 := by
  decide +kernel

/-- `V = |v|² = 301` (fixed certificate, `decide +kernel`). -/
theorem threeUseV_normSq : ∑ s, threeUseV s * threeUseV s = 301 := by
  decide +kernel

/-- AJ1: three uses of `D_{11/50}` fail the symmetrized Schwarz test. -/
theorem not_schwarzTest_three_elevenFiftieths :
    ¬ SchwarzTest (krausPow (depolarizing (11 / 50)) 3) := by
  intro hT
  set L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ := of fun y y' => (threeUseL y y' : ℂ)
  have hY : L * Lᴴ + Lᴴ * L = of fun y y' => (threeUseLL y y' : ℂ) := by
    ext y y'
    simp only [L, Matrix.add_apply, mul_apply, conjTranspose_apply, of_apply, star_intCast,
      threeUseLL, Finset.sum_add_distrib]
    push_cast
    rfl
  have hV : star (fun s => (threeUseV s : ℂ)) ⬝ᵥ (fun s => (threeUseV s : ℂ)) =
      ((301 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, star_intCast]
    exact_mod_cast threeUseV_normSq
  have H := schwarzTest_dot_le hT L (fun s => (threeUseX s : ℂ))
    (fun s => (threeUseV s : ℂ)) (5161823382 / 75 ^ 3 / 301)
  rw [hY, threeUseBilinear_eq, threeUseBilinear_eq, hV, threeUseBilinear_L,
    threeUseBilinear_LL] at H
  simp only [Complex.ofReal_re] at H
  norm_num at H

/-- No `p ≤ 11/50` passes the test on `m ≥ 3` uses (monotonicity in `p` and in `m`). -/
theorem not_schwarzTest_of_le_elevenFiftieths {p : ℝ} {m : ℕ} (h0 : 0 ≤ p) (hp : p ≤ 11 / 50)
    (hm : 3 ≤ m) : ¬ SchwarzTest (krausPow (depolarizing p) m) := fun h =>
  not_schwarzTest_three_elevenFiftieths (schwarzTest_depolarizing_mono h0 hp (by norm_num)
    (schwarzTest_krausPow_mono (depolarizing_isTracePreserving h0 (by linarith)) hm h))

/-- Every `p₀` with the test at all `m` (the hypothesis of
`not_statement_of_schwarzTest`) exceeds `11/50`. -/
theorem elevenFiftieths_lt_of_forall_schwarzTest {p : ℝ} (h0 : 0 ≤ p)
    (hT : ∀ m : ℕ, SchwarzTest (krausPow (depolarizing p) m)) : 11 / 50 < p := by
  by_contra hp
  exact not_schwarzTest_of_le_elevenFiftieths h0 (not_lt.mp hp) le_rfl (hT 3)

/-- The test of `K` gives the test of `K^{⊗1}` on strings of length one. -/
theorem schwarzTest_krausPow_one {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]
    {K : κ → Matrix β α ℂ} (h : SchwarzTest K) : SchwarzTest (krausPow K 1) := by
  intro L
  set e := Equiv.funUnique (Fin 1) β
  set f := Equiv.funUnique (Fin 1) α
  obtain ⟨M, rfl⟩ : ∃ M : Matrix β β ℂ, L = M.submatrix e e :=
    ⟨L.submatrix e.symm e.symm, by rw [submatrix_submatrix, Equiv.symm_comp_self,
      submatrix_id_id]⟩
  have hadd : ∀ A B : Matrix β β ℂ, A.submatrix e e + B.submatrix e e = (A + B).submatrix e e :=
    fun _ _ => rfl
  have hsub : ∀ A B : Matrix α α ℂ, A.submatrix f f - B.submatrix f f = (A - B).submatrix f f :=
    fun _ _ => rfl
  have hsmul : ∀ (c : ℂ) (A : Matrix α α ℂ), c • A.submatrix f f = (c • A).submatrix f f :=
    fun _ _ => rfl
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, hadd,
    adjointMap_krausPow_one, adjointMap_krausPow_one, conjTranspose_submatrix,
    submatrix_mul_equiv, hsmul, hsub]
  exact (h M).submatrix f

/-- The plain product law of the test is false at `p = 11/50`: one use passes, three fail. -/
theorem not_schwarzTest_productLaw :
    ¬ ∀ m₁ m₂ : ℕ, SchwarzTest (krausPow (depolarizing (11 / 50)) m₁) →
      SchwarzTest (krausPow (depolarizing (11 / 50)) m₂) →
        SchwarzTest (krausPow (depolarizing (11 / 50)) (m₁ + m₂)) := by
  intro hL
  have h1 : SchwarzTest (krausPow (depolarizing (11 / 50)) 1) :=
    schwarzTest_krausPow_one
      ((schwarzTest_depolarizing_iff (by norm_num) (by norm_num)).mpr (by norm_num))
  exact not_schwarzTest_three_elevenFiftieths (hL 2 1 (hL 1 1 h1 h1) h1)

/-- Satisfiability of the refuted law: it holds at `p = 1/4`. -/
theorem schwarzTest_productLaw_quarter :
    ∀ m₁ m₂ : ℕ, SchwarzTest (krausPow (depolarizing (1 / 4)) m₁) →
      SchwarzTest (krausPow (depolarizing (1 / 4)) m₂) →
        SchwarzTest (krausPow (depolarizing (1 / 4)) (m₁ + m₂)) :=
  fun _ _ _ _ => schwarzTest_quarter _

/-- The one-use criterion `2 η² ≤ 1` does not tensorize: at `p = 11/50` one use passes and some
number of uses fails. -/
theorem not_oneUse_schwarzTest_tensorizes :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ SchwarzTest (depolarizing p) ∧
      ¬ ∀ m : ℕ, SchwarzTest (krausPow (depolarizing p) m) :=
  ⟨11 / 50, by norm_num, by norm_num,
    (schwarzTest_depolarizing_iff (by norm_num) (by norm_num)).mpr (by norm_num),
    fun h => not_schwarzTest_three_elevenFiftieths (h 3)⟩

end DepolarizingThreshold
