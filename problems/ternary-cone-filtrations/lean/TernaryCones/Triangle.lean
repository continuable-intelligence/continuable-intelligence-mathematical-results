import TernaryCones.Order
import TernaryCones.Laurent

set_option autoImplicit false

/-!
# Unimodular triangles

For exponents with `μ + π + κ = 3 c` the form `x ^ (2 μ) + x ^ (2 π) + x ^ (2 κ) - 3 x ^ (2 c)`.
-/

namespace TernaryCones

open MvPolynomial

variable {d : ℕ}

/-- A multiplicative relation between the coordinates of the real points. -/
theorem realPoints_mul {M : Set (Exponent d)} {z : Exponent d → ℝ} (hz : z ∈ realPoints M)
    {α β γ δ : Exponent d} (hα : α ∈ M) (hβ : β ∈ M) (hγ : γ ∈ M) (hδ : δ ∈ M)
    (h : α.1 + β.1 = γ.1 + δ.1) : z α * z β = z γ * z δ := by
  have h1 := hz 2 (X α * X β - X γ * X δ)
    (((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub
      ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))) fun w ⟨x, hx⟩ => by
    simp only [map_sub, map_mul, eval_X]
    rw [hx α hα, hx β hβ, hx γ hγ, hx δ hδ, ← value_add, ← value_add, h, sub_self]
  simp only [map_sub, map_mul, eval_X] at h1
  have h2 : ((z α * z β - z γ * z δ : ℝ) : ℂ) = 0 := by
    push_cast
    exact h1
  exact sub_eq_zero.1 (Complex.ofReal_eq_zero.1 h2)

theorem realPoints_cube {M : Set (Exponent d)} {z : Exponent d → ℝ} (hz : z ∈ realPoints M)
    {α β γ δ : Exponent d} (hα : α ∈ M) (hβ : β ∈ M) (hγ : γ ∈ M) (hδ : δ ∈ M)
    (h : α.1 + β.1 + γ.1 = δ.1 + δ.1 + δ.1) : z α * z β * z γ = z δ * z δ * z δ := by
  have h1 := hz 3 (X α * X β * X γ - X δ * X δ * X δ)
    ((((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _)).sub
      (((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _)))
      fun w ⟨x, hx⟩ => by
    simp only [map_sub, map_mul, eval_X]
    rw [hx α hα, hx β hβ, hx γ hγ, hx δ hδ, ← value_add, ← value_add, ← value_add, ← value_add,
      h, sub_self]
  simp only [map_sub, map_mul, eval_X] at h1
  have h2 : ((z α * z β * z γ - z δ * z δ * z δ : ℝ) : ℂ) = 0 := by
    push_cast
    exact h1
  exact sub_eq_zero.1 (Complex.ofReal_eq_zero.1 h2)

/-- `f` has a Gram matrix with the quadratic form `q`. -/
def IsGram (f : MvPolynomial (Fin 3) ℝ) (q : (Exponent d → ℝ) → ℝ) : Prop :=
  ∃ A : Matrix (Exponent d) (Exponent d) ℝ, A.IsSymm ∧ f = gram A ∧ ∀ z, quad A z = q z

theorem IsGram.add {f g : MvPolynomial (Fin 3) ℝ} {q r : (Exponent d → ℝ) → ℝ}
    (hf : IsGram f q) (hg : IsGram g r) : IsGram (f + g) fun z => q z + r z := by
  obtain ⟨A, hA, rfl, hq⟩ := hf
  obtain ⟨B, hB, rfl, hr⟩ := hg
  exact ⟨A + B, hA.add hB, (gram_add A B).symm, fun z => by rw [quad_add, hq, hr]⟩

theorem isGram_zero : IsGram (d := d) 0 fun _ => 0 :=
  ⟨0, Matrix.transpose_zero, by simp [gram], fun z => by simp [quad]⟩

theorem IsGram.sum {ι : Type*} (S : Finset ι) {f : ι → MvPolynomial (Fin 3) ℝ}
    {q : ι → (Exponent d → ℝ) → ℝ} (h : ∀ i ∈ S, IsGram (f i) (q i)) :
    IsGram (∑ i ∈ S, f i) fun z => ∑ i ∈ S, q i z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isGram_zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isGram_monomial (α β : Exponent d) (c : ℝ) :
    IsGram (monomial (α.1 + β.1) c) fun z => c * z α * z β := by
  classical
  let A : Matrix (Exponent d) (Exponent d) ℝ := fun γ δ =>
    (if γ = α ∧ δ = β then c / 2 else 0) + if δ = α ∧ γ = β then c / 2 else 0
  have sum_ite : ∀ (μ ν : Exponent d) (F : Exponent d → Exponent d → ℝ),
      ∑ γ, ∑ δ, (if γ = μ ∧ δ = ν then c / 2 * F γ δ else 0) = c / 2 * F μ ν := by
    intro μ ν F
    simp [ite_and]
  have sum_ite' : ∀ (μ ν : Exponent d) (F : Exponent d → Exponent d → ℝ),
      ∑ γ, ∑ δ, (if δ = μ ∧ γ = ν then c / 2 * F γ δ else 0) = c / 2 * F ν μ := by
    intro μ ν F
    simp [ite_and]
  have hquad : ∀ z, quad A z = c * z α * z β := by
    intro z
    have h1 : quad A z = ∑ γ, ∑ δ, (if γ = α ∧ δ = β then c / 2 * (z γ * z δ) else 0) +
        ∑ γ, ∑ δ, (if δ = α ∧ γ = β then c / 2 * (z γ * z δ) else 0) := by
      rw [quad_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun δ _ => ?_
      change ((if γ = α ∧ δ = β then c / 2 else 0) + if δ = α ∧ γ = β then c / 2 else 0) *
        z γ * z δ = _
      split_ifs <;> ring
    rw [h1, sum_ite α β fun γ δ => z γ * z δ, sum_ite' α β fun γ δ => z γ * z δ]
    ring
  refine ⟨A, ?_, ?_, hquad⟩
  · ext γ δ
    change (if δ = α ∧ γ = β then c / 2 else 0) + (if γ = α ∧ δ = β then c / 2 else 0) =
      (if γ = α ∧ δ = β then c / 2 else 0) + if δ = α ∧ γ = β then c / 2 else 0
    rw [add_comm]
  · refine MvPolynomial.funext fun x => ?_
    rw [eval_gram, hquad, eval_monomial_value, value_add, mul_assoc]

theorem IsGram.eval {f : MvPolynomial (Fin 3) ℝ} {q : (Exponent d → ℝ) → ℝ} (h : IsGram f q)
    (x : Fin 3 → ℝ) : MvPolynomial.eval x f = q fun α => value x α.1 := by
  obtain ⟨A, -, rfl, hq⟩ := h
  rw [eval_gram, hq]

theorem IsGram.mem_cone {f : MvPolynomial (Fin 3) ℝ} {q : (Exponent d → ℝ) → ℝ} (h : IsGram f q)
    {M : Set (Exponent d)} (hq : ∀ z ∈ realPoints M, 0 ≤ q z) : f ∈ cone M := by
  obtain ⟨A, hA, hf, hA'⟩ := h
  refine ⟨A, hA, hf, fun z hz => ?_⟩
  have := hq z hz
  rwa [← hA'] at this

theorem amgm_three {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a * b * c = t ^ 3) : 3 * t ≤ a + b + c := by
  have h1 : (3 * t) ^ 3 ≤ (a + b + c) ^ 3 := by
    nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)),
      mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
        (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a)))]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1

/-- The form of a triangle. -/
noncomputable def triangleForm (μ π κ c : Exponent d) : MvPolynomial (Fin 3) ℝ :=
  monomial (μ.1 + μ.1) 1 + monomial (π.1 + π.1) 1 + monomial (κ.1 + κ.1) 1 +
    monomial (c.1 + c.1) (-3)

theorem isGram_triangle (μ π κ c : Exponent d) : IsGram (triangleForm μ π κ c)
    fun z : Exponent d → ℝ => 1 * z μ * z μ + 1 * z π * z π + 1 * z κ * z κ + -3 * z c * z c :=
  (((isGram_monomial μ μ 1).add (isGram_monomial π π 1)).add (isGram_monomial κ κ 1)).add
    (isGram_monomial c c (-3))

theorem triangle_mem {M : Set (Exponent d)} {μ π κ c : Exponent d} (hμ : μ ∈ M) (hπ : π ∈ M)
    (hκ : κ ∈ M) (hc : c ∈ M) (h : μ.1 + π.1 + κ.1 = c.1 + c.1 + c.1) :
    triangleForm μ π κ c ∈ cone M := by
  refine (isGram_triangle μ π κ c).mem_cone fun z hz => ?_
  have h1 := realPoints_cube hz hμ hπ hκ hc h
  have h2 := amgm_three (sq_nonneg (z μ)) (sq_nonneg (z π)) (sq_nonneg (z κ))
    (t := z c ^ 2) (by
      rw [← mul_pow, ← mul_pow, h1]
      ring)
  linarith

/-- The form of a triangle is not in the cone of `M` if no two exponents of `M` have the sum `2 μ`.
The integers `k` are a chart in which the triangle is standard. -/
theorem triangle_notMem {M : Set (Exponent d)} {μ π κ c : Exponent d}
    (hM : ∀ α ∈ M, ∀ β ∈ M, α.1 + β.1 ≠ μ.1 + μ.1)
    (h : μ.1 + π.1 + κ.1 = c.1 + c.1 + c.1) (k11 k12 k21 k22 : ℤ)
    (hdet : k11 * k22 - k12 * k21 ≠ 0)
    (hμ1 : k11 * μ.1 1 + k21 * μ.1 2 = k11 * c.1 1 + k21 * c.1 2 + 1)
    (hμ2 : k12 * μ.1 1 + k22 * μ.1 2 = k12 * c.1 1 + k22 * c.1 2)
    (hπ1 : k11 * π.1 1 + k21 * π.1 2 = k11 * c.1 1 + k21 * c.1 2)
    (hπ2 : k12 * π.1 1 + k22 * π.1 2 = k12 * c.1 1 + k22 * c.1 2 + 1) :
    triangleForm μ π κ c ∉ cone M := by
  classical
  set L1 : Exponent d → ℤ := fun α => k11 * α.1 1 + k21 * α.1 2 - (k11 * c.1 1 + k21 * c.1 2)
    with hL1
  set L2 : Exponent d → ℤ := fun α => k12 * α.1 1 + k22 * α.1 2 - (k12 * c.1 1 + k22 * c.1 2)
    with hL2
  have hc1 : μ.1 1 + π.1 1 + κ.1 1 = c.1 1 + c.1 1 + c.1 1 := by
    simpa using DFunLike.congr_fun h 1
  have hc2 : μ.1 2 + π.1 2 + κ.1 2 = c.1 2 + c.1 2 + c.1 2 := by
    simpa using DFunLike.congr_fun h 2
  have e1 : (μ.1 1 : ℤ) + π.1 1 + κ.1 1 = c.1 1 + c.1 1 + c.1 1 := by exact_mod_cast hc1
  have e2 : (μ.1 2 : ℤ) + π.1 2 + κ.1 2 = c.1 2 + c.1 2 + c.1 2 := by exact_mod_cast hc2
  have Lμ : L1 μ = 1 ∧ L2 μ = 0 := ⟨by simp only [hL1]; linarith, by simp only [hL2]; linarith⟩
  have Lπ : L1 π = 0 ∧ L2 π = 1 := ⟨by simp only [hL1]; linarith, by simp only [hL2]; linarith⟩
  have Lc : L1 c = 0 ∧ L2 c = 0 := ⟨by simp [hL1], by simp [hL2]⟩
  have Lκ : L1 κ = -1 ∧ L2 κ = -1 := by
    constructor
    · simp only [hL1]
      linear_combination k11 * e1 + k21 * e2 - hμ1 - hπ1
    · simp only [hL2]
      linear_combination k12 * e1 + k22 * e2 - hμ2 - hπ2
  have hinj : ∀ α β : Exponent d, L1 α = L1 β → L2 α = L2 β → α = β := by
    intro α β h1 h2
    simp only [hL1, hL2] at h1 h2
    have f1 : (k11 * k22 - k12 * k21) * ((α.1 1 : ℤ) - β.1 1) = 0 := by
      linear_combination k22 * h1 - k21 * h2
    have f2 : (k11 * k22 - k12 * k21) * ((α.1 2 : ℤ) - β.1 2) = 0 := by
      linear_combination k11 * h2 - k12 * h1
    have g1 := (mul_eq_zero.1 f1).resolve_left hdet
    have g2 := (mul_eq_zero.1 f2).resolve_left hdet
    have g1' : α.1 1 = β.1 1 := by omega
    have g2' : α.1 2 = β.1 2 := by omega
    have s1 := sum_exponent α
    have s2 := sum_exponent β
    refine Subtype.ext ?_
    rw [eq_mon α.1, eq_mon β.1, mon_inj]
    omega
  have hne : ∀ α, α ≠ μ → α.1 + α.1 ≠ μ.1 + μ.1 := by
    intro α hα hcon
    refine hα (Subtype.ext ?_)
    ext i
    have := DFunLike.congr_fun hcon i
    simp only [Finsupp.add_apply] at this
    omega
  have ne1 : π ≠ μ := by
    rintro rfl
    have := Lμ.1.symm.trans Lπ.1
    omega
  have ne2 : κ ≠ μ := by
    rintro rfl
    have := Lμ.1.symm.trans Lκ.1
    omega
  have ne3 : c ≠ μ := by
    rintro rfl
    have := Lμ.1.symm.trans Lc.1
    omega
  refine notMem_cone (γ := μ.1 + μ.1) hM ?_ ?_
  · simp only [triangleForm, coeff_add, coeff_monomial]
    rw [if_true, if_neg (hne _ ne1), if_neg (hne _ ne2), if_neg (hne _ ne3)]
    norm_num
  intro p hp hle
  set a : Exponent d → ℝ := fun α => p.coeff α.1 with ha
  have hp' : p = polyOf a := eq_polyOf hp
  -- the point
  have key : ∀ j, 1 ≤ L1 j → a j = 0 := by
    refine laurent_zero (r := L2) hinj fun U W hU hW => ?_
    let x : Fin 3 → ℝ := ![1, U ^ k11 * W ^ k12, U ^ k21 * W ^ k22]
    have hx : ∀ α : Exponent d, value x α.1 = value x c.1 * (W ^ L2 α * U ^ L1 α) := by
      have hval : ∀ α : Exponent d, value x α.1 =
          U ^ (k11 * α.1 1 + k21 * α.1 2) * W ^ (k12 * α.1 1 + k22 * α.1 2) := by
        intro α
        simp only [value, Fin.prod_univ_three, x, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, one_mul]
        rw [mul_pow, mul_pow, zpow_add₀ hU, zpow_add₀ hW, zpow_mul, zpow_mul, zpow_mul, zpow_mul]
        simp only [zpow_natCast]
        ring
      intro α
      have i1 : k11 * (α.1 1 : ℤ) + k21 * α.1 2 = (k11 * c.1 1 + k21 * c.1 2) + L1 α := by
        simp only [hL1]
        ring
      have i2 : k12 * (α.1 1 : ℤ) + k22 * α.1 2 = (k12 * c.1 1 + k22 * c.1 2) + L2 α := by
        simp only [hL2]
        ring
      rw [hval α, hval c, i1, i2, zpow_add₀ hU, zpow_add₀ hW]
      ring
    have hV : value x c.1 ≠ 0 := by
      rw [value, Finset.prod_ne_zero_iff]
      intro i _
      refine pow_ne_zero _ ?_
      fin_cases i
      · exact one_ne_zero
      · exact mul_ne_zero (zpow_ne_zero _ hU) (zpow_ne_zero _ hW)
      · exact mul_ne_zero (zpow_ne_zero _ hU) (zpow_ne_zero _ hW)
    have h1 := hle x
    rw [(isGram_triangle μ π κ c).eval, hp', eval_polyOf] at h1
    have h2 : ∑ α, a α * value x α.1 = value x c.1 * ∑ α, a α * W ^ L2 α * U ^ L1 α := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hx α]
      ring
    beta_reduce at h1
    rw [h2, hx μ, hx π, hx κ, Lμ.1, Lμ.2, Lπ.1, Lπ.2, Lκ.1, Lκ.2, mul_pow] at h1
    have hpos : 0 < value x c.1 ^ 2 := by positivity
    refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) hpos
    simp only [zpow_zero, zpow_one, zpow_neg_one, mul_inv]
    ring
  rw [hp', polyOf_sq, gram, coeff_sum]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [coeff_monomial]
  split_ifs with hαβ
  · rw [Matrix.vecMulVec_apply]
    have i1 : α.1 1 + β.1 1 = μ.1 1 + μ.1 1 := by simpa using DFunLike.congr_fun hαβ 1
    have i2 : α.1 2 + β.1 2 = μ.1 2 + μ.1 2 := by simpa using DFunLike.congr_fun hαβ 2
    have i1' : (α.1 1 : ℤ) + β.1 1 = μ.1 1 + μ.1 1 := by exact_mod_cast i1
    have i2' : (α.1 2 : ℤ) + β.1 2 = μ.1 2 + μ.1 2 := by exact_mod_cast i2
    have hs : L1 α + L1 β = 2 := by
      have : L1 α + L1 β = L1 μ + L1 μ := by
        simp only [hL1]
        linear_combination k11 * i1' + k21 * i2'
      rw [this, Lμ.1]
      norm_num
    rcases le_or_gt 1 (L1 α) with h1 | h1
    · rw [key α h1, zero_mul]
    · rw [key β (by omega), mul_zero]
  · rfl

end TernaryCones
