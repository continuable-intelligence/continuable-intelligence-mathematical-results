import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# The Poisson kernel of a nilpotent contraction

`N = ∑ (μ S)^k = (1 - μ S)⁻¹` and `M = N + N* - 1` for a graded contraction `S`, and the inequality
`(1/μ - μ)⁻¹ M ≥ (μ + 1/μ - S - S*)⁻¹` in its variational form. It rests on one identity.
-/

namespace BlockJacobi

open Finset Matrix
open scoped ComplexOrder

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The identity: the difference of the two sides of the variational inequality is a square and two
defects of the contraction. `a` and `b` stand for the images of `y` and `z`. -/
theorem defect_identity (y z a b : H) (μ : ℝ) (hμ : μ ^ 2 ≠ 1) :
    μ ^ 2 / (1 - μ ^ 2) * (‖z‖ ^ 2 - μ ^ 2 * ‖b‖ ^ 2) + (1 + μ ^ 2) * ‖y‖ ^ 2
      - 2 * μ * (inner ℂ a y).re - 2 * μ * (inner ℂ (z - (μ : ℂ) • b) y).re =
    ‖a - (μ : ℂ) • (y + b)‖ ^ 2
      + (‖y - (μ : ℂ) • z‖ ^ 2 - ‖a - (μ : ℂ) • b‖ ^ 2)
      + μ ^ 4 / (1 - μ ^ 2) * (‖z‖ ^ 2 - ‖b‖ ^ 2) := by
  have hsq : ∀ v : H, ‖v‖ ^ 2 = (inner ℂ v v).re := fun v => (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
  have h1 : (inner ℂ z y).re = (inner ℂ y z).re := inner_re_symm (𝕜 := ℂ) z y
  have h2 : (inner ℂ b y).re = (inner ℂ y b).re := inner_re_symm (𝕜 := ℂ) b y
  have h3 : (inner ℂ a y).re = (inner ℂ y a).re := inner_re_symm (𝕜 := ℂ) a y
  have h4 : (inner ℂ a b).re = (inner ℂ b a).re := inner_re_symm (𝕜 := ℂ) a b
  have h : 1 - μ ^ 2 ≠ 0 := sub_ne_zero.mpr hμ.symm
  simp only [hsq, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul,
    h1, h2, h3, h4]
  field_simp
  ring

/-- The variational inequality behind the bound. -/
theorem variational (y z a b : H) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    (hb : ‖b‖ ≤ ‖z‖) (hab : ‖a - (μ : ℂ) • b‖ ≤ ‖y - (μ : ℂ) • z‖) :
    (1 / μ - μ) * (2 * (inner ℂ (z - (μ : ℂ) • b) y).re + 2 * (inner ℂ a y).re
      - (μ + 1 / μ) * ‖y‖ ^ 2) ≤ ‖z‖ ^ 2 - μ ^ 2 * ‖b‖ ^ 2 := by
  have hμ : 0 < 1 - μ ^ 2 := by nlinarith
  have h := defect_identity y z a b μ (by nlinarith)
  have e1 : 0 ≤ ‖y - (μ : ℂ) • z‖ ^ 2 - ‖a - (μ : ℂ) • b‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hab 2)
  have e2 : 0 ≤ ‖z‖ ^ 2 - ‖b‖ ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  have e3 : 0 ≤ μ ^ 4 / (1 - μ ^ 2) * (‖z‖ ^ 2 - ‖b‖ ^ 2) := by positivity
  have e4 := sq_nonneg ‖a - (μ : ℂ) • (y + b)‖
  set X := ‖z‖ ^ 2 - μ ^ 2 * ‖b‖ ^ 2
  set p := (inner ℂ (z - (μ : ℂ) • b) y).re
  set r := (inner ℂ a y).re
  have h5 : 0 ≤ μ ^ 2 / (1 - μ ^ 2) * X + (1 + μ ^ 2) * ‖y‖ ^ 2 - 2 * μ * r - 2 * μ * p := by
    linarith
  have h6 : X - (1 / μ - μ) * (2 * p + 2 * r - (μ + 1 / μ) * ‖y‖ ^ 2) =
      (1 - μ ^ 2) / μ ^ 2 *
        (μ ^ 2 / (1 - μ ^ 2) * X + (1 + μ ^ 2) * ‖y‖ ^ 2 - 2 * μ * r - 2 * μ * p) := by
    field_simp
    ring
  have h7 : 0 ≤ (1 - μ ^ 2) / μ ^ 2 := by positivity
  nlinarith [mul_nonneg h7 h5]

end Abstract

/-! ## Vectors and forms -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix applied to a vector of the Euclidean space. -/
noncomputable def act {κ : Type*} (M : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ κ := WithLp.toLp 2 (M *ᵥ x.ofLp)

section Act

variable {κ ρ : Type*} [Fintype κ] [Fintype ρ]

theorem act_add (M : Matrix κ ι ℂ) (x y : EuclideanSpace ℂ ι) :
    act M (x + y) = act M x + act M y := by
  ext; simp [act, mulVec_add]

theorem act_sub (M : Matrix κ ι ℂ) (x y : EuclideanSpace ℂ ι) :
    act M (x - y) = act M x - act M y := by
  ext; simp [act, mulVec_sub]

theorem act_smul (M : Matrix κ ι ℂ) (c : ℂ) (x : EuclideanSpace ℂ ι) :
    act M (c • x) = c • act M x := by
  ext; simp [act, mulVec_smul]

theorem add_act (M M' : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (M + M') x = act M x + act M' x := by
  ext; simp [act, add_mulVec]

theorem sub_act (M M' : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (M - M') x = act M x - act M' x := by
  ext; simp [act, sub_mulVec]

theorem smul_act (c : ℂ) (M : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (c • M) x = c • act M x := by
  ext; simp [act, smul_mulVec]

theorem one_act (x : EuclideanSpace ℂ ι) : act (1 : Matrix ι ι ℂ) x = x := by
  ext; simp [act]

theorem act_act (M : Matrix ρ κ ℂ) (M' : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι) :
    act M (act M' x) = act (M * M') x := by
  simp [act]

theorem inner_act (M : Matrix κ ι ℂ) (x : EuclideanSpace ℂ κ) (y : EuclideanSpace ℂ ι) :
    inner ℂ x (act M y) = inner ℂ (act Mᴴ x) y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [act, star_mulVec, conjTranspose_conjTranspose]
  rw [dotProduct_comm (M *ᵥ y.ofLp), dotProduct_comm y.ofLp, dotProduct_mulVec]

theorem inner_act' (M : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ κ) :
    inner ℂ (act M x) y = inner ℂ x (act Mᴴ y) := by
  classical
  rw [inner_act, conjTranspose_conjTranspose]

theorem inner_eq (x : EuclideanSpace ℂ ι) (M : Matrix ι ι ℂ) :
    inner ℂ x (act M x) = star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem posSemidef_of_re {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (h : ∀ x : EuclideanSpace ℂ ι, 0 ≤ (inner ℂ x (act M x)).re) : M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun x => ?_
  have := h (WithLp.toLp 2 x)
  rw [inner_eq] at this
  rw [Complex.nonneg_iff]
  refine ⟨this, ?_⟩
  have h2 := hM.im_star_dotProduct_mulVec_self x
  exact h2.symm

end Act

/-! ## The kernel -/

/-- `(1 - μ S)⁻¹` as a finite geometric sum. -/
noncomputable def geom (S : Matrix ι ι ℂ) (n : ℕ) (μ : ℝ) : Matrix ι ι ℂ :=
  ∑ k ∈ range n, (μ : ℂ) ^ k • S ^ k

/-- The Poisson kernel. -/
noncomputable def poisson (S : Matrix ι ι ℂ) (n : ℕ) (μ : ℝ) : Matrix ι ι ℂ :=
  geom S n μ + (geom S n μ)ᴴ - 1

theorem isHermitian_poisson (S : Matrix ι ι ℂ) (n : ℕ) (μ : ℝ) :
    (poisson S n μ).IsHermitian := by
  unfold poisson IsHermitian
  simp [add_comm]

theorem mul_geom {S : Matrix ι ι ℂ} {n : ℕ} (hn : S ^ n = 0) (μ : ℝ) :
    geom S n μ * (1 - (μ : ℂ) • S) = 1 := by
  have h : geom S n μ = ∑ k ∈ range n, ((μ : ℂ) • S) ^ k := by
    simp only [geom, smul_pow]
  rw [h, geom_sum_mul_neg, smul_pow, hn]
  simp

theorem form_poisson {S : Matrix ι ι ℂ} {n : ℕ} (hn : S ^ n = 0) (μ : ℝ)
    (x : EuclideanSpace ℂ ι) :
    ∃ z, x = z - (μ : ℂ) • act Sᴴ z ∧
      (inner ℂ x (act (poisson S n μ) x)).re = ‖z‖ ^ 2 - μ ^ 2 * ‖act Sᴴ z‖ ^ 2 := by
  have hx : act (geom S n μ)ᴴ x - (μ : ℂ) • act Sᴴ (act (geom S n μ)ᴴ x) = x := by
    have h := congrArg conjTranspose (mul_geom hn μ)
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
      show star (μ : ℂ) = μ from Complex.conj_ofReal μ, sub_mul, one_mul, smul_mul_assoc] at h
    rw [act_act, ← smul_act, ← sub_act, h, one_act]
  refine ⟨act (geom S n μ)ᴴ x, hx.symm, ?_⟩
  set z := act (geom S n μ)ᴴ x with hz
  set b := act Sᴴ z
  have hsq : ∀ v : EuclideanSpace ℂ ι, ‖v‖ ^ 2 = (inner ℂ v v).re :=
    fun v => (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
  have h1 : (inner ℂ x (act (poisson S n μ) x)).re =
      (inner ℂ z x).re + (inner ℂ x z).re - (inner ℂ x x).re := by
    rw [poisson, sub_act, add_act, one_act, inner_sub_right, inner_add_right,
      inner_act (geom S n μ), ← hz, Complex.sub_re, Complex.add_re]
  have h2 : (inner ℂ b z).re = (inner ℂ z b).re := inner_re_symm (𝕜 := ℂ) b z
  rw [h1, hsq, hsq]
  conv_lhs => rw [← hx]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, h2]
  ring

theorem posSemidef_poisson {S : Matrix ι ι ℂ} {n : ℕ} (hn : S ^ n = 0)
    (hS : ∀ z, ‖act Sᴴ z‖ ≤ ‖z‖) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    (poisson S n μ).PosSemidef := by
  refine posSemidef_of_re (isHermitian_poisson S n μ) fun x => ?_
  obtain ⟨z, -, hz⟩ := form_poisson hn μ x
  rw [hz]
  have := pow_le_pow_left₀ (norm_nonneg _) (hS z) 2
  have h2 : μ ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  nlinarith [sq_nonneg ‖act Sᴴ z‖]

/-- `(1/μ - μ)⁻¹ M ≥ (μ + 1/μ - S - S*)⁻¹`, in variational form. -/
theorem poisson_variational {S : Matrix ι ι ℂ} {n : ℕ} (hn : S ^ n = 0)
    (hS : ∀ z, ‖act Sᴴ z‖ ≤ ‖z‖) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) (x y : EuclideanSpace ℂ ι) :
    (1 / μ - μ) * (2 * (inner ℂ x y).re + 2 * (inner ℂ (act Sᴴ y) y).re
      - (μ + 1 / μ) * ‖y‖ ^ 2) ≤ (inner ℂ x (act (poisson S n μ) x)).re := by
  obtain ⟨z, hx, hz⟩ := form_poisson hn μ x
  rw [hz]
  conv_lhs => rw [hx]
  refine variational y z (act Sᴴ y) (act Sᴴ z) h0 h1 (hS z) ?_
  have := hS (y - (μ : ℂ) • z)
  rwa [act_sub, act_smul] at this

/-! ## Grading -/

section Graded

variable {S : Matrix ι ι ℂ} {ℓ : ι → ℕ} {n : ℕ}

theorem pow_graded (hS : ∀ i j, S i j ≠ 0 → ℓ j = ℓ i + 1) (k : ℕ) (i j : ι)
    (h : (S ^ k) i j ≠ 0) : ℓ j = ℓ i + k := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero] at h
    by_cases hij : i = j
    · simp [hij]
    · exact absurd (one_apply_ne hij) h
  | succ k ih =>
    rw [pow_succ, mul_apply] at h
    obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero h
    have h1 := ih m (left_ne_zero_of_mul hm)
    have h2 := hS m j (right_ne_zero_of_mul hm)
    omega

theorem pow_eq_zero_of_graded (hS : ∀ i j, S i j ≠ 0 → ℓ j = ℓ i + 1) (hn : ∀ i, ℓ i < n) :
    S ^ n = 0 := by
  ext i j
  by_contra h
  have := pow_graded hS n i j h
  have := hn j
  omega

/-- The multiplier `ρ ^ |level i - level j|`. -/
noncomputable def multiplier (ℓ : ι → ℕ) (ρ : ℝ) : Matrix ι ι ℂ :=
  of fun i j => (ρ : ℂ) ^ Nat.dist (ℓ i) (ℓ j)

theorem geom_multiplier (hS : ∀ i j, S i j ≠ 0 → ℓ j = ℓ i + 1) (ρ ν : ℝ) :
    geom S n (ρ * ν) = (multiplier ℓ ρ).hadamard (geom S n ν) := by
  ext i j
  simp only [geom, hadamard_apply, multiplier, of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : (S ^ k) i j = 0
  · simp [h]
  · have := pow_graded hS k i j h
    rw [this, Nat.dist_eq_sub_of_le (by omega), show ℓ i + k - ℓ i = k by omega]
    push_cast
    ring

theorem poisson_multiplier (hS : ∀ i j, S i j ≠ 0 → ℓ j = ℓ i + 1) (ρ ν : ℝ) :
    poisson S n (ρ * ν) = (multiplier ℓ ρ).hadamard (poisson S n ν) := by
  have hG : (multiplier ℓ ρ)ᴴ = multiplier ℓ ρ := by
    ext i j
    simp [multiplier, Nat.dist_comm]
  ext i j
  have h1 := congrFun (congrFun (geom_multiplier (n := n) hS ρ ν) i) j
  have h2 := congrFun (congrFun (geom_multiplier (n := n) hS ρ ν) j) i
  have h3 := congrFun (congrFun hG i) j
  simp only [hadamard_apply, conjTranspose_apply] at h1 h2 h3
  simp only [poisson, hadamard_apply, Matrix.sub_apply, Matrix.add_apply, conjTranspose_apply]
  rw [h1, h2, star_mul', h3]
  by_cases hij : i = j
  · subst hij
    have : multiplier ℓ ρ i i = 1 := by simp [multiplier]
    rw [this]
    ring
  · rw [one_apply_ne hij]
    ring

theorem geom_level (hS : ∀ i j, S i j ≠ 0 → ℓ j = ℓ i + 1) (hn : ∀ i, ℓ i < n) (μ : ℝ) {i j : ι}
    (h : ℓ i = ℓ j) : geom S n μ i j = (1 : Matrix ι ι ℂ) i j := by
  simp only [geom, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_eq_single 0]
  · simp
  · intro k _ hk
    by_contra h'
    have := pow_graded hS k i j (right_ne_zero_of_mul h')
    omega
  · intro h'
    have := hn i
    simp at h'
    omega

theorem poisson_level (hS : ∀ i j, S i j ≠ 0 → ℓ j = ℓ i + 1) (hn : ∀ i, ℓ i < n) (μ : ℝ)
    {i j : ι} (h : ℓ i = ℓ j) : poisson S n μ i j = (1 : Matrix ι ι ℂ) i j := by
  have h1 := geom_level hS hn μ h
  have h2 := geom_level hS hn μ h.symm
  simp only [poisson, Matrix.sub_apply, Matrix.add_apply, conjTranspose_apply]
  rw [h1, h2]
  by_cases hij : i = j
  · subst hij; simp
  · simp [one_apply_ne hij, one_apply_ne (Ne.symm hij)]

end Graded

/-! ## The multiplier is positive semidefinite -/

/-- Weights with `∑_{k ≤ m} (weight k)² = ρ⁻²ᵐ`. -/
noncomputable def weight (ρ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => √((ρ⁻¹ ^ 2) ^ (k + 1) - (ρ⁻¹ ^ 2) ^ k)

theorem sum_weight {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (m : ℕ) :
    ∑ k ∈ range (m + 1), weight ρ k ^ 2 = (ρ⁻¹ ^ 2) ^ m := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    have h2 : 1 ≤ ρ⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ h0).mpr h1)
    rw [sum_range_succ, ih, weight, Real.sq_sqrt]
    · ring
    · exact sub_nonneg.mpr (pow_le_pow_right₀ h2 (Nat.le_succ m))

theorem posSemidef_multiplier (ℓ : ι → ℕ) {n : ℕ} (hn : ∀ i, ℓ i < n) {ρ : ℝ} (h0 : 0 < ρ)
    (h1 : ρ ≤ 1) : (multiplier ℓ ρ).PosSemidef := by
  let L : Matrix ι (Fin n) ℂ := of fun i k =>
    if (k : ℕ) ≤ ℓ i then ((ρ ^ ℓ i * weight ρ k : ℝ) : ℂ) else 0
  have key : multiplier ℓ ρ = L * Lᴴ := by
    ext i j
    simp only [multiplier, of_apply, mul_apply, conjTranspose_apply, L]
    have hterm : ∀ k : Fin n,
        ((if (k : ℕ) ≤ ℓ i then ((ρ ^ ℓ i * weight ρ k : ℝ) : ℂ) else 0) *
          star (if (k : ℕ) ≤ ℓ j then ((ρ ^ ℓ j * weight ρ k : ℝ) : ℂ) else 0)) =
        (((if (k : ℕ) < min (ℓ i) (ℓ j) + 1 then
          ρ ^ (ℓ i + ℓ j) * weight ρ k ^ 2 else 0 : ℝ)) : ℂ) := by
      intro k
      by_cases a : (k : ℕ) ≤ ℓ i <;> by_cases b : (k : ℕ) ≤ ℓ j
      · rw [if_pos a, if_pos b, if_pos (by omega)]
        simp
        ring
      · have h : ¬(k : ℕ) < min (ℓ i) (ℓ j) + 1 := by omega
        rw [if_neg h, if_neg b]; simp
      · have h : ¬(k : ℕ) < min (ℓ i) (ℓ j) + 1 := by omega
        rw [if_neg h, if_neg a]; simp
      · have h : ¬(k : ℕ) < min (ℓ i) (ℓ j) + 1 := by omega
        rw [if_neg h, if_neg a]; simp
    rw [sum_congr rfl fun k _ => hterm k, ← Complex.ofReal_sum,
      Fin.sum_univ_eq_sum_range (fun k => if k < min (ℓ i) (ℓ j) + 1 then
        ρ ^ (ℓ i + ℓ j) * weight ρ k ^ 2 else 0) n, ← sum_filter]
    have hf : (range n).filter (fun k => k < min (ℓ i) (ℓ j) + 1) =
        range (min (ℓ i) (ℓ j) + 1) := by
      ext k
      have := hn i
      simp only [mem_filter, mem_range]
      omega
    rw [hf, ← mul_sum, sum_weight h0 h1, ← Complex.ofReal_pow]
    congr 1
    rw [← pow_mul, inv_pow]
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ h0.ne'), ← pow_add]
    congr 1
    simp only [Nat.dist]
    omega
  rw [key]
  exact posSemidef_self_mul_conjTranspose L

end BlockJacobi
