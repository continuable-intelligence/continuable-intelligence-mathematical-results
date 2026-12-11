import Mathlib
import RidgeDepthSeparation.Ball

set_option autoImplicit false

/-!
# Differential operators with constant coefficients on polynomials

`dop A` is the operator `A(∂₁, …, ∂_d)` acting on real polynomials in `d` variables.
-/

namespace RidgeDepthSeparation

open MvPolynomial

variable {d : ℕ}

theorem pderiv_pderiv_comm (i j : Fin d) (p : MvPolynomial (Fin d) ℝ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  have h : ⁅(pderiv i : Derivation ℝ (MvPolynomial (Fin d) ℝ) (MvPolynomial (Fin d) ℝ)),
      (pderiv j : Derivation ℝ (MvPolynomial (Fin d) ℝ) (MvPolynomial (Fin d) ℝ))⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun k => ?_
    rw [Derivation.commutator_apply]
    simp only [pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  have h2 := congrArg (fun D : Derivation ℝ (MvPolynomial (Fin d) ℝ) _ => D p) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at h2
  exact sub_eq_zero.1 h2

/-- The partial derivatives, as a set of linear operators. -/
def partials (d : ℕ) : Set (Module.End ℝ (MvPolynomial (Fin d) ℝ)) :=
  Set.range fun i => (pderiv i : Derivation ℝ _ _).toLinearMap

theorem partials_comm : ∀ a ∈ partials d, ∀ b ∈ partials d, a * b = b * a := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact LinearMap.ext fun p => pderiv_pderiv_comm i j p

open scoped IsMulCommutative in
/-- The operator `A(∂₁, …, ∂_d)`. -/
noncomputable def dop : MvPolynomial (Fin d) ℝ →ₐ[ℝ] Module.End ℝ (MvPolynomial (Fin d) ℝ) :=
  haveI := Algebra.isMulCommutative_adjoin ℝ (partials_comm (d := d))
  (Subalgebra.val _).comp (aeval fun i =>
    (⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℝ (partials d)))

@[simp] theorem dop_X (i : Fin d) (q : MvPolynomial (Fin d) ℝ) : dop (X i) q = pderiv i q := by
  simp [dop]

theorem dop_mul (A B q : MvPolynomial (Fin d) ℝ) : dop (A * B) q = dop A (dop B q) := by
  rw [map_mul]; rfl

theorem dop_mul' (A B q : MvPolynomial (Fin d) ℝ) : dop (A * B) q = dop B (dop A q) := by
  rw [mul_comm, dop_mul]

@[simp] theorem dop_C (a : ℝ) (q : MvPolynomial (Fin d) ℝ) : dop (C a) q = a • q := by
  have : (C a : MvPolynomial (Fin d) ℝ) = algebraMap ℝ _ a := rfl
  rw [this, AlgHom.commutes]; rfl

theorem dop_add (A B q : MvPolynomial (Fin d) ℝ) : dop (A + B) q = dop A q + dop B q := by
  rw [map_add]; rfl

theorem dop_smul (c : ℝ) (A q : MvPolynomial (Fin d) ℝ) : dop (c • A) q = c • dop A q := by
  rw [map_smul]; rfl

@[simp] theorem dop_zero (q : MvPolynomial (Fin d) ℝ) : dop 0 q = 0 := by
  rw [map_zero]; rfl

@[simp] theorem dop_one (q : MvPolynomial (Fin d) ℝ) : dop 1 q = q := by
  rw [map_one]; rfl

/-- Induction over homogeneous polynomials of a given degree. -/
theorem homogeneous_induction {P : ℕ → MvPolynomial (Fin d) ℝ → Prop} (h0 : ∀ n, P n 0)
    (hadd : ∀ n A B, P n A → P n B → P n (A + B)) (hsmul : ∀ n (c : ℝ) A, P n A → P n (c • A))
    (h1 : P 0 1) (hX : ∀ n i A, A.IsHomogeneous n → P n A → P (n + 1) (X i * A)) {n : ℕ}
    {A : MvPolynomial (Fin d) ℝ}
    (hA : A.IsHomogeneous n) : P n A := by
  have hmon : ∀ (n : ℕ) (α : Fin d →₀ ℕ), α.degree = n → P n (monomial α (1 : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro α hα
      have : α = 0 := (Finsupp.degree_eq_zero_iff α).1 hα
      subst this; simpa using h1
    | succ n ih =>
      intro α hα
      have hne : α ≠ 0 := by rintro rfl; simp at hα
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hne
      have hle : Finsupp.single i 1 ≤ α := by
        rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
      obtain ⟨β, rfl⟩ := exists_add_of_le hle
      have hβ : β.degree = n := by
        rw [map_add, Finsupp.degree_single] at hα; omega
      have : (monomial (Finsupp.single i 1 + β) (1 : ℝ)) = X i * monomial β 1 := by
        rw [X, monomial_mul, one_mul]
      rw [this]
      exact hX n i _ (isHomogeneous_monomial _ hβ) (ih β hβ)
  rw [A.as_sum]
  refine Finset.sum_induction _ (P n) (hadd n) (h0 n) fun α hα => ?_
  have hd : α.degree = n := by
    have := hA (mem_support_iff.1 hα)
    rwa [Finsupp.degree_eq_weight_one]
  have : monomial α (coeff α A) = coeff α A • monomial α (1 : ℝ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this]
  exact hsmul _ _ _ (hmon n α hd)

/-- An operator of order `a` lowers the degree by `a`, and kills degrees below `a`. -/
theorem dop_homogeneous {a b : ℕ} {A B : MvPolynomial (Fin d) ℝ} (hA : A.IsHomogeneous a)
    (hB : B.IsHomogeneous b) :
    (a ≤ b → (dop A B).IsHomogeneous (b - a)) ∧ (b < a → dop A B = 0) := by
  refine homogeneous_induction (P := fun a A => (a ≤ b → (dop A B).IsHomogeneous (b - a)) ∧
    (b < a → dop A B = 0)) ?_ ?_ ?_ ?_ ?_ hA
  · intro n; simp [isHomogeneous_zero]
  · intro n A A' h h'
    rw [dop_add]
    exact ⟨fun hn => (h.1 hn).add (h'.1 hn), fun hn => by rw [h.2 hn, h'.2 hn, add_zero]⟩
  · intro n c A h
    rw [dop_smul]
    refine ⟨fun hn => ?_, fun hn => by rw [h.2 hn, smul_zero]⟩
    exact (homogeneousSubmodule (Fin d) ℝ _).smul_mem c (h.1 hn)
  · simpa using hB
  · intro n i A _ h
    rw [dop_mul, dop_X]
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · rw [← Nat.sub_sub]
      exact (h.1 (by omega)).pderiv
    · rcases Nat.lt_or_ge b n with hbn | hbn
      · rw [h.2 hbn, map_zero]
      · have h2 := h.1 hbn
        have : b - n = 0 := by omega
        rw [this] at h2
        rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h2
        rw [h2, pderiv_C]

theorem dop_mul_X (A B : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    dop A (X i * B) = X i * dop A B + dop (pderiv i A) B := by
  induction A using MvPolynomial.induction_on generalizing B with
  | C a => simp
  | add p q hp hq => rw [dop_add, hp, hq, dop_add, map_add, dop_add]; ring
  | mul_X p j hp =>
    have h1 : dop (p * X j) (X i * B) =
        X i * dop p (pderiv j B) + dop (pderiv i p) (pderiv j B) +
          (if i = j then 1 else 0 : ℝ) • dop p B := by
      rw [dop_mul, dop_X, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, hp, pderiv_X]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have h2 : dop (pderiv i (p * X j)) B =
        dop (pderiv i p) (pderiv j B) + (if i = j then 1 else 0 : ℝ) • dop p B := by
      rw [Derivation.leibniz, dop_add, smul_eq_mul, smul_eq_mul, dop_mul' (X j), dop_X, pderiv_X,
        add_comm]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [h1, h2, dop_mul, dop_X, add_assoc]

theorem dop_apply_C (A : MvPolynomial (Fin d) ℝ) (b : ℝ) :
    dop A (C b) = C (b * constantCoeff A) := by
  induction A using MvPolynomial.induction_on with
  | C a => simp [smul_eq_C_mul, mul_comm]
  | add p q hp hq => rw [dop_add, hp, hq, map_add, mul_add, C_add]
  | mul_X p j hp => rw [dop_mul]; simp

/-- Symmetry of the Fischer pairing `(A, B) ↦ (A(∂) B)(0)`. -/
theorem constantCoeff_dop_comm (A B : MvPolynomial (Fin d) ℝ) :
    constantCoeff (dop A B) = constantCoeff (dop B A) := by
  induction B using MvPolynomial.induction_on generalizing A with
  | C b => rw [dop_apply_C]; simp [smul_eq_C_mul]
  | add p q hp hq => rw [map_add, map_add, hp, hq, dop_add, map_add]
  | mul_X p i hp =>
    rw [mul_comm p, dop_mul_X, map_add, map_mul, constantCoeff_X, zero_mul, zero_add, hp, dop_mul',
      dop_X]

/-! ### The weight `1 - |x|²` -/

theorem pderiv_rsq (i : Fin d) : pderiv i (rsq d) = 2 * X i := by
  classical
  have h : ∀ j : Fin d, pderiv i (X j ^ 2 : MvPolynomial (Fin d) ℝ) =
      if j = i then 2 * X i else 0 := by
    intro j
    rw [Derivation.leibniz_pow, pderiv_X]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]
  rw [rsq, map_sum, Finset.sum_congr rfl fun j _ => h j]
  simp

theorem rsq_isHomogeneous : (rsq d).IsHomogeneous 2 := by
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (isHomogeneous_X ℝ i).pow 2

theorem rsq_pow_isHomogeneous (n : ℕ) : (rsq d ^ n).IsHomogeneous (2 * n) :=
  rsq_isHomogeneous.pow n

theorem pderiv_weight (i : Fin d) : pderiv i (1 - rsq d) = -(2 * X i) := by
  rw [map_sub, pderiv_rsq, pderiv_one, zero_sub]

/-- `A(∂)(1 - |x|²)ⁿ` is divisible by `(1 - |x|²)^(n - a)` when `A` has order `a ≤ n`. -/
theorem dop_weight_pow {a : ℕ} {A : MvPolynomial (Fin d) ℝ} (hA : A.IsHomogeneous a) (n : ℕ) :
    a ≤ n → (1 - rsq d) ^ (n - a) ∣ dop A ((1 - rsq d) ^ n) := by
  refine homogeneous_induction
    (P := fun a A => a ≤ n → (1 - rsq d) ^ (n - a) ∣ dop A ((1 - rsq d) ^ n)) ?_ ?_ ?_ ?_ ?_ hA
  · intro a _; simp
  · intro a A B hA hB h
    rw [dop_add]; exact dvd_add (hA h) (hB h)
  · intro a c A hA h
    rw [dop_smul, smul_eq_C_mul]; exact (hA h).mul_left _
  · intro _; simp
  · intro a i A _ hA h
    obtain ⟨B, hB⟩ := hA (by omega)
    rw [dop_mul, dop_X, hB, Derivation.leibniz, Derivation.leibniz_pow]
    have : n - a = (n - (a + 1)) + 1 := by omega
    rw [this]
    simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
    refine dvd_add ?_ ?_
    · rw [pow_succ, mul_assoc]; exact dvd_mul_right _ _
    · exact Dvd.intro (B * (((n - (a + 1) + 1 : ℕ) : MvPolynomial (Fin d) ℝ) *
        pderiv i (1 - rsq d))) (by ring)

/-- Repeated integration by parts over the unit ball. -/
theorem ballInt_dop_weight {a : ℕ} {A : MvPolynomial (Fin d) ℝ} (hA : A.IsHomogeneous a) (n : ℕ) :
    a ≤ n → ∀ q, ballInt (dop A ((1 - rsq d) ^ n) * q) =
      (-1) ^ a * ballInt ((1 - rsq d) ^ n * dop A q) := by
  refine homogeneous_induction
    (P := fun a A => a ≤ n → ∀ q, ballInt (dop A ((1 - rsq d) ^ n) * q) =
      (-1) ^ a * ballInt ((1 - rsq d) ^ n * dop A q)) ?_ ?_ ?_ ?_ ?_ hA
  · intro a _ q; simp
  · intro a A B hA hB h q
    rw [dop_add, dop_add, add_mul, mul_add, map_add, map_add, hA h, hB h, mul_add]
  · intro a c A hA h q
    rw [dop_smul, dop_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hA h, smul_eq_mul,
      smul_eq_mul]
    ring
  · intro _ q; simp
  · intro a i A hAh hA h q
    obtain ⟨B, hB⟩ := dop_weight_pow hAh n (by omega)
    have h1 : n - a = (n - (a + 1)) + 1 := by omega
    have h2 := ballInt_pderiv_weight i ((1 - rsq d) ^ (n - (a + 1)) * B * q)
    have h3 : (1 - rsq d) * ((1 - rsq d) ^ (n - (a + 1)) * B * q) =
        dop A ((1 - rsq d) ^ n) * q := by
      rw [hB, h1]; ring
    rw [h3, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, hA (by omega),
      mul_comm q] at h2
    rw [dop_mul, dop_X, dop_mul', dop_X, pow_succ]
    linarith

/-! ### Homogeneous polynomials under `ballInt` -/

theorem rsq_eq_sum : rsq d = ∑ i, X i * X i := by
  simp [rsq, sq]

theorem dop_rsq (q : MvPolynomial (Fin d) ℝ) : dop (rsq d) q = ∑ i, pderiv i (pderiv i q) := by
  have : dop (rsq d) = ∑ i, dop (X i * X i : MvPolynomial (Fin d) ℝ) := by
    rw [rsq_eq_sum, map_sum]
  rw [this, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [dop_mul, dop_X, dop_X]

/-- `∫_B |x|² C = (d + c) / (d + c + 2) ∫_B C` for `C` homogeneous of degree `c`. -/
theorem ballInt_rsq_mul {c : ℕ} {Q : MvPolynomial (Fin d) ℝ} (hQ : Q.IsHomogeneous c) :
    (d + c + 2 : ℝ) * ballInt (rsq d * Q) = (d + c) * ballInt Q := by
  have h1 : ∀ i : Fin d, pderiv i ((1 - rsq d) * (X i * Q)) =
      (1 - rsq d) * Q + (1 - rsq d) * (X i * pderiv i Q) - (2 : ℝ) • (X i * X i * Q) := by
    intro i
    rw [Derivation.leibniz, Derivation.leibniz, pderiv_weight, pderiv_X_self]
    simp only [smul_eq_mul, smul_eq_C_mul, map_ofNat]; ring
  have h2 : ∑ i : Fin d, pderiv i ((1 - rsq d) * (X i * Q)) =
      (d + c : ℝ) • Q - (d + c + 2 : ℝ) • (rsq d * Q) := by
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hQ.sum_X_mul_pderiv, ← Finset.smul_sum,
      ← Finset.sum_mul, ← rsq_eq_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_C_mul,
      map_add, map_natCast, map_ofNat]
    ring
  have h3 := congrArg ballInt h2
  rw [map_sum, Finset.sum_eq_zero fun i _ => ballInt_pderiv_weight i _, map_sub, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul] at h3
  linarith

/-- `∫_B |x|^(2 j) C = (d + c) / (d + c + 2 j) ∫_B C` for `C` homogeneous of degree `c`. -/
theorem ballInt_rsq_pow_mul {c : ℕ} {Q : MvPolynomial (Fin d) ℝ} (hQ : Q.IsHomogeneous c)
    (j : ℕ) :
    (d + c + 2 * j : ℝ) * ballInt (rsq d ^ j * Q) = (d + c) * ballInt Q := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := ballInt_rsq_mul ((rsq_pow_isHomogeneous j).mul hQ)
    rw [← mul_assoc, ← pow_succ'] at h
    push_cast at h ⊢
    rw [← ih]
    linarith

/-- `∫_B Δ A = n (d + n) ∫_B A` for `A` homogeneous of degree `n`. -/
theorem ballInt_dop_rsq {n : ℕ} {A : MvPolynomial (Fin d) ℝ} (hA : A.IsHomogeneous n) :
    ballInt (dop (rsq d) A) = n * (d + n) * ballInt A := by
  have h1 : ∀ i : Fin d, pderiv i ((1 - rsq d) * pderiv i A) =
      (1 - rsq d) * pderiv i (pderiv i A) - (2 : ℝ) • (X i * pderiv i A) := by
    intro i
    rw [Derivation.leibniz, pderiv_weight]
    simp only [smul_eq_mul, smul_eq_C_mul, map_ofNat]; ring
  have h2 : ∑ i : Fin d, pderiv i ((1 - rsq d) * pderiv i A) =
      dop (rsq d) A - rsq d * dop (rsq d) A - (2 * n : ℝ) • A := by
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← dop_rsq,
      ← Finset.smul_sum, hA.sum_X_mul_pderiv]
    simp only [nsmul_eq_mul, smul_eq_C_mul, map_mul, map_natCast, map_ofNat]
    ring
  have h3 := congrArg ballInt h2
  rw [map_sum, Finset.sum_eq_zero fun i _ => ballInt_pderiv_weight i _, map_sub, map_sub, map_smul,
    smul_eq_mul] at h3
  have h4 := dop_homogeneous rsq_isHomogeneous hA
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rw [h4.2 hn] at h3 ⊢
    simp only [mul_zero, map_zero] at h3 ⊢
    linear_combination (-(d + n) / 2 : ℝ) * h3
  · have h5 := ballInt_rsq_mul (h4.1 hn)
    have h6 : ((n - 2 : ℕ) : ℝ) = n - 2 := by push_cast [hn]; ring
    rw [h6] at h5
    linear_combination (-(d + n) / 2 : ℝ) * h3 + (1 / 2 : ℝ) * h5

/-- `A(∂)|x|^(2 n)` is a positive multiple of `∫_B A` for `A` homogeneous of degree `2 n`. -/
theorem exists_dop_rsq_pow (d n : ℕ) : ∃ b : ℝ, 0 < b ∧ ∀ A : MvPolynomial (Fin d) ℝ,
    A.IsHomogeneous (2 * n) → dop A (rsq d ^ n) = C (b * ballInt A) := by
  have key : ∃ b : ℝ, 0 < b ∧ ∀ A : MvPolynomial (Fin d) ℝ, A.IsHomogeneous (2 * n) →
      constantCoeff (dop (rsq d ^ n) A) = b * ballInt A := by
    induction n with
    | zero =>
      refine ⟨(ballInt (1 : MvPolynomial (Fin d) ℝ))⁻¹, inv_pos.2 ballInt_one_pos, fun A hA => ?_⟩
      have hA' := hA
      rw [mul_zero, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hA'
      have h1 : (C (coeff 0 A) : MvPolynomial (Fin d) ℝ) = coeff 0 A • 1 := by
        rw [smul_eq_C_mul, mul_one]
      rw [hA', pow_zero, dop_one, constantCoeff_C, h1, map_smul, smul_eq_mul]
      have := (ballInt_one_pos (d := d)).ne'
      field_simp
    | succ n ih =>
      obtain ⟨b, hb, h⟩ := ih
      refine ⟨b * ((2 * (n + 1) : ℕ) * (d + (2 * (n + 1) : ℕ))), by positivity, fun A hA => ?_⟩
      have h1 := (dop_homogeneous rsq_isHomogeneous hA).1 (by omega)
      have h2 : 2 * (n + 1) - 2 = 2 * n := by omega
      rw [h2] at h1
      rw [pow_succ, dop_mul, h _ h1, ballInt_dop_rsq hA]
      ring
  obtain ⟨b, hb, h⟩ := key
  refine ⟨b, hb, fun A hA => ?_⟩
  have h1 := (dop_homogeneous hA (rsq_pow_isHomogeneous n)).1 le_rfl
  rw [Nat.sub_self, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h1
  rw [h1, ← h A hA, constantCoeff_dop_comm, constantCoeff_eq]

end RidgeDepthSeparation
