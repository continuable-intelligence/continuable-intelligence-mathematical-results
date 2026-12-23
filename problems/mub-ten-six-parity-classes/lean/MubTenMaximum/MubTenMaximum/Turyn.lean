import MubTenMaximum.PairBlocks

set_option autoImplicit false

/-!
# The Paley-Turyn pair at `d = 10`

This module proves the law from mathlib and from the `PairBlocks` and `Blocks` modules.

* `IsConference C`: an integer conference matrix of order `n` (symmetric, zero diagonal,
  `±1` off the diagonal, `C C = (n - 1) 1`). `turynG C = C + i 1` over `ℤ[i]` has unit entries and
  `W Wᴴ = n 1` (`turynG_gram`); `turyn C = W / √n` is unitary and unbiased to the standard basis.
* `turyn_not_anticomm` (for every odd `m ≥ 3` and every conference matrix of order `2 m`):
  for every pair of balanced sign vectors `e₀, e₁`, `diag(e₀)` and `W diag(e₁) Wᴴ / n` do not
  anticommute. By `pair_blocks` anticommutation would make the upper-left `m × m` block of `W`
  (read along the two splits) a complex Hadamard matrix with Gaussian-unit entries, which
  `no_odd_gaussian_hadamard` excludes. The law covers every balance at once; no sign vector or
  split is examined.
* `paley9`: the Paley conference matrix of order 10 over `GF(9)` (fixed certificate);
  `turynTen = turyn paley9` and `turynTen_not_anticomm`: the MU pair `(1, turynTen)` of `ℂ^10` on
  which relation (a) fails for every balance of signs.
* `anticomm_of_order_two`, `turyn_two_anticomm_witness`: at `d = 2` (`m = 1`) anticommutation holds
  for every unbiased pair and every balance, in particular on `(1, turyn paley1)` (the refuted
  relation is satisfiable at another instance); `balancedSigns_ten_witness`: balanced sign vectors
  of length 10 exist. Checks, not used in any proof.

Decide sites (each on one fixed certificate): `paley9_isConference` (three facts of the fixed
`10 × 10` integer matrix `paley9`), `paley1_isConference` (the fixed `2 × 2` matrix), and
`gaussI_mul_neg` (one product in `ℤ[i]`), and `star_gaussI` (one conjugate in `ℤ[i]`).
-/

namespace MubTenMaximum

open Matrix

/-- An integer conference matrix of order `n`: symmetric, zero diagonal, `±1` off the diagonal,
`C C = (n - 1) 1`. -/
structure IsConference {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : Prop where
  symm : Cᵀ = C
  entries : C ⊙ C = Matrix.of fun a b => if a = b then (0 : ℤ) else 1
  sq : C * C = ((n : ℤ) - 1) • (1 : Matrix (Fin n) (Fin n) ℤ)

theorem IsConference.entry {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    (a b : Fin n) : C a b * C a b = if a = b then 0 else 1 := by
  have := congrFun (congrFun hC.entries a) b
  rwa [hadamard_apply, of_apply] at this

/-- The Gaussian unit `i`. -/
def gaussI : GaussianInt := ⟨0, 1⟩

/-- Decide site: one product in `ℤ[i]`. -/
theorem gaussI_mul_neg : gaussI * -gaussI = 1 := by decide

theorem gaussI_mul_self : gaussI * gaussI = -1 := by
  rw [← neg_neg (gaussI * gaussI), ← mul_neg, gaussI_mul_neg]

theorem star_gaussI : star gaussI = -gaussI := by decide

/-- The Turyn matrix `W = C + i 1` over `ℤ[i]`. -/
def turynG {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) GaussianInt :=
  C.map (Int.castRingHom GaussianInt) + gaussI • 1

theorem turynG_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n) :
    turynG C a b = (C a b : GaussianInt) + if a = b then gaussI else 0 := by
  by_cases h : a = b <;> simp [turynG, one_apply, h]

theorem isUnit_turynG {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C) (a b : Fin n) :
    IsUnit (turynG C a b) := by
  rw [turynG_apply]
  by_cases h : a = b
  · subst h
    have h0 := hC.entry a a
    rw [if_pos rfl, mul_self_eq_zero] at h0
    rw [h0, if_pos rfl, Int.cast_zero, zero_add]
    exact ⟨⟨gaussI, -gaussI, gaussI_mul_neg, by rw [mul_comm, gaussI_mul_neg]⟩, rfl⟩
  · rw [if_neg h, add_zero]
    have h1 := hC.entry a b
    rw [if_neg h, mul_self_eq_one_iff] at h1
    rcases h1 with h1 | h1 <;> rw [h1] <;> simp

theorem turynG_conjTranspose {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C) :
    (turynG C)ᴴ = C.map (Int.castRingHom GaussianInt) - gaussI • 1 := by
  refine Matrix.ext fun a b => ?_
  have hs : C b a = C a b := by
    have := congrFun (congrFun hC.symm a) b
    rwa [transpose_apply] at this
  rw [conjTranspose_apply, turynG_apply, star_add, hs]
  by_cases h : a = b
  · subst h; simp [star_gaussI, sub_eq_add_neg]
  · simp [h, Ne.symm h]

theorem turynG_gram {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C) :
    turynG C * (turynG C)ᴴ = (n : GaussianInt) • 1 := by
  rw [turynG_conjTranspose hC, turynG]
  set X := C.map (Int.castRingHom GaussianInt)
  have hX : X * X = ((n : GaussianInt) - 1) • 1 := by
    rw [← Matrix.map_mul, hC.sq]
    refine Matrix.ext fun a b => ?_
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
    by_cases h : a = b <;> simp [one_apply, h]
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hX, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, gaussI_mul_self,
    sub_add_sub_cancel, ← sub_smul, sub_neg_eq_add, sub_add_cancel]

/-- The normalised Turyn basis `W / √n` in `ℂ`. -/
noncomputable def turyn {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  ((Real.sqrt ((n : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ • (turynG C).map GaussianInt.toComplex

theorem invSqrt_mul_star (n : ℕ) :
    ((Real.sqrt ((n : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ * star ((Real.sqrt ((n : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ =
      ((n : ℕ) : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

theorem turynC_gram {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C) :
    (turynG C).map GaussianInt.toComplex * ((turynG C).map GaussianInt.toComplex)ᴴ =
      (n : ℂ) • 1 := by
  rw [← conjTranspose_map _ (fun z => GaussianInt.toComplex_star z), ← Matrix.map_mul,
    turynG_gram hC]
  refine Matrix.ext fun a b => ?_
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
  by_cases h : a = b <;> simp [one_apply, h]

theorem turyn_mem_unitaryGroup {n : ℕ} (hn : 0 < n) {C : Matrix (Fin n) (Fin n) ℤ}
    (hC : IsConference C) : turyn C ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, turyn, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, turynC_gram hC, smul_smul, mul_comm, invSqrt_mul_star,
    mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]

theorem norm_toComplex_of_isUnit {u : GaussianInt} (hu : IsUnit u) : ‖(u : ℂ)‖ = 1 := by
  have hn : u.norm = 1 := by
    rcases Int.isUnit_iff.mp (Zsqrtd.isUnit_iff_norm_isUnit u |>.mp hu) with h | h
    · exact h
    · have := GaussianInt.norm_nonneg u
      omega
  have h2 : ‖(u : ℂ)‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm, hn, Int.cast_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

theorem unbiased_one_turyn {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C) :
    Unbiased 1 (turyn C) := by
  intro i j
  rw [conjTranspose_one, one_mul, turyn, Matrix.smul_apply, smul_eq_mul, norm_mul, map_apply,
    norm_toComplex_of_isUnit (isUnit_turynG hC i j), mul_one, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- For `d = 2 m`, `m` odd, `m ≥ 3`, and every
conference matrix `C` of order `d`, the MU pair `(1, turyn C)` carries no balanced signs `e₀, e₁`
with `signInv 1 e₀` and `signInv (turyn C) e₁` anticommuting. -/
theorem turyn_not_anticomm {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m)
    {C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ} (hC : IsConference C) (e₀ e₁ : Fin (2 * m) → ℂ)
    (h₀ : BalancedSigns e₀) (h₁ : BalancedSigns e₁) :
    ¬ (signInv 1 e₀ * signInv (turyn C) e₁ = -(signInv (turyn C) e₁ * signInv 1 e₀)) := by
  classical
  intro h
  obtain ⟨σ₀, σ₁, -, -, hiff⟩ := pair_blocks (turyn C)
    (turyn_mem_unitaryGroup (by omega) hC) (unbiased_one_turyn hC) e₀ e₁ h₀ h₁
  have h' : diagonal e₀ * (turyn C * diagonal e₁ * (turyn C)ᴴ) =
      -(turyn C * diagonal e₁ * (turyn C)ᴴ * diagonal e₀) := by
    simpa [signInv] using h
  obtain ⟨hK, -⟩ := hiff.1 h'
  have hs : ((Real.sqrt ((2 * m : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast (by omega : 0 < 2 * m)
  have hpair : pairK σ₀ σ₁ (turyn C) =
      reindex σ₀ σ₁ ((turynG C).map GaussianInt.toComplex) := by
    refine Matrix.ext fun x y => ?_
    rw [pairK, Matrix.smul_apply, reindex_apply, reindex_apply, submatrix_apply, submatrix_apply,
      turyn, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  set Q : Matrix (Fin m) (Fin m) GaussianInt := (reindex σ₀ σ₁ (turynG C)).toBlocks₁₁ with hQdef
  have hQ : (pairK σ₀ σ₁ (turyn C)).toBlocks₁₁ = Q.map GaussianInt.toComplex := by
    rw [hpair]; rfl
  rw [hQ] at hK
  refine no_odd_gaussian_hadamard hm h3 Q (fun a b => isUnit_turynG hC _ _) ?_
  apply Matrix.map_injective GaussianInt.toComplex_injective
  dsimp only
  rw [Matrix.map_mul, conjTranspose_map _ (fun z => GaussianInt.toComplex_star z), hK.2]
  refine Matrix.ext fun a b => ?_
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
  by_cases h : a = b <;> simp [one_apply, h]

/-- The Paley conference matrix of order 10 over `GF(9) = F₃[t]/(t² + 1)` (fixed certificate;
row and column 0 the point at infinity). -/
def paley9 : Matrix (Fin (2 * 5)) (Fin (2 * 5)) ℤ :=
  !![0, 1, 1, 1, 1, 1, 1, 1, 1, 1;
  1, 0, 1, 1, 1, -1, -1, 1, -1, -1;
  1, 1, 0, 1, -1, 1, -1, -1, 1, -1;
  1, 1, 1, 0, -1, -1, 1, -1, -1, 1;
  1, 1, -1, -1, 0, 1, 1, 1, -1, -1;
  1, -1, 1, -1, 1, 0, 1, -1, 1, -1;
  1, -1, -1, 1, 1, 1, 0, -1, -1, 1;
  1, 1, -1, -1, 1, -1, -1, 0, 1, 1;
  1, -1, 1, -1, -1, 1, -1, 1, 0, 1;
  1, -1, -1, 1, -1, -1, 1, 1, 1, 0]

/-- Decide sites: three facts of the one fixed certificate `paley9`. -/
theorem paley9_isConference : IsConference paley9 :=
  ⟨by decide, by decide, by decide⟩

/-- The Paley-Turyn basis of `ℂ^10`: `(C₉ + i 1)/√10`. -/
noncomputable def turynTen : Matrix (Fin 10) (Fin 10) ℂ := turyn paley9

theorem turynTen_mem_unitaryGroup : turynTen ∈ unitaryGroup (Fin 10) ℂ :=
  turyn_mem_unitaryGroup (by norm_num) paley9_isConference

theorem unbiased_one_turynTen : Unbiased 1 turynTen :=
  unbiased_one_turyn paley9_isConference

/-- At `d = 10`: on the MU pair `(1, turynTen)` relation (a) fails for every
balance of signs. -/
theorem turynTen_not_anticomm (e₀ e₁ : Fin 10 → ℂ) (h₀ : BalancedSigns e₀)
    (h₁ : BalancedSigns e₁) :
    ¬ (signInv 1 e₀ * signInv turynTen e₁ = -(signInv turynTen e₁ * signInv 1 e₀)) :=
  turyn_not_anticomm (m := 5) ⟨2, rfl⟩ (by norm_num) paley9_isConference e₀ e₁ h₀ h₁

/-- A check, not used in any proof: balanced sign vectors of length 10
exist, so `turynTen_not_anticomm` is not vacuous. -/
theorem balancedSigns_ten_witness : ∃ e : Fin 10 → ℂ, BalancedSigns e :=
  ⟨![1, 1, 1, 1, 1, -1, -1, -1, -1, -1], fun a => by fin_cases a <;> simp,
    by simp [Fin.sum_univ_succ]⟩

/-- A `1 × 1` matrix with a unimodular entry is complex Hadamard. -/
theorem isComplexHadamard_one {K : Matrix (Fin 1) (Fin 1) ℂ} (h : ‖K 0 0‖ = 1) :
    IsComplexHadamard K := by
  refine ⟨fun a b => by rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; exact h, ?_⟩
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, mul_apply, Fin.sum_univ_one,
    conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  simp

theorem norm_pairK {m : ℕ} (hm : 0 < m) {H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hu : Unbiased 1 H) (σ₀ σ₁ : Fin (2 * m) ≃ Fin m ⊕ Fin m) (x y : Fin m ⊕ Fin m) :
    ‖pairK σ₀ σ₁ H x y‖ = 1 := by
  have h := hu (σ₀.symm x) (σ₁.symm y)
  rw [conjTranspose_one, one_mul] at h
  have h2 : ‖pairK σ₀ σ₁ H x y‖ ^ 2 = 1 := by
    rw [pairK, Matrix.smul_apply, reindex_apply, submatrix_apply, smul_eq_mul, norm_mul, mul_pow, h,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact mul_inv_cancel₀ (by exact_mod_cast (by omega : 2 * m ≠ 0))
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- Check case `d = 2` (`m = 1`) of `turyn_not_anticomm`: for every unbiased pair and every balance, the
involutions anticommute (the four blocks are `1 × 1`). -/
theorem anticomm_of_order_two {H : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ}
    (hH : H ∈ unitaryGroup (Fin (2 * 1)) ℂ) (hu : Unbiased 1 H) (e₀ e₁ : Fin (2 * 1) → ℂ)
    (h₀ : BalancedSigns e₀) (h₁ : BalancedSigns e₁) :
    signInv 1 e₀ * signInv H e₁ = -(signInv H e₁ * signInv 1 e₀) := by
  obtain ⟨σ₀, σ₁, -, -, hiff⟩ := pair_blocks H hH hu e₀ e₁ h₀ h₁
  have hb := fun x y => norm_pairK one_pos hu σ₀ σ₁ x y
  have key := hiff.2 ⟨isComplexHadamard_one (hb _ _), isComplexHadamard_one (hb _ _),
    isComplexHadamard_one (hb _ _), isComplexHadamard_one (hb _ _)⟩
  simpa [signInv] using key

/-- The conference matrix of order 2. -/
def paley1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℤ := !![0, 1; 1, 0]

/-- Decide sites: three facts of the one fixed certificate `paley1`. -/
theorem paley1_isConference : IsConference paley1 :=
  ⟨by decide, by decide, by decide⟩

/-- A check, not used in any proof: at `d = 2` the relation refuted by
`turyn_not_anticomm` holds on the Turyn pair `(1, turyn paley1)` for a balanced sign vector. -/
theorem turyn_two_anticomm_witness : ∃ e : Fin (2 * 1) → ℂ, BalancedSigns e ∧
    signInv 1 e * signInv (turyn paley1) e = -(signInv (turyn paley1) e * signInv 1 e) := by
  obtain ⟨e, he, hs⟩ := balanced_sign_order_two
  exact ⟨e, ⟨he, hs⟩, anticomm_of_order_two (turyn_mem_unitaryGroup (by norm_num)
    paley1_isConference) (unbiased_one_turyn paley1_isConference) e e ⟨he, hs⟩ ⟨he, hs⟩⟩

end MubTenMaximum
