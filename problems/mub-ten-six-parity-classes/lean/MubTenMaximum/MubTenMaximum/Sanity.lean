import MubTenMaximum.Statement

set_option autoImplicit false

/-!
# Checks of the definitions

* `statement_iff`: `Statement` is `IsGreatest (mubSizes 10) 3`, with `mubSizes d` the set
  of sizes of families of pairwise mutually unbiased bases of `ℂ^d`.
* Degenerate sizes: `zero_mem` (the empty family), `one_mem` (one basis, the identity; the
  condition on pairs is empty). `two_mem`: the standard basis and the Fourier basis `F_10` are
  mutually unbiased (`unbiased_one_fourier`), so `2 ∈ mubSizes 10`.
* `not_unbiased_self`: a basis is not unbiased to itself (`d ≥ 2`), so `Unbiased` is not
  automatic and a family cannot repeat a basis.
* `unbiased_symm`: `Unbiased` is symmetric.
* `four_mem_four`: the predicate "four pairwise mutually unbiased bases", refuted in `ℂ^10` by
  the upper half of `Statement` (`∀ m ∈ mubSizes 10, m ≤ 3`), is satisfiable in `ℂ^4`: `I`,
  `h4`, `b4`, `d4` (entries in `{±1, ±i}/2`). So the negation is not vacuous.

Every check on `h4`, `b4`, `d4` is a fixed exact computation with Gaussian rationals. No statement
here is used for `Statement` or its negation.
-/

namespace MubTenMaximum

open Matrix Complex

/-- The sizes of families of pairwise mutually unbiased bases of `ℂ^d`. -/
def mubSizes (d : ℕ) : Set ℕ :=
  {m : ℕ | ∃ B : Fin m → Matrix (Fin d) (Fin d) ℂ,
    (∀ i, B i ∈ unitaryGroup (Fin d) ℂ) ∧ ∀ i j, i ≠ j → Unbiased (B i) (B j)}

theorem statement_iff : Statement ↔ IsGreatest (mubSizes 10) 3 := Iff.rfl

theorem zero_mem (d : ℕ) : 0 ∈ mubSizes d :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem one_mem (d : ℕ) : 1 ∈ mubSizes d :=
  ⟨fun _ => 1, fun _ => Submonoid.one_mem _, fun i j h => absurd (Subsingleton.elim i j) h⟩

theorem unbiased_symm {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℂ} (h : Unbiased U V) :
    Unbiased V U := by
  intro i j
  have e : (V.conjTranspose * U) i j = star ((U.conjTranspose * V) j i) := by
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [e, norm_star]
  exact h j i

/-- A basis is not unbiased to itself in dimension `d ≥ 2`: the diagonal of `Uᴴ U = 1` has squared
modulus `1 ≠ 1/d`. -/
theorem not_unbiased_self {d : ℕ} (hd : 2 ≤ d) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) : ¬ Unbiased U U := by
  intro h
  have e := h ⟨0, by omega⟩ ⟨0, by omega⟩
  rw [← star_eq_conjTranspose, (mem_unitaryGroup_iff').1 hU, one_apply_eq, norm_one, one_pow]
    at e
  have : (1 : ℝ) < d := by exact_mod_cast hd
  have := inv_lt_one_of_one_lt₀ this
  linarith

/-- The Fourier basis of `ℂ^d`: `(F_d)_{jk} = e^{2πi jk/d} / √d`. -/
noncomputable def fourier (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun j k => Complex.exp (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ)) /
    (Real.sqrt d : ℂ)

/-- The primitive root `ζ_d = e^{2πi/d}`. -/
noncomputable def zeta (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

theorem zeta_prim {d : ℕ} (hd : d ≠ 0) : IsPrimitiveRoot (zeta d) d :=
  Complex.isPrimitiveRoot_exp d hd

theorem fourier_eq {d : ℕ} (j k : Fin d) :
    fourier d j k = zeta d ^ (j.val * k.val) / (Real.sqrt d : ℂ) := by
  unfold fourier zeta
  rw [← Complex.exp_nat_mul]
  congr 2
  ring

theorem norm_zeta (d : ℕ) : ‖zeta d‖ = 1 := by
  unfold zeta
  rw [Complex.norm_exp]
  simp [Complex.div_re, Complex.mul_re, Complex.mul_im]

theorem star_zeta {d : ℕ} (hd : d ≠ 0) : star (zeta d) = zeta d ^ (d - 1) := by
  have h1 : zeta d ^ d = 1 := (zeta_prim hd).pow_eq_one
  have hn : zeta d ≠ 0 := by
    intro h; have := norm_zeta d; rw [h, norm_zero] at this; exact zero_ne_one this
  have hstar : star (zeta d) * zeta d = 1 := by
    rw [Complex.star_def, Complex.conj_mul', norm_zeta]
    simp
  have hpow : zeta d ^ (d - 1) * zeta d = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd), h1]
  exact mul_right_cancel₀ hn (hstar.trans hpow.symm)

/-- `∑_{k < d} ζ^{(j + (d-1) l) k}` is `d` when `j = l` and `0` otherwise. -/
theorem geom_fourier {d : ℕ} (hd : d ≠ 0) (j l : Fin d) :
    ∑ k : Fin d, (zeta d ^ (j.val + (d - 1) * l.val)) ^ k.val = if j = l then (d : ℂ) else 0 := by
  have hz := zeta_prim hd
  rw [Fin.sum_univ_eq_sum_range (fun k => (zeta d ^ (j.val + (d - 1) * l.val)) ^ k)]
  have key : zeta d ^ (j.val + (d - 1) * l.val) = 1 ↔ j = l := by
    rw [hz.pow_eq_one_iff_dvd]
    constructor
    · rintro ⟨c, hc⟩
      apply Fin.ext
      have e : j.val + (d - 1) * l.val + l.val = j.val + d * l.val := by
        rcases Nat.exists_eq_succ_of_ne_zero hd with ⟨e, rfl⟩
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
      have e2 : j.val + d * l.val = l.val + d * c := by
        rw [← e, hc, add_comm]
      have h3 := congrArg (· % d) e2
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt,
        Nat.mod_eq_of_lt l.isLt] at h3
      exact h3
    · intro h
      subst h
      refine ⟨j.val, ?_⟩
      rcases Nat.exists_eq_succ_of_ne_zero hd with ⟨e, rfl⟩
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
  split_ifs with h
  · rw [key.mpr h]; simp
  · have hne : zeta d ^ (j.val + (d - 1) * l.val) ≠ 1 := fun h' => h (key.mp h')
    rw [geom_sum_eq hne]
    have : (zeta d ^ (j.val + (d - 1) * l.val)) ^ d = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    rw [this, sub_self, zero_div]

theorem fourier_mem_unitaryGroup {d : ℕ} (hd : d ≠ 0) : fourier d ∈ unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext j l
  have hs : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d)]; simp
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  simp only [Matrix.mul_apply, Matrix.star_apply, fourier_eq, star_div₀, star_pow, star_zeta hd,
    Complex.star_def, Complex.conj_ofReal]
  have term : ∀ k : Fin d, zeta d ^ (j.val * k.val) / ((Real.sqrt d : ℝ) : ℂ) *
      ((zeta d ^ (d - 1)) ^ (l.val * k.val) / ((Real.sqrt d : ℝ) : ℂ)) =
      (zeta d ^ (j.val + (d - 1) * l.val)) ^ k.val / (d : ℂ) := by
    intro k
    rw [← hs]
    field_simp
    ring
  simp only [term, ← Finset.sum_div, geom_fourier hd, Matrix.one_apply]
  split_ifs <;> simp [hd']

theorem unbiased_one_fourier (d : ℕ) :
    Unbiased (1 : Matrix (Fin d) (Fin d) ℂ) (fourier d) := by
  intro i j
  rw [Matrix.conjTranspose_one, Matrix.one_mul, fourier_eq, norm_div, norm_pow, norm_zeta,
    one_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt (Nat.cast_nonneg d)]
  simp

theorem two_mem : 2 ∈ mubSizes 10 := by
  refine ⟨![1, fourier 10], fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact Submonoid.one_mem _
    · exact fourier_mem_unitaryGroup (by norm_num)
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact unbiased_one_fourier 10
    · exact unbiased_symm (unbiased_one_fourier 10)
    · exact absurd rfl hij

/-! ## Dimension four: four pairwise mutually unbiased bases -/

/-- The real Hadamard matrix of order four, normalised. -/
noncomputable def h4 : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

/-- The common eigenbasis of `XZ` and `ZY`. -/
noncomputable def b4 : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • !![1, 1, 1, 1; I, -I, I, -I; I, I, -I, -I; -1, 1, 1, -1]

/-- A third basis unbiased to `I`, `h4` and `b4`. -/
noncomputable def d4 : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • !![1, 1, 1, 1; I, -I, I, -I; 1, 1, -1, -1; -I, I, I, -I]

theorem sq_norm_quarter (z : ℂ) (h : z.re ^ 2 + z.im ^ 2 = 1 / 4) : ‖z‖ ^ 2 = (4 : ℝ)⁻¹ := by
  rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [h]

set_option maxHeartbeats 4000000 in
-- 16 entries, each a sum of four Gaussian-rational products normalised by `simp` and `norm_num`
theorem h4_mem : h4 ∈ unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_apply, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 4000000 in
-- 16 entries, each a sum of four Gaussian-rational products normalised by `simp` and `norm_num`
theorem b4_mem : b4 ∈ unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [b4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_apply, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 4000000 in
-- 16 entries, each a sum of four Gaussian-rational products normalised by `simp` and `norm_num`
theorem d4_mem : d4 ∈ unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_apply, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 4000000 in
-- 16 entries, each a sum of four Gaussian-rational products normalised by `simp` and `norm_num`
theorem unbiased_one (U : Matrix (Fin 4) (Fin 4) ℂ) (hU : U = h4 ∨ U = b4 ∨ U = d4) :
    Unbiased (1 : Matrix (Fin 4) (Fin 4) ℂ) U := by
  intro i j
  rw [Matrix.conjTranspose_one, Matrix.one_mul]
  apply sq_norm_quarter
  rcases hU with rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp [h4, b4, d4] <;> norm_num

set_option maxHeartbeats 4000000 in
-- 16 entries, each a sum of four Gaussian-rational products normalised by `simp` and `norm_num`
theorem unbiased_h4_b4 : Unbiased h4 b4 := by
  intro i j
  apply sq_norm_quarter
  fin_cases i <;> fin_cases j <;>
    simp [h4, b4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply] <;> norm_num

set_option maxHeartbeats 4000000 in
-- 16 entries, each a sum of four Gaussian-rational products normalised by `simp` and `norm_num`
theorem unbiased_h4_d4 : Unbiased h4 d4 := by
  intro i j
  apply sq_norm_quarter
  fin_cases i <;> fin_cases j <;>
    simp [h4, d4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply] <;> norm_num

set_option maxHeartbeats 4000000 in
-- 16 entries, each a sum of four Gaussian-rational products normalised by `simp` and `norm_num`
theorem unbiased_b4_d4 : Unbiased b4 d4 := by
  intro i j
  apply sq_norm_quarter
  fin_cases i <;> fin_cases j <;>
    simp [b4, d4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply] <;> norm_num

theorem four_mem_four : 4 ∈ mubSizes 4 := by
  refine ⟨![1, h4, b4, d4], fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact Submonoid.one_mem _
    · exact h4_mem
    · exact b4_mem
    · exact d4_mem
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact unbiased_one h4 (Or.inl rfl)
    · exact unbiased_one b4 (Or.inr (Or.inl rfl))
    · exact unbiased_one d4 (Or.inr (Or.inr rfl))
    · exact unbiased_symm (unbiased_one h4 (Or.inl rfl))
    · exact absurd rfl hij
    · exact unbiased_h4_b4
    · exact unbiased_h4_d4
    · exact unbiased_symm (unbiased_one b4 (Or.inr (Or.inl rfl)))
    · exact unbiased_symm unbiased_h4_b4
    · exact absurd rfl hij
    · exact unbiased_b4_d4
    · exact unbiased_symm (unbiased_one d4 (Or.inr (Or.inr rfl)))
    · exact unbiased_symm unbiased_h4_d4
    · exact unbiased_symm unbiased_b4_d4
    · exact absurd rfl hij

end MubTenMaximum
