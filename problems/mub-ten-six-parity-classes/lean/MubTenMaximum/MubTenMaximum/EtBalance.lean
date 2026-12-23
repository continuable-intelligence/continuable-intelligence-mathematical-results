import MubTenMaximum.EtSplit

set_option autoImplicit false

/-!
# The balance law and the counting law in eigen coordinates

For an integer conference matrix `C` of order `n` (`C C = (n - 1) 1`) and a real
`a` with `a² = n - 1`, `a ≠ 0`, the eigenprojectors are `P = (C + a)/(2a)` onto `ker (C - a)` and
`Q = (a - C)/(2a)` onto `ker (C + a)`: `P + Q = 1`, `P Q = 0`, `Pᴴ = P`, `Qᴴ = Q`, `C P = a P`,
`C Q = -a Q`. For a unitary `H` with columns `h_k = p_k + m_k` (`p_k = P h_k`, `m_k = Q h_k`):

* `balance_law`: `(P H)(Q H)ᴴ = P H Hᴴ Q = P Q = 0`, i.e. `Σ_k p_k m_kᴴ = 0`; entrywise
  `balance_entry`: `Σ_k p_kj conj(m_kj') = 0`.
* `balance_col`: `Σ_j p_kj conj(m_kj) = 0` for every column (eigenvectors of distinct eigenvalues).
  So the real matrix `t(H)` of the split law (`p_kj conj(m_kj) = t_kj (-1 + 3i)` at `d = 10`)
  has zero row sums and zero column sums.
* `count_law`, `count_entry`: `(P H)(P H)ᴴ = P` and `Σ_k |p_kj|² = P_jj = 1/2`.
* `column_split_ten`: at `d = 10` every column of every matrix splits as `p_k + m_k` with
  `C p_k = 3 p_k`, `C m_k = -3 m_k` (the hypotheses of `flatPair_split_iff`).
* `balance_hyps_witness`: the hypotheses hold together at `(paley9, 3, turynTen)` (a check, not
  used in any proof).

Decide sites: none.
-/

namespace MubTenMaximum

open Matrix Complex ComplexConjugate

/-- The eigenprojector onto `ker (C - a)`: `P = (C + a)/(2a)`. -/
noncomputable def eigP {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((2 * a : ℝ) : ℂ)⁻¹ • (confC C + (a : ℂ) • 1)

/-- The eigenprojector onto `ker (C + a)`: `Q = (a - C)/(2a)`. -/
noncomputable def eigQ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((2 * a : ℝ) : ℂ)⁻¹ • ((a : ℂ) • 1 - confC C)

theorem confC_sq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) : confC C * confC C = ((a : ℂ) ^ 2) • 1 := by
  rw [confC, ← Matrix.map_mul, hC.sq]
  have e : ((a : ℂ) ^ 2) = (n : ℂ) - 1 := by
    rw [← ofReal_pow, ha]
    push_cast
    ring
  rw [e]
  ext i j
  rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases h : i = j <;> simp [one_apply, h]

theorem eigP_add_eigQ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) {a : ℝ} (ha0 : a ≠ 0) :
    eigP C a + eigQ C a = 1 := by
  rw [eigP, eigQ, ← smul_add]
  have e : confC C + (a : ℂ) • 1 + ((a : ℂ) • 1 - confC C) = ((2 * a : ℝ) : ℂ) • 1 := by
    push_cast
    rw [two_mul, add_smul]
    abel
  have h2 : ((2 * a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero ha0
  rw [e, smul_smul, inv_mul_cancel₀ h2, one_smul]

theorem eigP_mul_eigQ {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) : eigP C a * eigQ C a = 0 := by
  have e : (confC C + (a : ℂ) • 1) * ((a : ℂ) • 1 - confC C) = 0 := by
    rw [add_mul, mul_sub, mul_sub, confC_sq hC ha]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
    rw [sq]
    abel
  rw [eigP, eigQ, Matrix.smul_mul, Matrix.mul_smul, e, smul_zero, smul_zero]

theorem eigP_conjTranspose {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    (a : ℝ) : (eigP C a)ᴴ = eigP C a := by
  rw [eigP, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    confC_conjTranspose hC]
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]

theorem eigQ_conjTranspose {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    (a : ℝ) : (eigQ C a)ᴴ = eigQ C a := by
  rw [eigQ, conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    confC_conjTranspose hC]
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]

theorem confC_mul_eigP {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) : confC C * eigP C a = (a : ℂ) • eigP C a := by
  rw [eigP, Matrix.mul_smul, smul_comm (a : ℂ)]
  congr 1
  rw [mul_add, confC_sq hC ha, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, sq]
  abel

theorem confC_mul_eigQ {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) :
    confC C * eigQ C a = ((-a : ℝ) : ℂ) • eigQ C a := by
  rw [eigQ, Matrix.mul_smul, smul_comm ((-a : ℝ) : ℂ)]
  congr 1
  rw [mul_sub, confC_sq hC ha, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, sq]
  push_cast
  rw [neg_mul, neg_smul, neg_smul]
  abel

theorem eigP_mulVec {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) (v : Fin n → ℂ) :
    confC C *ᵥ (eigP C a *ᵥ v) = (a : ℂ) • (eigP C a *ᵥ v) := by
  rw [mulVec_mulVec, confC_mul_eigP hC ha, Matrix.smul_mulVec]

theorem eigQ_mulVec {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) (v : Fin n → ℂ) :
    confC C *ᵥ (eigQ C a *ᵥ v) = ((-a : ℝ) : ℂ) • (eigQ C a *ᵥ v) := by
  rw [mulVec_mulVec, confC_mul_eigQ hC ha, Matrix.smul_mulVec]

theorem eig_split {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) {a : ℝ} (ha0 : a ≠ 0)
    (v : Fin n → ℂ) : eigP C a *ᵥ v + eigQ C a *ᵥ v = v := by
  rw [← add_mulVec, eigP_add_eigQ C ha0, one_mulVec]

/-- The columns of `A * H` are `A` applied to the columns of `H`. -/
theorem col_mul {n : ℕ} (A H : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    (fun x => (A * H) x k) = A *ᵥ (fun y => H y k) := by
  funext x
  simp [mul_apply, mulVec, dotProduct]

/-- The balance law: `Σ_k p_k m_kᴴ = P H Hᴴ Q = P Q = 0`. -/
theorem balance_law {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) {H : Matrix (Fin n) (Fin n) ℂ} (hH : H * Hᴴ = 1) :
    (eigP C a * H) * (eigQ C a * H)ᴴ = 0 := by
  rw [conjTranspose_mul, eigQ_conjTranspose hC, Matrix.mul_assoc, ← Matrix.mul_assoc H, hH,
    Matrix.one_mul, eigP_mul_eigQ hC ha]

/-- The balance law entrywise: `Σ_k p_kj conj(m_kj') = 0`. -/
theorem balance_entry {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) {H : Matrix (Fin n) (Fin n) ℂ} (hH : H * Hᴴ = 1)
    (j j' : Fin n) : ∑ k, (eigP C a * H) j k * conj ((eigQ C a * H) j' k) = 0 := by
  have h := congrFun (congrFun (balance_law hC ha hH) j) j'
  rw [Matrix.mul_apply] at h
  simpa only [conjTranspose_apply, Complex.star_def, Matrix.zero_apply] using h

/-- Column sums: `Σ_j p_kj conj(m_kj) = 0` (eigenvectors of distinct eigenvalues). -/
theorem balance_col {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) (ha0 : a ≠ 0) (H : Matrix (Fin n) (Fin n) ℂ)
    (k : Fin n) : ∑ j, (eigP C a * H) j k * conj ((eigQ C a * H) j k) = 0 := by
  have hab : -a ≠ a := fun h => ha0 (by linarith)
  have hp := eigP_mulVec hC ha (fun y => H y k)
  have hm := eigQ_mulVec hC ha (fun y => H y k)
  rw [← col_mul] at hp hm
  have h := eigen_orth hC hab hm hp
  simp only [dotProduct, Pi.star_apply, Complex.star_def] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem eigP_idem {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) (ha0 : a ≠ 0) : eigP C a * eigP C a = eigP C a := by
  calc eigP C a * eigP C a = eigP C a * (eigP C a + eigQ C a) := by
        rw [mul_add, eigP_mul_eigQ hC ha, add_zero]
    _ = eigP C a := by rw [eigP_add_eigQ C ha0, Matrix.mul_one]

theorem eigP_diag {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha0 : a ≠ 0) (j : Fin n) : eigP C a j j = 1 / 2 := by
  have h0 : C j j = 0 := by
    have h := hC.entry j j
    rw [if_pos rfl] at h
    exact mul_self_eq_zero.1 h
  have ha0' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  simp only [eigP, Matrix.smul_apply, Matrix.add_apply, map_apply, h0, map_zero,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, zero_add]
  push_cast
  field_simp

/-- The counting law: `(P H)(P H)ᴴ = P`. -/
theorem count_law {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) (ha0 : a ≠ 0) {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H * Hᴴ = 1) : (eigP C a * H) * (eigP C a * H)ᴴ = eigP C a := by
  rw [conjTranspose_mul, eigP_conjTranspose hC, Matrix.mul_assoc, ← Matrix.mul_assoc H, hH,
    Matrix.one_mul, eigP_idem hC ha ha0]

/-- The counting law entrywise: `Σ_k |p_kj|² = 1/2`. -/
theorem count_entry {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) (ha0 : a ≠ 0) {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H * Hᴴ = 1) (j : Fin n) : ∑ k, ‖(eigP C a * H) j k‖ ^ 2 = 1 / 2 := by
  have h := congrFun (congrFun (count_law hC ha ha0 hH) j) j
  rw [mul_apply, eigP_diag hC ha0 j] at h
  simp only [conjTranspose_apply, Complex.star_def, Complex.mul_conj] at h
  rw [← Complex.ofReal_sum] at h
  have h' : ∑ k, normSq ((eigP C a * H) j k) = 1 / 2 := by
    apply Complex.ofReal_injective
    rw [h]
    norm_num
  simpa only [Complex.sq_norm] using h'

/-- At `d = 10` every column splits into its two eigen parts. -/
theorem column_split_ten (H : Matrix (Fin 10) (Fin 10) ℂ) (k : Fin 10) :
    (fun x => H x k) = (fun x => (eigP paley9 3 * H) x k) + (fun x => (eigQ paley9 3 * H) x k) ∧
      confC paley9 *ᵥ (fun x => (eigP paley9 3 * H) x k) =
        ((3 : ℝ) : ℂ) • (fun x => (eigP paley9 3 * H) x k) ∧
      confC paley9 *ᵥ (fun x => (eigQ paley9 3 * H) x k) =
        ((-3 : ℝ) : ℂ) • (fun x => (eigQ paley9 3 * H) x k) := by
  have ha : (3 : ℝ) ^ 2 = ((2 * 5 : ℕ) : ℝ) - 1 := by norm_num
  rw [col_mul, col_mul]
  exact ⟨(eig_split paley9 (by norm_num) _).symm, eigP_mulVec paley9_isConference ha _,
    eigQ_mulVec paley9_isConference ha _⟩

/-- The balance and counting laws at `d = 10` for a unitary `H`. -/
theorem balance_ten {H : Matrix (Fin 10) (Fin 10) ℂ} (hH : H ∈ unitaryGroup (Fin 10) ℂ)
    (j j' : Fin 10) :
    ∑ k, (eigP paley9 3 * H) j k * conj ((eigQ paley9 3 * H) j' k) = 0 ∧
      ∑ k, ‖(eigP paley9 3 * H) j k‖ ^ 2 = 1 / 2 := by
  have ha : (3 : ℝ) ^ 2 = ((2 * 5 : ℕ) : ℝ) - 1 := by norm_num
  have hH' : H * Hᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact (mem_unitaryGroup_iff).1 hH
  exact ⟨balance_entry paley9_isConference ha hH' j j',
    count_entry paley9_isConference ha (by norm_num) hH' j⟩

/-- A check, not used in any proof: the hypotheses of
`balance_law`, `count_law` and `balance_col` hold together at `paley9`, `a = 3`, `H = turynTen`. -/
theorem balance_hyps_witness : IsConference paley9 ∧ (3 : ℝ) ^ 2 = ((2 * 5 : ℕ) : ℝ) - 1 ∧
    (3 : ℝ) ≠ 0 ∧ turynTen * turynTenᴴ = 1 := by
  refine ⟨paley9_isConference, by norm_num, by norm_num, ?_⟩
  rw [← star_eq_conjTranspose]
  exact (mem_unitaryGroup_iff).1 turynTen_mem_unitaryGroup

end MubTenMaximum
