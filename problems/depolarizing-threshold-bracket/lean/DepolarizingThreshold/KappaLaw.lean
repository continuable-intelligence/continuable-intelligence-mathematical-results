import DepolarizingThreshold.DualBlochLawMono

/-! The dual Bloch law without the code quantifier: the kappa law.

For a trace-preserving encoder `E`, positivity of `(id ⊗ E)†` and the Bell expectation
`⟨Ω|(Qᵀ ⊗ M)|Ω⟩ = tr(Q M)/2` (`bell_kronecker_transpose`) turn one operator inequality on
`ℂ² ⊗ (ℂ²)^{⊗m}`, `1 - (c σ_aᵀ ⊗ D_p^{⊗m}†(M_a) + s σ_bᵀ ⊗ D_p^{⊗m}†(M_b)) ⪰ 0` for all
`c² + s² ≤ 1`,
into the pair-disk inequality of every code at once (`dualBlochLaw_of_kappaLaw`). So `KappaLaw p₀`
at one `p₀ ∈ [0, 1/4)` refutes `Statement` (`not_statement_of_kappaLaw`; the hypothesis is the
subject of the implication, not a premise). `KappaLaw` is an up-set on `[0, 3/4]`
(`kappaLaw_mono`). Satisfiability witness: `kappaLaw_threeQuarter` (`D_{3/4}` is completely
depolarizing, and `1 - (x σ_aᵀ + y σ_bᵀ) ⪰ 0` for `x² + y² ≤ 1`, `posSemidef_one_sub_pair`).

Decide sites: none. `fin_cases` sites: none (the anticommutation of the transposed pair comes
from `pauli_anticomm` of ConeLaw). `omega` sites: none. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-- `⟨Ω|(Qᵀ ⊗ M)|Ω⟩ = tr(Q M)/2` for the Bell vector `Ω`. -/
theorem bell_kronecker_transpose (Q M : Matrix (Fin 2) (Fin 2) ℂ) :
    star bell ⬝ᵥ ((Qᵀ ⊗ₖ M) *ᵥ bell) = (Q * M).trace / 2 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply,
    bell, transpose_apply, Pi.star_apply, trace, diag, mul_apply, Fin.isValue]
  simp
  linear_combination (Q 0 0 * M 0 0 + Q 0 1 * M 1 0 + Q 1 0 * M 0 1 + Q 1 1 * M 1 1) * h2

/-- `(id ⊗ E)†(Q ⊗ A) = Q ⊗ E†(A)`. -/
theorem adjointMap_tensor_id_kronecker {κ α β : Type*} [Fintype κ] [Fintype β]
    (E : κ → Matrix β α ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix β β ℂ) :
    adjointMap (tensor (idKraus (ξ := Fin 2)) E) (Q ⊗ₖ A) = Q ⊗ₖ adjointMap E A := by
  have hk : ∀ k, ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ E k)ᴴ * (Q ⊗ₖ A) * (1 ⊗ₖ E k) =
      Q ⊗ₖ ((E k)ᴴ * A * E k) := by
    intro k
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    rw [show Q ⊗ₖ ((E k)ᴴ * A * E k) = (Q * 1) ⊗ₖ ((E k)ᴴ * A * E k) by rw [Matrix.mul_one]]
    exact (mul_kronecker_mul Q 1 ((E k)ᴴ * A) (E k)).symm
  unfold adjointMap tensor idKraus
  rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  refine (Finset.sum_congr rfl fun k _ => hk k).trans ?_
  ext i j
  simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]

/-- The code-free form of the dual Bloch law: for every `m`, every pair of Hermitian contractions
and every `c² + s² ≤ 1`, the operator `c σ_aᵀ ⊗ D_p^{⊗m}†(M_a) + s σ_bᵀ ⊗ D_p^{⊗m}†(M_b)` lies below
`1`. -/
def KappaLaw (p : ℝ) : Prop :=
  ∀ (m : ℕ) (Ma Mb : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ),
    (1 - Ma).PosSemidef → (1 + Ma).PosSemidef → (1 - Mb).PosSemidef → (1 + Mb).PosSemidef →
    ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → a ≠ b → ∀ c s : ℝ, c ^ 2 + s ^ 2 ≤ 1 →
      (1 - ((c : ℂ) • ((pauli a)ᵀ ⊗ₖ adjointMap (krausPow (depolarizing p) m) Ma) +
        (s : ℂ) • ((pauli b)ᵀ ⊗ₖ adjointMap (krausPow (depolarizing p) m) Mb))).PosSemidef

/-- A point with `c x + s y ≤ 1` for every `c² + s² ≤ 1` lies in the unit disk. -/
theorem sq_add_sq_le_one_of_dual {x y : ℝ} (h : ∀ c s : ℝ, c ^ 2 + s ^ 2 ≤ 1 → c * x + s * y ≤ 1) :
    x ^ 2 + y ^ 2 ≤ 1 := by
  by_contra hle
  have hlt := not_le.mp hle
  set t := Real.sqrt (x ^ 2 + y ^ 2) with htdef
  have ht : t ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htpos : 0 < t := by nlinarith
  have hcs : (x / t) ^ 2 + (y / t) ^ 2 ≤ 1 := by
    rw [div_pow, div_pow, ← add_div, ← ht, div_self (by positivity)]
  have e : x / t * x + y / t * y = t := by
    field_simp
    nlinarith [ht]
  have := h (x / t) (y / t) hcs
  nlinarith

/-- The kappa law gives the dual Bloch law: every code satisfies the pair-disk inequality. -/
theorem dualBlochLaw_of_kappaLaw {p : ℝ} (h : KappaLaw p) : DualBlochLaw p := by
  intro m r E hE Ma Mb ha1 ha2 hb1 hb2 a b ha hb hab
  rw [adjointMap_comp, adjointMap_comp]
  set A := adjointMap (krausPow (depolarizing p) m) Ma
  set B := adjointMap (krausPow (depolarizing p) m) Mb
  apply sq_add_sq_le_one_of_dual
  intro c s hcs
  have hP := posSemidef_adjointMap (tensor (idKraus (ξ := Fin 2)) E)
    (h m Ma Mb ha1 ha2 hb1 hb2 a b ha hb hab c s hcs)
  have hv := hP.dotProduct_mulVec_nonneg bell
  rw [← one_kronecker_one, adjointMap_sub, adjointMap_add, adjointMap_smul, adjointMap_smul,
    adjointMap_tensor_id_kronecker, adjointMap_tensor_id_kronecker,
    adjointMap_tensor_id_kronecker, adjointMap_one hE] at hv
  simp only [sub_mulVec, add_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, bell_kronecker_transpose, bell_dot_kron, smul_eq_mul] at hv
  have h2 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp
  rw [h2] at hv
  have hre := (Complex.nonneg_iff.mp hv).1
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.div_ofNat_re] at hre
  norm_num at hre
  linarith

/-- Consumer: the kappa law at one `p₀ ∈ [0, 1/4)` refutes `Statement`. -/
theorem not_statement_of_kappaLaw {p₀ : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ < 1 / 4) (h : KappaLaw p₀) :
    ¬ Statement :=
  not_statement_of_dualBlochLaw h0 h1 (dualBlochLaw_of_kappaLaw h)

/-- Site facts for transposed Pauli matrices: Hermitian, involutive, and anticommuting for two
distinct non-identity labels. -/
theorem transpose_pauli_facts {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ((pauli a)ᵀ)ᴴ = (pauli a)ᵀ ∧ (pauli a)ᵀ * (pauli a)ᵀ = 1 ∧
      (pauli a)ᵀ * (pauli b)ᵀ + (pauli b)ᵀ * (pauli a)ᵀ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun (pauli_conjTranspose a) j) i
    simpa [conjTranspose_apply] using h
  · rw [← transpose_mul, pauli_mul_self, transpose_one]
  · rw [← transpose_mul, ← transpose_mul, ← transpose_add, add_comm, pauli_anticomm ha hb hab,
      add_neg_cancel, transpose_zero]

/-- `1 - (x P + y Q) ⪰ 0` for Hermitian involutions `P, Q` that anticommute and `x² + y² ≤ 1`:
`1 - u = (1/2)(1 - u)ᴴ(1 - u) + (1/2)(1 - x² - y²)·1`. -/
theorem posSemidef_one_sub_pair {n : Type*} [Fintype n] [DecidableEq n] {P Q : Matrix n n ℂ}
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPP : P * P = 1) (hQQ : Q * Q = 1) (hPQ : P * Q + Q * P = 0)
    {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 1) :
    (1 - ((x : ℂ) • P + (y : ℂ) • Q)).PosSemidef := by
  set u := (x : ℂ) • P + (y : ℂ) • Q with hu
  have huH : uᴴ = u := by
    rw [hu, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hP, hQ]
    simp
  have hu2 : u * u = (((x ^ 2 + y ^ 2 : ℝ)) : ℂ) • 1 := by
    have h3 : u * u = ((x : ℂ) * x) • (P * P) + ((x : ℂ) * y) • (P * Q + Q * P) +
        ((y : ℂ) * y) • (Q * Q) := by
      rw [hu]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_add]
      rw [mul_comm (y : ℂ) (x : ℂ)]
      abel
    rw [h3, hPP, hQQ, hPQ, smul_zero, add_zero, ← add_smul]
    congr 1
    push_cast
    ring
  have e : 1 - u = (((1 / 2 : ℝ)) : ℂ) • ((1 - u)ᴴ * (1 - u)) +
      (((1 / 2 * (1 - (x ^ 2 + y ^ 2)) : ℝ)) : ℂ) • 1 := by
    rw [conjTranspose_sub, conjTranspose_one, huH]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hu2]
    push_cast
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> ring
  rw [e]
  refine ((posSemidef_conjTranspose_mul_self _).smul ?_).add (PosSemidef.one.smul ?_)
  · exact Complex.zero_le_real.mpr (by norm_num)
  · exact Complex.zero_le_real.mpr (by nlinarith)

/-- The Pauli-identity coordinate of a Hermitian contraction is a real number in `[-1, 1]`. -/
theorem pauliCoord_zero_bounds {m : ℕ} {M : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ}
    (h1 : (1 - M).PosSemidef) (h2 : (1 + M).PosSemidef) :
    pauliCoord M (fun _ => 0) = ((pauliCoord M (fun _ => 0)).re : ℂ) ∧
      -1 ≤ (pauliCoord M (fun _ => 0)).re ∧ (pauliCoord M (fun _ => 0)).re ≤ 1 := by
  have hN := isTracePreserving_krausPow
    (depolarizing_isTracePreserving (p := 3 / 4) (by norm_num) (by norm_num)) m
  have k1 := (posSemidef_adjointMap (krausPow (depolarizing (3 / 4)) m) h1).diag_nonneg
    (i := fun _ => 0)
  have k2 := (posSemidef_adjointMap (krausPow (depolarizing (3 / 4)) m) h2).diag_nonneg
    (i := fun _ => 0)
  rw [adjointMap_sub, adjointMap_one hN, adjointMap_krausPow_depol_threeQuarter] at k1
  rw [adjointMap_add, adjointMap_one hN, adjointMap_krausPow_depol_threeQuarter] at k2
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at k1 k2
  obtain ⟨r1, i1⟩ := Complex.nonneg_iff.mp k1
  obtain ⟨r2, i2⟩ := Complex.nonneg_iff.mp k2
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im,
    Complex.one_im] at r1 r2 i1 i2
  refine ⟨Complex.ext (by simp) (by simp; linarith), by linarith, by linarith⟩

/-- Satisfiability witness of `KappaLaw`: at `p = 3/4` the
operator is `(1 - u) ⊗ 1` with `u = c α σ_aᵀ + s β σ_bᵀ`, `|α|, |β| ≤ 1`. -/
theorem kappaLaw_threeQuarter : KappaLaw (3 / 4) := by
  intro m Ma Mb ha1 ha2 hb1 hb2 a b ha hb hab c s hcs
  obtain ⟨hPH, hPP, hPQ⟩ := transpose_pauli_facts ha hb hab
  obtain ⟨hQH, hQQ, -⟩ := transpose_pauli_facts hb ha (Ne.symm hab)
  obtain ⟨eα, lα, uα⟩ := pauliCoord_zero_bounds ha1 ha2
  obtain ⟨eβ, lβ, uβ⟩ := pauliCoord_zero_bounds hb1 hb2
  rw [adjointMap_krausPow_depol_threeQuarter, adjointMap_krausPow_depol_threeQuarter, eα, eβ]
  set α := (pauliCoord Ma (fun _ => 0)).re
  set β := (pauliCoord Mb (fun _ => 0)).re
  have hxy : (c * α) ^ 2 + (s * β) ^ 2 ≤ 1 := by
    have hα : α ^ 2 ≤ 1 := by nlinarith
    have hβ : β ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg c, sq_nonneg s]
  have hpair := posSemidef_one_sub_pair hPH hQH hPP hQQ hPQ hxy
  have e : (1 - ((c : ℂ) • ((pauli a)ᵀ ⊗ₖ ((α : ℂ) • (1 : Matrix (Fin m → Fin 2)
      (Fin m → Fin 2) ℂ))) + (s : ℂ) • ((pauli b)ᵀ ⊗ₖ ((β : ℂ) • (1 : Matrix (Fin m → Fin 2)
      (Fin m → Fin 2) ℂ))))) =
      (1 - (((c * α : ℝ) : ℂ) • (pauli a)ᵀ + ((s * β : ℝ) : ℂ) • (pauli b)ᵀ)) ⊗ₖ
        (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    push_cast
    split_ifs <;> simp_all <;> ring
  rw [e]
  exact hpair.kronecker PosSemidef.one

/-- The kappa law is an up-set in the noise on `[0, 3/4]` (as `dualBlochLaw_mono`). -/
theorem kappaLaw_mono {p p' : ℝ} (h0 : 0 ≤ p) (hpp' : p ≤ p') (hp' : p' ≤ 3 / 4)
    (h : KappaLaw p) : KappaLaw p' := by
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
    intro m Ma Mb ha1 ha2 hb1 hb2 a b ha hb hab c s hcs
    have hN := isTracePreserving_krausPow (depolarizing_isTracePreserving hq0 hq1) m
    set Q := krausPow (depolarizing q) m with hQ
    have hsite : ∀ X, adjointMap (krausPow (depolarizing p') m) X =
        adjointMap (krausPow (depolarizing p) m) (adjointMap Q X) := fun X => by
      rw [adjointMap_krausPow_depolarizing_comp (by linarith) (by linarith) h0 (by linarith)
          hq0 hq1 hrel]
    have c1 : ∀ M : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ, (1 - M).PosSemidef →
        (1 - adjointMap Q M).PosSemidef := fun M hM => by
      rw [← adjointMap_one hN, ← adjointMap_sub]
      exact posSemidef_adjointMap Q hM
    have c2 : ∀ M : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ, (1 + M).PosSemidef →
        (1 + adjointMap Q M).PosSemidef := fun M hM => by
      rw [← adjointMap_one hN, ← adjointMap_add]
      exact posSemidef_adjointMap Q hM
    rw [hsite, hsite]
    exact h m _ _ (c1 Ma ha1) (c2 Ma ha2) (c1 Mb hb1) (c2 Mb hb2) a b ha hb hab c s hcs

end DepolarizingThreshold
