import IsoholonomicMixed.System
import IsoholonomicMixed.Loop

/-! # Loops of mixed states: the isoholonomic inequality and the necessity of the criterion -/

namespace IsoholonomicMixed

open Matrix Set NormedSpace
open scoped ComplexOrder

section Closed

variable {N l : ℕ} {m : Fin l → ℕ} {p : Fin l → ℝ}

theorem state_mul {E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hE : IsFrames E) (k : Fin l) :
    state p E * E k = (p k : ℂ) • E k := by
  unfold state
  rw [Matrix.sum_mul, Finset.sum_eq_single k]
  · rw [Matrix.smul_mul, Matrix.mul_assoc, hE.1, Matrix.mul_one]
  · intro j _ hj
    rw [Matrix.smul_mul, Matrix.mul_assoc, hE.2 j k hj, Matrix.mul_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem mul_state {E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hE : IsFrames E) (k : Fin l) :
    (E k)ᴴ * state p E = (p k : ℂ) • (E k)ᴴ := by
  unfold state
  rw [Matrix.mul_sum, Finset.sum_eq_single k]
  · rw [Matrix.mul_smul, ← Matrix.mul_assoc, hE.1, Matrix.one_mul]
  · intro j _ hj
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hE.2 k j hj.symm, Matrix.zero_mul, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Two frame families of the same state differ by a block-diagonal unitary. -/
theorem holonomy_facts (hp : ∀ j, 0 < p j) (hinj : Function.Injective p)
    {E G : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hE : IsFrames E) (hG : IsFrames G)
    (h : state p G = state p E) (k : Fin l) :
    G k = E k * ((E k)ᴴ * G k) ∧
      (E k)ᴴ * G k ∈ unitary (Matrix (Fin (m k)) (Fin (m k)) ℂ) := by
  have hz : ∀ j, j ≠ k → (E j)ᴴ * G k = 0 := by
    intro j hj
    have h1 : (E j)ᴴ * state p E * G k = (p j : ℂ) • ((E j)ᴴ * G k) := by
      rw [mul_state hE, Matrix.smul_mul]
    have h2 : (E j)ᴴ * state p E * G k = (p k : ℂ) • ((E j)ᴴ * G k) := by
      rw [← h, Matrix.mul_assoc, state_mul hG, Matrix.mul_smul]
    have h3 : ((p j : ℂ) - p k) • ((E j)ᴴ * G k) = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    refine (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 ?_)
    exact fun e => hj (hinj (by exact_mod_cast e))
  have hk : (p k : ℂ) • G k = (p k : ℂ) • (E k * ((E k)ᴴ * G k)) := by
    rw [← state_mul hG, h]
    unfold state
    rw [Matrix.sum_mul, Finset.sum_eq_single k]
    · rw [Matrix.smul_mul, Matrix.mul_assoc]
    · intro j _ hj
      rw [Matrix.smul_mul, Matrix.mul_assoc, hz j hj, Matrix.mul_zero, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hpk : (p k : ℂ) ≠ 0 := by exact_mod_cast (hp k).ne'
  have hGk : G k = E k * ((E k)ᴴ * G k) := smul_right_injective _ hpk hk
  have hu : ((E k)ᴴ * G k)ᴴ * ((E k)ᴴ * G k) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← hGk, hG.1]
  exact ⟨hGk, Unitary.mem_iff.2 ⟨hu, mul_eq_one_comm.1 hu⟩⟩

end Closed

section Columns

variable {N : ℕ} {κ : Type*}

/-- A column of a matrix as a vector of the Hermitian space `ℂ^N`. -/
noncomputable def col (M : Matrix (Fin N) κ ℂ) (a : κ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun r => M r a

theorem inner_col {κ' : Type*} (M : Matrix (Fin N) κ ℂ) (M' : Matrix (Fin N) κ' ℂ) (a : κ)
    (b : κ') : inner ℂ (col M a) (col M' b) = (Mᴴ * M') a b := by
  simp [col, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, mul_comm]

theorem norm_col_sq (M : Matrix (Fin N) κ ℂ) (a : κ) : ‖col M a‖ ^ 2 = ∑ r, ‖M r a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem hasDerivWithinAt_col {M : ℝ → Matrix (Fin N) κ ℂ} {M' : Matrix (Fin N) κ ℂ} {s : Set ℝ}
    {t : ℝ} {a : κ} (h : ∀ r, HasDerivWithinAt (fun u => M u r a) (M' r a) s t) :
    HasDerivWithinAt (fun u => col (M u) a) (col M' a) s t := by
  have h2 : HasDerivWithinAt (fun u => fun r => M u r a) (fun r => M' r a) s t :=
    hasDerivWithinAt_pi.2 h
  let L : (Fin N → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => ℂ).symm
  exact L.hasFDerivAt.comp_hasDerivWithinAt t h2

theorem continuousOn_col {M : ℝ → Matrix (Fin N) κ ℂ} {s : Set ℝ} {a : κ}
    (h : ∀ r, ContinuousOn (fun u => M u r a) s) : ContinuousOn (fun u => col (M u) a) s :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => ℂ).symm.continuous.comp_continuousOn
    (continuousOn_pi.2 h)

theorem sum_norm_col [Fintype κ] (M : Matrix (Fin N) κ ℂ) :
    ∑ a, ‖col M a‖ ^ 2 = (Mᴴ * M).trace.re := by
  simp only [norm_col_sq]
  rw [Finset.sum_comm]
  exact sum_norm_sq M

theorem sum_norm_col_mul [Fintype κ] [DecidableEq κ] (M : Matrix (Fin N) κ ℂ) {U : Matrix κ κ ℂ}
    (hU : U * Uᴴ = 1) : ∑ a, ‖col (M * U) a‖ ^ 2 = ∑ r, ∑ a, ‖M r a‖ ^ 2 := by
  rw [sum_norm_col, sum_norm_sq, conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]

end Columns

/-- The eigenphases of a unitary block. -/
theorem block_phases {k : ℕ} {Γ : Matrix (Fin k) (Fin k) ℂ}
    (hΓ : Γ ∈ unitary (Matrix (Fin k) (Fin k) ℂ)) :
    ∃ (U : Matrix (Fin k) (Fin k) ℂ) (q : Fin k → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ a, 0 ≤ q a) ∧ (∀ a, q a ≤ 1) ∧
      spectralLog Γ = U * diagonal (fun a => (q a : ℂ)) * Uᴴ ∧
      Γ * U = U * diagonal (fun a => Complex.exp (-(2 * Real.pi * Complex.I) * (q a : ℂ))) ∧
      isoBoundSq Γ = ∑ a, 4 * Real.pi ^ 2 * (q a - q a ^ 2) := by
  have hlog := spectralLog_isUnitLog Γ hΓ
  have hH := spectralLog_isHermitian Γ
  have hUU : (eigenUnit hH : Matrix (Fin k) (Fin k) ℂ)ᴴ * (eigenUnit hH : Matrix _ _ ℂ) = 1 :=
    (eigenUnit hH).inv_mul
  refine ⟨eigenUnit hH, hH.eigenvalues, hUU, (eigenUnit hH).mul_inv,
    fun a => (eigenvalues_mem_unit hH hlog.1 hlog.2.1 a).1,
    fun a => (eigenvalues_mem_unit hH hlog.1 hlog.2.1 a).2, eq_conj_diagonal hH, ?_, ?_⟩
  · have h : Γ = (eigenUnit hH : Matrix _ _ ℂ) * diagonal (fun a =>
        Complex.exp (-(2 * Real.pi * Complex.I) * (hH.eigenvalues a : ℂ))) *
        (eigenUnit hH : Matrix (Fin k) (Fin k) ℂ)ᴴ :=
      hlog.2.2.symm.trans (exp_smul_conj_diagonal hH _)
    exact (congrArg (fun M => M * (eigenUnit hH : Matrix _ _ ℂ)) h).trans
      (by rw [Matrix.mul_assoc, hUU, Matrix.mul_one])
  · rw [isoBoundSq_eq hlog, sub_mul_self_conj_diagonal hH, trace_units_conj,
      Matrix.trace_diagonal, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    simp only [Complex.sub_re, Complex.ofReal_re]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- The spectral criterion with the diagonal blocks `spectralLog Γ_j`. -/
def StrongCriterion {l : ℕ} {m : Fin l → ℕ} (N : ℕ)
    (Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ) : Prop :=
  ∃ S : Matrix (Σ j, Fin (m j)) (Σ j, Fin (m j)) ℂ, S.PosSemidef ∧ (1 - S).PosSemidef ∧
    ∑ j, m j + (S - S * S).rank ≤ N ∧
    ∀ j, S.submatrix (Sigma.mk j) (Sigma.mk j) = spectralLog (Γ j)

theorem blockDiagonal'_conj_submatrix {l : ℕ} {m : Fin l → ℕ}
    (U : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ)
    (S : Matrix (Σ j, Fin (m j)) (Σ j, Fin (m j)) ℂ) (j : Fin l) :
    (blockDiagonal' U * S * (blockDiagonal' U)ᴴ).submatrix (Sigma.mk j) (Sigma.mk j) =
      U j * S.submatrix (Sigma.mk j) (Sigma.mk j) * (U j)ᴴ := by
  have h1 : ∀ (S : Matrix (Σ j, Fin (m j)) (Σ j, Fin (m j)) ℂ) a y,
      (blockDiagonal' U * S) ⟨j, a⟩ y = ∑ b, U j a b * S ⟨j, b⟩ y := by
    intro S a y
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single j]
    · exact Finset.sum_congr rfl fun b _ => by rw [blockDiagonal'_apply_eq]
    · intro k _ hk
      exact Finset.sum_eq_zero fun b _ => by rw [blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  ext a b
  rw [submatrix_apply, Matrix.mul_assoc, h1]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  have h2 : (S * (blockDiagonal' U)ᴴ) ⟨j, c⟩ ⟨j, b⟩ =
      star ((blockDiagonal' U * Sᴴ) ⟨j, b⟩ ⟨j, c⟩) := by
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h2, h1, star_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [star_mul', conjTranspose_apply, star_star, submatrix_apply, conjTranspose_apply, mul_comm]

/-- The linear algebra of the two modes. -/
theorem modes_criterion {N : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (A B : X → EuclideanSpace ℂ (Fin N)) (hAB : ∀ x y, inner ℂ (A x) (B y) = 0)
    (hsum : ∀ x y, inner ℂ (A x) (A y) + inner ℂ (B x) (B y) = if x = y then (1 : ℂ) else 0) :
    ∃ S : Matrix X X ℂ, S.PosSemidef ∧ (1 - S).PosSemidef ∧
      Fintype.card X + (S - S * S).rank ≤ N ∧ ∀ x y, S x y = inner ℂ (B x) (B y) := by
  let Am : Matrix (Fin N) X ℂ := Matrix.of fun r x => A x r
  let Bm : Matrix (Fin N) X ℂ := Matrix.of fun r x => B x r
  have cA : ∀ x, col Am x = A x := fun x => rfl
  have cB : ∀ x, col Bm x = B x := fun x => rfl
  let S : Matrix X X ℂ := Bmᴴ * Bm
  have hSxy : ∀ x y, S x y = inner ℂ (B x) (B y) := fun x y => by
    rw [← cB, ← cB, inner_col]
  have hABm : Amᴴ * Bm = 0 := by
    ext x y
    rw [← inner_col, cA, cB, hAB, Matrix.zero_apply]
  have hBAm : Bmᴴ * Am = 0 := by
    have := congrArg conjTranspose hABm
    simpa [conjTranspose_mul] using this
  have hsumm : Amᴴ * Am + Bmᴴ * Bm = 1 := by
    ext x y
    rw [Matrix.add_apply, ← inner_col, ← inner_col, cA, cA, cB, cB, hsum, Matrix.one_apply]
  have hSone : 1 - S = Amᴴ * Am := by rw [← hsumm, add_sub_cancel_right]
  have hWW : (Am + Bm)ᴴ * (Am + Bm) = 1 := by
    rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hABm, hBAm, add_zero,
      zero_add, hsumm]
  have hBW : Bmᴴ * (Am + Bm) = S := by rw [Matrix.mul_add, hBAm, zero_add]
  have hWB : (Am + Bm)ᴴ * Bm = S := by rw [conjTranspose_add, Matrix.add_mul, hABm, zero_add]
  have hSS : S - S * S = Bmᴴ * ((1 - (Am + Bm) * (Am + Bm)ᴴ) * Bm) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc (Am + Bm), hWB,
      ← Matrix.mul_assoc Bmᴴ (Am + Bm) S, hBW]
  refine ⟨S, posSemidef_conjTranspose_mul_self _, ?_, ?_, hSxy⟩
  · rw [hSone]
    exact posSemidef_conjTranspose_mul_self _
  · have h1 : (Am + Bm)ᴴ * (1 - (Am + Bm) * (Am + Bm)ᴴ) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hWW, Matrix.mul_one, Matrix.one_mul, sub_self]
    have h2 := rank_add_rank_le_card_of_mul_eq_zero h1
    have h3 : ((Am + Bm)ᴴ).rank = Fintype.card X := by
      rw [rank_conjTranspose, ← rank_conjTranspose_mul_self, hWW, rank_one]
    rw [h3, Fintype.card_fin] at h2
    have h4 : (S - S * S).rank ≤ (1 - (Am + Bm) * (Am + Bm)ᴴ).rank := by
      rw [hSS]
      exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)
    omega

/-- Conjugation of a criterion matrix by a block-diagonal unitary. -/
theorem conj_criterion {N l : ℕ} {m : Fin l → ℕ} {U : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ}
    (hUU : ∀ j, (U j)ᴴ * U j = 1) {S : Matrix (Σ j, Fin (m j)) (Σ j, Fin (m j)) ℂ}
    (hSpos : S.PosSemidef) (hSpos' : (1 - S).PosSemidef)
    (hrank : ∑ j, m j + (S - S * S).rank ≤ N) :
    ∃ S' : Matrix (Σ j, Fin (m j)) (Σ j, Fin (m j)) ℂ, S'.PosSemidef ∧ (1 - S').PosSemidef ∧
      ∑ j, m j + (S' - S' * S').rank ≤ N ∧
      ∀ j, S'.submatrix (Sigma.mk j) (Sigma.mk j) =
        U j * S.submatrix (Sigma.mk j) (Sigma.mk j) * (U j)ᴴ := by
  set V := blockDiagonal' U with hV
  have hVV : Vᴴ * V = 1 := by
    rw [hV, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
    simp only [hUU]
    exact blockDiagonal'_one
  have hVV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hVV
  refine ⟨V * S * Vᴴ, hSpos.mul_mul_conjTranspose_same V, ?_, ?_, fun j =>
    blockDiagonal'_conj_submatrix U S j⟩
  · have e : 1 - V * S * Vᴴ = V * (1 - S) * Vᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVV']
    rw [e]
    exact hSpos'.mul_mul_conjTranspose_same V
  · have e : V * S * Vᴴ - V * S * Vᴴ * (V * S * Vᴴ) = V * ((S - S * S) * Vᴴ) := by
      have e2 : V * S * Vᴴ * (V * S * Vᴴ) = V * (S * (Vᴴ * V) * S) * Vᴴ := by
        simp only [Matrix.mul_assoc]
      rw [e2, hVV, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
    rw [e]
    have := (rank_mul_le_right V ((S - S * S) * Vᴴ)).trans (rank_mul_le_left _ _)
    omega

/-- The columns of a loop in eigenbases of its block holonomies. -/
theorem exists_columns {N l : ℕ} {m : Fin l → ℕ} {p : Fin l → ℝ} {T : ℝ}
    {F F' : ℝ → ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hL : IsHorizontalLoop p T F F')
    {Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ}
    (hΓu : ∀ j, Γ j ∈ unitary (Matrix (Fin (m j)) (Fin (m j)) ℂ))
    (hFT : ∀ j, F T j = F 0 j * Γ j) :
    ∃ (U : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ) (q : (Σ j, Fin (m j)) → ℝ)
      (f f' : (Σ j, Fin (m j)) → ℝ → EuclideanSpace ℂ (Fin N)),
      (∀ j, (U j)ᴴ * U j = 1) ∧ (∀ x, 0 ≤ q x) ∧ (∀ x, q x ≤ 1) ∧
      (∀ j, spectralLog (Γ j) = U j * diagonal (fun a => (q ⟨j, a⟩ : ℂ)) * (U j)ᴴ) ∧
      (∀ x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (f x) (f' x t) (Icc 0 T) t) ∧
      (∀ x, ContinuousOn (f' x) (Icc 0 T)) ∧
      (∀ x y, ∀ t ∈ Icc 0 T, inner ℂ (f x t) (f y t) = if x = y then (1 : ℂ) else 0) ∧
      (∀ j a b, ∀ t ∈ Icc 0 T, inner ℂ (f ⟨j, a⟩ t) (f' ⟨j, b⟩ t) = 0) ∧
      (∀ x, f x T = Complex.exp (-(2 * Real.pi * Complex.I) * q x) • f x 0) ∧
      length p T F' = ∫ t in (0 : ℝ)..T, √(∑ x, p x.1 * ‖f' x t‖ ^ 2) ∧
      boundSq p Γ = ∑ x, p x.1 * (4 * Real.pi ^ 2 * (q x - q x ^ 2)) := by
  obtain ⟨hder, hcont, hfr, hhor, -⟩ := hL
  choose U q0 hUU hUU' hq0 hq1 hPU hΓU hiso using fun j => block_phases (hΓu j)
  let q : (Σ j, Fin (m j)) → ℝ := fun x => q0 x.1 x.2
  -- the columns
  let f : (Σ j, Fin (m j)) → ℝ → EuclideanSpace ℂ (Fin N) :=
    fun x t => col (F t x.1 * U x.1) x.2
  let f' : (Σ j, Fin (m j)) → ℝ → EuclideanSpace ℂ (Fin N) :=
    fun x t => col (F' t x.1 * U x.1) x.2
  have hfd : ∀ x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (f x) (f' x t) (Icc 0 T) t := by
    intro x t ht
    refine hasDerivWithinAt_col fun r => ?_
    simp only [Matrix.mul_apply]
    exact HasDerivWithinAt.fun_sum fun a _ => (hder t ht x.1 r a).mul_const _
  have hfc : ∀ x, ContinuousOn (f' x) (Icc 0 T) := by
    intro x
    refine continuousOn_col fun r => ?_
    simp only [Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun a _ => (hcont x.1 r a).mul continuousOn_const
  have hort : ∀ x y, ∀ t ∈ Icc 0 T, inner ℂ (f x t) (f y t) = if x = y then (1 : ℂ) else 0 := by
    rintro ⟨j, a⟩ ⟨k, b⟩ t ht
    change inner ℂ (col (F t j * U j) a) (col (F t k * U k) b) = _
    rw [inner_col, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F t j)ᴴ]
    by_cases hjk : j = k
    · subst hjk
      rw [(hfr t ht).1, Matrix.one_mul, hUU, Matrix.one_apply]
      simp
    · rw [(hfr t ht).2 j k hjk, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply,
        if_neg fun h => hjk (congrArg Sigma.fst h)]
  have hhb : ∀ j a b, ∀ t ∈ Icc 0 T, inner ℂ (f ⟨j, a⟩ t) (f' ⟨j, b⟩ t) = 0 := by
    intro j a b t ht
    change inner ℂ (col (F t j * U j) a) (col (F' t j * U j) b) = _
    rw [inner_col, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F t j)ᴴ, hhor t ht,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply]
  have hend : ∀ x, f x T = Complex.exp (-(2 * Real.pi * Complex.I) * q x) • f x 0 := by
    rintro ⟨j, a⟩
    change col (F T j * U j) a =
      Complex.exp (-(2 * Real.pi * Complex.I) * q0 j a) • col (F 0 j * U j) a
    have e : F T j * U j = F 0 j * U j * diagonal (fun a =>
        Complex.exp (-(2 * Real.pi * Complex.I) * (q0 j a : ℂ))) := by
      rw [hFT, Matrix.mul_assoc, hΓU, Matrix.mul_assoc]
    rw [e]
    ext r
    simp [col, mul_diagonal, mul_comm]
  have hspeed : ∀ t, ∑ x, p x.1 * ‖f' x t‖ ^ 2 = ∑ j, p j * ∑ r, ∑ a, ‖F' t j r a‖ ^ 2 := by
    intro t
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ∑ a, p j * ‖col (F' t j * U j) a‖ ^ 2 = _
    rw [← Finset.mul_sum, sum_norm_col_mul _ (hUU' j)]
  have hlen : length p T F' = ∫ t in (0 : ℝ)..T, √(∑ x, p x.1 * ‖f' x t‖ ^ 2) := by
    unfold length
    simp only [hspeed]
  have hbound : boundSq p Γ = ∑ x, p x.1 * (4 * Real.pi ^ 2 * (q x - q x ^ 2)) := by
    unfold boundSq
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = ∑ a, p j * (4 * Real.pi ^ 2 * (q0 j a - q0 j a ^ 2))
    rw [← Finset.mul_sum, hiso]
  exact ⟨U, q, f, f', hUU, fun x => hq0 x.1 x.2, fun x => hq1 x.1 x.2, hPU, hfd, hfc, hort, hhb,
    hend, hlen, hbound⟩

/-- The inequality, and the criterion in the equality case. -/
theorem loop_core {N l : ℕ} {m : Fin l → ℕ} {p : Fin l → ℝ} (hp : ∀ j, 0 < p j) {T : ℝ}
    (hT : 0 < T) {F F' : ℝ → ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hL : IsHorizontalLoop p T F F')
    {Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ}
    (hΓu : ∀ j, Γ j ∈ unitary (Matrix (Fin (m j)) (Fin (m j)) ℂ))
    (hFT : ∀ j, F T j = F 0 j * Γ j) :
    boundSq p Γ ≤ length p T F' ^ 2 ∧
      (length p T F' ^ 2 = boundSq p Γ → StrongCriterion N Γ) := by
  obtain ⟨U, q, f, f', hUU, hq0, hq1, hPU, hfd, hfc, hort, hhb, hend, hlen, hbound⟩ :=
    exists_columns hL hΓu hFT
  have hn : ∀ x, ∀ t ∈ Icc 0 T, ‖f x t‖ = 1 := by
    intro x t ht
    have h' : ‖f x t‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hort x x t ht, if_pos rfl]
      simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'
  have hhx : ∀ x, ∀ t ∈ Icc 0 T, inner ℂ (f x t) (f' x t) = 0 := fun x => hhb x.1 x.2 x.2
  refine ⟨?_, fun heq => ?_⟩
  · rw [hbound, hlen]
    exact (system_bound hT (fun x => hp x.1) hq0 hq1 hfd hfc
      hn hhx hend).1
  rw [hbound, hlen] at heq
  obtain ⟨A, B, -, hAB, hsum, hblock⟩ := system_equality hT (fun x => hp x.1)
    hq0 hq1 hfd hfc hort hhx hend heq
  obtain ⟨S, hS0, hS1, hr, hSxy⟩ := modes_criterion A B hAB hsum
  obtain ⟨S', h0, h1, hr', hb⟩ := conj_criterion (N := N) hUU hS0 hS1
    (by simpa [Fintype.card_sigma] using hr)
  refine ⟨S', h0, h1, hr', fun j => ?_⟩
  rw [hb, hPU j]
  congr 2
  ext a b
  rw [submatrix_apply, hSxy, hblock _ _ (hhb j a b), diagonal_apply]
  simp

/-- The inequality of a loop, and the criterion in the equality case. -/
theorem loop_analysis {N l : ℕ} {m : Fin l → ℕ} {p : Fin l → ℝ} (hp : ∀ j, 0 < p j)
    (hinj : Function.Injective p) {T : ℝ} (hT : 0 < T)
    {F F' : ℝ → ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hL : IsHorizontalLoop p T F F') :
    boundSq p (fun j => (F 0 j)ᴴ * F T j) ≤ length p T F' ^ 2 ∧
      (length p T F' ^ 2 = boundSq p (fun j => (F 0 j)ᴴ * F T j) →
        StrongCriterion N fun j => (F 0 j)ᴴ * F T j) := by
  have hfact := fun j => holonomy_facts hp hinj (hL.2.2.1 0 (left_mem_Icc.2 hT.le))
    (hL.2.2.1 T (right_mem_Icc.2 hT.le)) hL.2.2.2.2 j
  exact loop_core hp hT hL (Γ := fun j => (F 0 j)ᴴ * F T j) (fun j => (hfact j).2)
    fun j => (hfact j).1

end IsoholonomicMixed
