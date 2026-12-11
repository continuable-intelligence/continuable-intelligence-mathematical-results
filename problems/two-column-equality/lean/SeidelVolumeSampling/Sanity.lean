import SeidelVolumeSampling.Statement

/-!
# Checks of the definitions

The mean at `diag(lam)` is `(k + 1) e_{k+1} / e_k`; the maximum in (15) is attained; `x` and `y` are
positive for `k < n`; `Statement` refutes strictness for spectra of distinct numbers at `k = n - 2`.
-/

set_option autoImplicit false

namespace SeidelVolumeSampling

open Matrix Finset

variable {n : ℕ}

theorem block_diagonal (lam : Fin n → ℝ) (I : Finset (Fin n)) :
    block (diagonal lam) I = diagonal fun i : I => lam i := by
  unfold block
  rw [submatrix_diagonal _ _ Subtype.val_injective]
  rfl

theorem det_block_diagonal (lam : Fin n → ℝ) (I : Finset (Fin n)) :
    (block (diagonal lam) I).det = ∏ i ∈ I, lam i := by
  rw [block_diagonal, det_diagonal]
  exact Finset.prod_coe_sort I lam

/-- The trace error as a trace minus a trace over the chosen columns. -/
theorem error_eq (K : Matrix (Fin n) (Fin n) ℝ) (I : Finset (Fin n)) :
    error K I = K.trace - (K.submatrix id (Subtype.val : I → Fin n) * (block K I)⁻¹ *
      K.submatrix (Subtype.val : I → Fin n) id).trace := by
  rw [error, trace_sub]

theorem error_diagonal {lam : Fin n → ℝ} (h : ∀ i, 0 < lam i) (I : Finset (Fin n)) :
    error (diagonal lam) I = ∑ i ∈ Iᶜ, lam i := by
  have hinv : (block (diagonal lam) I)⁻¹ = diagonal fun i : I => (lam i)⁻¹ := by
    rw [block_diagonal]
    apply Matrix.inv_eq_left_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    exact inv_mul_cancel₀ (h i).ne'
  have hB : (diagonal lam).submatrix (Subtype.val : I → Fin n) id *
      (diagonal lam).submatrix id (Subtype.val : I → Fin n) =
        diagonal fun i : I => lam i * lam i := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (i : Fin n)]
    · by_cases hij : i = j
      · subst hij; simp
      · have : (i : Fin n) ≠ j := fun hh => hij (Subtype.ext hh)
        simp [hij, this]
    · intro b _ hb
      simp [diagonal_apply_ne _ hb.symm]
    · simp
  rw [error_eq, trace_mul_cycle, hB, hinv, diagonal_mul_diagonal, trace_diagonal, trace_diagonal]
  have h1 : ∑ i : I, lam i * lam i * (lam i)⁻¹ = ∑ i ∈ I, lam i := by
    rw [← Finset.sum_coe_sort I lam]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, mul_inv_cancel₀ (h i).ne', mul_one]
  rw [h1, ← Finset.sum_add_sum_compl I lam, add_sub_cancel_left]

/-- The elementary symmetric polynomial `e_k(lam)`. -/
noncomputable def e (k : ℕ) (lam : Fin n → ℝ) : ℝ :=
  ∑ I ∈ powersetCard k univ, ∏ i ∈ I, lam i

theorem e_eq_esymm (k : ℕ) (lam : Fin n → ℝ) : e k lam = (univ.val.map lam).esymm k :=
  (Finset.esymm_map_val lam univ k).symm

theorem sum_prod_mul_sum_compl (k : ℕ) (lam : Fin n → ℝ) :
    ∑ I ∈ powersetCard k univ, (∏ i ∈ I, lam i) * ∑ j ∈ Iᶜ, lam j = (k + 1) * e (k + 1) lam := by
  have hr : ((k : ℝ) + 1) * e (k + 1) lam =
      ∑ J ∈ powersetCard (k + 1) (univ : Finset (Fin n)), ∑ _j ∈ J, ∏ i ∈ J, lam i := by
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.sum_const, (mem_powersetCard.mp hJ).2, nsmul_eq_mul]
    push_cast
    rfl
  rw [hr]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I, j⟩ hp
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_compl] at hp ⊢
    exact ⟨by rw [card_insert_of_notMem hp.2, hp.1], mem_insert_self _ _⟩
  · rintro ⟨J, j⟩ hp
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_compl] at hp ⊢
    exact ⟨by rw [card_erase_of_mem hp.2, hp.1]; rfl, notMem_erase _ _⟩
  · rintro ⟨I, j⟩ hp
    simp only [mem_sigma, mem_compl] at hp
    simp [erase_insert hp.2]
  · rintro ⟨J, j⟩ hp
    simp only [mem_sigma] at hp
    simp [insert_erase hp.2]
  · rintro ⟨I, j⟩ hp
    simp only [mem_sigma, mem_compl] at hp
    simp only
    rw [prod_insert hp.2, mul_comm]

/-- Formula (16). -/
theorem y_eq (k : ℕ) {lam : Fin n → ℝ} (h : ∀ i, 0 < lam i) :
    y k lam = (k + 1) * e (k + 1) lam / e k lam := by
  rw [y, samplingMean, ← sum_prod_mul_sum_compl]
  simp_rw [det_block_diagonal, error_diagonal h]
  rfl

theorem e_pos {k : ℕ} (hk : k ≤ n) {lam : Fin n → ℝ} (h : ∀ i, 0 < lam i) : 0 < e k lam := by
  refine Finset.sum_pos (fun I _ => Finset.prod_pos fun i _ => h i) ?_
  exact powersetCard_nonempty.mpr (by simpa using hk)

theorem y_pos {k : ℕ} (hk : k < n) {lam : Fin n → ℝ} (h : ∀ i, 0 < lam i) : 0 < y k lam := by
  rw [y_eq k h]
  have := e_pos hk.le h
  have := e_pos (k := k + 1) hk h
  positivity

theorem card_subtype_nonempty {k : ℕ} (hk : k ≤ n) :
    Nonempty {I : Finset (Fin n) // I.card = k} := by
  obtain ⟨I, hI⟩ := powersetCard_nonempty.mpr (show k ≤ (univ : Finset (Fin n)).card by simpa)
  exact ⟨⟨I, (mem_powersetCard.mp hI).2⟩⟩

/-- `bestError` is a minimum over the sets of `k` columns. -/
theorem isLeast_bestError {k : ℕ} (hk : k ≤ n) (K : Matrix (Fin n) (Fin n) ℝ) :
    IsLeast {r | ∃ I : Finset (Fin n), I.card = k ∧ error K I = r} (bestError k K) := by
  have := card_subtype_nonempty hk
  refine ⟨?_, ?_⟩
  · obtain ⟨I, hI⟩ := exists_eq_ciInf_of_finite
      (f := fun I : {I : Finset (Fin n) // I.card = k} => error K I.1)
    exact ⟨I.1, I.2, hI⟩
  · rintro r ⟨I, hI, rfl⟩
    exact ciInf_le (Set.finite_range _).bddBelow (⟨I, hI⟩ : {I : Finset (Fin n) // I.card = k})

theorem mul_transpose_of_mem {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ) :
    V * Vᵀ = 1 := by
  simpa [star_eq_conjTranspose] using (mem_orthogonalGroup_iff (Fin n) ℝ).mp hV

theorem trace_conj {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) : (conj V lam).trace = ∑ i, lam i := by
  rw [conj, trace_mul_cycle, mul_transpose_of_mem hV, one_mul, trace_diagonal]

theorem posDef_conj {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    {lam : Fin n → ℝ} (h : ∀ i, 0 < lam i) : (conj V lam).PosDef := by
  have hD : (diagonal lam).PosDef := posDef_diagonal_iff.mpr h
  have hv : Function.Injective (V *ᵥ ·) := by
    intro u w huw
    have hh := congrArg (Vᵀ *ᵥ ·) huw
    rwa [mulVec_mulVec, mulVec_mulVec, mul_eq_one_comm.mp (mul_transpose_of_mem hV),
      one_mulVec, one_mulVec] at hh
  simpa only [conj, conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same hv

theorem error_le_trace {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) (I : Finset (Fin n)) :
    error K I ≤ K.trace := by
  rw [error_eq]
  have hA : (block K I)⁻¹.PosSemidef :=
    (hK.submatrix (e := (Subtype.val : I → Fin n)) Subtype.val_injective).inv.posSemidef
  have hB : (K.submatrix (Subtype.val : I → Fin n) id)ᴴ =
      K.submatrix id (Subtype.val : I → Fin n) := by
    rw [conjTranspose_submatrix, hK.isHermitian.eq]
  have := (hA.conjTranspose_mul_mul_same (K.submatrix (Subtype.val : I → Fin n) id)).trace_nonneg
  rw [hB] at this
  linarith

theorem bestErrors_bddAbove {k : ℕ} (hk : k ≤ n) {lam : Fin n → ℝ} (h : ∀ i, 0 < lam i) :
    BddAbove (bestErrors k lam) := by
  refine ⟨∑ i, lam i, ?_⟩
  rintro r ⟨V, hV, rfl⟩
  obtain ⟨I, hI, hr⟩ := (isLeast_bestError hk (conj V lam)).1
  rw [← hr, ← trace_conj hV lam]
  exact error_le_trace (posDef_conj hV h) I

theorem one_mem : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ orthogonalGroup (Fin n) ℝ :=
  Submonoid.one_mem _

theorem bestErrors_nonempty (k : ℕ) (lam : Fin n → ℝ) : (bestErrors k lam).Nonempty :=
  ⟨_, 1, one_mem, rfl⟩

theorem conj_one (lam : Fin n → ℝ) : conj 1 lam = diagonal lam := by
  simp [conj]

theorem x_pos {k : ℕ} (hk : k < n) {lam : Fin n → ℝ} (h : ∀ i, 0 < lam i) : 0 < x k lam := by
  refine lt_of_lt_of_le ?_ (le_csSup (bestErrors_bddAbove hk.le h) ⟨1, one_mem, rfl⟩)
  rw [conj_one]
  obtain ⟨I, hI, hr⟩ := (isLeast_bestError hk.le (diagonal lam)).1
  rw [← hr, error_diagonal h]
  refine Finset.sum_pos (fun i _ => h i) ?_
  rw [← card_pos, card_compl, hI, Fintype.card_fin]
  omega

theorem continuousOn_error {lam : Fin n → ℝ} (h : ∀ i, 0 < lam i) (I : Finset (Fin n)) :
    ContinuousOn (fun V => error (conj V lam) I)
      (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have hc : Continuous fun V : Matrix (Fin n) (Fin n) ℝ => conj V lam := by
    unfold conj; fun_prop
  have hinv : ContinuousOn (fun V => (block (conj V lam) I)⁻¹)
      (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    have hb : Continuous fun V : Matrix (Fin n) (Fin n) ℝ => block (conj V lam) I :=
      hc.matrix_submatrix _ _
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    refine ContinuousOn.smul (hb.matrix_det.continuousOn.inv₀ fun V hV => ?_)
      hb.matrix_adjugate.continuousOn
    exact ((posDef_conj hV h).submatrix
      (e := (Subtype.val : I → Fin n)) Subtype.val_injective).det_pos.ne'
  have h1 : ContinuousOn (fun V => (conj V lam).submatrix id (Subtype.val : I → Fin n))
      (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    (hc.matrix_submatrix _ _).continuousOn
  have h2 : ContinuousOn (fun V => (conj V lam).submatrix (Subtype.val : I → Fin n) id)
      (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    (hc.matrix_submatrix _ _).continuousOn
  have hm : ContinuousOn (fun V => conj V lam - (conj V lam).submatrix id (Subtype.val : I → Fin n)
      * (block (conj V lam) I)⁻¹ * (conj V lam).submatrix (Subtype.val : I → Fin n) id)
      (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    refine hc.continuousOn.sub ?_
    rw [continuousOn_iff_continuous_domRestrict] at *
    exact (h1.matrix_mul hinv).matrix_mul h2
  rw [continuousOn_iff_continuous_domRestrict] at *
  exact hm.matrix_trace

theorem entry_mem {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (i j : Fin n) : V i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hd := congrFun (congrFun (mul_transpose_of_mem hV) i) i
  rw [Matrix.mul_apply, one_apply_eq] at hd
  have hs : V i j * V i j ≤ 1 := by
    rw [← hd]
    exact Finset.single_le_sum (f := fun j => V i j * V i j)
      (fun j _ => mul_self_nonneg _) (mem_univ j)
  exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr hs)

theorem isCompact_orthogonal :
    IsCompact (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have hcl : IsClosed (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    have : (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
        {V | V * Vᵀ = 1} := by
      ext V
      exact mem_orthogonalGroup_iff (Fin n) ℝ
    rw [this]
    exact isClosed_eq (by fun_prop) continuous_const
  have hb : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n =>
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hb.of_isClosed_subset hcl fun V hV => ?_
  exact fun i _ j _ => entry_mem hV i j

/-- The maximum in (15) exists. -/
theorem isGreatest_x {k : ℕ} (hk : k ≤ n) {lam : Fin n → ℝ} (h : ∀ i, 0 < lam i) :
    IsGreatest (bestErrors k lam) (x k lam) := by
  have := card_subtype_nonempty hk
  refine ⟨?_, fun r hr => le_csSup (bestErrors_bddAbove hk h) hr⟩
  have hc : ContinuousOn (fun V => bestError k (conj V lam))
      (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    have hf : ∀ V, bestError k (conj V lam) = univ.inf' univ_nonempty
        fun I : {I : Finset (Fin n) // I.card = k} => error (conj V lam) I.1 := fun V =>
      (Finset.inf'_univ_eq_ciInf _).symm
    simp only [hf]
    exact ContinuousOn.finset_inf'_apply _ fun I _ => continuousOn_error h I.1
  obtain ⟨V, hV, hmax⟩ := isCompact_orthogonal.exists_isMaxOn ⟨1, one_mem⟩ hc
  refine ⟨V, hV, le_antisymm (le_csSup (bestErrors_bddAbove hk h) ⟨V, hV, rfl⟩) ?_⟩
  refine csSup_le (bestErrors_nonempty k lam) ?_
  rintro r ⟨W, hW, rfl⟩
  exact hmax hW

/-- `Statement` refutes strictness for spectra of distinct numbers at `k = n - 2`, for every
`n ≥ 4`. -/
theorem not_strict_of_statement (h : Statement) :
    ∀ n : ℕ, 4 ≤ n → ¬ ∀ lam : Fin n → ℝ, (∀ i, 0 < lam i) → Function.Injective lam →
      x (n - 2) lam < y (n - 2) lam := by
  intro n hn hs
  obtain ⟨lam, hp, hi, he⟩ := h.2.2.2.1 n (by omega)
  exact (hs lam hp hi).ne he

/-- The lower bound contained in `StatementR42`. -/
theorem StatementR42.lower (h : StatementR42) {lam : Fin 4 → ℝ} (hp : ∀ i, 0 < lam i) :
    (3 + √5) / 6 * y 2 lam ≤ x 2 lam := by
  have hx := x_pos (k := 2) (by norm_num) hp
  have h5 : 0 < 3 + √5 := by positivity
  have := h.1 ⟨lam, hp, rfl⟩
  rw [div_le_div_iff₀ hx h5] at this
  linarith

/-- `StatementR42` as an infimum of `x_2 / y_2`. -/
theorem statementR42_iff : StatementR42 ↔
    IsGLB {r | ∃ lam : Fin 4 → ℝ, (∀ i, 0 < lam i) ∧ x 2 lam / y 2 lam = r} ((3 + √5) / 6) := by
  have h5 : (0 : ℝ) < (3 + √5) / 6 := by positivity
  have he : (6 : ℝ) / (3 + √5) = ((3 + √5) / 6)⁻¹ := (inv_div _ _).symm
  have hx : ∀ lam : Fin 4 → ℝ, (∀ i, 0 < lam i) → 0 < x 2 lam :=
    fun lam hp => x_pos (by norm_num) hp
  have hy : ∀ lam : Fin 4 → ℝ, (∀ i, 0 < lam i) → 0 < y 2 lam :=
    fun lam hp => y_pos (by norm_num) hp
  unfold StatementR42
  rw [he]
  constructor
  · rintro ⟨hu, hl⟩
    refine ⟨?_, fun c hc => ?_⟩
    · rintro r ⟨lam, hp, rfl⟩
      have := hu ⟨lam, hp, rfl⟩
      rw [← inv_div (y 2 lam)]
      exact (le_inv_comm₀ h5 (div_pos (hy lam hp) (hx lam hp))).mpr this
    · rcases le_or_gt c 0 with h0 | h0
      · exact h0.trans h5.le
      · refine (le_inv_comm₀ h0 (inv_pos.mpr h5)).mpr (hl ?_) |>.trans (inv_inv _).le
        rintro r ⟨lam, hp, rfl⟩
        have := hc ⟨lam, hp, rfl⟩
        rw [← inv_div (x 2 lam)]
        exact (inv_le_inv₀ (div_pos (hx lam hp) (hy lam hp)) h0).mpr this
  · rintro ⟨hl, hu⟩
    refine ⟨?_, fun c hc => ?_⟩
    · rintro r ⟨lam, hp, rfl⟩
      have := hl ⟨lam, hp, rfl⟩
      rw [← inv_div (x 2 lam)]
      exact (inv_le_inv₀ (div_pos (hx lam hp) (hy lam hp)) h5).mpr this
    · have h0 : 0 < c := by
        refine lt_of_lt_of_le ?_ (hc ⟨fun _ => 1, fun _ => one_pos, rfl⟩)
        exact div_pos (hy _ fun _ => one_pos) (hx _ fun _ => one_pos)
      refine (inv_le_comm₀ h5 h0).mpr (hu ?_)
      rintro r ⟨lam, hp, rfl⟩
      have := hc ⟨lam, hp, rfl⟩
      rw [← inv_div (y 2 lam)]
      exact (inv_le_inv₀ h0 (div_pos (hy lam hp) (hx lam hp))).mpr this

theorem ratios_nonempty : (ratios 4 2).Nonempty :=
  ⟨_, fun _ => 1, fun _ => one_pos, rfl⟩

/-- The path of four vertices. -/
def pathFour : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 1, 1; -1, 0, -1, 1; 1, -1, 0, -1; 1, 1, -1, 0]

theorem isSeidel_pathFour : IsSeidel pathFour := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pathFour]
  · intro i
    fin_cases i <;> simp [pathFour]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [pathFour] at hij ⊢

/-- The hypotheses of `SeidelCase` hold together. -/
theorem posDef_pathFour :
    ((4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + (1 : ℝ) • pathFour).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pathFour]
  · have hq : star v ⬝ᵥ (((4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + (1 : ℝ) • pathFour) *ᵥ v) =
        v ⬝ᵥ v + (v 0 - v 1) ^ 2 + (v 0 + v 2) ^ 2 + (v 0 + v 3) ^ 2 + (v 1 - v 2) ^ 2 +
          (v 1 + v 3) ^ 2 + (v 2 - v 3) ^ 2 := by
      simp [pathFour, mulVec, dotProduct, Fin.sum_univ_four, Matrix.one_apply]
      ring
    have hpos : 0 < v ⬝ᵥ v := by
      simpa using dotProduct_star_self_pos_iff.mpr hv
    rw [hq]
    positivity

theorem isBalanced_seidel {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsSeidel S) {a b : ℝ}
    (hab : a ^ 2 - b ^ 2 ≠ 0) :
    IsBalanced (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • S) (2 * a / (a ^ 2 - b ^ 2)) := by
  intro i j hij
  have hs : S j i = S i j := hS.1.apply i j
  have hq : S i j * S i j = 1 := by
    rcases hS.2.2 i j hij with hh | hh <;> rw [hh] <;> norm_num
  simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, one_apply_ne hij,
    one_apply_ne hij.symm, hS.2.1, hs, smul_eq_mul]
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hab]
  linear_combination -2 * a * b ^ 2 * hq

end SeidelVolumeSampling
