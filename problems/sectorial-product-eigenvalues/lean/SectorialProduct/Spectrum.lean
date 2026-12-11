import SectorialProduct.Schur
import SectorialProduct.Statement

set_option autoImplicit false

/-!
# Products of eigenvalues and compound matrices

The product of the moduli of any `k` eigenvalues of `M` is at most `‖wedgeMatrix k M‖`, with
equality for the `k` largest ones if `M` is Hermitian.
-/

namespace SectorialProduct

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-! ## Multisets -/

lemma exists_le_of_le_map {α β : Type*} {f : α → β} {m : Multiset α} {s : Multiset β}
    (h : s ≤ m.map f) : ∃ t ≤ m, t.map f = s := by
  classical
  induction m using Multiset.induction generalizing s with
  | empty => exact ⟨0, le_rfl, by simpa [eq_comm] using h⟩
  | cons a m ih =>
    rw [Multiset.map_cons] at h
    by_cases ha : f a ∈ s
    · obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨t, ht, rfl⟩ := ih ((Multiset.cons_le_cons_iff _).mp h)
      exact ⟨a ::ₘ t, (Multiset.cons_le_cons_iff _).mpr ht, by simp⟩
    · obtain ⟨t, ht, rfl⟩ := ih ((Multiset.le_cons_of_notMem ha).mp h)
      exact ⟨t, ht.trans (Multiset.le_cons_self _ _), rfl⟩

/-- A product of `k` elements of a decreasing list is at most the product of the first `k`. -/
lemma prod_le_prod_take {l : List ℝ} (hl : l.Pairwise (· ≥ ·)) (h0 : ∀ x ∈ l, 0 ≤ x)
    {s : Multiset ℝ} (hs : s ≤ (l : Multiset ℝ)) : s.prod ≤ (l.take (Multiset.card s)).prod := by
  induction l generalizing s with
  | nil =>
    have : s = 0 := by simpa using hs
    simp [this]
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    have hl0 : ∀ x ∈ l, 0 ≤ x := fun x hx => h0 x (List.mem_cons_of_mem _ hx)
    have ha0 : 0 ≤ a := h0 a List.mem_cons_self
    rw [← Multiset.cons_coe] at hs
    by_cases ha : a ∈ s
    · obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem ha
      have := ih hl.2 hl0 ((Multiset.cons_le_cons_iff _).mp hs)
      simpa using mul_le_mul_of_nonneg_left this ha0
    · have hs' := (Multiset.le_cons_of_notMem ha).mp hs
      rcases Multiset.empty_or_exists_mem s with rfl | ⟨b, hb⟩
      · simp
      · have hbl : b ∈ l := by simpa using Multiset.mem_of_le hs' hb
        obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hb
        have hs2 : s' ≤ (l : Multiset ℝ) := (Multiset.le_cons_self _ _).trans hs'
        have := ih hl.2 hl0 hs2
        have hp : 0 ≤ s'.prod := Multiset.prod_nonneg fun x hx =>
          hl0 x (by simpa using Multiset.mem_of_le hs2 hx)
        simpa using mul_le_mul (hl.1 b hbl) this hp ha0

/-! ## Moduli of eigenvalues -/

lemma coe_moduli (M : Matrix (Fin n) (Fin n) ℂ) :
    (moduli M : Multiset ℝ) = M.charpoly.roots.map fun z => ‖z‖ := Multiset.sort_eq _ _

lemma moduli_pairwise (M : Matrix (Fin n) (Fin n) ℂ) : (moduli M).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

lemma moduli_nonneg (M : Matrix (Fin n) (Fin n) ℂ) : ∀ x ∈ moduli M, 0 ≤ x := by
  intro x hx
  have : x ∈ (moduli M : Multiset ℝ) := hx
  rw [coe_moduli, Multiset.mem_map] at this
  obtain ⟨z, -, rfl⟩ := this
  exact norm_nonneg z

lemma length_moduli (M : Matrix (Fin n) (Fin n) ℂ) : (moduli M).length = n := by
  rw [moduli, Multiset.length_sort, Multiset.card_map,
    ← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim,
    Fintype.card_fin]

lemma moduli_congr {M N : Matrix (Fin n) (Fin n) ℂ} (h : M.charpoly = N.charpoly) :
    moduli M = moduli N := by rw [moduli, moduli, h]

lemma largest_congr {M N : Matrix (Fin n) (Fin n) ℂ} (h : M.charpoly = N.charpoly) (k : ℕ) :
    largest k M = largest k N := by rw [largest, largest, moduli_congr h]

lemma largest_nonneg (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ largest k M :=
  List.prod_nonneg fun x hx => moduli_nonneg M x (List.mem_of_mem_take hx)

lemma smallest_nonneg (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ smallest k M :=
  List.prod_nonneg fun x hx => moduli_nonneg M x (List.mem_of_mem_drop hx)

lemma prod_moduli (M : Matrix (Fin n) (Fin n) ℂ) : (moduli M).prod = ‖M.det‖ := by
  rw [← Multiset.prod_coe, coe_moduli, det_eq_prod_roots_charpoly]
  exact (map_multiset_prod (normHom : ℂ →*₀ ℝ) _).symm

lemma largest_mul_smallest (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    largest (n - k) M * smallest k M = ‖M.det‖ := by
  rw [largest, smallest, List.prod_take_mul_prod_drop, prod_moduli]

lemma largest_self (M : Matrix (Fin n) (Fin n) ℂ) : largest n M = ‖M.det‖ := by
  rw [largest, List.take_of_length_le (length_moduli M).le, prod_moduli]

/-- The product of the moduli of any `k` eigenvalues is at most the product of the `k` largest. -/
lemma prod_norm_le_largest {M : Matrix (Fin n) (Fin n) ℂ} {s : Multiset ℂ}
    (hs : s ≤ M.charpoly.roots) : (s.map fun z => ‖z‖).prod ≤ largest (Multiset.card s) M := by
  have h := prod_le_prod_take (moduli_pairwise M) (moduli_nonneg M)
    (s := s.map fun z => ‖z‖) (by rw [coe_moduli]; exact Multiset.map_le_map hs)
  rwa [Multiset.card_map] at h

/-- The product of the `k` largest moduli is the product of the moduli of some `k` eigenvalues. -/
lemma exists_prod_norm_eq_largest {k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ s ≤ M.charpoly.roots, Multiset.card s = k ∧ (s.map fun z => ‖z‖).prod = largest k M := by
  have h : (((moduli M).take k : List ℝ) : Multiset ℝ) ≤ M.charpoly.roots.map fun z => ‖z‖ := by
    rw [← coe_moduli, Multiset.coe_le]
    exact (List.take_sublist _ _).subperm
  obtain ⟨s, hs, hsk⟩ := exists_le_of_le_map h
  refine ⟨s, hs, ?_, ?_⟩
  · rw [← Multiset.card_map (fun z : ℂ => ‖z‖) s, hsk, Multiset.coe_card, List.length_take,
      length_moduli, min_eq_left hk]
  · rw [hsk, Multiset.prod_coe, largest]

/-! ## Compound matrices -/

lemma norm_entry_le {N : Type*} [Fintype N] [DecidableEq N] (M : Matrix N N ℂ) (i j : N) :
    ‖M i j‖ ≤ ‖M‖ := by
  have h := l2_opNorm_mulVec M (PiLp.single 2 j (1 : ℂ))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ ((PiLp.norm_apply_le _ i).trans h)
  simp

/-- Minors are bounded by the norm of the compound matrix. -/
lemma norm_minor_le {k : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (f g : Fin k ↪o Fin n) :
    ‖(M.submatrix f g).det‖ ≤ ‖wedgeMatrix k M‖ := by
  have h := norm_entry_le (wedgeMatrix k M) (Set.powersetCard.ofFinEmbEquiv f)
    (Set.powersetCard.ofFinEmbEquiv g)
  rwa [wedgeMatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h

lemma wedge_mul_le (k : ℕ) (M N : Matrix (Fin n) (Fin n) ℂ) :
    ‖wedgeMatrix k (M * N)‖ ≤ ‖wedgeMatrix k M‖ * ‖wedgeMatrix k N‖ := by
  rw [wedgeMatrix_mul]
  exact l2_opNorm_mul _ _

lemma wedge_conjTranspose (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖wedgeMatrix k Mᴴ‖ = ‖wedgeMatrix k M‖ := by
  rw [wedgeMatrix_conjTranspose, l2_opNorm_conjTranspose]

lemma wedge_conjTranspose_mul_self (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖wedgeMatrix k (Mᴴ * M)‖ = ‖wedgeMatrix k M‖ * ‖wedgeMatrix k M‖ := by
  rw [wedgeMatrix_mul, wedgeMatrix_conjTranspose, l2_opNorm_conjTranspose_mul_self]

/-- Unitary invariance of the norm of the compound matrix. -/
lemma wedge_unitary_conj (k : ℕ) {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖wedgeMatrix k (U * M * Uᴴ)‖ = ‖wedgeMatrix k M‖ := by
  rw [wedgeMatrix_mul, wedgeMatrix_mul, wedgeMatrix_conjTranspose]
  refine norm_unitary_conj ?_
  rw [← wedgeMatrix_conjTranspose, ← wedgeMatrix_mul, hU, wedgeMatrix_one]

/-- The product of the moduli of any `k` eigenvalues is at most `‖wedgeMatrix k M‖`. -/
theorem prod_norm_le_norm_wedge {M : Matrix (Fin n) (Fin n) ℂ} {s : Multiset ℂ}
    (hs : s ≤ M.charpoly.roots) :
    (s.map fun z => ‖z‖).prod ≤ ‖wedgeMatrix (Multiset.card s) M‖ := by
  obtain ⟨U, hU, hT⟩ := exists_unitary_upperTriangular n M
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  set T := Uᴴ * M * U
  have hroots : M.charpoly.roots = Finset.univ.val.map fun i => T i i := by
    have h1 : T.charpoly = M.charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
    rw [← h1, charpoly_of_isUpperTriangular T fun i j h => hT i j h, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hroots] at hs
  obtain ⟨t, ht, rfl⟩ := exists_le_of_le_map hs
  have hnd : t.Nodup := Multiset.nodup_of_le ht Finset.univ.nodup
  rw [Multiset.card_map, Multiset.map_map]
  have hT' : ‖wedgeMatrix (Multiset.card t) M‖ = ‖wedgeMatrix (Multiset.card t) T‖ := by
    have := wedge_unitary_conj (Multiset.card t) (U := Uᴴ)
      (by rwa [conjTranspose_conjTranspose]) M
    rw [conjTranspose_conjTranspose] at this
    exact this.symm
  let I : Set.powersetCard (Fin n) (Multiset.card t) := ⟨⟨t, hnd⟩, rfl⟩
  have hI := norm_entry_le (wedgeMatrix (Multiset.card t) T) I I
  rw [wedgeMatrix_apply, det_of_isUpperTriangular, ← hT'] at hI
  · simp only [submatrix_apply] at hI
    rw [prod_ofFinEmbEquiv_symm I fun i => T i i, norm_prod] at hI
    exact hI
  · intro i j hij
    exact hT _ _ ((Set.powersetCard.ofFinEmbEquiv.symm I).strictMono hij)

theorem largest_le_norm_wedge {k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℂ) :
    largest k M ≤ ‖wedgeMatrix k M‖ := by
  obtain ⟨s, hs, hsk, h⟩ := exists_prod_norm_eq_largest hk M
  rw [← h, ← hsk]
  exact prod_norm_le_norm_wedge hs

lemma norm_wedge_diagonal_le {k : ℕ} {d : Fin n → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ I : Finset (Fin n), I.card = k → ∏ i ∈ I, ‖d i‖ ≤ C) :
    ‖wedgeMatrix k (diagonal d)‖ ≤ C := by
  rw [wedgeMatrix_diagonal, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hC]
  intro I
  rw [norm_prod]
  exact h I.val I.prop

/-- A bound of the compound of a unitarily diagonalized matrix. -/
lemma norm_wedge_conj_diagonal_le {k : ℕ} {U M : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1)
    {d : Fin n → ℂ} (hM : M = U * diagonal d * Uᴴ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ I : Finset (Fin n), I.card = k → ∏ i ∈ I, ‖d i‖ ≤ C) :
    ‖wedgeMatrix k M‖ ≤ C := by
  rw [hM, wedge_unitary_conj k hU]
  exact norm_wedge_diagonal_le hC h

lemma exists_unitary_diagonal {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧
      M = U * diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ := by
  refine ⟨hM.eigenvectorUnitary, ?_, ?_⟩
  · rw [← star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.prop
  · conv_lhs => rw [hM.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    rfl

theorem norm_wedge_le_largest {k : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    ‖wedgeMatrix k M‖ ≤ largest k M := by
  obtain ⟨U, hU, hd⟩ := exists_unitary_diagonal hM
  refine norm_wedge_conj_diagonal_le hU hd (largest_nonneg _ _) fun I hI => ?_
  have hs : I.val.map (fun i => (hM.eigenvalues i : ℂ)) ≤ M.charpoly.roots := by
    rw [hM.roots_charpoly_eq_eigenvalues]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ I))
  have h := prod_norm_le_largest hs
  rw [Multiset.card_map, Finset.card_val, hI, Multiset.map_map] at h
  exact h

theorem norm_wedge_eq_largest {k : ℕ} (hk : k ≤ n) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) : ‖wedgeMatrix k M‖ = largest k M :=
  le_antisymm (norm_wedge_le_largest hM) (largest_le_norm_wedge hk M)

lemma singular_eq (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : singular k M = ‖wedgeMatrix k M‖ :=
  (norm_wedgeMatrix k M).symm

lemma singular_nonneg (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ singular k M := by
  rw [singular_eq]
  exact norm_nonneg _

/-- The product of all singular values is the modulus of the determinant. -/
lemma singular_self (M : Matrix (Fin n) (Fin n) ℂ) : singular n M = ‖M.det‖ := by
  have h := wedge_conjTranspose_mul_self n M
  rw [norm_wedge_eq_largest le_rfl (isHermitian_conjTranspose_mul_self M), largest_self, det_mul,
    det_conjTranspose, norm_mul, norm_star] at h
  rw [singular_eq]
  exact ((mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp h).symm

end SectorialProduct
