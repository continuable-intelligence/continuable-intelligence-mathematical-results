import SectorialProduct.Sector

set_option autoImplicit false

/-!
# Direct sums of a `2 × 2` matrix and a diagonal matrix
-/

namespace SectorialProduct

open Matrix Real
open scoped Matrix.Norms.L2Operator

variable {n m : ℕ}

/-! ## Moduli of given eigenvalues -/

lemma moduli_eq {M : Matrix (Fin n) (Fin n) ℂ} {l : List ℝ} (hl : l.Pairwise (· ≥ ·))
    (h : (M.charpoly.roots.map fun z => ‖z‖) = (l : Multiset ℝ)) : moduli M = l := by
  refine List.Perm.eq_of_pairwise' (moduli_pairwise M) hl ?_
  rw [← Multiset.coe_eq_coe, coe_moduli, h]

lemma roots_diagonal (d : Fin n → ℂ) :
    (diagonal d).charpoly.roots = Finset.univ.val.map d := by
  rw [charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

lemma roots_fin_two {M : Matrix (Fin 2) (Fin 2) ℂ} {z w : ℂ} (ht : M.trace = z + w)
    (hd : M.det = z * w) : M.charpoly.roots = {z, w} := by
  have h : M.charpoly = (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C w) := by
    rw [charpoly_fin_two, ht, hd, Polynomial.C_add, Polynomial.C_mul]
    ring
  rw [h, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero z)
    (Polynomial.X_sub_C_ne_zero w)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-! ## The direct sum -/

/-- The direct sum of a `2 × 2` matrix and a diagonal matrix. -/
def pad (M : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin m → ℂ) :
    Matrix (Fin (2 + m)) (Fin (2 + m)) ℂ :=
  (fromBlocks M 0 0 (diagonal d)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

variable (M N : Matrix (Fin 2) (Fin 2) ℂ) (d e : Fin m → ℂ)

lemma pad_mul : pad M d * pad N e = pad (M * N) (fun i => d i * e i) := by
  rw [pad, pad, submatrix_mul_equiv, fromBlocks_multiply, diagonal_mul_diagonal]
  simp [pad]

lemma pad_conjTranspose : (pad M d)ᴴ = pad Mᴴ (fun i => star (d i)) := by
  rw [pad, pad, conjTranspose_submatrix, fromBlocks_conjTranspose, diagonal_conjTranspose]
  simp only [conjTranspose_zero]
  rfl

lemma pad_add : pad M d + pad N e = pad (M + N) (fun i => d i + e i) := by
  have h : fromBlocks (M + N) 0 0 (diagonal fun i => d i + e i) =
      fromBlocks M 0 0 (diagonal d) + fromBlocks N 0 0 (diagonal e) := by
    rw [fromBlocks_add, diagonal_add, add_zero, add_zero]
  rw [pad, pad, pad, h]
  rfl

lemma pad_smul (c : ℂ) : c • pad M d = pad (c • M) (fun i => c * d i) := by
  have h : fromBlocks (c • M) 0 0 (diagonal fun i => c * d i) =
      c • fromBlocks M 0 0 (diagonal d) := by
    rw [fromBlocks_smul, smul_zero, smul_zero, ← diagonal_smul]
    rfl
  rw [pad, pad, h]
  rfl

lemma pad_one : pad (m := m) 1 (fun _ => 1) = 1 := by
  rw [pad, diagonal_one, fromBlocks_one, submatrix_one_equiv]

lemma hermitianPart_pad (d : Fin m → ℝ) :
    hermitianPart (pad M fun i => (d i : ℂ)) = pad (hermitianPart M) fun i => (d i : ℂ) := by
  rw [hermitianPart, pad_conjTranspose, pad_add, pad_smul, hermitianPart]
  congr 1
  ext i
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

@[simp] lemma pad_cast_cast (i j : Fin 2) :
    pad M d (Fin.castAdd m i) (Fin.castAdd m j) = M i j := by
  simp [pad]

@[simp] lemma pad_cast_nat (i : Fin 2) (j : Fin m) :
    pad M d (Fin.castAdd m i) (Fin.natAdd 2 j) = 0 := by
  simp [pad]

@[simp] lemma pad_nat_cast (i : Fin m) (j : Fin 2) :
    pad M d (Fin.natAdd 2 i) (Fin.castAdd m j) = 0 := by
  simp [pad]

@[simp] lemma pad_nat_nat (i j : Fin m) :
    pad M d (Fin.natAdd 2 i) (Fin.natAdd 2 j) = diagonal d i j := by
  simp [pad]

lemma roots_pad : (pad M d).charpoly.roots = M.charpoly.roots + Finset.univ.val.map d := by
  have h : (pad M d).charpoly = M.charpoly * (diagonal d).charpoly := by
    rw [pad, ← charpoly_fromBlocks_zero₁₂ (M₁₁ := M) (M₂₁ := 0) (M₂₂ := diagonal d)]
    exact charpoly_reindex finSumFinEquiv _
  rw [h, Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero),
    roots_diagonal]

lemma form_pad (x : Fin (2 + m) → ℂ) :
    star x ⬝ᵥ pad M d *ᵥ x =
      star (fun i => x (Fin.castAdd m i)) ⬝ᵥ M *ᵥ (fun i => x (Fin.castAdd m i)) +
        ∑ i, d i * (star (x (Fin.natAdd 2 i)) * x (Fin.natAdd 2 i)) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Fin.sum_univ_add, pad_cast_cast, pad_cast_nat,
    pad_nat_cast, pad_nat_nat, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [diagonal_apply_eq]
    ring
  · intro j _ hj
    rw [diagonal_apply_ne _ hj.symm, zero_mul]
  · simp

variable {M}

lemma Sector.pad {α : ℝ} (hM : Sector α M) (ht : 0 ≤ tan α) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    Sector α (pad M fun i => (d i : ℂ)) := by
  intro x hx
  have hs : ∑ i, (d i : ℂ) * (star (x (Fin.natAdd 2 i)) * x (Fin.natAdd 2 i)) =
      ((∑ i, d i * Complex.normSq (x (Fin.natAdd 2 i)) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
  rw [form_pad, hs, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
  have hnn : ∀ i, 0 ≤ d i * Complex.normSq (x (Fin.natAdd 2 i)) := fun i =>
    mul_nonneg (hd i).le (Complex.normSq_nonneg _)
  have hs0 : 0 ≤ ∑ i, d i * Complex.normSq (x (Fin.natAdd 2 i)) :=
    Finset.sum_nonneg fun i _ => hnn i
  by_cases hu : (fun i => x (Fin.castAdd m i)) = 0
  · rw [hu]
    simp only [mulVec_zero, dotProduct_zero, Complex.zero_re, Complex.zero_im, abs_zero, zero_add]
    refine ⟨?_, mul_nonneg ht hs0⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin m, x (Fin.natAdd 2 j) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hx (funext fun i => ?_)
      refine Fin.addCases (fun i => congrFun hu i) (fun i => hcon i) i
    refine lt_of_lt_of_le (mul_pos (hd j) (Complex.normSq_pos.mpr hj))
      (Finset.single_le_sum (f := fun i => d i * Complex.normSq (x (Fin.natAdd 2 i)))
        (fun i _ => hnn i) (Finset.mem_univ j))
  · obtain ⟨h1, h2⟩ := hM _ hu
    refine ⟨by linarith, h2.trans ?_⟩
    rw [mul_add]
    exact le_add_of_nonneg_right (mul_nonneg ht hs0)

/-! ## The diagonal part used below: `p` ones and `q` copies of `δ` -/

/-- The vector `(1, …, 1, δ, …, δ)` with `p` ones and `q` copies of `δ`. -/
def tail (p q : ℕ) (δ : ℝ) : Fin (p + q) → ℝ := Fin.append (fun _ => 1) (fun _ => δ)

lemma tail_pos (p q : ℕ) {δ : ℝ} (hδ : 0 < δ) (i : Fin (p + q)) : 0 < tail p q δ i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [tail]
  · simpa [tail] using hδ

lemma map_tail (p q : ℕ) (δ : ℝ) : Finset.univ.val.map (tail p q δ) =
    ((List.replicate p 1 ++ List.replicate q δ : List ℝ) : Multiset ℝ) := by
  rw [Fin.univ_val_map, tail, List.ofFn_fin_append, List.ofFn_const, List.ofFn_const]

/-- The moduli of the eigenvalues of a direct sum with the tail `(1, …, 1, δ, …, δ)`. -/
lemma moduli_pad {p q : ℕ} {δ u v : ℝ} (hM : (M.charpoly.roots.map fun z => ‖z‖) = {u, v})
    (hu : u ≤ 1) (hv : v ≤ u) (hδv : δ ≤ v) (hδ : 0 < δ) :
    moduli (SectorialProduct.pad M fun i => (tail p q δ i : ℂ)) =
      List.replicate p 1 ++ u :: v :: List.replicate q δ := by
  refine moduli_eq ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ?_, ?_⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.mem_replicate]
      refine ⟨?_, ?_, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
      · rintro a (rfl | ⟨-, rfl⟩)
        · exact hv
        · exact hδv.trans hv
      · rintro a ⟨-, rfl⟩
        exact hδv
    · simp only [List.mem_cons, List.mem_replicate]
      rintro a ⟨-, rfl⟩ b (rfl | rfl | ⟨-, rfl⟩)
      · exact hu
      · exact hv.trans hu
      · exact (hδv.trans hv).trans hu
  · have h1 : (fun i => ‖((tail p q δ i : ℝ) : ℂ)‖) = tail p q δ := by
      ext i
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (tail_pos p q hδ i)]
    rw [roots_pad, Multiset.map_add, hM, Multiset.map_map]
    simp only [Function.comp_def, h1, map_tail]
    rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.cons_coe,
      Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add, Multiset.add_cons,
      Multiset.add_cons]

lemma largest_of_moduli {M : Matrix (Fin n) (Fin n) ℂ} {p q : ℕ} {δ u v : ℝ}
    (h : moduli M = List.replicate p 1 ++ u :: v :: List.replicate q δ) :
    largest (p + 1) M = u := by
  rw [largest, h, List.take_append]
  simp

lemma smallest_of_moduli {M : Matrix (Fin n) (Fin n) ℂ} {p q : ℕ} {δ u v : ℝ}
    (h : moduli M = List.replicate p 1 ++ u :: v :: List.replicate q δ) :
    smallest (q + 1) M = v * δ ^ q := by
  have hn : n - (q + 1) = p + 1 := by
    have := length_moduli M
    rw [h] at this
    simp at this
    omega
  rw [smallest, hn, h, List.drop_append]
  simp

/-- A minor of a direct sum whose tail begins with `p` ones. -/
lemma entry_le_singular (M : Matrix (Fin 2) (Fin 2) ℂ) {p q : ℕ} (d : Fin (p + q) → ℂ)
    (hd : ∀ j : Fin p, d (Fin.castAdd q j) = 1) :
    ‖M 0 1‖ ≤ singular (p + 1) (SectorialProduct.pad M d) := by
  have hmono : ∀ a : Fin 2, StrictMono (Fin.cons (Fin.castAdd (p + q) a)
      (fun j : Fin p => Fin.natAdd 2 (Fin.castAdd q j)) : Fin (p + 1) → Fin (2 + (p + q))) := by
    intro a i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun h => absurd h (lt_irrefl _)
    · intro _
      rw [Fin.cons_zero, Fin.cons_succ, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      omega
    · exact fun h => absurd h (Fin.not_lt_zero _)
    · intro h
      rw [Fin.succ_lt_succ_iff, Fin.lt_def] at h
      rw [Fin.cons_succ, Fin.cons_succ, Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd,
        Fin.val_castAdd, Fin.val_castAdd]
      omega
  have hminor := norm_minor_le (SectorialProduct.pad M d) (OrderEmbedding.ofStrictMono _ (hmono 0))
    (OrderEmbedding.ofStrictMono _ (hmono 1))
  have hsub : (SectorialProduct.pad M d).submatrix (OrderEmbedding.ofStrictMono _ (hmono 0))
      (OrderEmbedding.ofStrictMono _ (hmono 1)) =
      diagonal (Fin.cons (M 0 1) (fun _ => 1) : Fin (p + 1) → ℂ) := by
    ext i j
    rw [submatrix_apply, OrderEmbedding.coe_ofStrictMono, OrderEmbedding.coe_ofStrictMono]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp [(Fin.succ_ne_zero j).symm]
    · simp
    · rw [Fin.cons_succ, Fin.cons_succ, pad_nat_nat]
      by_cases h : i = j
      · subst h
        rw [diagonal_apply_eq, diagonal_apply_eq, hd, Fin.cons_succ]
      · rw [diagonal_apply_ne _ (fun h' => h (Fin.castAdd_injective _ _ h')),
          diagonal_apply_ne _ (fun h' => h (Fin.succ_injective _ h'))]
  rw [hsub, det_diagonal, Fin.prod_univ_succ] at hminor
  rw [singular_eq]
  simpa using hminor

end SectorialProduct
