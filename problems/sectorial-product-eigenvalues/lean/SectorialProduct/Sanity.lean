import SectorialProduct.Main

set_option autoImplicit false

/-!
# Checks of the definitions

* `sector_iff`: `Sector α A` is the inclusion of the numerical range (unit vectors) in the sector.
* `hermitianPart_eq_realPart`: `hermitianPart A` is `ℜ A` of Mathlib.
* `Sector.posDef`, `sector_of_posDef`, `sector_zero_iff`: sectorial matrices have a positive
  definite Hermitian part; the sector of half-angle `0` is the class of positive definite matrices.
* `roots_hermitianPart_mul`: the eigenvalues of `Re A * Re B` are positive, so `largest` and
  `smallest` of this matrix are products of eigenvalues.
* `length_moduli`, `exists_prod_norm_eq_largest`, `prod_norm_le_largest`, `smallest_attained`,
  `smallest_le_prod_norm`: `largest` and `smallest` are the extreme products of `k` moduli of
  eigenvalues (the last one for invertible matrices).
* `prod_norm_le`, `le_prod_norm`: the first two items of the statement for any `k` eigenvalues.
* `one_notMem_lowerConstants`, `one_notMem_lowerConstants_of_pos`: `largest` in place of `smallest`
  in the second item is false if one of the angles is positive.
* `singular_one`, `largest_zero`: one singular value is the operator norm, the empty product is `1`.
* `exists_sector`, `statement_witness`: the classes of matrices and of constants are inhabited.
-/

namespace SectorialProduct

open Matrix Real
open scoped Matrix.Norms.L2Operator ComplexStarModule ComplexOrder

variable {n : ℕ} {α β : ℝ} {A B : Matrix (Fin n) (Fin n) ℂ}

lemma form_smul (A : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (x : Fin n → ℂ) :
    star ((c : ℂ) • x) ⬝ᵥ A *ᵥ ((c : ℂ) • x) = ((c * c : ℝ) : ℂ) * (star x ⬝ᵥ A *ᵥ x) := by
  rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- `Sector α A` says that the numerical range `{x⋆ A x : x⋆ x = 1}` is contained in the sector
`{z : Re z > 0, |Im z| ≤ Re z * tan α}`. -/
theorem sector_iff (α : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : Sector α A ↔
    {z | ∃ x : Fin n → ℂ, star x ⬝ᵥ x = 1 ∧ z = star x ⬝ᵥ A *ᵥ x} ⊆
      {z : ℂ | 0 < z.re ∧ |z.im| ≤ z.re * tan α} := by
  constructor
  · rintro h z ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    exact ⟨(h x hx0).1, by rw [mul_comm]; exact (h x hx0).2⟩
  · intro h x hx
    have hpos : 0 < ∑ i, Complex.normSq (x i) := by
      obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
      exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj)
        (Finset.single_le_sum (f := fun i => Complex.normSq (x i))
          (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ j))
    have hself : star x ⬝ᵥ x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
      rw [dotProduct, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Pi.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]
    set s := ∑ i, Complex.normSq (x i)
    have hcc : (√s)⁻¹ * (√s)⁻¹ = s⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hpos.le]
    have h1 : star ((((√s)⁻¹ : ℝ) : ℂ) • x) ⬝ᵥ ((((√s)⁻¹ : ℝ) : ℂ) • x) = 1 := by
      have h0 := form_smul (1 : Matrix (Fin n) (Fin n) ℂ) (√s)⁻¹ x
      rw [one_mulVec, one_mulVec, hself, hcc, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
        Complex.ofReal_one] at h0
      exact h0
    obtain ⟨a, b⟩ := h ⟨(((√s)⁻¹ : ℝ) : ℂ) • x, h1, rfl⟩
    rw [form_smul, hcc] at a b
    rw [Complex.re_ofReal_mul] at a b
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos), mul_assoc] at b
    refine ⟨(mul_pos_iff_of_pos_left (inv_pos.mpr hpos)).mp a, ?_⟩
    rw [mul_comm (tan α)]
    exact le_of_mul_le_mul_left b (inv_pos.mpr hpos)

lemma hermitianPart_eq_realPart (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianPart A = (ℜ A : Matrix (Fin n) (Fin n) ℂ) := by
  rw [realPart_apply_coe, hermitianPart, star_eq_conjTranspose]
  ext i j
  simp
  ring

lemma Sector.posDef (hA : Sector α A) : (hermitianPart A).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hermitianPart_isHermitian A) fun x hx => ?_
  rw [form_hermitianPart]
  exact Complex.zero_lt_real.mpr (hA x hx).1

lemma sector_of_posDef (ht : 0 ≤ tan α) (hA : A.PosDef) : Sector α A := by
  intro x hx
  have h := hA.dotProduct_mulVec_pos hx
  obtain ⟨h1, h2⟩ := Complex.pos_iff.mp h
  refine ⟨h1, ?_⟩
  rw [← h2, abs_zero]
  exact mul_nonneg ht h1.le

lemma sector_zero_iff : Sector 0 A ↔ A.PosDef := by
  refine ⟨fun h => ?_, fun h => sector_of_posDef (by rw [tan_zero]) h⟩
  obtain ⟨S, V, l, hS, -, -, -, hl, hA⟩ := h.exists_factor
  have hl0 : ∀ i, l i = 0 := fun i => by
    have := hl i
    rw [tan_zero] at this
    exact abs_nonpos_iff.mp this
  have hAH : A.IsHermitian := by
    rw [hA]
    refine isHermitian_conj hS ?_
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      Matrix.mul_assoc]
    congr 3
    ext i
    simp [hl0]
  have := h.posDef
  rwa [hermitianPart, hAH.eq, ← two_smul ℂ A, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero,
    one_smul] at this

/-- The eigenvalues of `Re A * Re B` are positive. -/
theorem roots_hermitianPart_mul (hA : Sector α A) (hB : Sector β B) :
    ∀ z ∈ (hermitianPart A * hermitianPart B).charpoly.roots, 0 < z := by
  obtain ⟨S, -, -, hS, hSS, hSd, -⟩ := hA.exists_factor
  obtain ⟨T, -, -, hT, hTT, hTd, -⟩ := hB.exists_factor
  have hc : (hermitianPart A * hermitianPart B).charpoly = ((T * S)ᴴ * (T * S)).charpoly := by
    rw [← hSS, ← hTT, conjTranspose_mul, hS, hT, Matrix.mul_assoc, charpoly_mul_comm]
    simp only [Matrix.mul_assoc]
  have hH := isHermitian_conjTranspose_mul_self (T * S)
  have hP := posSemidef_conjTranspose_mul_self (T * S)
  intro z hz
  rw [hc, hH.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at hz
  obtain ⟨i, -, rfl⟩ := hz
  have h0 : 0 ≤ hH.eigenvalues i := hP.eigenvalues_nonneg i
  have hne : hH.eigenvalues i ≠ 0 := by
    intro h
    have hdet := hH.det_eq_prod_eigenvalues
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h]; simp), det_mul, det_conjTranspose,
      det_mul] at hdet
    simp [hSd, hTd] at hdet
  exact Complex.zero_lt_real.mpr (lt_of_le_of_ne h0 hne.symm)

/-- The product of the `k` smallest moduli is the product of the moduli of some `k` eigenvalues. -/
theorem smallest_attained {k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ s ≤ M.charpoly.roots, Multiset.card s = k ∧ (s.map fun z => ‖z‖).prod = smallest k M := by
  have h : (((moduli M).drop (n - k) : List ℝ) : Multiset ℝ) ≤
      M.charpoly.roots.map fun z => ‖z‖ := by
    rw [← coe_moduli, Multiset.coe_le]
    exact (List.drop_sublist _ _).subperm
  obtain ⟨s, hs, hsk⟩ := exists_le_of_le_map h
  refine ⟨s, hs, ?_, ?_⟩
  · rw [← Multiset.card_map (fun z : ℂ => ‖z‖) s, hsk, Multiset.coe_card, List.length_drop,
      length_moduli]
    omega
  · rw [hsk, Multiset.prod_coe, smallest]

/-- The product of the moduli of any `k` eigenvalues is at least the product of the `k` smallest. -/
theorem smallest_le_prod_norm {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.det ≠ 0) {s : Multiset ℂ}
    (hs : s ≤ M.charpoly.roots) : smallest (Multiset.card s) M ≤ (s.map fun z => ‖z‖).prod := by
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hs
  have hcard : Multiset.card t = n - Multiset.card s := by
    have h := congrArg Multiset.card ht
    rw [← Multiset.card_map (fun z : ℂ => ‖z‖), ← coe_moduli, Multiset.coe_card, length_moduli,
      Multiset.card_add] at h
    omega
  have h1 := prod_norm_le_largest (M := M) (s := t) (by rw [ht]; exact Multiset.le_add_left _ _)
  rw [hcard] at h1
  have h2 : (s.map fun z => ‖z‖).prod * (t.map fun z => ‖z‖).prod = ‖M.det‖ := by
    rw [← Multiset.prod_add, ← Multiset.map_add, ← ht, ← coe_moduli, Multiset.prod_coe, prod_moduli]
  have h3 := largest_mul_smallest (Multiset.card s) M
  have hpos : 0 < ‖M.det‖ := norm_pos_iff.mpr hM
  have hs0 : 0 ≤ (s.map fun z => ‖z‖).prod := Multiset.prod_nonneg fun x hx => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_nonneg z
  have hl : 0 < largest (n - Multiset.card s) M := by
    refine lt_of_le_of_ne (largest_nonneg _ _) fun h => ?_
    rw [← h, zero_mul] at h3
    exact hpos.ne h3
  refine le_of_mul_le_mul_left ?_ hl
  rw [h3, ← h2, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 hs0

/-- The first item for any `k` eigenvalues of `A * B` and one angle. -/
theorem prod_norm_le (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hA : Sector α A) (hB : Sector α B)
    {s : Multiset ℂ} (hs : s ≤ (A * B).charpoly.roots) :
    (s.map fun z => ‖z‖).prod ≤ (cos α)⁻¹ ^ (2 * Multiset.card s) *
      largest (Multiset.card s) (hermitianPart A * hermitianPart B) := by
  have hk : Multiset.card s ≤ n := by
    have h := Multiset.card_le_card hs
    rwa [← Multiset.card_map (fun z : ℂ => ‖z‖) (A * B).charpoly.roots, ← coe_moduli,
      Multiset.coe_card, length_moduli] at h
  refine (prod_norm_le_largest hs).trans ?_
  have h := largest_le hα0 hα1 hα0 hα1 hk hA hB
  rwa [mul_inv, ← sq, ← pow_mul] at h

/-- The second item for any `k` eigenvalues of `A * B`. -/
theorem le_prod_norm (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2)
    (hA : Sector α A) (hB : Sector β B) {s : Multiset ℂ} (hs : s ≤ (A * B).charpoly.roots) :
    smallest (Multiset.card s) (hermitianPart A * hermitianPart B) ≤
      (s.map fun z => ‖z‖).prod := by
  refine (smallest_le hα0 hα1 hβ0 hβ1 hA hB).trans (smallest_le_prod_norm ?_ hs)
  rw [det_mul]
  exact mul_ne_zero hA.det_ne_zero hB.det_ne_zero

/-- The inequality of the second item fails for the `k` largest eigenvalues, `1 ≤ k < n`. -/
theorem one_notMem_lowerConstants (hα0 : 0 < α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β)
    (hβ1 : β < π / 2) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (1 : ℝ) ∉ LowerConstants (n := n) α β (largest k) := by
  intro h
  have h1 := lowerConstants_largest hα0.le hα1 hβ0 hβ1 hk hkn h
  have ha : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 (by linarith [pi_pos])
  have hb : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith [pi_pos])
  have h2 : ((1 + sin α) * (1 + sin β))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  linarith

/-- The same with one positive angle. -/
theorem one_notMem_lowerConstants_of_pos (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β)
    (hβ1 : β < π / 2) (hpos : 0 < α ∨ 0 < β) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (1 : ℝ) ∉ LowerConstants (n := n) α β (largest k) := by
  intro h
  have h1 := lowerConstants_largest hα0 hα1 hβ0 hβ1 hk hkn h
  have ha : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [pi_pos])
  have hb : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith [pi_pos])
  have h2 : 1 < (1 + sin α) * (1 + sin β) := by
    rcases hpos with h | h
    · nlinarith [sin_pos_of_pos_of_lt_pi h (by linarith [pi_pos])]
    · nlinarith [sin_pos_of_pos_of_lt_pi h (by linarith [pi_pos])]
  linarith [inv_lt_one_of_one_lt₀ h2]

lemma largest_zero (M : Matrix (Fin n) (Fin n) ℂ) : largest 0 M = 1 := by simp [largest]

lemma smallest_zero (M : Matrix (Fin n) (Fin n) ℂ) : smallest 0 M = 1 := by
  rw [smallest, Nat.sub_zero, List.drop_of_length_le (length_moduli M).le, List.prod_nil]

/-- The largest singular value is the operator norm. -/
lemma singular_one [NeZero n] (M : Matrix (Fin n) (Fin n) ℂ) : singular 1 M = ‖M‖ := by
  refine le_antisymm ?_ ?_
  · rw [singular_eq]
    simpa using norm_wedge_le_pow 1 M
  · have hH := isHermitian_conjTranspose_mul_self M
    obtain ⟨U, hU, hd⟩ := exists_unitary_diagonal hH
    have h1 : ‖Mᴴ * M‖ = ‖diagonal fun i => (hH.eigenvalues i : ℂ)‖ := by
      conv_lhs => rw [hd]
      exact norm_unitary_conj hU
    have h2 : ‖diagonal fun i => (hH.eigenvalues i : ℂ)‖ ≤ largest 1 (Mᴴ * M) := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (largest_nonneg _ _)]
      intro i
      have hs : ({(hH.eigenvalues i : ℂ)} : Multiset ℂ) ≤ (Mᴴ * M).charpoly.roots := by
        rw [Multiset.singleton_le, hH.roots_charpoly_eq_eigenvalues]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      simpa using prod_norm_le_largest hs
    have h3 : ‖M‖ * ‖M‖ ≤ singular 1 M * singular 1 M := by
      rw [← l2_opNorm_conjTranspose_mul_self, h1, singular_eq, ← wedge_conjTranspose_mul_self,
        norm_wedge_eq_largest NeZero.one_le hH]
      exact h2
    exact (mul_self_le_mul_self_iff (norm_nonneg _) (singular_nonneg _ _)).mpr h3

/-- Sectorial matrices exist for all sizes and angles; for `α > 0` and `n ≥ 1` there are sectorial
matrices that are not Hermitian. -/
theorem exists_sector (hα0 : 0 ≤ α) (hα1 : α < π / 2) (n : ℕ) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, Sector α A ∧ (0 < α → 1 ≤ n → ¬ A.IsHermitian) := by
  refine ⟨scalarMatrix n (tan α), sector_scalarMatrix (abs_of_nonneg (tan_nonneg' hα0 hα1)).le,
    fun h hn hH => ?_⟩
  have h1 := hermitianPart_scalarMatrix (n := n) (tan α)
  rw [hermitianPart, hH.eq, ← two_smul ℂ, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero,
    one_smul] at h1
  have h2 := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
  rw [scalarMatrix, diagonal_apply_eq, one_apply_eq] at h2
  have h3 := congrArg Complex.im h2
  simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at h3
  exact (tan_pos_of_pos_of_lt_pi_div_two h hα1).ne' h3

/-- The hypotheses of the statement are satisfiable, all of them by one object. -/
theorem statement_witness :
    ∃ (n k : ℕ) (α β : ℝ) (_ : 0 ≤ α) (_ : α < π / 2) (_ : 0 ≤ β) (_ : β < π / 2) (_ : k ≤ n),
      (∃ (_ : 1 ≤ k) (_ : k < n),
        (∃ (c : ℝ) (_ : c ∈ LowerConstants (n := n) α β (largest k)), True) ∧
        (∃ (c : ℝ) (_ : c ∈ UpperConstants (n := n) α β (smallest k)), True) ∧
        ∃ (_ : 0 < α ∨ 0 < β) (c : ℝ) (_ : c ∈ LowerConstants (n := n) α β (singular k)), True) ∧
      ∃ (_ : n = 2) (_ : k = 1), True := by
  have h1 : 0 < π / 4 := by linarith [pi_pos]
  have h2 : π / 4 < π / 2 := by linarith [pi_pos]
  have h3 : (0 : ℝ) < π / 2 := by linarith [pi_pos]
  refine ⟨2, 1, π / 4, 0, h1.le, h2, le_rfl, h3, one_le_two,
    ⟨le_rfl, one_lt_two, ⟨_, (sharp_two h1.le h2 le_rfl h3).1.1, trivial⟩,
      ⟨_, (sharp_two h1.le h2 le_rfl h3).2.1, trivial⟩, Or.inl h1, 0, ?_, trivial⟩,
    rfl, rfl, trivial⟩
  intro A B _ _
  rw [zero_mul]
  exact singular_nonneg _ _

end SectorialProduct
