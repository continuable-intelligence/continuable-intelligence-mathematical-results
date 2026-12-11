import SectorialProduct.Congruence

set_option autoImplicit false

/-!
# The reverse comparison of the largest eigenvalues

If `A` and `B` are upper triangular, then `A * B` has the eigenvalues `A i i * B i i`. After scaling
the diagonals to modulus one, the entries of the Hermitian parts are at most `sin α` and `sin β` off
the diagonal.
-/

namespace SectorialProduct

open Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n : ℕ} {α β : ℝ}

/-! ## Entries of a triangular sectorial matrix with unimodular diagonal -/

lemma exists_phase (w : ℂ) : ∃ u : ℂ, Complex.normSq u = 1 ∧ (w * u).re = ‖w‖ := by
  by_cases hw : w = 0
  · exact ⟨1, by simp, by simp [hw]⟩
  · have h : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    refine ⟨(starRingEnd ℂ) w / (‖w‖ : ℂ), ?_, ?_⟩
    · rw [Complex.normSq_eq_norm_sq, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm,
        div_self h, one_pow]
    · rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div,
        Complex.ofReal_re, sq, mul_div_assoc, div_self h, mul_one]

/-- The `2 × 2` principal block: `|c|² ≤ 4 Re (κ a) Re (κ d)` if the rotation by `κ` keeps the form
in the right half-plane. -/
lemma normSq_entry_le {a d c κ : ℂ} (hκ : ‖κ‖ = 1)
    (h : ∀ u v : ℂ, 0 ≤ (κ * (a * Complex.normSq u + d * Complex.normSq v +
      c * ((starRingEnd ℂ) u * v))).re) :
    ‖c‖ ^ 2 ≤ 4 * (κ * a).re * (κ * d).re := by
  obtain ⟨w, hw, hwc⟩ := exists_phase (κ * c)
  rw [norm_mul, hκ, one_mul] at hwc
  have hq : ∀ t : ℝ, 0 ≤ (κ * d).re * (t * t) + ‖c‖ * t + (κ * a).re := by
    intro t
    have h1 := h 1 (t * w)
    have e : κ * (a * Complex.normSq 1 + d * Complex.normSq (t * w) +
        c * ((starRingEnd ℂ) 1 * (t * w))) =
        κ * a + ((t * t : ℝ) : ℂ) * (κ * d) + (t : ℂ) * (κ * c * w) := by
      rw [Complex.normSq_mul, hw, Complex.normSq_ofReal, map_one, map_one]
      push_cast
      ring
    rw [e, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hwc] at h1
    linarith
  have hdisc := discrim_le_zero hq
  rw [discrim] at hdisc
  linarith

lemma entry_le {A : Matrix (Fin n) (Fin n) ℂ} (h0 : 0 ≤ α) (h1 : α < π / 2) (hA : Sector α A)
    {i j : Fin n} (hji : A j i = 0) (hi : ‖A i i‖ = 1) (hj : ‖A j j‖ = 1) :
    ‖A i j‖ ≤ 2 * sin α := by
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hs : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hsc := sin_sq_add_cos_sq α
  have hform : ∀ u v : ℂ, 0 ≤ sin α * (A i i * Complex.normSq u + A j j * Complex.normSq v +
      A i j * ((starRingEnd ℂ) u * v)).re - cos α * |(A i i * Complex.normSq u +
      A j j * Complex.normSq v + A i j * ((starRingEnd ℂ) u * v)).im| := by
    intro u v
    set x : Fin n → ℂ := Pi.single i u + Pi.single j v
    have hAx : ∀ k, (A *ᵥ x) k = A k i * u + A k j * v := by
      intro k
      rw [mulVec_add, Pi.add_apply, mulVec_single, mulVec_single]
      simp
    have e : star x ⬝ᵥ A *ᵥ x = A i i * Complex.normSq u + A j j * Complex.normSq v +
        A i j * ((starRingEnd ℂ) u * v) := by
      rw [star_add, add_dotProduct, ← Pi.single_star, ← Pi.single_star, single_dotProduct,
        single_dotProduct, hAx, hAx, hji, Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_conj_mul_self, Complex.star_def]
      ring
    rw [← e]
    by_cases hx : x = 0
    · simp [hx]
    · have h2 := (hA x hx).2
      rw [tan_eq_sin_div_cos, div_mul_eq_mul_div, le_div_iff₀ hc] at h2
      linarith
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ‖A i j‖ ^ 2 ≤
      4 * (sin α * (A i i).re - σ * cos α * (A i i).im) *
        (sin α * (A j j).re - σ * cos α * (A j j).im) := by
    intro σ hσ
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hre : ∀ z : ℂ, (((⟨sin α, σ * cos α⟩ : ℂ)) * z).re =
        sin α * z.re - σ * cos α * z.im := fun z => by rw [Complex.mul_re]
    have hk : ‖(⟨sin α, σ * cos α⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      calc sin α * sin α + σ * cos α * (σ * cos α) = sin α ^ 2 + σ ^ 2 * cos α ^ 2 := by ring
        _ = 1 := by rw [hσ2, one_mul, hsc]
    have h3 := normSq_entry_le hk (a := A i i) (d := A j j) (c := A i j) fun u v => by
      rw [hre]
      have h4 := hform u v
      set f := A i i * Complex.normSq u + A j j * Complex.normSq v +
        A i j * ((starRingEnd ℂ) u * v)
      have h5 : σ * cos α * f.im ≤ cos α * |f.im| := by
        have : σ * f.im ≤ |f.im| := by
          rcases hσ with rfl | rfl
          · rw [one_mul]
            exact le_abs_self _
          · rw [neg_one_mul]
            exact neg_le_abs _
        nlinarith
      linarith
    rw [hre, hre] at h3
    exact h3
  have k1 := key 1 (Or.inl rfl)
  have k2 := key (-1) (Or.inr rfl)
  have sq1 : ∀ z : ℂ, ‖z‖ = 1 → z.re ^ 2 + z.im ^ 2 = 1 := fun z hz => by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    linarith
  have hi2 := sq1 _ hi
  have hj2 := sq1 _ hj
  set a1 := (A i i).re
  set a2 := (A i i).im
  set d1 := (A j j).re
  set d2 := (A j j).im
  set s := sin α
  set k := cos α
  set m := ‖A i j‖
  have hm : 0 ≤ m := norm_nonneg _
  have e1 : (s * a1 - 1 * k * a2) * (s * a1 - -1 * k * a2) = s ^ 2 - a2 ^ 2 := by
    have hk2 : k ^ 2 = 1 - s ^ 2 := by linarith
    have ha : a1 ^ 2 = 1 - a2 ^ 2 := by linarith
    calc (s * a1 - 1 * k * a2) * (s * a1 - -1 * k * a2) = s ^ 2 * a1 ^ 2 - k ^ 2 * a2 ^ 2 := by ring
      _ = _ := by rw [hk2, ha]; ring
  have e2 : (s * d1 - 1 * k * d2) * (s * d1 - -1 * k * d2) = s ^ 2 - d2 ^ 2 := by
    have hk2 : k ^ 2 = 1 - s ^ 2 := by linarith
    have hd : d1 ^ 2 = 1 - d2 ^ 2 := by linarith
    calc (s * d1 - 1 * k * d2) * (s * d1 - -1 * k * d2) = s ^ 2 * d1 ^ 2 - k ^ 2 * d2 ^ 2 := by ring
      _ = _ := by rw [hk2, hd]; ring
  -- the diagonal entries lie in the sector
  have hdiag : ∀ l, |(A l l).im| * k ≤ s * (A l l).re := by
    intro l
    have h2 := (hA (Pi.single l 1) (by
      intro h
      have := congrFun h l
      simp at this)).2
    rw [tan_eq_sin_div_cos, div_mul_eq_mul_div, le_div_iff₀ hc] at h2
    simpa using h2
  have hnn : 0 ≤ s ^ 2 - a2 ^ 2 := by
    rw [← e1]
    have h2 := hdiag i
    have h3 := le_abs_self a2
    have h4 := neg_le_abs a2
    refine mul_nonneg ?_ ?_ <;> nlinarith
  have hprod : m ^ 2 * m ^ 2 ≤ 16 * ((s ^ 2 - a2 ^ 2) * (s ^ 2 - d2 ^ 2)) := by
    have h2 := mul_le_mul k1 k2 (sq_nonneg m) (le_trans (sq_nonneg m) k1)
    refine h2.trans (le_of_eq ?_)
    rw [← e1, ← e2]
    ring
  have hfin : (m ^ 2) ^ 2 ≤ ((2 * s) ^ 2) ^ 2 := by
    have h2 : (s ^ 2 - a2 ^ 2) * (s ^ 2 - d2 ^ 2) ≤ s ^ 2 * s ^ 2 := by
      calc (s ^ 2 - a2 ^ 2) * (s ^ 2 - d2 ^ 2) ≤ (s ^ 2 - a2 ^ 2) * s ^ 2 :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg d2]) hnn
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg a2]) (sq_nonneg s)
    nlinarith
  have h3 : m ^ 2 ≤ (2 * s) ^ 2 := le_of_sq_le_sq hfin (sq_nonneg _)
  exact le_of_sq_le_sq h3 (by linarith)

/-! ## The norm of the Hermitian part -/

/-- Off-diagonal entries at most `s` and diagonal entries at most `1`. -/
lemma re_form_le {H : Matrix (Fin n) (Fin n) ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ i, ‖H i i‖ ≤ 1) (ho : ∀ i j, i ≠ j → ‖H i j‖ ≤ s) (x : Fin n → ℂ) :
    (star x ⬝ᵥ H *ᵥ x).re ≤ (1 + (n - 1) * s) * ∑ i, ‖x i‖ ^ 2 := by
  have hH : ∀ i j, ‖H i j‖ ≤ (if i = j then 1 - s else 0) + s := by
    intro i j
    by_cases h : i = j
    · subst h
      simpa using hd i
    · simpa [h] using ho i j h
  have hcs : (∑ i, ‖x i‖) ^ 2 ≤ n * ∑ i, ‖x i‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖x i‖)
    simpa using this
  calc (star x ⬝ᵥ H *ᵥ x).re ≤ ‖star x ⬝ᵥ H *ᵥ x‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖x i‖ * (((if i = j then 1 - s else 0) + s) * ‖x j‖) := by
      rw [dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Pi.star_apply, norm_star, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hH i j) (norm_nonneg _)
    _ = (1 - s) * ∑ i, ‖x i‖ ^ 2 + s * (∑ i, ‖x i‖) ^ 2 := by
      have h1 : ∀ i, ∑ j, ‖x i‖ * (((if i = j then 1 - s else 0) + s) * ‖x j‖) =
          (1 - s) * ‖x i‖ ^ 2 + s * ‖x i‖ * ∑ j, ‖x j‖ := by
        intro i
        simp only [add_mul, mul_add, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ => by ring
      simp only [h1, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hcs hs]

/-- The compounds of a positive definite matrix with a bounded form. -/
lemma norm_wedge_le_of_form {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (h0 : ∀ x : Fin n → ℂ, 0 ≤ (star x ⬝ᵥ H *ᵥ x).re) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : Fin n → ℂ, (star x ⬝ᵥ H *ᵥ x).re ≤ C * ∑ i, ‖x i‖ ^ 2) (k : ℕ) :
    ‖wedgeMatrix k H‖ ≤ C ^ k := by
  obtain ⟨U, hU, hd⟩ := exists_unitary_diagonal hH
  have hμ : ∀ j, ‖(hH.eigenvalues j : ℂ)‖ ≤ C := by
    intro j
    have h1 := form_column H U j
    have h2 : Uᴴ * H * U = diagonal fun i => (hH.eigenvalues i : ℂ) := by
      conv_lhs => rw [hd]
      rw [show Uᴴ * (U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) * U =
        (Uᴴ * U) * diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) by
          simp only [Matrix.mul_assoc], hU, Matrix.one_mul, Matrix.mul_one]
    rw [h2, diagonal_apply_eq] at h1
    have h3 := h0 fun i => U i j
    have h4 := h fun i => U i j
    rw [h1, Complex.ofReal_re] at h3 h4
    have h5 : ∑ i, ‖U i j‖ ^ 2 = 1 := by
      have h6 := congrFun (congrFun hU j) j
      rw [mul_apply, one_apply_eq] at h6
      have h7 : ((∑ i, ‖U i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← h6]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      exact_mod_cast h7
    rw [h5, mul_one] at h4
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h3]
    exact h4
  refine norm_wedge_conj_diagonal_le hU hd (pow_nonneg hC k) fun I hI => ?_
  calc ∏ i ∈ I, ‖(hH.eigenvalues i : ℂ)‖ ≤ ∏ _i ∈ I, C :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hμ i
    _ = C ^ k := by rw [Finset.prod_const, hI]

lemma Sector.re_form_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : Sector α A) (x : Fin n → ℂ) :
    0 ≤ (star x ⬝ᵥ A *ᵥ x).re := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (hA x hx).1.le

/-- Compounds of the Hermitian part of a triangular sectorial matrix with unimodular diagonal. -/
theorem norm_wedge_hermitianPart_le {A : Matrix (Fin n) (Fin n) ℂ} (h0 : 0 ≤ α) (h1 : α < π / 2)
    (hA : Sector α A) (ht : ∀ i j, j < i → A i j = 0) (hd : ∀ i, ‖A i i‖ = 1) (k : ℕ)
    (hn : 1 ≤ n) : ‖wedgeMatrix k (hermitianPart A)‖ ≤ (1 + (n - 1) * sin α) ^ k := by
  have hs : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hn1 : (0 : ℝ) ≤ n - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hentry : ∀ i j, hermitianPart A i j = (1 / 2 : ℂ) * (A i j + star (A j i)) := fun i j => rfl
  refine norm_wedge_le_of_form (hermitianPart_isHermitian A) (fun x => ?_) (by positivity)
    (fun x => re_form_le hs (fun i => ?_) (fun i j hij => ?_) x) k
  · rw [form_hermitianPart, Complex.ofReal_re]
    exact hA.re_form_nonneg x
  · rw [hentry, norm_mul]
    have := norm_add_le (A i i) (star (A i i))
    rw [norm_star, hd i] at this
    norm_num at this ⊢
    linarith
  · rw [hentry, norm_mul]
    rcases lt_or_gt_of_ne hij with h | h
    · have := entry_le h0 h1 hA (ht j i h) (hd i) (hd j)
      rw [ht j i h, star_zero, add_zero]
      norm_num
      linarith
    · have := entry_le h0 h1 hA (ht i j h) (hd j) (hd i)
      rw [ht i j h, zero_add, norm_star]
      norm_num
      linarith

/-! ## The comparison -/

/-- A triangular sectorial matrix with the diagonal scaled to modulus one. -/
lemma Sector.exists_scaled {A : Matrix (Fin n) (Fin n) ℂ} (hA : Sector α A)
    (ht : ∀ i j, j < i → A i j = 0) :
    ∃ A1 : Matrix (Fin n) (Fin n) ℂ, Sector α A1 ∧ (∀ i j, j < i → A1 i j = 0) ∧
      (∀ i, ‖A1 i i‖ = 1) ∧
      hermitianPart A = diagonal (fun i => ((√‖A i i‖ : ℝ) : ℂ)) * hermitianPart A1 *
        diagonal (fun i => ((√‖A i i‖ : ℝ) : ℂ)) := by
  have hpos : ∀ i, 0 < ‖A i i‖ := fun i => norm_pos_iff.mpr fun h => by
    have := hA.diag_pos i
    rw [h] at this
    simp at this
  have hsq : ∀ i, 0 < √‖A i i‖ := fun i => Real.sqrt_pos.mpr (hpos i)
  set D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => ((√‖A i i‖ : ℝ) : ℂ)
  set E : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => (((√‖A i i‖)⁻¹ : ℝ) : ℂ)
  have hED : E * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hsq i).ne', Complex.ofReal_one]
  have hDE : D * E = 1 := mul_eq_one_comm.mp hED
  have hEH : Eᴴ = E := by
    rw [diagonal_conjTranspose]
    congr 1
    ext i
    simp
  have hDH : Dᴴ = D := by
    rw [diagonal_conjTranspose]
    congr 1
    ext i
    simp
  have hentry : ∀ i j, (E * A * Eᴴ) i j =
      (((√‖A i i‖)⁻¹ : ℝ) : ℂ) * A i j * (((√‖A j j‖)⁻¹ : ℝ) : ℂ) := by
    intro i j
    rw [hEH, mul_diagonal, diagonal_mul]
  refine ⟨E * A * Eᴴ, hA.congr hED, fun i j hij => ?_, fun i => ?_, ?_⟩
  · rw [hentry, ht i j hij, mul_zero, zero_mul]
  · rw [hentry, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hsq i)), mul_right_comm, ← mul_inv, Real.mul_self_sqrt (hpos i).le,
      inv_mul_cancel₀ (hpos i).ne']
  · have h1 := hermitianPart_congr (E * A * Eᴴ) D
    rw [hDH, hEH, show D * (E * A * E) * D = (D * E) * A * (E * D) by
      simp only [Matrix.mul_assoc], hDE, hED, Matrix.one_mul, Matrix.mul_one] at h1
    rw [hEH]
    exact h1

/-- The comparison for triangular matrices. -/
lemma largest_triangular_le (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2)
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : Sector α A) (hB : Sector β B)
    (hAt : ∀ i j, j < i → A i j = 0) (hBt : ∀ i j, j < i → B i j = 0) {k : ℕ} (hk : k ≤ n)
    (hn : 1 ≤ n) :
    largest k (hermitianPart A * hermitianPart B) ≤ sineFactor n α β ^ k * largest k (A * B) := by
  obtain ⟨A1, hA1, hA1t, hA1d, hHA⟩ := hA.exists_scaled hAt
  obtain ⟨B1, hB1, hB1t, hB1d, hHB⟩ := hB.exists_scaled hBt
  set D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => ((√‖A i i‖ : ℝ) : ℂ)
  set E : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => ((√‖B i i‖ : ℝ) : ℂ)
  have hroots : (A * B).charpoly.roots = Finset.univ.val.map fun i => A i i * B i i := by
    have hT : ∀ i j, j < i → (A * B) i j = 0 := by
      intro i j hij
      rw [mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rcases lt_or_ge l i with h | h
      · rw [hAt i l h, zero_mul]
      · rw [hBt l j (hij.trans_le h), mul_zero]
    have hdiag : ∀ i, (A * B) i i = A i i * B i i := by
      intro i
      rw [mul_apply, Finset.sum_eq_single i]
      · intro l _ hl
        rcases lt_or_gt_of_ne hl with h | h
        · rw [hAt i l h, zero_mul]
        · rw [hBt l i h, mul_zero]
      · simp
    rw [charpoly_of_isUpperTriangular (A * B) fun i j h => hT i j h, Polynomial.roots_prod]
    · simp only [hdiag, Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hDE : ‖wedgeMatrix k (D * E)‖ * ‖wedgeMatrix k (D * E)‖ ≤ largest k (A * B) := by
    have h1 : ‖wedgeMatrix k (D * E)‖ ≤ √(largest k (A * B)) := by
      rw [diagonal_mul_diagonal]
      refine norm_wedge_diagonal_le (Real.sqrt_nonneg _) fun I hI => ?_
      have hs : I.val.map (fun i => A i i * B i i) ≤ (A * B).charpoly.roots := by
        rw [hroots]
        exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ I))
      have h2 := prod_norm_le_largest hs
      rw [Multiset.card_map, Finset.card_val, hI, Multiset.map_map] at h2
      refine Real.le_sqrt_of_sq_le ?_
      refine le_of_eq_of_le ?_ h2
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _), Function.comp_apply, norm_mul]
    calc _ ≤ √(largest k (A * B)) * √(largest k (A * B)) :=
          mul_le_mul h1 h1 (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (largest_nonneg _ _)
  have hED : E * D = D * E := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    ext i
    ring
  have hc : (hermitianPart A * hermitianPart B).charpoly =
      ((D * E) * hermitianPart A1 * (D * E) * hermitianPart B1).charpoly := by
    rw [hHA, hHB, show D * hermitianPart A1 * D * (E * hermitianPart B1 * E) =
      (D * hermitianPart A1 * D * E * hermitianPart B1) * E by simp only [Matrix.mul_assoc],
      charpoly_mul_comm, show E * (D * hermitianPart A1 * D * E * hermitianPart B1) =
      (E * D) * hermitianPart A1 * (D * E) * hermitianPart B1 by simp only [Matrix.mul_assoc], hED]
  have hwA := norm_wedge_hermitianPart_le hα0 hα1 hA1 hA1t hA1d k hn
  have hwB := norm_wedge_hermitianPart_le hβ0 hβ1 hB1 hB1t hB1d k hn
  rw [largest_congr hc]
  calc largest k ((D * E) * hermitianPart A1 * (D * E) * hermitianPart B1) ≤
        ‖wedgeMatrix k ((D * E) * hermitianPart A1 * (D * E) * hermitianPart B1)‖ :=
        largest_le_norm_wedge hk _
    _ ≤ ‖wedgeMatrix k (D * E)‖ * ‖wedgeMatrix k (hermitianPart A1)‖ * ‖wedgeMatrix k (D * E)‖ *
          ‖wedgeMatrix k (hermitianPart B1)‖ := by
        refine (wedge_mul_le k _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (wedge_mul_le k _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact wedge_mul_le k _ _
    _ = (‖wedgeMatrix k (hermitianPart A1)‖ * ‖wedgeMatrix k (hermitianPart B1)‖) *
          (‖wedgeMatrix k (D * E)‖ * ‖wedgeMatrix k (D * E)‖) := by ring
    _ ≤ sineFactor n α β ^ k * largest k (A * B) := by
        rw [sineFactor, mul_pow]
        exact mul_le_mul (mul_le_mul hwA hwB (norm_nonneg _) (le_trans (norm_nonneg _) hwA)) hDE
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (le_trans (norm_nonneg _) hwA) (le_trans (norm_nonneg _) hwB))

lemma sineFactor_pos (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2)
    (hn : 1 ≤ n) : 0 < sineFactor n α β := by
  have ha : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [pi_pos])
  have hb : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith [pi_pos])
  have hn1 : (0 : ℝ) ≤ n - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [sineFactor]
  positivity

/-- The reverse comparison of the `k` largest eigenvalues. -/
theorem largest_hermitianPart_le (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β)
    (hβ1 : β < π / 2) {A B : Matrix (Fin n) (Fin n) ℂ} (hA : Sector α A) (hB : Sector β B) {k : ℕ}
    (hk : k ≤ n) :
    largest k (hermitianPart A * hermitianPart B) ≤ sineFactor n α β ^ k * largest k (A * B) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : k = 0 := by omega
    simp [largest]
  obtain ⟨X, Y, hXY, hAt, hBt⟩ := exists_congr_upperTriangular n hA hB
  have hYX : Y * X = 1 := mul_eq_one_comm.mp hXY
  have hYX' : Yᴴ * Xᴴ = 1 := by rw [← conjTranspose_mul, hXY, conjTranspose_one]
  have hXY' : Xᴴ * Yᴴ = 1 := mul_eq_one_comm.mp hYX'
  have hB1 := hB.congr (X := Yᴴ) hYX'
  rw [conjTranspose_conjTranspose] at hB1
  have h := largest_triangular_le hα0 hα1 hβ0 hβ1 (hA.congr hXY) hB1 hAt hBt hk hn
  have hGB : hermitianPart (Yᴴ * B * Y) = Yᴴ * hermitianPart B * Y := by
    have := hermitianPart_congr B Yᴴ
    rwa [conjTranspose_conjTranspose] at this
  have hsim : ∀ M N : Matrix (Fin n) (Fin n) ℂ,
      ((X * M * Xᴴ) * (Yᴴ * N * Y)).charpoly = (M * N).charpoly := by
    intro M N
    rw [show (X * M * Xᴴ) * (Yᴴ * N * Y) = X * (M * (Xᴴ * Yᴴ) * N * Y) by
      simp only [Matrix.mul_assoc], hXY', Matrix.mul_one, charpoly_mul_comm,
      show M * N * Y * X = M * N * (Y * X) by simp only [Matrix.mul_assoc], hYX, Matrix.mul_one]
  rwa [hermitianPart_congr, hGB, largest_congr (hsim _ _), largest_congr (hsim _ _)] at h

end SectorialProduct
