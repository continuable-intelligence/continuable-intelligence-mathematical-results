import SeidelVolumeSampling.Spectra
import SeidelVolumeSampling.Ineq

/-!
# The bound `x_2 ≥ ((3 + √5)/6) y_2` for all positive spectra of four numbers
-/

set_option autoImplicit false

namespace SeidelVolumeSampling

open Matrix Finset

section Permutation

variable {n : ℕ}

theorem conj_apply (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (i j : Fin n) :
    conj V lam i j = ∑ l, V l i * lam l * V l j := by
  rw [conj, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [mul_diagonal, transpose_apply]

theorem conj_submatrix (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : conj (V.submatrix σ id) (lam ∘ σ) = conj V lam := by
  ext i j
  rw [conj_apply, conj_apply]
  exact Equiv.sum_comp σ fun l => V l i * lam l * V l j

theorem submatrix_mem {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : V.submatrix σ id ∈ orthogonalGroup (Fin n) ℝ := by
  refine (mem_orthogonalGroup_iff' (Fin n) ℝ).mpr ?_
  have h := conj_submatrix V (fun _ => 1) σ
  have h1 : diagonal (fun _ : Fin n => (1 : ℝ)) = 1 := diagonal_one
  have h2 : ((fun _ => 1) ∘ σ : Fin n → ℝ) = fun _ => 1 := rfl
  rw [conj, conj, h2, h1, Matrix.mul_one, Matrix.mul_one, transpose_mul_of_mem hV] at h
  exact h

theorem bestErrors_perm (k : ℕ) (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    bestErrors k lam ⊆ bestErrors k (lam ∘ σ) := by
  rintro r ⟨V, hV, rfl⟩
  exact ⟨V.submatrix σ id, submatrix_mem hV σ, by rw [conj_submatrix]⟩

theorem x_perm (k : ℕ) (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    x k (lam ∘ σ) = x k lam := by
  have h := bestErrors_perm k (lam ∘ σ) σ.symm
  have h1 : (lam ∘ σ) ∘ σ.symm = lam := by
    ext i
    simp
  rw [h1] at h
  exact congrArg sSup (h.antisymm (bestErrors_perm k lam σ))

theorem y_perm {k : ℕ} (hk : k < n) {lam : Fin n → ℝ} (h : ∀ i, 0 < lam i)
    (σ : Equiv.Perm (Fin n)) : y k (lam ∘ σ) = y k lam := by
  rw [← samplingMean_conj hk (submatrix_mem one_mem σ.symm) h, y, ← conj_one]
  congr 1
  rw [← conj_submatrix _ lam σ]
  congr 1
  ext i j
  change (1 : Matrix (Fin n) (Fin n) ℝ) i j = (1 : Matrix (Fin n) (Fin n) ℝ) (σ.symm (σ i)) j
  rw [Equiv.symm_apply_apply]

end Permutation

section Spectrum

variable {a b c d : ℝ}

/-- The numbers `1/a, 1/b, 1/c, 1/d`. -/
noncomputable def recip (a b c d : ℝ) : Fin 4 → ℝ := fun i => (![a, b, c, d] i)⁻¹

theorem recip_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∀ i, 0 < recip a b c d i := by
  intro i
  fin_cases i <;> simpa [recip]

theorem e_two (lam : Fin 4 → ℝ) : e 2 lam = lam 0 * lam 1 + lam 0 * lam 2 + lam 0 * lam 3 +
    lam 1 * lam 2 + lam 1 * lam 3 + lam 2 * lam 3 := by
  have h : powersetCard 2 (univ : Finset (Fin 4)) =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  rw [e, h]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  repeat rw [prod_pair (by decide)]
  ring

theorem e_three (lam : Fin 4 → ℝ) : e 3 lam = lam 0 * lam 1 * lam 2 + lam 0 * lam 1 * lam 3 +
    lam 0 * lam 2 * lam 3 + lam 1 * lam 2 * lam 3 := by
  have h : powersetCard 3 (univ : Finset (Fin 4)) =
      {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
  rw [e, h]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  repeat rw [prod_insert (by decide), prod_pair (by decide)]
  ring

theorem y_recip (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    y 2 (recip a b c d) = 3 * s1 a b c d / s2 a b c d := by
  rw [y_eq 2 (recip_pos ha hb hc hd), e_three, e_two]
  have h0 : recip a b c d 0 = a⁻¹ := rfl
  have h1 : recip a b c d 1 = b⁻¹ := rfl
  have h2 : recip a b c d 2 = c⁻¹ := rfl
  have h3 : recip a b c d 3 = d⁻¹ := rfl
  rw [h0, h1, h2, h3]
  have e1 : a⁻¹ * b⁻¹ * c⁻¹ + a⁻¹ * b⁻¹ * d⁻¹ + a⁻¹ * c⁻¹ * d⁻¹ + b⁻¹ * c⁻¹ * d⁻¹ =
      s1 a b c d / (a * b * c * d) := by
    unfold s1
    field_simp
    ring
  have e2 : a⁻¹ * b⁻¹ + a⁻¹ * c⁻¹ + a⁻¹ * d⁻¹ + b⁻¹ * c⁻¹ + b⁻¹ * d⁻¹ + c⁻¹ * d⁻¹ =
      s2 a b c d / (a * b * c * d) := by
    unfold s2
    field_simp
    ring
  have hs : 0 < s2 a b c d := by unfold s2; positivity
  have hp : 0 < a * b * c * d := by positivity
  rw [e1, e2, mul_div_assoc', div_div_div_cancel_right₀ hp.ne']
  norm_num

/-- The inverse of `conj V (recip a b c d)`. -/
theorem conj_recip_inv {V : Matrix (Fin 4) (Fin 4) ℝ} (hV : V ∈ orthogonalGroup (Fin 4) ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (conj V (recip a b c d))⁻¹ = conj V ![a, b, c, d] := by
  rw [conj_inv hV fun i => (recip_pos ha hb hc hd i).ne']
  congr 1
  ext i
  simp [recip]

/-- The orthogonal matrix of the route; `C² + S² = 1`. -/
noncomputable def frame (C S : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (√2)⁻¹ • !![1, -1, 0, 0; C, C, S, S; 0, 0, 1, -1; -S, -S, C, C]

theorem inv_sqrt_two_mul : (√2 : ℝ)⁻¹ * (√2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem frame_mem {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) : frame C S ∈ orthogonalGroup (Fin 4) ℝ := by
  refine (mem_orthogonalGroup_iff (Fin 4) ℝ).mpr ?_
  change frame C S * (frame C S)ᵀ = 1
  unfold frame
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul]
  ext i j
  rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem conj_frame_apply (C S : ℝ) (nu : Fin 4 → ℝ) (i j : Fin 4) :
    conj (frame C S) nu i j = 1 / 2 * ∑ l,
      !![1, -1, 0, 0; C, C, S, S; 0, 0, 1, -1; -S, -S, C, C] l i * nu l *
        !![1, -1, 0, 0; C, C, S, S; 0, 0, 1, -1; -S, -S, C, C] l j := by
  rw [conj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [frame, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← inv_sqrt_two_mul]
  ring

/-- If all six pairs satisfy the inequality, `x_2` is at least `G`. -/
theorem le_x_of_pairs (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {V : Matrix (Fin 4) (Fin 4) ℝ} (hV : V ∈ orthogonalGroup (Fin 4) ℝ) {G : ℝ}
    (h : ∀ i j, i ≠ j → G * (conj V ![a, b, c, d] i i * conj V ![a, b, c, d] j j -
      conj V ![a, b, c, d] i j * conj V ![a, b, c, d] j i) ≤
        conj V ![a, b, c, d] i i + conj V ![a, b, c, d] j j) :
    G ≤ x 2 (recip a b c d) := by
  have hp := recip_pos ha hb hc hd
  have hK := posDef_conj hV hp
  refine le_trans ?_ ((isGreatest_x (k := 2) (by norm_num) hp).2 ⟨V, hV, rfl⟩)
  obtain ⟨I, hI, hr⟩ := (isLeast_bestError (k := 2) (by norm_num) (conj V (recip a b c d))).1
  rw [← hr]
  have hcard : Iᶜ.card = 2 := by
    rw [card_compl, hI, Fintype.card_fin]
  obtain ⟨i, j, hij, he⟩ := card_eq_two.mp hcard
  have h1 := error_compl_pair hK hij
  have h2 := det_block_pos hK.inv {i, j}
  rw [det_block_pair _ hij] at h2
  rw [← he, compl_compl] at h1
  rw [conj_recip_inv hV ha hb hc hd] at h1 h2
  refine le_of_mul_le_mul_left ?_ h2
  rw [h1, mul_comm]
  exact h i j hij

theorem le_x_sorted {k : ℝ} (hd : 0 < d) (hcd : d ≤ c) (hbc : c ≤ b) (hab : b ≤ a)
    (h1 : 0.381 ≤ k) (h2 : k ≤ 0.382) (hk : k ^ 2 = 3 * k - 1) :
    s1 a b c d / (k * s2 a b c d) ≤ x 2 (recip a b c d) := by
  have hc : 0 < c := by linarith
  have hb : 0 < b := by linarith
  have ha : 0 < a := by linarith
  have hE : 0 < k * s2 a b c d := mul_pos (by linarith) (s2_pos hd hcd hbc hab)
  obtain ⟨p, hdp, hpb, hA, hB, hC⟩ := exists_split hd hcd hbc hab h1 h2 hk
  obtain ⟨t, ht0, ht1, hpt⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = b * t + d * (1 - t) := by
    rcases (hdp.trans hpb).eq_or_lt with h | h
    · exact ⟨1, zero_le_one, le_rfl, by linarith⟩
    · have hbd : 0 < b - d := by linarith
      refine ⟨(p - d) / (b - d), by apply div_nonneg <;> linarith, ?_, ?_⟩
      · rw [div_le_one hbd]
        linarith
      · field_simp
        ring
  have hCsq := Real.sq_sqrt ht0
  have hSsq := Real.sq_sqrt (sub_nonneg.mpr ht1)
  set C := √t
  set S := √(1 - t)
  have hV := frame_mem (C := C) (S := S) (by rw [hCsq, hSsq]; ring)
  have hA' : s1 a b c d / (k * s2 a b c d) * (p * a) ≤ p + a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hE]
    linarith
  have hB' : s1 a b c d / (k * s2 a b c d) * ((b + d - p) * c) ≤ b + d - p + c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hE]
    linarith
  have hC' : s1 a b c d / (k * s2 a b c d) *
      ((a * c + b * d + p * c + (b + d - p) * a) / 4) ≤ s1 a b c d / 2 := by
    have hs : 0 < s1 a b c d := by unfold s1; positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hE]
    nlinarith [mul_le_mul_of_nonneg_left hC hs.le]
  have hpq : (b - d) ^ 2 * (C ^ 2 * S ^ 2) = p * (b + d - p) - b * d := by
    rw [hCsq, hSsq, hpt]
    ring
  set G := s1 a b c d / (k * s2 a b c d)
  have hs1 : s1 a b c d = a + b + c + d := rfl
  rw [hs1] at hC'
  -- the entries
  have m00 : conj (frame C S) ![a, b, c, d] 0 0 = (p + a) / 2 := by
    rw [conj_frame_apply, Fin.sum_univ_four]
    simp
    linear_combination (b / 2) * hCsq + (d / 2) * hSsq - hpt / 2
  have m11 : conj (frame C S) ![a, b, c, d] 1 1 = (p + a) / 2 := by
    rw [conj_frame_apply, Fin.sum_univ_four]
    simp
    linear_combination (b / 2) * hCsq + (d / 2) * hSsq - hpt / 2
  have m01 : conj (frame C S) ![a, b, c, d] 0 1 = (p - a) / 2 := by
    rw [conj_frame_apply, Fin.sum_univ_four]
    simp
    linear_combination (b / 2) * hCsq + (d / 2) * hSsq - hpt / 2
  have m22 : conj (frame C S) ![a, b, c, d] 2 2 = (b + d - p + c) / 2 := by
    rw [conj_frame_apply, Fin.sum_univ_four]
    simp
    linear_combination (d / 2) * hCsq + (b / 2) * hSsq + hpt / 2
  have m33 : conj (frame C S) ![a, b, c, d] 3 3 = (b + d - p + c) / 2 := by
    rw [conj_frame_apply, Fin.sum_univ_four]
    simp
    linear_combination (d / 2) * hCsq + (b / 2) * hSsq + hpt / 2
  have m23 : conj (frame C S) ![a, b, c, d] 2 3 = (b + d - p - c) / 2 := by
    rw [conj_frame_apply, Fin.sum_univ_four]
    simp
    linear_combination (d / 2) * hCsq + (b / 2) * hSsq + hpt / 2
  have m02 : conj (frame C S) ![a, b, c, d] 0 2 = (b - d) * (C * S) / 2 := by
    rw [conj_frame_apply, Fin.sum_univ_four]
    simp
    ring
  have m03 : conj (frame C S) ![a, b, c, d] 0 3 = (b - d) * (C * S) / 2 := by
    rw [conj_frame_apply, Fin.sum_univ_four]
    simp
    ring
  have m12 : conj (frame C S) ![a, b, c, d] 1 2 = (b - d) * (C * S) / 2 := by
    rw [conj_frame_apply, Fin.sum_univ_four]
    simp
    ring
  have m13 : conj (frame C S) ![a, b, c, d] 1 3 = (b - d) * (C * S) / 2 := by
    rw [conj_frame_apply, Fin.sum_univ_four]
    simp
    ring
  have hsymm : ∀ i j, conj (frame C S) ![a, b, c, d] i j =
      conj (frame C S) ![a, b, c, d] j i := by
    intro i j
    rw [conj_apply, conj_apply]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hcross : G * ((p + a) / 2 * ((b + d - p + c) / 2) -
      (b - d) * (C * S) / 2 * ((b - d) * (C * S) / 2)) ≤ (p + a) / 2 + (b + d - p + c) / 2 := by
    have e1 : (p + a) / 2 * ((b + d - p + c) / 2) -
        (b - d) * (C * S) / 2 * ((b - d) * (C * S) / 2) =
          (a * c + b * d + p * c + (b + d - p) * a) / 4 := by
      linear_combination (-1 / 4) * hpq
    rw [e1]
    linarith
  have hfirst : G * ((p + a) / 2 * ((p + a) / 2) - (p - a) / 2 * ((p - a) / 2)) ≤
      (p + a) / 2 + (p + a) / 2 := by
    have e1 : (p + a) / 2 * ((p + a) / 2) - (p - a) / 2 * ((p - a) / 2) = p * a := by ring
    rw [e1]
    linarith
  have hsecond : G * ((b + d - p + c) / 2 * ((b + d - p + c) / 2) -
      (b + d - p - c) / 2 * ((b + d - p - c) / 2)) ≤
      (b + d - p + c) / 2 + (b + d - p + c) / 2 := by
    have e1 : (b + d - p + c) / 2 * ((b + d - p + c) / 2) -
      (b + d - p - c) / 2 * ((b + d - p - c) / 2) = (b + d - p) * c := by ring
    rw [e1]
    linarith
  have hlt : ∀ i j : Fin 4, i < j → G * (conj (frame C S) ![a, b, c, d] i i *
      conj (frame C S) ![a, b, c, d] j j - conj (frame C S) ![a, b, c, d] i j *
        conj (frame C S) ![a, b, c, d] j i) ≤
      conj (frame C S) ![a, b, c, d] i i + conj (frame C S) ![a, b, c, d] j j := by
    intro i j hij
    rw [hsymm j i]
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd hij (by decide)
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, m00, m11, m01]; exact hfirst)
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, m22, m33, m23]; exact hsecond)
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, m00, m11, m22, m33, m02, m03, m12,
          m13]; exact hcross)
  refine le_x_of_pairs ha hb hc hd hV fun i j hij => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · have := hlt j i h
    linarith

end Spectrum

/-- The number `(3 - √5)/2`. -/
noncomputable def kap : ℝ := (3 - √5) / 2

theorem kap_sq : kap ^ 2 = 3 * kap - 1 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold kap
  linear_combination this / 4

theorem kap_lower : 0.381 ≤ kap := by
  have : √5 ≤ 2.238 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  unfold kap
  linarith

theorem kap_upper : kap ≤ 0.382 := by
  have : 2.236 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  unfold kap
  linarith

/-- The lower bound of `x_2` for all positive spectra. -/
theorem y_le (lam : Fin 4 → ℝ) (h : ∀ i, 0 < lam i) : y 2 lam ≤ 3 * kap * x 2 lam := by
  let σ := Tuple.sort lam
  have hm := Tuple.monotone_sort lam
  have hr : lam ∘ σ = recip (lam (σ 0))⁻¹ (lam (σ 1))⁻¹ (lam (σ 2))⁻¹ (lam (σ 3))⁻¹ := by
    ext i
    fin_cases i <;> simp [recip]
  have hle : ∀ i j : Fin 4, i ≤ j → (lam (σ j))⁻¹ ≤ (lam (σ i))⁻¹ := fun i j hij =>
    (inv_le_inv₀ (h _) (h _)).mpr (hm hij)
  have hp : ∀ i, 0 < (lam (σ i))⁻¹ := fun i => inv_pos.mpr (h _)
  have hk : 0 < kap := lt_of_lt_of_le (by norm_num) kap_lower
  have h23 := hle 2 3 (by decide)
  have h12 := hle 1 2 (by decide)
  have h01 := hle 0 1 (by decide)
  have hx := le_x_sorted (hp 3) h23 h12 h01 kap_lower kap_upper kap_sq
  rw [← x_perm 2 lam σ, ← y_perm (by norm_num) h σ, hr, y_recip (hp 0) (hp 1) (hp 2) (hp 3)]
  have hs := s2_pos (hp 3) h23 h12 h01
  calc _ = 3 * kap * (s1 _ _ _ _ / (kap * s2 _ _ _ _)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

end SeidelVolumeSampling
