import SectorialProduct.Families

set_option autoImplicit false

/-!
# Singular values: no comparison for `k < n`
-/

namespace SectorialProduct

open Matrix Real
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-! ## Two bounds of compounds -/

lemma norm_wedge_le_pow (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖wedgeMatrix k M‖ ≤ ‖M‖ ^ k := by
  have hH := isHermitian_conjTranspose_mul_self M
  obtain ⟨U, hU, hd⟩ := exists_unitary_diagonal hH
  have hμ : ∀ i, ‖(hH.eigenvalues i : ℂ)‖ ≤ ‖M‖ * ‖M‖ := by
    intro i
    rw [← l2_opNorm_conjTranspose_mul_self]
    have h1 : ‖Mᴴ * M‖ = ‖diagonal fun i => (hH.eigenvalues i : ℂ)‖ := by
      conv_lhs => rw [hd]
      exact norm_unitary_conj hU
    have h2 := norm_entry_le (diagonal fun i => (hH.eigenvalues i : ℂ)) i i
    rw [diagonal_apply_eq] at h2
    rw [h1]
    exact h2
  have h := norm_wedge_conj_diagonal_le (k := k) (C := (‖M‖ * ‖M‖) ^ k) hU hd
    (pow_nonneg (mul_self_nonneg _) k) fun I hI => by
      calc ∏ i ∈ I, ‖(hH.eigenvalues i : ℂ)‖ ≤ ∏ _i ∈ I, ‖M‖ * ‖M‖ :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hμ i
        _ = (‖M‖ * ‖M‖) ^ k := by rw [Finset.prod_const, hI]
  rw [wedge_conjTranspose_mul_self, mul_pow] at h
  exact le_of_sq_le_sq (by rw [sq, sq]; exact h) (pow_nonneg (norm_nonneg _) k)

/-- The compound of order `p + 1` of `diag (ε², ε², 1, …, 1, ε², …, ε²)` with `p` ones. -/
lemma norm_wedge_pad_diagBlock (p q : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ‖wedgeMatrix (p + 1) (pad (diagBlock δ δ) fun i => (tail p q δ i : ℂ))‖ ≤ δ := by
  have hH : (pad (diagBlock δ δ) fun i => (tail p q δ i : ℂ)).IsHermitian := by
    have h := hermitianPart_isHermitian (pad (diagBlock δ δ) fun i => (tail p q δ i : ℂ))
    rwa [hermitianPart_pad, hermitianPart_diagBlock] at h
  refine (norm_wedge_le_largest hH).trans ?_
  have hm := moduli_pad (p := p) (q := q) (M := diagBlock δ δ) (u := δ) (v := δ) (δ := δ)
    (by
      rw [roots_fin_two (z := (δ : ℂ)) (w := (δ : ℂ))]
      · simp [abs_of_pos h0]
      · simp [diagBlock, trace_fin_two]
      · simp [diagBlock, det_fin_two]) h1 le_rfl le_rfl h0
  exact (largest_of_moduli hm).le

lemma tail_mul_one (p q : ℕ) (δ : ℝ) : (fun i : Fin (p + q) =>
    ((tail p q δ i : ℝ) : ℂ) * (((fun _ => 1 : Fin (p + q) → ℝ) i : ℝ) : ℂ)) =
      fun i => ((tail p q δ i : ℝ) : ℂ) := by
  ext i
  simp

lemma tail_castAdd (p q : ℕ) (δ : ℝ) (j : Fin p) :
    ((tail p q δ (Fin.castAdd q j) : ℝ) : ℂ) = 1 := by
  simp [tail]

/-! ## Symmetry -/

lemma singular_conjTranspose (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    singular k Mᴴ = singular k M := by
  rw [singular_eq, singular_eq, wedge_conjTranspose]

lemma singular_swap (k : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    singular k (Bᴴ * Aᴴ) = singular k (A * B) ∧
      singular k (hermitianPart Bᴴ * hermitianPart Aᴴ) =
        singular k (hermitianPart A * hermitianPart B) := by
  constructor
  · rw [← conjTranspose_mul, singular_conjTranspose]
  · rw [hermitianPart_conjTranspose, hermitianPart_conjTranspose,
      ← singular_conjTranspose k (hermitianPart A * hermitianPart B), conjTranspose_mul,
      (hermitianPart_isHermitian A).eq, (hermitianPart_isHermitian B).eq]

lemma upperConstants_swap {α β c : ℝ} {k : ℕ}
    (h : c ∈ UpperConstants (n := n) α β (singular k)) :
    c ∈ UpperConstants (n := n) β α (singular k) := by
  intro A B hA hB
  have := h Bᴴ Aᴴ hB.conjTranspose hA.conjTranspose
  rwa [(singular_swap k A B).1, (singular_swap k A B).2] at this

lemma lowerConstants_swap {α β c : ℝ} {k : ℕ}
    (h : c ∈ LowerConstants (n := n) α β (singular k)) :
    c ∈ LowerConstants (n := n) β α (singular k) := by
  intro A B hA hB
  have := h Bᴴ Aᴴ hB.conjTranspose hA.conjTranspose
  rwa [(singular_swap k A B).1, (singular_swap k A B).2] at this

/-! ## The two families -/

variable {α β : ℝ}

/-- `A * B` is large: the ratio is at least `tan α / ε`. -/
theorem exists_large (hα0 : 0 < α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2) (p q : ℕ)
    {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) :
    ∃ A B : Matrix (Fin (2 + (p + q))) (Fin (2 + (p + q))) ℂ, Sector α A ∧ Sector β B ∧
      e * tan α ≤ singular (p + 1) (A * B) ∧
      singular (p + 1) (hermitianPart A * hermitianPart B) ≤ e ^ 2 := by
  have hta0 := tan_nonneg' hα0.le hα1
  have htb0 := tan_nonneg' hβ0 hβ1
  have he2 : e ^ 2 ≤ 1 := pow_le_one₀ he0.le he1
  refine ⟨pad (crossBlock (e * tan α) (e ^ 2)) (fun i => (tail p q (e ^ 2) i : ℂ)),
    pad (diagBlock (e ^ 2) 1) (fun i => (((fun _ => 1 : Fin (p + q) → ℝ) i : ℝ) : ℂ)),
    (sector_crossBlock hta0 (pow_pos he0 2) (by rw [mul_pow, mul_comm])).pad hta0
      (tail_pos p q (pow_pos he0 2)),
    (sector_diagBlock htb0 (pow_pos he0 2) one_pos).pad htb0 fun _ => one_pos, ?_, ?_⟩
  · rw [pad_mul, tail_mul_one]
    refine le_trans ?_ (entry_le_singular _ _ (tail_castAdd p q (e ^ 2)))
    generalize tan α = t at hta0 ⊢
    simp [crossBlock, diagBlock, mul_apply, Fin.sum_univ_two, abs_of_pos he0, abs_of_nonneg hta0]
  · rw [hermitianPart_pad, hermitianPart_pad, hermitianPart_crossBlock, hermitianPart_diagBlock,
      pad_mul, tail_mul_one, singular_eq]
    have hb : diagBlock 1 (e ^ 2) * diagBlock (e ^ 2) 1 = diagBlock (e ^ 2) (e ^ 2) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagBlock, mul_apply, Fin.sum_univ_two]
    rw [hb]
    exact norm_wedge_pad_diagBlock p q (pow_pos he0 2) he2

/-- `A * B` is small: the ratio is at most a constant times `ε`. -/
theorem exists_small (hα0 : 0 < α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2) (p q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, 0 < e → e ≤ 1 →
      ∃ A B : Matrix (Fin (2 + (p + q))) (Fin (2 + (p + q))) ℂ, Sector α A ∧ Sector β B ∧
        singular (p + 1) (A * B) ≤ C * e ^ 2 ∧
        e * sin α ≤ singular (p + 1) (hermitianPart A * hermitianPart B) := by
  have hta0 := tan_nonneg' hα0.le hα1
  have htb0 := tan_nonneg' hβ0 hβ1
  have hs0 : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith [pi_pos])
  have hs1 : sin α ≤ 1 := sin_le_one α
  set E : Matrix (Fin (2 + (p + q))) (Fin (2 + (p + q))) ℂ := pad !![0, 0; 2, 0] (fun _ => 0)
  set F : ℝ := ‖(1 : Matrix (Fin (2 + (p + q))) (Fin (2 + (p + q))) ℂ)‖ + ‖E‖
  have hF : 0 ≤ F := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨F ^ (p + 1), pow_nonneg hF _, fun e he0 he1 => ?_⟩
  have he2 : e ^ 2 ≤ 1 := pow_le_one₀ he0.le he1
  set x := e * sin α
  have hx0 : 0 ≤ x := mul_nonneg he0.le hs0
  have hx1 : x ≤ 1 := mul_le_one₀ he1 hs0 hs1
  refine ⟨pad (lowerBlock x (e ^ 2)) (fun i => (tail p q (e ^ 2) i : ℂ)),
    pad (diagBlock (e ^ 2) 1) (fun i => (((fun _ => 1 : Fin (p + q) → ℝ) i : ℝ) : ℂ)),
    (sector_lowerBlock hα0.le hα1 he0).pad hta0 (tail_pos p q (pow_pos he0 2)),
    (sector_diagBlock htb0 (pow_pos he0 2) one_pos).pad htb0 fun _ => one_pos, ?_, ?_⟩
  · have hN : (1 : Matrix (Fin (2 + (p + q))) (Fin (2 + (p + q))) ℂ) + (x : ℂ) • E =
        pad !![1, 0; 2 * (x : ℂ), 1] (fun _ => 1) := by
      rw [← pad_one, pad_smul, pad_add]
      congr 1
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [mul_comm]
      · simp
    have hAB : pad (lowerBlock x (e ^ 2)) (fun i => (tail p q (e ^ 2) i : ℂ)) *
        pad (diagBlock (e ^ 2) 1) (fun i => (((fun _ => 1 : Fin (p + q) → ℝ) i : ℝ) : ℂ)) =
        pad (diagBlock (e ^ 2) (e ^ 2)) (fun i => (tail p q (e ^ 2) i : ℂ)) *
          (1 + (x : ℂ) • E) := by
      rw [hN, pad_mul, pad_mul, tail_mul_one]
      congr 1
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [lowerBlock, diagBlock, mul_apply, Fin.sum_univ_two, mul_comm]
      · simp
    rw [hAB, singular_eq]
    refine (wedge_mul_le _ _ _).trans ?_
    rw [mul_comm (F ^ (p + 1))]
    refine mul_le_mul (norm_wedge_pad_diagBlock p q (pow_pos he0 2) he2) ?_ (norm_nonneg _)
      (pow_nonneg he0.le 2)
    refine (norm_wedge_le_pow _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
    exact mul_le_of_le_one_left (norm_nonneg _) hx1
  · rw [hermitianPart_pad, hermitianPart_pad, hermitianPart_lowerBlock, hermitianPart_diagBlock,
      pad_mul, tail_mul_one]
    refine le_trans ?_ (entry_le_singular _ _ (tail_castAdd p q (e ^ 2)))
    simp [diagBlock, mul_apply, Fin.sum_univ_two, abs_of_nonneg hx0]

theorem upperConstants_singular (hα0 : 0 < α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2)
    (p q : ℕ) : UpperConstants (n := 2 + (p + q)) α β (singular (p + 1)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro c hc
  have ht : 0 < tan α := tan_pos_of_pos_of_lt_pi_div_two hα0 hα1
  have hd : 0 < |c| + tan α + 1 := by positivity
  set e := tan α / (|c| + tan α + 1)
  have he0 : 0 < e := div_pos ht hd
  have he1 : e ≤ 1 := by
    rw [div_le_one hd]
    linarith [abs_nonneg c]
  obtain ⟨A, B, hA, hB, h1, h2⟩ := exists_large hα0 hα1 hβ0 hβ1 p q he0 he1
  have h3 := hc A B hA hB
  have h4 : e * tan α ≤ |c| * e ^ 2 :=
    h1.trans (h3.trans (mul_le_mul (le_abs_self c) h2 (singular_nonneg _ _) (abs_nonneg c)))
  have h5 : tan α ≤ |c| * e := by nlinarith
  have h6 : e * (|c| + tan α + 1) = tan α := div_mul_cancel₀ _ hd.ne'
  nlinarith [mul_pos he0 ht]

theorem lowerConstants_singular (hα0 : 0 < α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2)
    (p q : ℕ) {c : ℝ} (hc : c ∈ LowerConstants (n := 2 + (p + q)) α β (singular (p + 1))) :
    c ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 (by linarith [pi_pos])
  obtain ⟨C, hC, h⟩ := exists_small hα0 hα1 hβ0 hβ1 p q
  have hcs : 0 < c * sin α := mul_pos hcon hs
  have hd : 0 < C + c * sin α + 1 := by positivity
  set e := c * sin α / (C + c * sin α + 1)
  have he0 : 0 < e := div_pos hcs hd
  have he1 : e ≤ 1 := by
    rw [div_le_one hd]
    linarith
  obtain ⟨A, B, hA, hB, h1, h2⟩ := h e he0 he1
  have h3 := hc A B hA hB
  have h4 : c * (e * sin α) ≤ C * e ^ 2 :=
    (mul_le_mul_of_nonneg_left h2 hcon.le).trans (h3.trans h1)
  have h5 : c * sin α ≤ C * e := by nlinarith
  have h6 : e * (C + c * sin α + 1) = c * sin α := div_mul_cancel₀ _ hd.ne'
  nlinarith [mul_pos he0 hcs]

end SectorialProduct
