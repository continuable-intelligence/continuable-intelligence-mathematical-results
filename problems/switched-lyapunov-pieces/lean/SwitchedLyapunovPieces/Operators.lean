import SwitchedLyapunovPieces.Chain
import SwitchedLyapunovPieces.Upper

set_option autoImplicit false

/-!
# Two chains of signed maps of the coordinates

On the first `k` coordinates the operator `op k true j` copies the coordinate `j` to all lower ones,
and `op k false j` replaces the coordinates up to `j` by the alternating multiples of the coordinate
`0`. Both kinds form chains, and both do not increase the maximum of `k` quadratic forms.
-/

namespace SwitchedLyapunovPieces

open Matrix

variable {n k : ℕ}

/-- The operators. -/
def op (n k : ℕ) (s : Bool) (j : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if j < k then
    if s then Matrix.of fun l c => if (c : ℕ) = max (l : ℕ) j then 1 else 0
    else Matrix.of fun l c =>
      if (l : ℕ) ≤ j then (if (c : ℕ) = 0 then (-1) ^ (l : ℕ) else 0) else if c = l then 1 else 0
  else 0

theorem op_true_mulVec (hk : k ≤ n) {j : ℕ} (hj : j < k) (x : Fin n → ℝ) (l : Fin n) :
    (op n k true j *ᵥ x) l = x ⟨max l j, max_lt l.2 (by omega)⟩ := by
  rw [op, if_pos hj, if_pos rfl, mulVec, dotProduct,
    Finset.sum_eq_single (⟨max l j, max_lt l.2 (by omega)⟩ : Fin n)]
  · simp
  · intro c _ hc
    rw [of_apply, if_neg fun h => hc (Fin.ext h), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem op_false_mulVec (hk : k ≤ n) {j : ℕ} (hj : j < k) (x : Fin n → ℝ) (l : Fin n) :
    (op n k false j *ᵥ x) l =
      if (l : ℕ) ≤ j then (-1) ^ (l : ℕ) * x ⟨0, by omega⟩ else x l := by
  rw [op, if_pos hj, if_neg Bool.false_ne_true, mulVec, dotProduct]
  by_cases hl : (l : ℕ) ≤ j
  · rw [if_pos hl, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [hl]
    · intro c _ hc
      rw [of_apply, if_pos hl, if_neg fun h => hc (Fin.ext h), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [if_neg hl, Finset.sum_eq_single l]
    · simp [hl]
    · intro c _ hc
      rw [of_apply, if_neg hl, if_neg hc, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

theorem op_of_le {s : Bool} {j : ℕ} (hj : k ≤ j) : op n k s j = 0 := if_neg (by omega)

theorem ext_mulVec {A B : Matrix (Fin n) (Fin n) ℝ} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.mulVec_injective (funext h)

/-- The operators of one sign form a chain. -/
theorem op_isChain (hk0 : 0 < k) (hk : k ≤ n) (s : Bool) : IsChain k (op n k s) where
  zero := by
    refine ext_mulVec fun x => ?_
    rw [one_mulVec]
    ext l
    cases s
    · rw [op_false_mulVec hk hk0]
      split_ifs with h
      · have hl : l = ⟨0, by omega⟩ := Fin.ext (by simpa using h)
        rw [hl]
        simp
      · rfl
    · rw [op_true_mulVec hk hk0]
      congr 1
      exact Fin.ext (by simp)
  top := op_of_le le_rfl
  mul j l := by
    by_cases hj : j < k
    · by_cases hl : l < k
      · refine ext_mulVec fun x => ?_
        rw [← mulVec_mulVec]
        have hmax : max j l < k := max_lt hj hl
        ext r
        cases s
        · rw [op_false_mulVec hk hj, op_false_mulVec hk hl, op_false_mulVec hk hl,
            op_false_mulVec hk hmax]
          by_cases h1 : (r : ℕ) ≤ j
          · simp [h1]
          · by_cases h2 : (r : ℕ) ≤ l
            · simp [h1, h2]
            · simp [h1, h2]
        · rw [op_true_mulVec hk hj, op_true_mulVec hk hl, op_true_mulVec hk hmax]
          congr 1
          exact Fin.ext (max_assoc _ _ _)
      · rw [op_of_le (j := l) (by omega), op_of_le (j := max j l) (by omega), Matrix.mul_zero]
    · rw [op_of_le (j := j) (by omega), op_of_le (j := max j l) (by omega), Matrix.zero_mul]

/-- The coordinates from `k` on are fixed; below `k` each new coordinate is an old one up to sign.
-/
theorem op_mulVec_sq (hk0 : 0 < k) (hk : k ≤ n) (s : Bool) {j : ℕ} (hj : j < k) (x : Fin n → ℝ)
    (l : Fin n) :
    (k ≤ (l : ℕ) → (op n k s j *ᵥ x) l = x l) ∧
      ((l : ℕ) < k → ∃ c : Fin n, (c : ℕ) < k ∧ (op n k s j *ᵥ x) l ^ 2 = x c ^ 2) := by
  cases s
  · rw [op_false_mulVec hk hj]
    refine ⟨fun h => if_neg (by omega), fun h => ?_⟩
    by_cases hl : (l : ℕ) ≤ j
    · refine ⟨⟨0, by omega⟩, hk0, ?_⟩
      rw [if_pos hl, mul_pow, ← pow_mul, mul_comm, Even.neg_one_pow (even_two.mul_left _), mul_one]
    · exact ⟨l, h, by rw [if_neg hl]⟩
  · rw [op_true_mulVec hk hj]
    refine ⟨fun h => ?_, fun h => ⟨⟨max l j, by omega⟩, max_lt h hj, rfl⟩⟩
    congr 1
    exact Fin.ext (max_eq_left (by omega))

/-- The pieces of the certificate. -/
def piece (n k : ℕ) (e : ℝ) (i : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun l => (if (l : ℕ) = min i (k - 1) ∨ k ≤ (l : ℕ) then 1 else 0) + e

theorem quad_piece (e : ℝ) (i : ℕ) (x : Fin n → ℝ) :
    quad (piece n k e i) x =
      ∑ l : Fin n, (if (l : ℕ) = min i (k - 1) ∨ k ≤ (l : ℕ) then 1 else 0) * x l ^ 2 +
        e * ∑ l, x l ^ 2 := by
  rw [quad, piece, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mulVec_diagonal]
  ring

theorem piece_posDef {e : ℝ} (he : 0 < e) (i : ℕ) : (piece n k e i).PosDef := by
  refine posDef_of_quad (diagonal_transpose _) fun x hx => ?_
  rw [quad_piece]
  have h1 : 0 ≤ ∑ l : Fin n,
      (if (l : ℕ) = min i (k - 1) ∨ k ≤ (l : ℕ) then (1 : ℝ) else 0) * x l ^ 2 :=
    Finset.sum_nonneg fun l _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
  have h2 : 0 < ∑ l, x l ^ 2 :=
    Finset.sum_pos' (fun l _ => sq_nonneg _) ⟨l, Finset.mem_univ l, by
      have : x l ≠ 0 := hl
      positivity⟩
  have := mul_pos he h2
  linarith

/-- One operator increases the maximum of the pieces at most by the factor `1 + n e`. -/
theorem quad_piece_op_le {m : ℕ} (hk0 : 0 < k) (hk : k ≤ n) (hm : k ≤ m) {e : ℝ} (he : 0 < e)
    (s : Bool) {j : ℕ} (hj : j < k) (x : Fin n → ℝ) (i : Fin m) :
    quad (piece n k e i) (op n k s j *ᵥ x) ≤
      (1 + n * e) * maxQuad (fun i : Fin m => piece n k e i) x := by
  set W := maxQuad (fun i : Fin m => piece n k e i) x with hW
  have hsq : 0 ≤ e * ∑ l, x l ^ 2 := mul_nonneg he.le (Finset.sum_nonneg fun l _ => sq_nonneg _)
  -- the part without `e` of every piece is at most `W`
  have hpart : ∀ p < k, ∑ l : Fin n, (if (l : ℕ) = p ∨ k ≤ (l : ℕ) then 1 else 0) * x l ^ 2 ≤ W :=
    fun p hp => by
      have h1 := quad_le_maxQuad (fun i : Fin m => piece n k e i) ⟨p, by omega⟩ x
      simp only [quad_piece] at h1
      rw [min_eq_left (by omega)] at h1
      linarith
  have hlow : ∀ c : Fin n, (c : ℕ) < k → ∀ p < k, (c : ℕ) = p → x c ^ 2 +
      ∑ l : Fin n, (if k ≤ (l : ℕ) then 1 else 0) * x l ^ 2 =
      ∑ l : Fin n, (if (l : ℕ) = p ∨ k ≤ (l : ℕ) then 1 else 0) * x l ^ 2 := by
    intro c hc p hp hcp
    have h1 : x c ^ 2 = ∑ l : Fin n, (if l = c then 1 else 0) * x l ^ 2 := by
      simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← add_mul]
    congr 1
    by_cases h2 : l = c
    · have h3 : (l : ℕ) = p := by rw [h2, hcp]
      rw [if_pos h2, if_neg (by omega), if_pos (Or.inl h3), add_zero]
    · have h3 : (l : ℕ) ≠ p := fun h => h2 (Fin.ext (h.trans hcp.symm))
      rw [if_neg h2, zero_add]
      exact if_congr (by simp [h3]) rfl rfl
  have hrest : ∑ l : Fin n, (if k ≤ (l : ℕ) then 1 else 0) * (op n k s j *ᵥ x) l ^ 2 =
      ∑ l : Fin n, (if k ≤ (l : ℕ) then 1 else 0) * x l ^ 2 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : k ≤ (l : ℕ)
    · rw [(op_mulVec_sq hk0 hk s hj x l).1 h]
    · rw [if_neg h, zero_mul, zero_mul]
  have hrest0 : 0 ≤ ∑ l : Fin n, (if k ≤ (l : ℕ) then (1 : ℝ) else 0) * x l ^ 2 :=
    Finset.sum_nonneg fun l _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)
  -- a new coordinate below `k` together with the fixed ones
  have hnew : ∀ l : Fin n, (l : ℕ) < k → (op n k s j *ᵥ x) l ^ 2 +
      ∑ l : Fin n, (if k ≤ (l : ℕ) then 1 else 0) * x l ^ 2 ≤ W := fun l hl => by
    obtain ⟨c, hc, hcl⟩ := (op_mulVec_sq hk0 hk s hj x l).2 hl
    rw [hcl, hlow c hc c hc rfl]
    exact hpart c hc
  have hcoord : ∀ l ∈ Finset.univ, (op n k s j *ᵥ x) l ^ 2 ≤ W := fun l _ => by
    by_cases hl : (l : ℕ) < k
    · have := hnew l hl
      linarith
    · rw [(op_mulVec_sq hk0 hk s hj x l).1 (by omega)]
      refine le_trans ?_ (hpart 0 hk0)
      have h1 : x l ^ 2 = (if (l : ℕ) = 0 ∨ k ≤ (l : ℕ) then (1 : ℝ) else 0) * x l ^ 2 := by
        rw [if_pos (Or.inr (by omega)), one_mul]
      rw [h1]
      exact Finset.single_le_sum
        (f := fun l : Fin n => (if (l : ℕ) = 0 ∨ k ≤ (l : ℕ) then (1 : ℝ) else 0) * x l ^ 2)
        (fun c _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)) (Finset.mem_univ l)
  have htotal : ∑ l, (op n k s j *ᵥ x) l ^ 2 ≤ n * W := by
    refine (Finset.sum_le_card_nsmul _ _ _ hcoord).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp : min (i : ℕ) (k - 1) < k := by omega
  let c : Fin n := ⟨min (i : ℕ) (k - 1), by omega⟩
  rw [quad_piece]
  have h1 : ∑ l : Fin n, (if (l : ℕ) = min (i : ℕ) (k - 1) ∨ k ≤ (l : ℕ) then 1 else 0) *
      (op n k s j *ᵥ x) l ^ 2 = (op n k s j *ᵥ x) c ^ 2 +
      ∑ l : Fin n, (if k ≤ (l : ℕ) then 1 else 0) * x l ^ 2 := by
    rw [← hrest]
    have h2 : (op n k s j *ᵥ x) c ^ 2 =
        ∑ l : Fin n, (if l = c then 1 else 0) * (op n k s j *ᵥ x) l ^ 2 := by simp
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← add_mul]
    congr 1
    by_cases h3 : l = c
    · have h4 : (l : ℕ) = min (i : ℕ) (k - 1) := by rw [h3]
      rw [if_pos h3, if_pos (Or.inl h4), if_neg (show ¬ k ≤ (l : ℕ) by omega), add_zero]
    · have h4 : (l : ℕ) ≠ min (i : ℕ) (k - 1) := fun h => h3 (Fin.ext h)
      rw [if_neg h3, zero_add]
      exact if_congr (by simp [h4]) rfl rfl
  rw [h1]
  have h2 := hnew c hp
  have h3 := mul_le_mul_of_nonneg_left htotal he.le
  nlinarith

end SwitchedLyapunovPieces
