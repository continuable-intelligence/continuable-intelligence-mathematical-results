import SinkhornUniform.Ergodic
import SinkhornUniform.Local
import SinkhornUniform.Spectral

set_option autoImplicit false

/-!
# The extremal kernels
-/

namespace SinkhornUniform

variable {n : ℕ}

/-- The kernel with the mass `g i` of the row `i` on the first `q` columns. -/
noncomputable def block (q : ℕ) (g : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (j : ℕ) < q then g i / q else (1 - g i) / (n - q)

/-- The first `q` columns. -/
def first (n q : ℕ) : Finset (Fin n) := Finset.univ.filter fun j => (j : ℕ) < q

theorem card_first {q : ℕ} (hq : q ≤ n) : (first n q).card = q := by
  rw [first, Fin.card_filter_val_lt, min_eq_right hq]

theorem sum_split {q : ℕ} (hq : q ≤ n) (a b : ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < q then a else b) = q * a + (n - q) * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) < q).card = q := card_first hq
  have h2 : (Finset.univ.filter fun j : Fin n => ¬ (j : ℕ) < q).card = n - q := by
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      fun j => (j : ℕ) < q
    rw [h1, Finset.card_univ, Fintype.card_fin] at h3
    omega
  rw [h1, h2, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hq]

section Block

variable {q : ℕ} {g : Fin n → ℝ} {κ : ℝ} (hq0 : 0 < q) (hqn : q < n)
include hq0 hqn

theorem block_sum (i : Fin n) : ∑ j ∈ first n q, block q g i j = g i := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  have h1 : ∀ j ∈ first n q, block q g i j = g i / q := fun j hj => by
    have : (j : ℕ) < q := (Finset.mem_filter.1 hj).2
    simp [block, this]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_first hqn.le, nsmul_eq_mul]
  field_simp

theorem kernel_block (hκ : 1 ≤ κ) (h0 : ∀ i, 0 < g i) (h1 : ∀ i, g i < 1)
    (hodds : ∀ i j, g i * (1 - g j) ≤ κ * (g j * (1 - g i))) (hsum : ∑ i, g i = q) :
    Kernel n κ (block q g) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast hq0
  have hn : (0 : ℝ) < n - q := by
    have : (q : ℝ) < n := by exact_mod_cast hqn
    linarith
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_, fun i j k l => ?_⟩
  · simp only [block, Matrix.of_apply]
    split_ifs
    · exact div_pos (h0 i) hq
    · exact div_pos (by linarith [h1 i]) hn
  · simp only [block, Matrix.of_apply]
    rw [sum_split hqn.le]
    field_simp
    ring
  · simp only [block, Matrix.of_apply]
    split_ifs
    · rw [← Finset.sum_div, hsum, div_self hq.ne']
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hn.ne']
  · have e1 : ∀ a b : ℝ, 0 < a → 0 < b → a * b ≤ κ * (a * b) := fun a b ha hb =>
      le_mul_of_one_le_left (mul_pos ha hb).le hκ
    simp only [block, Matrix.of_apply]
    split_ifs
    · exact e1 _ _ (div_pos (h0 i) hq) (div_pos (h0 j) hq)
    · rw [div_mul_div_comm, div_mul_div_comm, mul_comm ((n : ℝ) - q), ← mul_div_assoc,
        div_le_div_iff_of_pos_right (mul_pos hq hn), mul_comm (1 - g i)]
      exact hodds i j
    · rw [div_mul_div_comm, div_mul_div_comm, mul_comm ((n : ℝ) - q), ← mul_div_assoc,
        div_le_div_iff_of_pos_right (mul_pos hq hn), mul_comm (1 - g i)]
      exact hodds j i
    · exact e1 _ _ (div_pos (by linarith [h1 i]) hn) (div_pos (by linarith [h1 j]) hn)

theorem block_mulVec (i : Fin n) :
    (block q g).mulVec (fun j => if (j : ℕ) < q then (n - q : ℝ) else -q) i = n * g i - q := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hn : (n - q : ℝ) ≠ 0 := by
    have : (q : ℝ) < n := by exact_mod_cast hqn
    exact (by linarith : (0 : ℝ) < n - q).ne'
  rw [Matrix.mulVec, dotProduct]
  have h1 : ∀ j : Fin n, block q g i j * (if (j : ℕ) < q then (n - q : ℝ) else -q) =
      if (j : ℕ) < q then g i / q * (n - q) else (1 - g i) / (n - q) * -q := fun j => by
    simp only [block, Matrix.of_apply]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun j _ => h1 j, sum_split hqn.le]
  field_simp
  ring

end Block

end SinkhornUniform
