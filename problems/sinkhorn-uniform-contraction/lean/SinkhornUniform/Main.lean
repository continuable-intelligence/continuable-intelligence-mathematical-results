import SinkhornUniform.Extremal

set_option autoImplicit false

/-!
# The sharp local contraction factor
-/

namespace SinkhornUniform

variable {n : ℕ}

/-- Members of an interval of numbers with bounded odds ratio. -/
theorem odds_of_mem {κ lo hi x y : ℝ} (hκ : 0 ≤ κ) (h : hi * (1 - lo) ≤ κ * (lo * (1 - hi)))
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) :
    x * (1 - y) ≤ κ * (y * (1 - x)) := by
  have h1 : x * (1 - y) ≤ hi * (1 - lo) :=
    mul_le_mul hx.2 (by linarith) (by linarith) (by linarith)
  have h2 : lo * (1 - hi) ≤ y * (1 - x) := mul_le_mul hy.1 (by linarith) (by linarith) (by linarith)
  nlinarith

/-- The family with the value `x₀` at `i₀`, `x₁` at `i₁` and `c` elsewhere. -/
noncomputable def three (i₀ i₁ : Fin n) (x₀ x₁ c : ℝ) : Fin n → ℝ :=
  fun i => if i = i₀ then x₀ else if i = i₁ then x₁ else c

theorem sum_three {i₀ i₁ : Fin n} (h : i₀ ≠ i₁) (x₀ x₁ c : ℝ) :
    ∑ i, three i₀ i₁ x₀ x₁ c i = x₀ + x₁ + (n - 2) * c := by
  have e : ∀ i, three i₀ i₁ x₀ x₁ c i =
      c + ((if i = i₀ then x₀ - c else 0) + if i = i₁ then x₁ - c else 0) := fun i => by
    simp only [three]
    by_cases h0 : i = i₀
    · subst h0
      simp [h]
    · by_cases h1 : i = i₁ <;> simp [h0, h1, Ne.symm h]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem mem_three {i₀ i₁ : Fin n} {x₀ x₁ c lo hi : ℝ} (h0 : lo ≤ x₀ ∧ x₀ ≤ hi)
    (h1 : lo ≤ x₁ ∧ x₁ ≤ hi) (hc : lo ≤ c ∧ c ≤ hi) (i : Fin n) :
    lo ≤ three i₀ i₁ x₀ x₁ c i ∧ three i₀ i₁ x₀ x₁ c i ≤ hi := by
  simp only [three]
  split_ifs
  exacts [h0, h1, hc]

/-- A kernel whose local factor is `t`. -/
theorem attain {κ t : ℝ} (hn : 2 ≤ n) (hκ : 1 ≤ κ) (ht : IsFactor n κ t) (ht0 : 0 ≤ t) {q : ℕ}
    (hq0 : 0 < q) (hqn : q < n) {g : Fin n → ℝ} (h0 : ∀ i, 0 < g i) (h1 : ∀ i, g i < 1)
    (hodds : ∀ i j, g i * (1 - g j) ≤ κ * (g j * (1 - g i))) (hsum : ∑ i, g i = q) {i j : Fin n}
    (hij : g i - g j = t) :
    Kernel n κ (block q g) ∧ localFactor (block q g) = t := by
  have : NeZero n := ⟨by omega⟩
  have hK := kernel_block hq0 hqn hκ h0 h1 hodds hsum
  have hC := hK.contr hn hκ ht ht0
  refine ⟨hK, le_antisymm (localFactor_le hC hK.pos hK.row) ?_⟩
  refine le_localFactor hC hK.pos hK.row i j (first n q) ?_
  rw [Finset.sum_sub_distrib, block_sum hq0 hqn, block_sum hq0 hqn, hij]

theorem sqrt_facts {κ : ℝ} (hκ : 1 ≤ κ) : 1 ≤ √κ ∧ √κ ^ 2 = κ :=
  ⟨Real.one_le_sqrt.2 hκ, Real.sq_sqrt (by linarith)⟩

/-- Birkhoff's constant is nonnegative. -/
theorem birkhoff_nonneg {κ : ℝ} (hκ : 1 ≤ κ) : 0 ≤ (√κ - 1) / (√κ + 1) := by
  have := (sqrt_facts hκ).1
  exact div_nonneg (by linarith) (by linarith)

theorem IsFactor.nonneg {κ t : ℝ} (hκ : 1 ≤ κ) (ht : IsFactor n κ t) : 0 ≤ t := by
  rw [IsFactor] at ht
  split_ifs at ht
  · rw [ht]
    exact birkhoff_nonneg hκ
  · exact ht.1

/-- The quadratic function of the equation. -/
def quad (n κ t : ℝ) : ℝ :=
  κ * ((n - 1 - 2 * t) * (n + 1 - 2 * (n - 1) * t)) - (n - 1) * (1 + 2 * t) * (n + 1 + 2 * t)

theorem quad_anti {n κ t t' : ℝ} (hn : 3 ≤ n) (hκ : 0 ≤ κ) (ht : 0 ≤ t) (htt : t < t')
    (ht' : t' * (n - 2) ≤ 1) : quad n κ t' < quad n κ t := by
  have hA : 0 ≤ n - 1 - 2 * t' := by nlinarith
  have hB : 0 ≤ n + 1 - 2 * (n - 1) * t' := by nlinarith
  have h1 : (n - 1 - 2 * t') * (n + 1 - 2 * (n - 1) * t') ≤
      (n - 1 - 2 * t) * (n + 1 - 2 * (n - 1) * t) :=
    mul_le_mul (by linarith) (by nlinarith) hB (by linarith)
  have h2 : (n - 1) * (1 + 2 * t) * (n + 1 + 2 * t) <
      (n - 1) * (1 + 2 * t') * (n + 1 + 2 * t') := by
    have : (1 + 2 * t) * (n + 1 + 2 * t) < (1 + 2 * t') * (n + 1 + 2 * t') := by nlinarith
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h1 hκ
  rw [quad, quad]
  linarith

/-- Existence and uniqueness of the factor. -/
theorem exists_unique_factor {κ : ℝ} (hn : 2 ≤ n) (hκ : 1 ≤ κ) :
    ∃ t, IsFactor n κ t ∧ ∀ t', IsFactor n κ t' → t' = t := by
  by_cases hreg : Even n ∨ (n - 1 : ℝ) ^ 2 ≤ κ * (n - 3) ^ 2
  · refine ⟨(√κ - 1) / (√κ + 1), ?_, fun t' ht' => ?_⟩
    · rw [IsFactor, if_pos hreg]
    · rw [IsFactor, if_pos hreg] at ht'
      exact ht'
  · have hodd : ¬ Even n := fun h => hreg (Or.inl h)
    have hreg' : κ * (n - 3) ^ 2 < (n - 1) ^ 2 := by
      push Not at hreg
      exact hreg.2
    have hn3 : (3 : ℝ) ≤ n := by
      have : 3 ≤ n := by
        rcases Nat.lt_or_ge n 3 with h | h
        · exact absurd (by interval_cases n; decide) hodd
        · exact h
      exact_mod_cast this
    have hf : ∀ t, IsFactor n κ t ↔ 0 ≤ t ∧ t * (n - 2) < 1 ∧ quad n κ t = 0 := fun t => by
      rw [IsFactor, if_neg hreg, quad, sub_eq_zero]
    have hcont : ContinuousOn (fun t => quad n κ t) (Set.Icc 0 (1 / (n - 2))) := by
      unfold quad
      fun_prop
    have hq0 : 0 ≤ quad n κ 0 := by
      rw [quad]
      nlinarith
    have hq1 : quad n κ (1 / (n - 2)) < 0 := by
      have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
      have e : quad n κ (1 / (n - 2)) =
          n ^ 2 * (κ * (n - 3) ^ 2 - (n - 1) ^ 2) / (n - 2) ^ 2 := by
        rw [quad]
        field_simp
        ring
      rw [e]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
        (by positivity)
    have hpos : (0 : ℝ) ≤ 1 / (n - 2) := by
      have : (0 : ℝ) < n - 2 := by linarith
      positivity
    obtain ⟨t, ⟨ht0, ht1⟩, htq⟩ :=
      intermediate_value_Icc' hpos hcont ⟨hq1.le, hq0⟩
    replace htq : quad n κ t = 0 := htq
    have hlt : t * (n - 2) < 1 := by
      have hn2 : (0 : ℝ) < n - 2 := by linarith
      rcases lt_or_eq_of_le ht1 with h | h
      · rwa [lt_div_iff₀ hn2] at h
      · rw [h] at htq
        linarith
    refine ⟨t, (hf t).2 ⟨ht0, hlt, htq⟩, fun t' ht' => ?_⟩
    obtain ⟨h0', h1', h2'⟩ := (hf t').1 ht'
    rcases lt_trichotomy t' t with h | h | h
    · have := quad_anti (κ := κ) hn3 (by linarith) h0' h hlt.le
      linarith
    · exact h
    · have := quad_anti (κ := κ) hn3 (by linarith) ht0 h h1'.le
      linarith

/-- The upper bound for every kernel. -/
theorem localFactor_le_factor {κ t : ℝ} (hn : 2 ≤ n) (hκ : 1 ≤ κ) (ht : IsFactor n κ t)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : Kernel n κ P) : localFactor P ≤ t := by
  have : NeZero n := ⟨by omega⟩
  exact localFactor_le (hP.contr hn hκ ht (ht.nonneg hκ)) hP.pos hP.row

theorem secondValue_le_factor {κ t : ℝ} (hn : 2 ≤ n) (hκ : 1 ≤ κ) (ht : IsFactor n κ t)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : Kernel n κ P) : secondValue P ≤ t := by
  have : NeZero n := ⟨by omega⟩
  exact secondValue_le (hP.contr hn hκ ht (ht.nonneg hκ))
    (hP.transpose.contr hn hκ ht (ht.nonneg hκ)) hP.row hP.col

/-- The eigenvector of a block kernel. -/
theorem le_secondValue_block {κ t : ℝ} (hn : 2 ≤ n) (hκ : 1 ≤ κ) (ht : IsFactor n κ t) {q : ℕ}
    (hq0 : 0 < q) (hqn : q < n) {g : Fin n → ℝ} (hK : Kernel n κ (block q g))
    (hg : ∀ i : Fin n, n * g i - q = t * (if (i : ℕ) < q then (n - q : ℝ) else -q)) :
    secondValue (block q g) = t := by
  have : NeZero n := ⟨by omega⟩
  have hC := hK.contr hn hκ ht (ht.nonneg hκ)
  have hC' := hK.transpose.contr hn hκ ht (ht.nonneg hκ)
  refine le_antisymm (secondValue_le hC hC' hK.row hK.col) ?_
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  refine le_secondValue hC hC' hK.row hK.col (v := fun j => if (j : ℕ) < q then (n - q : ℝ) else -q)
    (fun h => ?_) ?_ ?_
  · have := congrFun h ⟨0, by omega⟩
    simp only [Pi.zero_apply] at this
    rw [if_pos hq0] at this
    have : (q : ℝ) < n := by exact_mod_cast hqn
    linarith
  · rw [sum_split hqn.le]
    ring
  · ext i
    rw [block_mulVec hq0 hqn, hg, Pi.smul_apply, smul_eq_mul]

end SinkhornUniform
