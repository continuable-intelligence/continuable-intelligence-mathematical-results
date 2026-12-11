import SwitchedLyapunovPieces.Forms

set_option autoImplicit false

/-!
# The exponential of a chain of idempotents

Let `T 0 = 1`, `T j * T l = T (max j l)` and `T k = 0`. The differences `T i - T (i + 1)`, `i < k`,
are orthogonal idempotents with sum one, so the exponential of a combination of them is computed
coefficient by coefficient.
-/

namespace SwitchedLyapunovPieces

open Matrix Filter Topology

variable {n : ℕ}

/-- A chain of idempotents of length `k`. -/
structure IsChain (k : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop where
  zero : T 0 = 1
  top : T k = 0
  mul : ∀ j l, T j * T l = T (max j l)

variable {k : ℕ} {T : ℕ → Matrix (Fin n) (Fin n) ℝ}

/-- The combination of the differences of a chain. -/
def chainComb (T : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (c : Fin k → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin k, c i • (T i - T (i + 1))

theorem IsChain.diff_mul (h : IsChain k T) (i j : ℕ) :
    (T i - T (i + 1)) * (T j - T (j + 1)) = if i = j then T i - T (i + 1) else 0 := by
  rw [sub_mul, mul_sub, mul_sub, h.mul, h.mul, h.mul, h.mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [if_neg hij.ne, max_eq_right hij.le, max_eq_right (by omega), max_eq_right (by omega),
      max_eq_right (by omega), sub_self]
  · rw [if_pos rfl, max_self, max_self, max_eq_right (by omega), max_eq_left (by omega), sub_self,
      sub_zero]
  · rw [if_neg hij.ne', max_eq_left hij.le, max_eq_left (by omega), max_eq_left (by omega),
      max_eq_left (by omega), sub_self, sub_self, sub_zero]

/-- The combinations form an algebra: coefficients are multiplied. -/
noncomputable def IsChain.hom (h : IsChain k T) : (Fin k → ℝ) →+* Matrix (Fin n) (Fin n) ℝ where
  toFun := chainComb T k
  map_one' := by
    simp only [chainComb, Pi.one_apply, one_smul]
    rw [Fin.sum_univ_eq_sum_range (fun i => T i - T (i + 1)) k, Finset.sum_range_sub', h.zero,
      h.top, sub_zero]
  map_mul' c d := by
    simp only [chainComb]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [smul_mul_smul_comm, h.diff_mul, if_pos rfl, Pi.mul_apply]
    · intro j _ hj
      rw [smul_mul_smul_comm, h.diff_mul, if_neg fun h => hj (Fin.ext h.symm), smul_zero]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  map_zero' := by simp [chainComb]
  map_add' c d := by simp [chainComb, add_smul, Finset.sum_add_distrib]

theorem continuous_chainComb (T : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Continuous (chainComb T k) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

/-- The exponential of a combination. -/
theorem IsChain.exp_chainComb (h : IsChain k T) (c : Fin k → ℝ) :
    NormedSpace.exp (chainComb T k c) = chainComb T k fun i => Real.exp (c i) := by
  have hmap : NormedSpace.exp (chainComb T k c) = chainComb T k (NormedSpace.exp c) := by
    open scoped Matrix.Norms.Operator in
    exact (NormedSpace.map_exp h.hom (continuous_chainComb T k) c).symm
  rw [hmap]
  congr 1
  ext i
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

theorem smul_chainComb (s : ℝ) (c : Fin k → ℝ) :
    s • chainComb T k c = chainComb T k fun i => s * c i := by
  simp only [chainComb, Finset.smul_sum, smul_smul]

/-- The increments of a sequence, with its first term in front. -/
def increment (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => c 0
  | j + 1 => c (j + 1) - c j

theorem sum_increment (c : ℕ → ℝ) (p : ℕ) : ∑ j ∈ Finset.range (p + 1), increment c j = c p := by
  rw [Finset.sum_range_succ']
  simp only [increment]
  rw [Finset.sum_range_sub, sub_add_cancel]

/-- Abel summation: a combination with coefficients `c` in terms of the chain itself. -/
theorem IsChain.chainComb_eq (h : IsChain k T) (c : ℕ → ℝ) :
    chainComb T k (fun i => c i) = ∑ j ∈ Finset.range k, increment c j • T j := by
  rw [chainComb, Fin.sum_univ_eq_sum_range (fun i => c i • (T i - T (i + 1))) k]
  rcases k with _ | p
  · simp
  have key : ∀ q : ℕ, ∑ i ∈ Finset.range (q + 1), c i • (T i - T (i + 1)) =
      ∑ j ∈ Finset.range (q + 1), increment c j • T j - c q • T (q + 1) := by
    intro q
    induction q with
    | zero => simp [increment, smul_sub]
    | succ q ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (q + 1), increment, smul_sub, sub_smul]
      abel
  rw [key, h.top, smul_zero, sub_zero]

/-- The combination with the coefficients `0` below `j` and `1` from `j` on is `T j`. -/
theorem IsChain.chainComb_indicator (h : IsChain k T) {j : ℕ} (hj : j < k) :
    chainComb T k (fun i => if j ≤ (i : ℕ) then 1 else 0) = T j := by
  rw [h.chainComb_eq fun i => if j ≤ i then 1 else 0, Finset.sum_eq_single j]
  · have : increment (fun i => if j ≤ i then 1 else 0) j = 1 := by
      rcases j with _ | j
      · simp [increment]
      · simp [increment]
    rw [this, one_smul]
  · intro l _ hl
    have : increment (fun i => if j ≤ i then 1 else 0) l = 0 := by
      rcases l with _ | l
      · simp only [increment]
        rw [if_neg (by omega)]
      · simp only [increment]
        by_cases h1 : j ≤ l
        · rw [if_pos h1, if_pos (by omega), sub_self]
        · rw [if_neg h1, if_neg (by omega), sub_self]
    rw [this, zero_smul]
  · exact fun hcon => absurd (Finset.mem_range.2 hj) hcon

/-- A mode: the generator with the rate `b + μ i` on the `i`-th difference of the chain. -/
noncomputable def mode (T : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (b : ℝ) (μ : ℕ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := chainComb T k fun i => -b - μ i

/-- The transition matrix of a mode in terms of the chain. -/
theorem IsChain.exp_mode (h : IsChain k T) (b : ℝ) (μ : ℕ → ℝ) (t : ℝ) :
    NormedSpace.exp (t • mode T k b μ) =
      Real.exp (-b * t) •
        ∑ j ∈ Finset.range k, increment (fun i => Real.exp (-μ i * t)) j • T j := by
  rw [mode, smul_chainComb, h.exp_chainComb, ← h.chainComb_eq, smul_chainComb]
  congr 1
  ext i
  rw [← Real.exp_add]
  congr 1
  ring

/-- The limit of transition matrices of modes: the fast rates collapse, the slow ones are not yet
felt. -/
theorem IsChain.tendsto_exp_mode (h : IsChain k T) {j : ℕ} (hj : j < k) {b t : ℝ → ℝ}
    {μ : ℝ → ℕ → ℝ} {a τ : ℝ} (hb : Tendsto b atTop (𝓝 a)) (ht : Tendsto t atTop (𝓝 τ))
    (hfast : ∀ i < j, Tendsto (fun M => μ M i * t M) atTop atTop)
    (hslow : ∀ i, j ≤ i → i < k → Tendsto (fun M => μ M i * t M) atTop (𝓝 0)) :
    Tendsto (fun M => NormedSpace.exp (t M • mode T k (b M) (μ M))) atTop
      (𝓝 (Real.exp (-a * τ) • T j)) := by
  have hexp : (fun M => NormedSpace.exp (t M • mode T k (b M) (μ M))) = fun M =>
      Real.exp (-b M * t M) • chainComb T k fun i => Real.exp (-(μ M i * t M)) := by
    funext M
    rw [h.exp_mode, ← h.chainComb_eq]
    simp only [neg_mul]
  rw [hexp, ← h.chainComb_indicator hj]
  refine ((Real.continuous_exp.tendsto _).comp (hb.neg.mul ht)).smul
    (((continuous_chainComb T k).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_))
  by_cases hi : j ≤ (i : ℕ)
  · rw [if_pos hi]
    have := (Real.continuous_exp.tendsto _).comp (hslow i hi i.2).neg
    rw [neg_zero, Real.exp_zero] at this
    exact this
  · rw [if_neg hi]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (hfast i (not_le.1 hi))

end SwitchedLyapunovPieces
