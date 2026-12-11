import WeylDivisible.Main

/-! # The classical layer: stochastic matrices of size three

Rows are distributions: an elementary generator moves mass from one state `i` to one state `j`. -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace WeylDivisible

/-- Real matrices of size three. -/
abbrev R3 : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- The elementary Markov generator `r (|i><j| - |i><i|)`. -/
noncomputable def elemGen (i j : Fin 3) (r : ℝ) : R3 :=
  r • (Matrix.single i j 1 - Matrix.single i i 1)

/-- The circulant Markov generator with rates `β` (one step) and `γ` (two steps). -/
noncomputable def circGen (β γ : ℝ) : R3 :=
  !![-(β + γ), β, γ; γ, -(β + γ), β; β, γ, -(β + γ)]

/-- The circulant with first row `(τ, τ, τ²)`. -/
noncomputable def circTau : R3 := !![tau, tau, tau ^ 2; tau ^ 2, tau, tau; tau, tau ^ 2, tau]

/-- The exponential of a multiple of an idempotent real matrix. -/
theorem exp_smul_idempotent_real {P : R3} (hP : P * P = P) (c : ℝ) :
    NormedSpace.exp (c • P) = 1 + (Real.exp c - 1) • P := by
  let f : ℝ × ℝ →+* R3 :=
    { toFun := fun z => z.1 • P + z.2 • (1 - P)
      map_one' := by simp
      map_zero' := by simp
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_mul' := by
        intro x y
        have h1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
        have h2 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
        have h3 : (1 - P) * (1 - P) = 1 - P := by rw [mul_sub, mul_one, h2, sub_zero]
        simp only [add_mul, mul_add, smul_mul_smul_comm, hP, h1, h2, h3, smul_zero, add_zero,
          zero_add, Prod.fst_mul, Prod.snd_mul] }
  have hf : Continuous f := by
    change Continuous fun z : ℝ × ℝ => z.1 • P + z.2 • (1 - P)
    fun_prop
  have h := NormedSpace.map_exp f hf ((c, 0) : ℝ × ℝ)
  have e1 : f (c, 0) = c • P := by change c • P + (0 : ℝ) • (1 - P) = _; simp
  have e2 : f (NormedSpace.exp ((c, 0) : ℝ × ℝ)) = Real.exp c • P + (1 - P) := by
    change (NormedSpace.exp ((c, 0) : ℝ × ℝ)).1 • P +
      (NormedSpace.exp ((c, 0) : ℝ × ℝ)).2 • (1 - P) = _
    rw [Prod.fst_exp, Prod.snd_exp, NormedSpace.exp_zero, one_smul, ← Real.exp_eq_exp_ℝ]
  rw [← e1, ← h, e2, sub_smul, one_smul]
  abel

/-- The exponential of an elementary generator, with survival probability `x`. -/
theorem exp_elemGen {i j : Fin 3} (hij : i ≠ j) {x : ℝ} (hx : 0 < x) :
    NormedSpace.exp (elemGen i j (-Real.log x)) =
      1 + (x - 1) • (Matrix.single i i 1 - Matrix.single i j 1) := by
  have hP : (Matrix.single i i 1 - Matrix.single i j 1 : R3) *
      (Matrix.single i i 1 - Matrix.single i j 1) =
        Matrix.single i i 1 - Matrix.single i j 1 := by
    simp [sub_mul, mul_sub, hij, Ne.symm hij]
  have e : elemGen i j (-Real.log x) =
      Real.log x • (Matrix.single i i 1 - Matrix.single i j 1) := by
    rw [elemGen]; module
  rw [e, exp_smul_idempotent_real hP, Real.exp_log hx]

theorem elemStep_one_two (x : ℝ) :
    (1 + (x - 1) • (Matrix.single 1 1 1 - Matrix.single 1 2 1) : R3) =
      !![1, 0, 0; 0, x, 1 - x; 0, 0, 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.single_apply, Matrix.one_apply]

theorem elemStep_zero_one (x : ℝ) :
    (1 + (x - 1) • (Matrix.single 0 0 1 - Matrix.single 0 1 1) : R3) =
      !![x, 1 - x, 0; 0, 1, 0; 0, 0, 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.single_apply, Matrix.one_apply]

theorem elemStep_two_zero (x : ℝ) :
    (1 + (x - 1) • (Matrix.single 2 2 1 - Matrix.single 2 0 1) : R3) =
      !![1, 0, 0; 0, 1, 0; 1 - x, 0, x] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.single_apply, Matrix.one_apply]

/-- `circ(τ, τ, τ²)` is the product of five exponentials of elementary Markov generators. -/
theorem circTau_eq_product : ∃ r₁ r₂ r₃ r₄ r₅ : ℝ,
    (0 ≤ r₁ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃ ∧ 0 ≤ r₄ ∧ 0 ≤ r₅) ∧
    circTau = NormedSpace.exp (elemGen 1 2 r₁) * NormedSpace.exp (elemGen 0 1 r₂) *
      NormedSpace.exp (elemGen 2 0 r₃) * NormedSpace.exp (elemGen 1 2 r₄) *
        NormedSpace.exp (elemGen 0 1 r₅) := by
  have h1 := tau_pos
  have h2 := two_tau_lt
  have ht := tau_sq
  have hl : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ -Real.log x := fun x h h' =>
    neg_nonneg.mpr (Real.log_nonpos h h')
  refine ⟨-Real.log (1 - tau), -Real.log (1 - tau), -Real.log tau, -Real.log (1 - tau),
    -Real.log ((1 + tau) / 2), ⟨hl _ ?_ ?_, hl _ ?_ ?_, hl _ ?_ ?_, hl _ ?_ ?_, hl _ ?_ ?_⟩, ?_⟩
  all_goals try linarith
  rw [exp_elemGen (by decide) (by linarith), exp_elemGen (by decide) (by linarith),
    exp_elemGen (by decide) h1, exp_elemGen (by decide) (by linarith), elemStep_one_two,
    elemStep_zero_one, elemStep_two_zero, elemStep_zero_one]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [circTau, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination (1 / 2) * ht
  · linear_combination (1 / 2) * ht
  · ring
  · linear_combination (tau / 2) * ht
  · linear_combination (1 - tau / 2) * ht
  · ring
  · linear_combination (1 / 2) * ht
  · linear_combination (1 / 2) * ht

/-! ### Circulant dynamics -/

/-- The finite products of exponentials of circulant Markov generators. -/
def circProducts : Set R3 :=
  {T | ∃ l : List (ℝ × ℝ), (∀ g ∈ l, 0 ≤ g.1 ∧ 0 ≤ g.2) ∧
    T = (l.map fun g => NormedSpace.exp (circGen g.1 g.2)).prod}

theorem circGen_commute (β γ β' γ' : ℝ) : Commute (circGen β γ) (circGen β' γ') := by
  change _ * _ = _ * _
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [circGen, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem circGen_add (β γ β' γ' : ℝ) :
    circGen β γ + circGen β' γ' = circGen (β + β') (γ + γ') := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [circGen] <;> ring

theorem circProducts_exp {T : R3} (hT : T ∈ circProducts) :
    ∃ β γ : ℝ, 0 ≤ β ∧ 0 ≤ γ ∧ T = NormedSpace.exp (circGen β γ) := by
  let _ : NormedAlgebra ℚ R3 := NormedAlgebra.restrictScalars ℚ ℝ R3
  obtain ⟨l, hl, rfl⟩ := hT
  induction l with
  | nil =>
    refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    have : circGen 0 0 = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [circGen]
    simp [this]
  | cons g l ih =>
    obtain ⟨β, γ, hβ, hγ, e⟩ := ih fun g' h => hl g' (List.mem_cons_of_mem _ h)
    obtain ⟨g1, g2⟩ := hl g List.mem_cons_self
    refine ⟨g.1 + β, g.2 + γ, add_nonneg g1 hβ, add_nonneg g2 hγ, ?_⟩
    rw [List.map_cons, List.prod_cons, e, ← circGen_add,
      NormedSpace.exp_add_of_commute (circGen_commute _ _ _ _)]

/-- The first row of the exponential of a circulant Markov generator. -/
theorem circ_exp {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    let T := NormedSpace.exp (circGen β γ)
    0 ≤ 2 * T 0 0 * T 0 2 - T 0 1 ^ 2 ∧ 0 ≤ 2 * T 0 0 * T 0 1 - T 0 2 ^ 2 := by
  have hd : ∀ (b : Fin 3) (t : ℝ), HasDerivAt
      (fun t : ℝ => NormedSpace.exp (t • circGen β γ) 0 b)
      ((NormedSpace.exp (t • circGen β γ) * circGen β γ) 0 b) t := by
    intro b t
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (circGen β γ) t
    exact (LinearMap.toContinuousLinearMap
      (Matrix.entryLinearMap ℝ ℝ (0 : Fin 3) b)).hasFDerivAt.comp_hasDerivAt t h
  have h0 : ∀ b, NormedSpace.exp ((0 : ℝ) • circGen β γ) 0 b = (1 : R3) 0 b := by
    intro b
    rw [zero_smul, NormedSpace.exp_zero]
  have d0 := fun t => hd 0 t
  have d1 := fun t => hd 1 t
  have d2 := fun t => hd 2 t
  simp only [Matrix.mul_apply, Fin.sum_univ_three] at d0 d1 d2
  intro T
  have eT : T = NormedSpace.exp ((1 : ℝ) • circGen β γ) := by rw [one_smul]
  constructor
  · rw [eT]
    refine quadratic_nonneg (a := fun t => NormedSpace.exp (t • circGen β γ) 0 0)
      (b := fun t => NormedSpace.exp (t • circGen β γ) 0 1)
      (c := fun t => NormedSpace.exp (t • circGen β γ) 0 2) hβ hγ
      (fun t => (d0 t).congr_deriv ?_) (fun t => (d1 t).congr_deriv ?_)
      (fun t => (d2 t).congr_deriv ?_) ?_ zero_le_one
    · simp [circGen]; ring
    · simp [circGen]; ring
    · simp [circGen]; ring
    · simp only [h0]; simp
  · rw [eT]
    refine quadratic_nonneg (a := fun t => NormedSpace.exp (t • circGen β γ) 0 0)
      (b := fun t => NormedSpace.exp (t • circGen β γ) 0 2)
      (c := fun t => NormedSpace.exp (t • circGen β γ) 0 1) hγ hβ
      (fun t => (d0 t).congr_deriv ?_) (fun t => (d2 t).congr_deriv ?_)
      (fun t => (d1 t).congr_deriv ?_) ?_ zero_le_one
    · simp [circGen]; ring
    · simp [circGen]; ring
    · simp [circGen]; ring
    · simp only [h0]; simp

/-- Every element of the closure of the circulant Markov products satisfies `2ac ≥ b²` and
`2ab ≥ c²` for its first row `(a, b, c)`. -/
theorem circ_closure {T : R3} (hT : T ∈ closure circProducts) :
    0 ≤ 2 * T 0 0 * T 0 2 - T 0 1 ^ 2 ∧ 0 ≤ 2 * T 0 0 * T 0 1 - T 0 2 ^ 2 := by
  have hc : ∀ b, Continuous fun T : R3 => T 0 b := fun b => by fun_prop
  have hclosed : IsClosed {T : R3 | 0 ≤ 2 * T 0 0 * T 0 2 - T 0 1 ^ 2 ∧
      0 ≤ 2 * T 0 0 * T 0 1 - T 0 2 ^ 2} :=
    (isClosed_le continuous_const
      (((continuous_const.mul (hc 0)).mul (hc 2)).sub ((hc 1).pow 2))).inter
    (isClosed_le continuous_const
      (((continuous_const.mul (hc 0)).mul (hc 1)).sub ((hc 2).pow 2)))
  refine closure_minimal (fun T hT => ?_) hclosed hT
  obtain ⟨β, γ, hβ, hγ, rfl⟩ := circProducts_exp hT
  exact circ_exp hβ hγ

/-- `circ(τ, τ, τ²)` is outside the closure of the circulant Markov products. -/
theorem circTau_not_circulant : circTau ∉ closure circProducts := by
  intro h
  have h1 := (circ_closure h).1
  have h2 := two_tau_lt
  have h3 := tau_pos
  simp [circTau] at h1
  have : 0 < tau ^ 2 * (1 - 2 * tau) := by
    have : 0 < 1 - 2 * tau := by linarith
    positivity
  nlinarith

end WeylDivisible
