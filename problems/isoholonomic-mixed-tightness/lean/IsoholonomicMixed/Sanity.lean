import IsoholonomicMixed.Spectrum

/-! # Witnesses and degenerate cases of the definitions -/

namespace IsoholonomicMixed

open Matrix Set
open scoped ComplexOrder

/-- The bound in the source's form: `∑ θ_a (2π - θ_a)` over phases in `[0, 2π]`. -/
theorem isoBoundSq_diagonal {k : ℕ} (θ : Fin k → ℝ) (h0 : ∀ a, 0 ≤ θ a)
    (h1 : ∀ a, θ a ≤ 2 * Real.pi) :
    isoBoundSq (diagonal fun a => Complex.exp (Complex.I * θ a)) =
      ∑ a, θ a * (2 * Real.pi - θ a) := by
  have hroots : (diagonal fun a => Complex.exp (Complex.I * θ a)).charpoly.roots =
      Finset.univ.val.map fun a => Complex.exp (Complex.I * θ a) := by
    rw [Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod,
      show Multiset.map (fun i => Polynomial.X - Polynomial.C (Complex.exp (Complex.I * θ i)))
        Finset.univ.val = (Finset.univ.val.map fun a => Complex.exp (Complex.I * θ a)).map
          (fun a => Polynomial.X - Polynomial.C a) by rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]
  rw [isoBoundSq, hroots, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hπ := Real.pi_pos
  have h := angle_term (p := 1 - θ a / (2 * Real.pi))
    (by rw [sub_nonneg, div_le_one (by positivity)]; exact h1 a)
    (by
      have : 0 ≤ θ a / (2 * Real.pi) := div_nonneg (h0 a) (by positivity)
      linarith)
  have e : Complex.exp (-(2 * Real.pi * Complex.I) * ((1 - θ a / (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * θ a) := by
    have hπC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    have e2 : -(2 * Real.pi * Complex.I) * ((1 - θ a / (2 * Real.pi) : ℝ) : ℂ) =
        Complex.I * θ a - 2 * Real.pi * Complex.I := by
      push_cast
      field_simp
      ring
    rw [e2, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  rw [e] at h
  rw [Function.comp_apply, h]
  field_simp
  ring

theorem isoBoundSq_one (k : ℕ) : isoBoundSq (1 : Matrix (Fin k) (Fin k) ℂ) = 0 := by
  have h := isoBoundSq_diagonal (fun _ : Fin k => (0 : ℝ)) (fun _ => le_rfl)
    (fun _ => by positivity)
  simpa using h

/-- The state of a frame family is positive with trace `∑ p_j m_j`; it is a density operator iff
this number is `1`. -/
theorem state_posSemidef {N l : ℕ} {m : Fin l → ℕ} {p : Fin l → ℝ} (hp : ∀ j, 0 < p j)
    (E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ) : (state p E).PosSemidef := by
  unfold state
  refine posSemidef_sum _ fun j _ => (posSemidef_self_mul_conjTranspose (E j)).smul ?_
  exact_mod_cast (hp j).le

theorem state_trace {N l : ℕ} {m : Fin l → ℕ} {p : Fin l → ℝ}
    {E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hE : IsFrames E) :
    (state p E).trace = ∑ j, (p j : ℂ) * m j := by
  unfold state
  rw [trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trace_smul, trace_mul_comm, hE.1, trace_one, Fintype.card_fin, smul_eq_mul]

/-- The constant curve is a horizontal loop. -/
theorem constant_loop {N l : ℕ} {m : Fin l → ℕ} (p : Fin l → ℝ) (T : ℝ)
    {E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hE : IsFrames E) :
    IsHorizontalLoop p T (fun _ => E) fun _ _ => 0 :=
  ⟨fun t _ _ _ _ => hasDerivWithinAt_const t _ _, fun _ _ _ => continuousOn_const, fun _ _ => hE,
    fun _ _ _ => Matrix.mul_zero _, rfl⟩

/-- The constant curve: holonomy `1`, length `0`, bound `0`. -/
theorem attained_one {N l : ℕ} {m : Fin l → ℕ} (p : Fin l → ℝ) (T : ℝ)
    {E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hE : IsFrames E) :
    Attained p T E fun _ => 1 := by
  refine ⟨fun _ => E, fun _ _ => 0, constant_loop p T hE, rfl, fun j => (Matrix.mul_one _).symm, ?_⟩
  simp [length, boundSq, isoBoundSq_one]

/-- Frame families exist in every dimension that is at least the rank; here the standard one. -/
theorem exists_frames {N l : ℕ} {m : Fin l → ℕ} (h : ∑ j, m j ≤ N) :
    ∃ E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ, IsFrames E := by
  obtain ⟨e⟩ : Nonempty ((Σ j, Fin (m j)) ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sigma] using h)
  refine ⟨fun j => Matrix.of fun r a => if r = e ⟨j, a⟩ then 1 else 0, fun j => ?_,
    fun j k hjk => ?_⟩
  · ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
  · ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r = e ⟨k, b⟩
    · rw [if_neg (c := r = e ⟨j, a⟩), star_zero, zero_mul]
      exact fun h' => hjk (congrArg Sigma.fst (e.injective (h'.symm.trans hr)))
    · rw [if_neg hr, mul_zero]

/-- The hypotheses of the statement are satisfiable: one eigenvalue of multiplicity one on `ℂ`. -/
theorem statement_witness :
    (∃ (N l : ℕ) (m : Fin l → ℕ) (p : Fin l → ℝ) (_ : ∀ j, 0 < p j) (_ : Function.Injective p)
      (E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ) (_ : IsFrames E) (T : ℝ) (_ : 0 < T),
      (∃ (F F' : ℝ → ∀ j, Matrix (Fin N) (Fin (m j)) ℂ) (_ : IsHorizontalLoop p T F F')
        (_ : F 0 = E), (∃ _ : Fin l, True) ∧ ∃ _ : Fin l, True) ∧
      ∃ (Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ)
        (_ : ∀ j, Γ j ∈ unitary (Matrix (Fin (m j)) (Fin (m j)) ℂ)), True) ∧
    ∃ (l : ℕ) (p : Fin l → ℝ) (_ : ∀ j, 0 < p j) (_ : Function.Injective p)
      (E : Fin l → Matrix (Fin l) (Fin 1) ℂ) (_ : IsFrames (m := fun _ => 1) E) (T : ℝ)
      (_ : 0 < T) (Γ : Fin l → Matrix (Fin 1) (Fin 1) ℂ)
      (_ : ∀ j, Γ j ∈ unitary (Matrix (Fin 1) (Fin 1) ℂ)), True := by
  obtain ⟨E, hE⟩ := exists_frames (N := 1) (l := 1) (m := fun _ => 1) (by simp)
  exact ⟨⟨1, 1, fun _ => 1, fun _ => 1, fun _ => one_pos, Function.injective_of_subsingleton _, E,
      hE, 1, one_pos, ⟨fun _ => E, fun _ _ => 0, constant_loop _ _ hE, rfl, ⟨0, trivial⟩, 0,
      trivial⟩, fun _ => 1, fun _ => one_mem _, trivial⟩, 1, fun _ => 1, fun _ => one_pos,
    Function.injective_of_subsingleton _, E, hE, 1, one_pos, fun _ => 1, fun _ => one_mem _,
    trivial⟩

end IsoholonomicMixed
