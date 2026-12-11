import OutputFeedbackGap.Statement

set_option autoImplicit false

/-!
# Sanity checks for the definitions

Equivalent forms of the definitions, the trivial direction, the degenerate dimensions, plants that
are and plants that are not stabilizable, controllable and observable, and the consequences of the
statement in the form "the least dimension is three".
-/

namespace OutputFeedbackGap

open Matrix

section Forms

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- Hurwitz in terms of the characteristic polynomial. -/
theorem isHurwitz_iff_charpoly (M : Matrix n n ℂ) :
    IsHurwitz M ↔ ∀ z ∈ M.charpoly.roots, z.re < 0 := by
  simp only [IsHurwitz, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.mem_roots M.charpoly_monic.ne_zero]

/-- Hurwitz in terms of eigenvectors. -/
theorem isHurwitz_iff_mulVec (M : Matrix n n ℂ) :
    IsHurwitz M ↔ ∀ (z : ℂ) (v : n → ℂ), v ≠ 0 → M *ᵥ v = z • v → z.re < 0 := by
  have key : ∀ z : ℂ, z ∈ spectrum ℂ M ↔ ∃ v : n → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v := fun z => by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    rw [sub_mulVec, Matrix.algebraMap_eq_diagonal, sub_eq_zero]
    have : (diagonal (algebraMap ℂ (n → ℂ) z)) *ᵥ v = z • v := by
      ext i
      simp [mulVec_diagonal]
    rw [this, eq_comm]
  simp only [IsHurwitz, key]
  exact ⟨fun h z v hv h1 => h z ⟨v, hv, h1⟩, fun h z ⟨v, hv, h1⟩ => h z v hv h1⟩

omit [Fintype n] [DecidableEq n] in
/-- The real closed loop is the complex closed loop with a real gain. -/
theorem toComplex_closedLoop (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K : Matrix m p ℝ) :
    toComplex (A + B * K * C) =
      toComplex A + toComplex B * toComplex K * toComplex C := by
  ext i j
  simp [Matrix.mul_apply]

/-- A plant stabilized by a real gain is stabilized by a complex gain. -/
theorem RealStabilizable.complex {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    (h : RealStabilizable A B C) : ComplexStabilizable A B C := by
  obtain ⟨K, hK⟩ := h
  exact ⟨toComplex K, toComplex_closedLoop A B C K ▸ hK⟩

/-- The zero gain: a plant with Hurwitz `A` is stabilized by a real gain. -/
theorem realStabilizable_of_isHurwitz {A : Matrix n n ℝ} (h : IsHurwitz (toComplex A))
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) : RealStabilizable A B C :=
  ⟨0, by simpa using h⟩

/-- Observability of `(A, C)` is controllability of `(Aᵀ, Cᵀ)`. -/
theorem observable_iff_controllable_transpose (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    Observable A C ↔ Controllable Aᵀ Cᵀ := by
  rw [Observable, Controllable, ← Matrix.rank_transpose]
  have : ∀ k : ℕ, Aᵀ ^ k * Cᵀ = (C * A ^ k)ᵀ := fun k => by
    rw [transpose_mul, transpose_pow]
  simp only [this]
  rfl

/-- A right inverse of the Kalman matrix certifies controllability. -/
theorem controllable_of_mul_eq_one {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {N : Matrix (Fin (Fintype.card n) × m) n ℝ}
    (h : (Matrix.of fun (i : n) (j : Fin (Fintype.card n) × m) => (A ^ (j.1 : ℕ) * B) i j.2) * N =
      1) : Controllable A B := by
  refine le_antisymm (Matrix.rank_le_card_height _) ?_
  have := Matrix.rank_mul_le_left
    (Matrix.of fun (i : n) (j : Fin (Fintype.card n) × m) => (A ^ (j.1 : ℕ) * B) i j.2) N
  rwa [h, Matrix.rank_one] at this

end Forms

/-! ### One input and one output: the gain is a scalar -/

section Scalar

variable {n : ℕ}

/-- With one input and one output the complex closed loop is `A + k b cᵀ`. -/
theorem complexStabilizable_iff_scalar (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) :
    ComplexStabilizable A (replicateCol (Fin 1) b) (replicateRow (Fin 1) c) ↔
      ∃ k : ℂ, IsHurwitz (toComplex A + k • toComplex (vecMulVec b c)) := by
  have key : ∀ K : Matrix (Fin 1) (Fin 1) ℂ,
      toComplex (replicateCol (Fin 1) b) * K * toComplex (replicateRow (Fin 1) c) =
        K 0 0 • toComplex (vecMulVec b c) := fun K => by
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply]
    ring
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨K 0 0, key K ▸ hK⟩
  · rintro ⟨k, hk⟩
    exact ⟨of fun _ _ => k, by rw [key]; exact hk⟩

/-- With one input and one output the real closed loop is `A + k b cᵀ`. -/
theorem realStabilizable_iff_scalar (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) :
    RealStabilizable A (replicateCol (Fin 1) b) (replicateRow (Fin 1) c) ↔
      ∃ k : ℝ, IsHurwitz (toComplex (A + k • vecMulVec b c)) := by
  have key : ∀ K : Matrix (Fin 1) (Fin 1) ℝ,
      replicateCol (Fin 1) b * K * replicateRow (Fin 1) c = K 0 0 • vecMulVec b c := fun K => by
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply]
    ring
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨K 0 0, key K ▸ hK⟩
  · rintro ⟨k, hk⟩
    exact ⟨of fun _ _ => k, by rw [key]; exact hk⟩

/-- `HasGap` in terms of vectors and scalars. -/
theorem hasGap_iff_scalar (n : ℕ) :
    HasGap n ↔ ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ),
      (∃ k : ℂ, IsHurwitz (toComplex A + k • toComplex (vecMulVec b c))) ∧
        ∀ k : ℝ, ¬ IsHurwitz (toComplex (A + k • vecMulVec b c)) := by
  constructor
  · rintro ⟨A, B, C, hc, hr⟩
    have hB : B = replicateCol (Fin 1) (fun i => B i 0) := by
      ext i j; rw [Subsingleton.elim j 0]; rfl
    have hC : C = replicateRow (Fin 1) (C 0) := by
      ext i j; rw [Subsingleton.elim i 0]; rfl
    rw [hB, hC] at hc hr
    exact ⟨A, fun i => B i 0, C 0, (complexStabilizable_iff_scalar _ _ _).1 hc,
      fun k hk => hr ((realStabilizable_iff_scalar _ _ _).2 ⟨k, hk⟩)⟩
  · rintro ⟨A, b, c, hc, hr⟩
    exact ⟨A, _, _, (complexStabilizable_iff_scalar _ _ _).2 hc,
      fun h => ((realStabilizable_iff_scalar _ _ _).1 h).elim hr⟩

end Scalar

/-! ### Degenerate dimensions -/

/-- The empty matrix has no eigenvalues and is Hurwitz. -/
theorem isHurwitz_zero (M : Matrix (Fin 0) (Fin 0) ℂ) : IsHurwitz M := by
  rw [isHurwitz_iff_mulVec]
  exact fun _ v hv _ => (hv (Subsingleton.elim v 0)).elim

/-- A `1 × 1` matrix is Hurwitz when its entry has negative real part. -/
theorem isHurwitz_one_iff (M : Matrix (Fin 1) (Fin 1) ℂ) : IsHurwitz M ↔ (M 0 0).re < 0 := by
  rw [isHurwitz_iff_mulVec]
  constructor
  · refine fun h => h (M 0 0) 1 one_ne_zero ?_
    ext i
    rw [Subsingleton.elim i 0]
    simp [mulVec, dotProduct]
  · intro h z v hv h1
    have h0 : v 0 ≠ 0 := fun h0 => hv (by ext i; rw [Subsingleton.elim i 0]; simpa using h0)
    have h2 : M 0 0 * v 0 = z * v 0 := by simpa [mulVec, dotProduct] using congrFun h1 0
    rwa [← mul_right_cancel₀ h0 h2]

theorem not_hasGap_zero : ¬ HasGap 0 := by
  rintro ⟨A, B, C, -, hr⟩
  exact hr ⟨0, isHurwitz_zero _⟩

/-- In dimension one the real part of a stabilizing gain stabilizes. -/
theorem not_hasGap_one : ¬ HasGap 1 := by
  rintro ⟨A, B, C, ⟨K, hK⟩, hr⟩
  refine hr ⟨K.map Complex.re, ?_⟩
  rw [isHurwitz_one_iff] at hK ⊢
  simpa [Matrix.mul_apply] using hK

theorem HasMinimalGap.hasGap {n : ℕ} (h : HasMinimalGap n) : HasGap n := by
  obtain ⟨A, B, C, -, -, h⟩ := h
  exact ⟨A, B, C, h⟩

/-! ### Plants that are, and that are not, stabilizable, controllable and observable -/

/-- The unstable scalar plant `x' = x + u`, `y = x` is stabilized by `u = -2 y`, it is controllable
and observable, and it is not stabilized by the zero gain. -/
theorem scalar_plant :
    RealStabilizable (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      Controllable (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      Observable (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ¬ IsHurwitz (toComplex (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have hc : Controllable (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine controllable_of_mul_eq_one (N := of fun _ _ => 1) ?_
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.mul_apply, Fintype.sum_prod_type]
  refine ⟨⟨of fun _ _ => -2, ?_⟩, hc, ?_, ?_⟩
  · rw [isHurwitz_one_iff]; norm_num [Matrix.mul_apply]
  · rw [observable_iff_controllable_transpose]; simpa using hc
  · rw [isHurwitz_one_iff]; norm_num

/-- With `B = 0` the feedback has no effect: the unstable plant `x' = x` is not stabilized by any
gain, real or complex. -/
theorem zero_input_plant (C : Matrix (Fin 1) (Fin 1) ℝ) :
    ¬ ComplexStabilizable (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) C := by
  rintro ⟨K, hK⟩
  rw [isHurwitz_one_iff] at hK
  norm_num at hK

/-- With `B = 0` no plant of positive dimension is controllable. -/
theorem not_controllable_zero {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ¬ Controllable A (0 : Matrix (Fin n) (Fin 1) ℝ) := by
  intro h
  rw [Controllable] at h
  have : (Matrix.of fun (i : Fin n) (j : Fin (Fintype.card (Fin n)) × Fin 1) =>
      (A ^ (j.1 : ℕ) * (0 : Matrix (Fin n) (Fin 1) ℝ)) i j.2) = 0 := by
    ext i j; simp
  rw [this, Matrix.rank_zero, Fintype.card_fin] at h
  omega

/-- The double integrator `x₁' = x₂`, `x₂' = u`, `y = x₁` is controllable and observable, and no
gain, real or complex, stabilizes it: the closed loop has the eigenvalues `± √k`. -/
theorem double_integrator :
    Controllable !![0, 1; 0, 0] !![0; 1] ∧ Observable !![0, 1; 0, 0] !![1, 0] ∧
      ¬ ComplexStabilizable !![0, 1; 0, 0] !![0; 1] !![1, 0] := by
  have hs : ∀ f : Fin (Fintype.card (Fin 2)) → ℝ,
      ∑ x, f x = f ⟨0, by simp⟩ + f ⟨1, by simp⟩ := fun f => Fin.sum_univ_two f
  refine ⟨?_, ?_, ?_⟩
  · refine controllable_of_mul_eq_one (N := of fun j i => if (j.1 : ℕ) = i then 0 else 1) ?_
    rw [← Matrix.ext_iff]
    simp [Fin.forall_fin_two, Matrix.mul_apply, Fintype.sum_prod_type, hs]
  · rw [observable_iff_controllable_transpose]
    refine controllable_of_mul_eq_one (N := of fun j i => if (j.1 : ℕ) = i then 1 else 0) ?_
    rw [← Matrix.ext_iff]
    simp [Fin.forall_fin_two, Matrix.mul_apply, Fintype.sum_prod_type, hs]
  · rintro ⟨K, hK⟩
    rw [isHurwitz_iff_mulVec] at hK
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (K 0 0) (n := 2) two_pos
    have key : ∀ w : ℂ, w ^ 2 = K 0 0 → w.re < 0 := fun w hw => by
      refine hK w ![1, w] (fun h => one_ne_zero (congrFun h 0)) ?_
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, ← hw, sq]
    have h1 := key z hz
    have h2 := key (-z) (by rw [neg_sq, hz])
    rw [Complex.neg_re] at h2
    linarith

/-! ### Consequences of the statement -/

/-- The statement splits in an existence part and a nonexistence part. -/
theorem statement_iff :
    Statement ↔ (∀ n, 3 ≤ n → HasMinimalGap n) ∧ ∀ n, n ≤ 2 → ¬ HasGap n := by
  constructor
  · intro h
    exact ⟨fun n hn => (h n).2.2 hn, fun n hn hg => by have := (h n).1.1 hg; omega⟩
  · rintro ⟨h1, h2⟩ n
    have h3 : HasGap n → 3 ≤ n := fun hg => by
      by_contra hn
      exact h2 n (by omega) hg
    exact ⟨⟨h3, fun hn => (h1 n hn).hasGap⟩, ⟨fun hg => h3 hg.hasGap, h1 n⟩⟩

/-- Under the statement three is the least gap dimension, among all plants and among minimal
plants. -/
theorem Statement.isLeast (h : Statement) :
    IsLeast {n | HasGap n} 3 ∧ IsLeast {n | HasMinimalGap n} 3 :=
  ⟨⟨(h 3).1.2 le_rfl, fun n hn => (h n).1.1 hn⟩, ⟨(h 3).2.2 le_rfl, fun n hn => (h n).2.1 hn⟩⟩

end OutputFeedbackGap
