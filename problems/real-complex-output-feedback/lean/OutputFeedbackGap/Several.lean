import OutputFeedbackGap.Main

set_option autoImplicit false

/-!
# Several inputs and outputs

For `m` inputs and `p` outputs, `m, p ≥ 1`, the gap between complex and real static output feedback
occurs in the state dimensions `n ≥ 3` and in no others.
-/

namespace OutputFeedbackGap

open Matrix

/-- In state dimension `n` some plant with `m` inputs and `p` outputs is stabilized by a complex
gain matrix and by no real one. -/
def HasGapOf (n m p : ℕ) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ),
    ComplexStabilizable A B C ∧ ¬ RealStabilizable A B C

/-- In state dimension `n` some controllable and observable plant with `m` inputs and `p` outputs is
stabilized by a complex gain matrix and by no real one. -/
def HasMinimalGapOf (n m p : ℕ) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ),
    Controllable A B ∧ Observable A C ∧ ComplexStabilizable A B C ∧ ¬ RealStabilizable A B C

/-- The definitions for one input and one output are the case `m = p = 1`. -/
theorem hasGap_iff_hasGapOf (n : ℕ) :
    (HasGap n ↔ HasGapOf n 1 1) ∧ (HasMinimalGap n ↔ HasMinimalGapOf n 1 1) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-! ### At most two states -/

section Two

variable {m p : Type*} [Fintype m] [Fintype p]

/-- Two states: a plant stabilized by a complex gain matrix is stabilized by a real one. -/
theorem realStabilizable_two {A : Matrix (Fin 2) (Fin 2) ℝ} {B : Matrix (Fin 2) m ℝ}
    {C : Matrix p (Fin 2) ℝ} (h : ComplexStabilizable A B C) : RealStabilizable A B C := by
  obtain ⟨K, hK⟩ := h
  set K₁ : Matrix m p ℝ := K.map Complex.re
  set K₂ : Matrix m p ℝ := K.map Complex.im
  set P : Matrix (Fin 2) (Fin 2) ℝ := A + B * K₁ * C
  set Q : Matrix (Fin 2) (Fin 2) ℝ := B * K₂ * C
  have hM : toComplex A + toComplex B * K * toComplex C =
      toComplex P + Complex.I • toComplex Q := by
    have hsplit : K = toComplex K₁ + Complex.I • toComplex K₂ := by
      ext i j
      simp [K₁, K₂, mul_comm Complex.I]
    rw [hsplit, Matrix.mul_add, Matrix.add_mul, ← add_assoc, ← toComplex_closedLoop,
      Matrix.mul_smul, Matrix.smul_mul, ← toComplex_mul, ← toComplex_mul]
  rw [hM] at hK
  obtain ⟨g1, g2⟩ := hK.two
  -- the line of real gains `K₁ + x K₂`
  set t := P.trace
  set d := P.det
  set τ := Q.trace
  set q := Q.det
  set δ := P 0 0 * Q 1 1 + P 1 1 * Q 0 0 - P 0 1 * Q 1 0 - P 1 0 * Q 0 1
  have hTc : (toComplex P + Complex.I • toComplex Q).trace = t + Complex.I * τ := by
    simp [t, τ, Matrix.trace_fin_two]
  have hDc : (toComplex P + Complex.I • toComplex Q).det = (d - q : ℝ) + Complex.I * δ := by
    simp only [d, q, δ, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    push_cast
    linear_combination ((Q 0 0 : ℂ) * Q 1 1 - (Q 0 1 : ℂ) * Q 1 0) * Complex.I_mul_I
  rw [hTc] at g1 g2
  rw [hDc] at g2
  have h1 : t < 0 := by simpa using g1
  have h2 : 0 < t ^ 2 * (d - q) + t * τ * δ - δ ^ 2 := by simpa using g2
  have key : ∀ x : ℝ, t + x * τ < 0 → 0 < d + x * δ + x ^ 2 * q → RealStabilizable A B C :=
    fun x e1 e2 => by
    refine ⟨K₁ + x • K₂, ?_⟩
    have e : A + B * (K₁ + x • K₂) * C = P + x • Q := by
      rw [Matrix.mul_add, Matrix.add_mul, ← add_assoc, Matrix.mul_smul, Matrix.smul_mul]
    rw [e]
    refine isHurwitz_two ?_ ?_
    · rwa [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    · have : (P + x • Q).det = d + x * δ + x ^ 2 * q := by
        simp only [d, q, δ, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rwa [this]
  by_cases hq : q = 0
  · rcases lt_or_ge (τ * δ) 0 with hneg | hpos
    · -- a large gain works
      have hδ : δ ≠ 0 := fun h => by simp [h] at hneg
      have hnd : 0 < -(τ * δ) := by linarith
      refine key ((|d| + 1) / -(τ * δ) * -τ) ?_ ?_
      · have : 0 ≤ (|d| + 1) / -(τ * δ) * τ ^ 2 := by positivity
        linarith
      · have : (|d| + 1) / -(τ * δ) * -τ * δ = |d| + 1 := by
          have hτ : τ ≠ 0 := fun h => by simp [h] at hneg
          field_simp
        rw [this, hq]
        linarith [neg_abs_le d]
    · -- the real part of the gain works
      refine key 0 (by linarith) ?_
      have h3 : t * (τ * δ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1.le hpos
      have h4 : 0 < t ^ 2 * d := by rw [hq] at h2; nlinarith [sq_nonneg δ]
      have := (pos_iff_pos_of_mul_pos h4).1 (sq_pos_of_neg h1)
      linarith
  · -- `B K₂ C` is invertible, so `B K C` takes every value
    have hu : IsUnit Q.det := isUnit_iff_ne_zero.2 hq
    refine ⟨K₂ * C * Q⁻¹ * (-1 - A) * Q⁻¹ * B * K₂, ?_⟩
    have e : A + B * (K₂ * C * Q⁻¹ * (-1 - A) * Q⁻¹ * B * K₂) * C = -1 := by
      have : B * (K₂ * C * Q⁻¹ * (-1 - A) * Q⁻¹ * B * K₂) * C =
          (Q * Q⁻¹) * (-1 - A) * (Q⁻¹ * Q) := by
        simp only [Q, Matrix.mul_assoc]
      rw [this, Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
        Matrix.mul_one]
      abel
    rw [e]
    refine isHurwitz_two ?_ ?_
    · norm_num [Matrix.trace_fin_two]
    · norm_num [Matrix.det_fin_two]

end Two

/-- There is no gap with at most two states. -/
theorem not_hasGapOf {n m p : ℕ} (hn : n ≤ 2) : ¬ HasGapOf n m p := by
  rintro ⟨A, B, C, hc, hr⟩
  interval_cases n
  · exact hr ⟨0, isHurwitz_zero _⟩
  · obtain ⟨K, hK⟩ := hc
    refine hr ⟨K.map Complex.re, ?_⟩
    rw [isHurwitz_one_iff] at hK ⊢
    simpa [Matrix.mul_apply] using hK
  · exact hr (realStabilizable_two hc)

/-! ### Zero columns and zero rows -/

section Zero

variable {n m p : ℕ}

/-- Selection of the first of `m` inputs. -/
def select (R : Type*) [Ring R] (hm : 0 < m) : Matrix (Fin 1) (Fin m) R :=
  of fun _ j => if j = ⟨0, hm⟩ then 1 else 0

theorem select_mul_transpose (R : Type*) [Ring R] (hm : 0 < m) :
    select R hm * (select R hm)ᵀ = 1 := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [select, Matrix.mul_apply]

theorem toComplex_select (hm : 0 < m) : toComplex (select ℝ hm) = select ℂ hm := by
  ext i j
  simp only [select, Matrix.map_apply, of_apply]
  split_ifs <;> simp

theorem Controllable.select (hm : 0 < m) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin 1) ℝ} (h : Controllable A B) :
    Controllable A (B * OutputFeedbackGap.select ℝ hm) := by
  refine le_antisymm (Matrix.rank_le_card_height _) ?_
  refine h.symm.le.trans ?_
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨⟨k, l⟩, rfl⟩
  refine ⟨⟨k, ⟨0, hm⟩⟩, ?_⟩
  ext i
  rw [Subsingleton.elim l 0]
  simp only [Matrix.col, transpose_apply, of_apply, ← Matrix.mul_assoc]
  rw [Matrix.mul_apply]
  simp [OutputFeedbackGap.select]

theorem Observable.select (hp : 0 < p) {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin 1) (Fin n) ℝ} (h : Observable A C) :
    Observable A ((OutputFeedbackGap.select ℝ hp)ᵀ * C) := by
  rw [observable_iff_controllable_transpose] at h ⊢
  rw [transpose_mul, transpose_transpose]
  exact h.select hp

/-- Zero columns of `B` and zero rows of `C` keep a gap. -/
theorem HasMinimalGap.of (hm : 0 < m) (hp : 0 < p) (h : HasMinimalGap n) :
    HasMinimalGapOf n m p := by
  obtain ⟨A, B, C, hc, ho, ⟨K, hK⟩, hr⟩ := h
  refine ⟨A, B * select ℝ hm, (select ℝ hp)ᵀ * C, hc.select hm, ho.select hp,
    ⟨(select ℂ hm)ᵀ * K * select ℂ hp, ?_⟩, ?_⟩
  · have e : toComplex (B * select ℝ hm) * ((select ℂ hm)ᵀ * K * select ℂ hp) *
        toComplex ((select ℝ hp)ᵀ * C) = toComplex B * K * toComplex C := by
      have hs : toComplex (select ℝ hp)ᵀ = (select ℂ hp)ᵀ := by
        rw [← toComplex_select]; rfl
      rw [toComplex_mul, toComplex_mul, toComplex_select, hs]
      calc _ = toComplex B * ((select ℂ hm * (select ℂ hm)ᵀ) * K *
            (select ℂ hp * (select ℂ hp)ᵀ)) * toComplex C := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [select_mul_transpose, select_mul_transpose, Matrix.one_mul, Matrix.mul_one]
    rwa [e]
  · rintro ⟨L, hL⟩
    refine hr ⟨select ℝ hm * L * (select ℝ hp)ᵀ, ?_⟩
    have e : B * select ℝ hm * L * ((select ℝ hp)ᵀ * C) =
        B * (select ℝ hm * L * (select ℝ hp)ᵀ) * C := by simp only [Matrix.mul_assoc]
    rwa [e] at hL

end Zero

/-- With `m ≥ 1` inputs and `p ≥ 1` outputs the gap occurs in the state dimensions `n ≥ 3` and in no
others, both among all plants and among controllable and observable plants. -/
theorem hasGapOf_iff (n : ℕ) {m p : ℕ} (hm : 0 < m) (hp : 0 < p) :
    (HasGapOf n m p ↔ 3 ≤ n) ∧ (HasMinimalGapOf n m p ↔ 3 ≤ n) := by
  have h1 : HasGapOf n m p → 3 ≤ n := fun h => by
    by_contra hn
    exact not_hasGapOf (by omega) h
  have h2 : HasMinimalGapOf n m p → HasGapOf n m p := fun ⟨A, B, C, _, _, h⟩ => ⟨A, B, C, h⟩
  have h3 : 3 ≤ n → HasMinimalGapOf n m p := fun hn => (hasMinimalGap hn).of hm hp
  exact ⟨⟨h1, fun h => h2 (h3 h)⟩, ⟨fun h => h1 (h2 h), h3⟩⟩

end OutputFeedbackGap
