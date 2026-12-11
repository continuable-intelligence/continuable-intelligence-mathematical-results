import CrossMoments.Sufficient

/-! # The criterion -/

set_option autoImplicit false

namespace CrossMoments

open Matrix
open scoped ComplexOrder

variable {q k : ℕ}

/-! ### Necessity -/

/-- Evaluation of vector polynomials at a point `(t, r)` of the cross. -/
noncomputable def evalMat (k q : ℕ) (t r : ℝ) : Matrix (Fin q) (Mon k × Fin q) ℂ :=
  Matrix.of fun p s => if s.2 = p then (match s.1 with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl i) => (t : ℂ) ^ (i.1 + 1)
    | Sum.inr (Sum.inr i) => (r : ℂ) ^ (i.1 + 1)) else 0

/-- The scalar value of a monomial. -/
noncomputable def mval (t r : ℝ) : Mon k → ℂ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl i) => (t : ℂ) ^ (i.1 + 1)
  | Sum.inr (Sum.inr i) => (r : ℂ) ^ (i.1 + 1)

theorem evalMat_apply (t r : ℝ) (p : Fin q) (s : Mon k × Fin q) :
    evalMat k q t r p s = if s.2 = p then mval t r s.1 else 0 := by
  obtain ⟨s, p'⟩ := s
  rcases s with _ | _ | _ <;> rfl

theorem evalMat_sandwich (t r : ℝ) (A : Matrix (Fin q) (Fin q) ℂ) (s s' : Mon k × Fin q) :
    ((evalMat k q t r)ᴴ * A * evalMat k q t r) s s' =
      mval t r s.1 * mval t r s'.1 * A s.2 s'.2 := by
  have hreal : (starRingEnd ℂ) (mval t r s.1) = mval t r s.1 := by
    obtain ⟨s, p⟩ := s
    rcases s with _ | _ | _ <;> simp [mval]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, evalMat_apply]
  rw [Finset.sum_eq_single s'.2]
  · rw [Finset.sum_eq_single s.2]
    · simp only [if_true, RCLike.star_def, hreal]
      ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem moment_decomposition {S₀ : Matrix (Fin q) (Fin q) ℂ} {a b : ℕ → Matrix (Fin q) (Fin q) ℂ}
    {n m : ℕ} {t : Fin n → ℝ} {A : Fin n → Matrix (Fin q) (Fin q) ℂ} {r : Fin m → ℝ}
    {B : Fin m → Matrix (Fin q) (Fin q) ℂ} (h0 : ∑ l, A l + ∑ l, B l = S₀)
    (hm : ∀ j, 1 ≤ j → j ≤ 2 * k →
      ∑ l, ((t l : ℂ) ^ j) • A l = a j ∧ ∑ l, ((r l : ℂ) ^ j) • B l = b j) :
    momentMatrix k S₀ a b =
      ∑ l, (evalMat k q (t l) 0)ᴴ * A l * evalMat k q (t l) 0 +
        ∑ l, (evalMat k q 0 (r l))ᴴ * B l * evalMat k q 0 (r l) := by
  ext s s'
  have ha : ∀ j, 1 ≤ j → j ≤ 2 * k → ∀ p p', a j p p' = ∑ l, (t l : ℂ) ^ j * A l p p' := by
    intro j h1 h2 p p'
    rw [← (hm j h1 h2).1, Matrix.sum_apply]
    rfl
  have hb : ∀ j, 1 ≤ j → j ≤ 2 * k → ∀ p p', b j p p' = ∑ l, (r l : ℂ) ^ j * B l p p' := by
    intro j h1 h2 p p'
    rw [← (hm j h1 h2).2, Matrix.sum_apply]
    rfl
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  simp only [evalMat_sandwich]
  obtain ⟨s, p⟩ := s
  obtain ⟨s', p'⟩ := s'
  rcases s with _ | i | i <;> rcases s' with _ | j | j
  · change S₀ p p' = _
    rw [← h0, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
    simp [mval]
  · change a (j.1 + 1) p p' = _
    rw [ha _ (by omega) (by omega)]
    simp [mval]
  · change b (j.1 + 1) p p' = _
    rw [hb _ (by omega) (by omega)]
    simp [mval]
  · change a (i.1 + 1) p p' = _
    rw [ha _ (by omega) (by omega)]
    simp [mval]
  · change a (i.1 + 1 + (j.1 + 1)) p p' = _
    rw [ha _ (by omega) (by omega)]
    simp [mval, pow_add]
  · change (0 : ℂ) = _
    simp [mval]
  · change b (i.1 + 1) p p' = _
    rw [hb _ (by omega) (by omega)]
    simp [mval]
  · change (0 : ℂ) = _
    simp [mval]
  · change b (i.1 + 1 + (j.1 + 1)) p p' = _
    rw [hb _ (by omega) (by omega)]
    simp [mval, pow_add]

/-- A sum of positive semidefinite matrices annihilates a vector only if every summand does. -/
theorem sum_mulVec_eq_zero {ι n : Type*} [Fintype n] (s : Finset ι) (M : ι → Matrix n n ℂ)
    (hM : ∀ l ∈ s, (M l).PosSemidef) (f : n → ℂ) (hf : star f ⬝ᵥ ((∑ l ∈ s, M l) *ᵥ f) = 0) :
    ∀ l ∈ s, M l *ᵥ f = 0 := by
  classical
  rw [Matrix.sum_mulVec, dotProduct_sum] at hf
  have hnn : ∀ l ∈ s, 0 ≤ star f ⬝ᵥ (M l *ᵥ f) := fun l hl => (hM l hl).dotProduct_mulVec_nonneg f
  intro l hl
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hf l hl
  exact ((hM l hl).dotProduct_mulVec_zero_iff f).1 h0

theorem sum_mon {M : Type*} [AddCommMonoid M] (g : Mon k × Fin q → M) :
    ∑ s, g s = ∑ p, g (Sum.inl (), p) + (∑ i : Fin k, ∑ p, g (Sum.inr (Sum.inl i), p) +
      ∑ i : Fin k, ∑ p, g (Sum.inr (Sum.inr i), p)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp

theorem eval_mulVec (t r : ℝ) (f : Mon k × Fin q → ℂ) (p : Fin q) :
    (evalMat k q t r *ᵥ f) p = f (Sum.inl (), p) +
      (∑ i : Fin k, (t : ℂ) ^ (i.1 + 1) * f (Sum.inr (Sum.inl i), p) +
        ∑ i : Fin k, (r : ℂ) ^ (i.1 + 1) * f (Sum.inr (Sum.inr i), p)) := by
  rw [Matrix.mulVec, dotProduct, sum_mon]
  simp [evalMat_apply, mval]

theorem eval_mulX (hk : 0 < k) (t : ℝ) (f : Mon k × Fin q → ℂ)
    (hf : ∀ (i : Fin k) (p : Fin q), i.1 + 1 = k → f (Sum.inr (Sum.inl i), p) = 0) :
    evalMat k q t 0 *ᵥ mulX f = (t : ℂ) • (evalMat k q t 0 *ᵥ f) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  funext p
  rw [Pi.smul_apply, eval_mulVec, eval_mulVec, Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := k')
    (f := fun i => (t : ℂ) ^ (i.1 + 1) * f (Sum.inr (Sum.inl i), p))]
  have h1 : f (Sum.inr (Sum.inl (Fin.last k')), p) = 0 := hf _ _ (by simp)
  have h2 : ∀ i : Fin k', mulX f (Sum.inr (Sum.inl i.succ), p) =
      f (Sum.inr (Sum.inl i.castSucc), p) := by
    intro i
    rw [mulX, dif_pos (show 0 < i.succ.1 by simp)]
    rfl
  have h3 : mulX f (Sum.inr (Sum.inl (0 : Fin (k' + 1))), p) = f (Sum.inl (), p) := by
    rw [mulX, dif_neg (by simp)]
  have h4 : mulX f (Sum.inl (), p) = 0 := rfl
  have h5 : ∀ i : Fin (k' + 1), ((0 : ℝ) : ℂ) ^ (i.1 + 1) = 0 := fun i => by simp
  rw [h1, h3, h4]
  simp only [h2, h5, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, zero_add, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, Fin.val_castSucc]
    ring

theorem eval_mulX_zero (r : ℝ) (f : Mon k × Fin q → ℂ) : evalMat k q 0 r *ᵥ mulX f = 0 := by
  funext p
  rw [eval_mulVec]
  have h4 : mulX f (Sum.inl (), p) = 0 := rfl
  have h5 : ∀ i : Fin k, mulX f (Sum.inr (Sum.inr i), p) = 0 := fun _ => rfl
  have h6 : ∀ i : Fin k, ((0 : ℝ) : ℂ) ^ (i.1 + 1) = 0 := fun i => by simp
  simp only [h4, h5, h6, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

theorem eval_mulY (hk : 0 < k) (r : ℝ) (f : Mon k × Fin q → ℂ)
    (hf : ∀ (i : Fin k) (p : Fin q), i.1 + 1 = k → f (Sum.inr (Sum.inr i), p) = 0) :
    evalMat k q 0 r *ᵥ mulY f = (r : ℂ) • (evalMat k q 0 r *ᵥ f) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  funext p
  rw [Pi.smul_apply, eval_mulVec, eval_mulVec, Fin.sum_univ_succ
    (f := fun i => (r : ℂ) ^ (i.1 + 1) * mulY f (Sum.inr (Sum.inr i), p)),
    Fin.sum_univ_castSucc (n := k')
      (f := fun i => (r : ℂ) ^ (i.1 + 1) * f (Sum.inr (Sum.inr i), p))]
  have h1 : f (Sum.inr (Sum.inr (Fin.last k')), p) = 0 := hf _ _ (by simp)
  have h2 : ∀ i : Fin k', mulY f (Sum.inr (Sum.inr i.succ), p) =
      f (Sum.inr (Sum.inr i.castSucc), p) := by
    intro i
    rw [mulY, dif_pos (show 0 < i.succ.1 by simp)]
    rfl
  have h3 : mulY f (Sum.inr (Sum.inr (0 : Fin (k' + 1))), p) = f (Sum.inl (), p) := by
    rw [mulY, dif_neg (by simp)]
  have h4 : mulY f (Sum.inl (), p) = 0 := rfl
  have h5 : ∀ i : Fin (k' + 1), ((0 : ℝ) : ℂ) ^ (i.1 + 1) = 0 := fun i => by simp
  rw [h1, h3, h4]
  simp only [h2, h5, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, zero_add, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, Fin.val_castSucc]
    ring

theorem eval_mulY_zero (t : ℝ) (f : Mon k × Fin q → ℂ) : evalMat k q t 0 *ᵥ mulY f = 0 := by
  funext p
  rw [eval_mulVec]
  have h4 : mulY f (Sum.inl (), p) = 0 := rfl
  have h5 : ∀ i : Fin k, mulY f (Sum.inr (Sum.inl i), p) = 0 := fun _ => rfl
  have h6 : ∀ i : Fin k, ((0 : ℝ) : ℂ) ^ (i.1 + 1) = 0 := fun i => by simp
  simp only [h4, h5, h6, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

theorem necessity {S₀ : Matrix (Fin q) (Fin q) ℂ} {a b : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (h : IsRepresented k S₀ a b) :
    (momentMatrix k S₀ a b).PosSemidef ∧ RecursiveX k S₀ a b ∧ RecursiveY k S₀ a b := by
  obtain ⟨n, m, t, A, r, B, hA, hB, h0, hm⟩ := h
  have hdec := moment_decomposition h0 hm
  have hPA : ∀ l, ((evalMat k q (t l) 0)ᴴ * A l * evalMat k q (t l) 0).PosSemidef := fun l =>
    (hA l).conjTranspose_mul_mul_same _
  have hPB : ∀ l, ((evalMat k q 0 (r l))ᴴ * B l * evalMat k q 0 (r l)).PosSemidef := fun l =>
    (hB l).conjTranspose_mul_mul_same _
  have hSA : (∑ l, (evalMat k q (t l) 0)ᴴ * A l * evalMat k q (t l) 0).PosSemidef :=
    Matrix.posSemidef_sum _ fun l _ => hPA l
  have hSB : (∑ l, (evalMat k q 0 (r l))ᴴ * B l * evalMat k q 0 (r l)).PosSemidef :=
    Matrix.posSemidef_sum _ fun l _ => hPB l
  have hkill : ∀ f : Mon k × Fin q → ℂ, momentMatrix k S₀ a b *ᵥ f = 0 →
      (∀ l, A l *ᵥ (evalMat k q (t l) 0 *ᵥ f) = 0) ∧
        ∀ l, B l *ᵥ (evalMat k q 0 (r l) *ᵥ f) = 0 := by
    intro f hf
    have h1 : star f ⬝ᵥ (momentMatrix k S₀ a b *ᵥ f) = 0 := by rw [hf, dotProduct_zero]
    rw [hdec, Matrix.add_mulVec, dotProduct_add] at h1
    have h2 := (add_eq_zero_iff_of_nonneg (hSA.dotProduct_mulVec_nonneg f)
      (hSB.dotProduct_mulVec_nonneg f)).1 h1
    have hform : ∀ (Ev : Matrix (Fin q) (Mon k × Fin q) ℂ) (C : Matrix (Fin q) (Fin q) ℂ),
        C.PosSemidef → (Evᴴ * C * Ev) *ᵥ f = 0 → C *ᵥ (Ev *ᵥ f) = 0 := by
      intro Ev C hC h3
      refine (hC.dotProduct_mulVec_zero_iff _).1 ?_
      have h4 : star f ⬝ᵥ ((Evᴴ * C * Ev) *ᵥ f) = 0 := by rw [h3, dotProduct_zero]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.star_mulVec] at h4
      exact h4
    refine ⟨fun l => hform _ _ (hA l) ?_, fun l => hform _ _ (hB l) ?_⟩
    · exact sum_mulVec_eq_zero Finset.univ _ (fun l _ => hPA l) f h2.1 l (Finset.mem_univ l)
    · exact sum_mulVec_eq_zero Finset.univ _ (fun l _ => hPB l) f h2.2 l (Finset.mem_univ l)
  refine ⟨by rw [hdec]; exact hSA.add hSB, fun f hf htop => ?_, fun f hf htop => ?_⟩
  · by_cases hk : 0 < k
    · obtain ⟨h1, -⟩ := hkill f hf
      rw [hdec, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec,
        Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro l _
        rw [← Matrix.mulVec_mulVec, eval_mulX_zero, Matrix.mulVec_zero]
      · intro l _
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, eval_mulX hk _ f htop,
          Matrix.mulVec_smul, h1, smul_zero, Matrix.mulVec_zero]
    · have : mulX f = 0 := by
        funext s
        obtain ⟨s, p⟩ := s
        rcases s with _ | i | i
        · rfl
        · exact absurd i.2 (by omega)
        · rfl
      rw [this, Matrix.mulVec_zero]
  · by_cases hk : 0 < k
    · obtain ⟨-, h1⟩ := hkill f hf
      rw [hdec, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec,
        Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro l _
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, eval_mulY hk _ f htop,
          Matrix.mulVec_smul, h1, smul_zero, Matrix.mulVec_zero]
      · intro l _
        rw [← Matrix.mulVec_mulVec, eval_mulY_zero, Matrix.mulVec_zero]
    · have : mulY f = 0 := by
        funext s
        obtain ⟨s, p⟩ := s
        rcases s with _ | i | i
        · rfl
        · rfl
        · exact absurd i.2 (by omega)
      rw [this, Matrix.mulVec_zero]

/-! ### Sufficiency -/

open scoped MatrixOrder in
theorem exists_factor {n : Type*} [Fintype n] {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    ∃ N : Matrix n n ℂ, M = Nᴴ * N := by
  classical
  obtain ⟨N, hN⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  exact ⟨N, hN⟩

theorem sufficiency {S₀ : Matrix (Fin q) (Fin q) ℂ} {a b : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hM : (momentMatrix k S₀ a b).PosSemidef) (hX : RecursiveX k S₀ a b)
    (hY : RecursiveY k S₀ a b) : IsRepresented k S₀ a b := by
  classical
  obtain ⟨N, hN⟩ := exists_factor hM
  let col : Mon k × Fin q → EuclideanSpace ℂ (Mon k × Fin q) :=
    fun s => WithLp.toLp 2 fun i => N i s
  have hcol : ∀ s s', inner ℂ (col s) (col s') = momentMatrix k S₀ a b s s' := by
    intro s s'
    rw [hN, PiLp.inner_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [col, mul_comm]
  have hcomb : ∀ f : Mon k × Fin q → ℂ, ∑ s, f s • col s = WithLp.toLp 2 (N *ᵥ f) := by
    intro f
    ext i
    simp [col, Matrix.mulVec, dotProduct, mul_comm]
  have hker : ∀ f : Mon k × Fin q → ℂ, ∑ s, f s • col s = 0 ↔ momentMatrix k S₀ a b *ᵥ f = 0 := by
    intro f
    rw [hcomb, hN, Matrix.conjTranspose_mul_self_mulVec_eq_zero]
    constructor
    · intro h
      exact congrArg WithLp.ofLp h
    · intro h
      rw [h]
      rfl
  let c : Fin q → EuclideanSpace ℂ (Mon k × Fin q) := fun p => col (Sum.inl (), p)
  let X : Fin k → Fin q → EuclideanSpace ℂ (Mon k × Fin q) :=
    fun i p => col (Sum.inr (Sum.inl i), p)
  let Z : Fin k → Fin q → EuclideanSpace ℂ (Mon k × Fin q) :=
    fun i p => col (Sum.inr (Sum.inr i), p)
  have hXZ : ∀ i p j r, inner ℂ (X i p) (Z j r) = 0 := fun i p j r => hcol _ _
  have hZX : ∀ i p j r, inner ℂ (Z i p) (X j r) = 0 := fun i p j r => hcol _ _
  let F : (Fin q → ℂ) → (Fin k → Fin q → ℂ) → (Fin k → Fin q → ℂ) → Mon k × Fin q → ℂ :=
    fun u v w s => match s with
      | (Sum.inl _, p) => u p
      | (Sum.inr (Sum.inl i), p) => v i p
      | (Sum.inr (Sum.inr i), p) => w i p
  have hF : ∀ u v w, ∑ s, F u v w s • col s =
      ∑ p, u p • c p + ∑ i, ∑ p, v i p • X i p + ∑ i, ∑ p, w i p • Z i p := by
    intro u v w
    rw [sum_mon, add_assoc]
  obtain ⟨n, t, A, hA, hA0, hAm⟩ := exists_axis c X Z hXZ a (fun j p r => hcol _ _)
    (fun j p r => hcol _ _) (fun i j p r => hcol _ _) (by
      intro u v w hv h
      rw [← hF, hker] at h
      have h1 := hX _ h (fun i p hi => by
        change v i p = 0
        rw [hv i hi]
        rfl)
      rw [← hker, sum_mon] at h1
      have e1 : ∑ p, mulX (F u v w) (Sum.inl (), p) • col (Sum.inl (), p) = 0 :=
        Finset.sum_eq_zero fun p _ => zero_smul _ _
      have e2 : ∑ i : Fin k, ∑ p, mulX (F u v w) (Sum.inr (Sum.inr i), p) •
          col (Sum.inr (Sum.inr i), p) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p _ => zero_smul _ _
      rw [e1, e2, zero_add, add_zero] at h1
      rw [← h1]
      rfl)
  obtain ⟨m, r, B, hB, hB0, hBm⟩ := exists_axis c Z X hZX b (fun j p r => hcol _ _)
    (fun j p r => hcol _ _) (fun i j p r => hcol _ _) (by
      intro u v w hv h
      have h' : ∑ p, u p • c p + ∑ i, ∑ p, w i p • X i p + ∑ i, ∑ p, v i p • Z i p = 0 := by
        rw [← h]
        abel
      rw [← hF, hker] at h'
      have h1 := hY _ h' (fun i p hi => by
        change v i p = 0
        rw [hv i hi]
        rfl)
      rw [← hker, sum_mon] at h1
      have e1 : ∑ p, mulY (F u w v) (Sum.inl (), p) • col (Sum.inl (), p) = 0 :=
        Finset.sum_eq_zero fun p _ => zero_smul _ _
      have e2 : ∑ i : Fin k, ∑ p, mulY (F u w v) (Sum.inr (Sum.inl i), p) •
          col (Sum.inr (Sum.inl i), p) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p _ => zero_smul _ _
      rw [e1, e2, zero_add, zero_add] at h1
      rw [← h1]
      rfl)
  refine ⟨n, m, t, A, r, B, hA, hB, ?_, fun j h1 h2 => ⟨hAm j h1 h2, hBm j h1 h2⟩⟩
  ext p p'
  rw [Matrix.add_apply, hA0, hB0]
  have hrest : rest c Z X = rest c X Z := by
    funext p
    simp only [rest]
    abel
  rw [hrest]
  have hsum : ∀ p, c p = along c X p + along c Z p + rest c X Z p := by
    intro p
    simp only [rest]
    abel
  have hS : S₀ p p' = inner ℂ (c p) (c p') :=
    (hcol (Sum.inl (), p) (Sum.inl (), p')).symm
  rw [hS, hsum p, hsum p']
  have e1 : ∀ p p', inner ℂ (along c X p) (along c Z p') = 0 := fun p p' =>
    axis_orthogonal hXZ (along_mem c X p) (along_mem c Z p')
  have e2 : ∀ p p', inner ℂ (along c Z p) (along c X p') = 0 := fun p p' =>
    axis_orthogonal hZX (along_mem c Z p) (along_mem c X p')
  have e3 : ∀ p p', inner ℂ (along c X p) (rest c X Z p') = 0 := fun p p' =>
    inner_rest c hXZ p' (along_mem c X p)
  have e4 : ∀ p p', inner ℂ (along c Z p) (rest c X Z p') = 0 := fun p p' => by
    rw [← hrest]
    exact inner_rest c hZX p' (along_mem c Z p)
  have e5 : ∀ p p', inner ℂ (rest c X Z p) (along c X p') = 0 := fun p p' => by
    rw [← inner_conj_symm, e3, map_zero]
  have e6 : ∀ p p', inner ℂ (rest c X Z p) (along c Z p') = 0 := fun p p' => by
    rw [← inner_conj_symm, e4, map_zero]
  simp only [inner_add_left, inner_add_right, e1, e2, e3, e4, e5, e6]
  ring

theorem main : Statement := fun _ _ _ _ _ => ⟨necessity, fun h => sufficiency h.1 h.2.1 h.2.2⟩

end CrossMoments
