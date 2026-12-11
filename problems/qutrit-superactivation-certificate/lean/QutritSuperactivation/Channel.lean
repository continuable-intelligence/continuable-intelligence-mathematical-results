import QutritSuperactivation.Entropy

/-! Channels of the form `K_e |a⟩ = ∑_{b : s a b = e} √(Q a b) |b⟩`, and the erasure channel. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace QutritSuperactivation

/-! ### General facts -/

section General

variable {κ α β ξ : Type*} [Fintype κ] [Fintype α] [Fintype β] [Fintype ξ]
  [DecidableEq α] [DecidableEq β] [DecidableEq ξ]

omit [DecidableEq α] [DecidableEq β] [Fintype β] in
theorem mul_pure_mul (K : Matrix β α ℂ) (φ : α → ℂ) :
    K * pure φ * Kᴴ = vecMulVec (K *ᵥ φ) (star (K *ᵥ φ)) := by
  rw [pure, mul_vecMulVec, vecMulVec_mul, star_mulVec]

omit [DecidableEq α] [DecidableEq β] [Fintype β] in
theorem krausMap_pure_apply (K : κ → Matrix β α ℂ) (φ : α → ℂ) (s t : β) :
    krausMap K (pure φ) s t = ∑ k, (K k *ᵥ φ) s * star ((K k *ᵥ φ) t) := by
  simp only [krausMap, mul_pure_mul, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]

omit [DecidableEq α] [DecidableEq β] [Fintype β] in
theorem idKraus_kronecker_mulVec (L : Matrix β α ℂ) (φ : ξ × α → ℂ) (x : ξ) (b : β) :
    ((1 : Matrix ξ ξ ℂ) ⊗ₖ L *ᵥ φ) (x, b) = (L *ᵥ fun a => φ (x, a)) b := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

omit [DecidableEq α] [DecidableEq β] [Fintype β] in
/-- The output of `id ⊗ N` at a pure state, through the conditional vectors. -/
theorem krausMap_tensor_id_pure (N : κ → Matrix β α ℂ) (φ : ξ × α → ℂ) (s t : ξ × β) :
    krausMap (tensor (idKraus (ξ := ξ)) N) (pure φ) s t =
      ∑ k, (N k *ᵥ fun a => φ (s.1, a)) s.2 * star ((N k *ᵥ fun a => φ (t.1, a)) t.2) := by
  rw [krausMap_pure_apply, Fintype.sum_prod_type]
  obtain ⟨x, b⟩ := s
  obtain ⟨y, c⟩ := t
  simp only [tensor, idKraus, idKraus_kronecker_mulVec, Finset.univ_unique, Finset.sum_singleton]

omit [DecidableEq α] [DecidableEq ξ] [Fintype α] in
theorem traceLeft_pure (φ : ξ × α → ℂ) : traceLeft (pure φ) = ∑ x, pure fun a => φ (x, a) := by
  ext i j
  simp [traceLeft, pure, vecMulVec_apply, Matrix.sum_apply]

omit [DecidableEq α] [DecidableEq β] [DecidableEq ξ] [Fintype β] in
theorem krausMap_sum (N : κ → Matrix β α ℂ) (f : ξ → Matrix α α ℂ) :
    krausMap N (∑ x, f x) = ∑ x, krausMap N (f x) := by
  simp only [krausMap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]

omit [DecidableEq α] [DecidableEq β] [DecidableEq ξ] [Fintype β] in
theorem krausMap_traceLeft_pure (N : κ → Matrix β α ℂ) (φ : ξ × α → ℂ) (s t : β) :
    krausMap N (traceLeft (pure φ)) s t =
      ∑ x, ∑ k, (N k *ᵥ fun a => φ (x, a)) s * star ((N k *ᵥ fun a => φ (x, a)) t) := by
  simp only [traceLeft_pure, krausMap_sum, Matrix.sum_apply, krausMap_pure_apply]

end General

/-! ### The erasure channel -/

theorem sqrt_half_mul : ((Real.sqrt (1 / 2) : ℝ) : ℂ) * ((Real.sqrt (1 / 2) : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The action of `K ⊗ erasure` on a vector. -/
theorem tensor_erasure_mulVec {κ α β : Type*} [Fintype α] (K : κ → Matrix β α ℂ)
    (v : α × Fin 4 → ℂ) (k : κ) (f : Fin 4 ⊕ Unit) (b : β) (g : Fin 4 ⊕ Unit) :
    (tensor K erasure (k, f) *ᵥ v) (b, g) =
      match f, g with
      | Sum.inl i, Sum.inr () => (Real.sqrt (1 / 2) : ℂ) * ∑ a, K k b a * v (a, i)
      | Sum.inr (), Sum.inl c => (Real.sqrt (1 / 2) : ℂ) * ∑ a, K k b a * v (a, c)
      | _, _ => 0 := by
  rcases f with i | ⟨⟩ <;> rcases g with c | ⟨⟩ <;>
    simp [tensor, erasure, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      single_apply, fromRows_apply_inl, fromRows_apply_inr, one_apply, Finset.mul_sum, mul_comm,
      mul_left_comm, mul_assoc]

theorem erasure_tracePreserving : IsTracePreserving erasure := by
  rw [IsTracePreserving, Fintype.sum_sum_type]
  ext i j
  simp only [erasure, conjTranspose_smul, smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, sqrt_half_mul, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Finset.univ_unique, Finset.sum_singleton, conjTranspose_single, single_mul_single_same,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp only [single_apply, one_apply, smul_eq_mul, mul_one, conjTranspose_one,
    conjTranspose_zero, Matrix.mul_zero]
  by_cases h : i = j
  · subst h
    simp
    norm_num
  · have : ∀ x : Fin 4, ¬(x = i ∧ x = j) := fun x hx => h (hx.1.symm.trans hx.2)
    simp [h, this]

theorem krausMap_erasure (ρ : Matrix (Fin 4) (Fin 4) ℂ) : krausMap erasure ρ =
    fromBlocks ((1 / 2 : ℂ) • ρ) 0 0 ((1 / 2 : ℂ) • of fun _ _ => ρ.trace) := by
  rw [krausMap, Fintype.sum_sum_type]
  simp only [erasure, conjTranspose_smul, smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, sqrt_half_mul, Finset.univ_unique, Finset.sum_singleton]
  ext s t
  rcases s with i | ⟨⟩ <;> rcases t with j | ⟨⟩ <;>
    simp [Matrix.add_apply, Matrix.sum_apply, mul_apply, fromRows_apply_inl,
      fromRows_apply_inr, one_apply, trace, Finset.mul_sum]

theorem complement_erasure (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    complement erasure ρ = krausMap erasure ρ := by
  rw [krausMap_erasure]
  ext s t
  rcases s with i | ⟨⟩ <;> rcases t with j | ⟨⟩ <;>
    simp only [complement, of_apply, erasure, conjTranspose_smul, smul_mul, Matrix.mul_smul,
      smul_smul, Complex.star_def, Complex.conj_ofReal, sqrt_half_mul, trace_smul]
  all_goals
    simp [mul_apply, single_apply, fromRows_apply_inl, fromRows_apply_inr, one_apply, trace,
      Finset.mul_sum]

/-! ### The classically labelled channels -/

section Labelled

variable {A B E X : Type*} [Fintype A] [Fintype B] [Fintype E] [Fintype X]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq X]
variable (s : A → B → E) (Q : A → B → ℝ)

/-- The Kraus family with labels `s` and conditional probabilities `Q`. -/
noncomputable def labelled (e : E) : Matrix B A ℂ :=
  of fun b a => if s a b = e then (Real.sqrt (Q a b) : ℂ) else 0

/-- The conditional probability of the label `e`. -/
def labelProb (a : A) (e : E) : ℝ := ∑ b, if s a b = e then Q a b else 0

variable {s Q}

theorem sqrt_mul_self' {r : ℝ} (hr : 0 ≤ r) :
    ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = r := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype E] in
theorem labelled_column (hQ : ∀ a b, 0 ≤ Q a b) (a : A) (e e' : E) :
    ∑ b, labelled s Q e b a * star (labelled s Q e' b a) =
      if e = e' then (labelProb s Q a e : ℂ) else 0 := by
  split_ifs with h
  · subst h
    rw [labelProb, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : s a b = e <;> simp [labelled, hb, sqrt_mul_self' (hQ a b)]
  · refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : s a b = e
    · simp [labelled, hb, h]
    · simp [labelled, hb]

omit [DecidableEq A] [Fintype A] [Fintype B] in
theorem labelled_row (hQ : ∀ a b, 0 ≤ Q a b) (hs : ∀ a, Function.Injective (s a)) (a : A)
    (b b' : B) :
    ∑ e, labelled s Q e b a * star (labelled s Q e b' a) = if b = b' then (Q a b : ℂ) else 0 := by
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single (s a b)]
    · simp [labelled, sqrt_mul_self' (hQ a b)]
    · intro e _ he
      simp [labelled, Ne.symm he]
    · simp
  · refine Finset.sum_eq_zero fun e _ => ?_
    by_cases hb : s a b = e
    · have : s a b' ≠ e := fun hb' => h (hs a (hb.trans hb'.symm))
      simp [labelled, this]
    · simp [labelled, hb]

omit [DecidableEq B] [Fintype A] in
theorem labelled_tracePreserving (hQ : ∀ a b, 0 ≤ Q a b) (hQ1 : ∀ a, ∑ b, Q a b = 1)
    (hs : ∀ b, Function.Injective fun a => s a b) : IsTracePreserving (labelled s Q) := by
  ext a a'
  simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]
  by_cases h : a = a'
  · subst h
    rw [one_apply_eq]
    have : ∀ b, ∑ e, star (labelled s Q e b a) * labelled s Q e b a = (Q a b : ℂ) := by
      intro b
      rw [Finset.sum_eq_single (s a b)]
      · simp [labelled, sqrt_mul_self' (hQ a b)]
      · intro e _ he
        simp [labelled, Ne.symm he]
      · simp
    simp only [this]
    exact_mod_cast hQ1 a
  · rw [one_apply_ne h]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun e _ => ?_
    by_cases hb : s a b = e
    · have : s a' b ≠ e := fun hb' => h (hs b (hb.trans hb'.symm))
      simp [labelled, this]
    · simp [labelled, hb]

end Labelled

end QutritSuperactivation
