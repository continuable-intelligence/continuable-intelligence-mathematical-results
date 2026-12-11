import QutritSuperactivation.Channel

/-! The Choi matrix of a labelled channel: a Gram factorisation, partial transposition, rank. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QutritSuperactivation

variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- The matrix with the columns `(a, b) ↦ ⟨b| K_e |a⟩`. -/
noncomputable def choiFactor (K : E → Matrix B A ℂ) : Matrix (A × B) E ℂ :=
  of fun p e => K e p.2 p.1

omit [DecidableEq B] [DecidableEq E] [Fintype B] in
theorem choi_apply (K : E → Matrix B A ℂ) (p t : A × B) :
    choi K p t = ∑ e, K e p.2 p.1 * star (K e t.2 t.1) := by
  simp only [choi, of_apply, krausMap, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [mul_apply, single_apply, ite_and, Finset.sum_ite_eq]

omit [DecidableEq B] [DecidableEq E] [Fintype B] in
theorem choi_eq (K : E → Matrix B A ℂ) : choi K = choiFactor K * (choiFactor K)ᴴ := by
  ext p t
  rw [choi_apply, mul_apply]
  rfl

omit [DecidableEq B] [DecidableEq E] [Fintype B] in
theorem choi_posSemidef [Finite B] (K : E → Matrix B A ℂ) : (choi K).PosSemidef := by
  rw [choi_eq]
  exact posSemidef_self_mul_conjTranspose _

omit [DecidableEq B] [Fintype B] in
theorem choi_labelled (s : A → B → E) (Q : A → B → ℝ) (p t : A × B) :
    choi (labelled s Q) p t = if s p.1 p.2 = s t.1 t.2 then
      ((Real.sqrt (Q p.1 p.2) * Real.sqrt (Q t.1 t.2) : ℝ) : ℂ) else 0 := by
  rw [choi_apply, Finset.sum_eq_single (s p.1 p.2)]
  · by_cases h : s p.1 p.2 = s t.1 t.2
    · simp [labelled, h]
    · simp [labelled, h, Ne.symm h]
  · intro e _ he
    simp [labelled, Ne.symm he]
  · simp

omit [DecidableEq B] [Fintype B] in
theorem partialTranspose_choi_labelled {s : A → B → E} {Q : A → B → ℝ} (hQ : ∀ a b, 0 ≤ Q a b)
    (h1 : ∀ a b a' b', s a b = s a' b' → s a b' = s a' b)
    (h2 : ∀ a b a' b', s a b = s a' b' → Q a b * Q a' b' = Q a b' * Q a' b) :
    partialTranspose (choi (labelled s Q)) = choi (labelled s Q) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [partialTranspose, of_apply, choi_labelled]
  by_cases h : s a b = s a' b'
  · rw [if_pos h, if_pos (h1 _ _ _ _ h), ← Real.sqrt_mul (hQ _ _), ← Real.sqrt_mul (hQ _ _),
      h2 _ _ _ _ h]
  · rw [if_neg h, if_neg fun h' => h (h1 _ _ _ _ h')]

omit [DecidableEq B] in
theorem rank_choi_labelled {s : A → B → E} {Q : A → B → ℝ} (hQ : ∀ a b, 0 < Q a b)
    (hs : ∀ e, ∃ a b, s a b = e) : (choi (labelled s Q)).rank = Fintype.card E := by
  have key : (choiFactor (labelled s Q))ᴴ * choiFactor (labelled s Q) =
      diagonal fun e => ((∑ a, labelProb s Q a e : ℝ) : ℂ) := by
    ext e e'
    rw [mul_apply, Fintype.sum_prod_type, diagonal_apply]
    have : ∀ a, ∑ b, (choiFactor (labelled s Q))ᴴ e (a, b) * choiFactor (labelled s Q) (a, b) e' =
        if e' = e then (labelProb s Q a e' : ℂ) else 0 := by
      intro a
      rw [← labelled_column (fun a b => (hQ a b).le)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm]
      rfl
    simp only [this]
    by_cases h : e = e'
    · subst h
      simp
    · simp [h, Ne.symm h]
  rw [choi_eq, rank_self_mul_conjTranspose, ← rank_conjTranspose_mul_self, key, rank_diagonal]
  have pos : ∀ e, ((∑ a, labelProb s Q a e : ℝ) : ℂ) ≠ 0 := by
    intro e
    obtain ⟨a, b, hab⟩ := hs e
    have h0 : ∀ a' b', 0 ≤ if s a' b' = e then Q a' b' else 0 := by
      intro a' b'
      split_ifs
      · exact (hQ _ _).le
      · exact le_rfl
    have h1 : 0 < labelProb s Q a e := by
      refine Finset.sum_pos' (fun b' _ => h0 a b') ⟨b, Finset.mem_univ _, ?_⟩
      rw [if_pos hab]
      exact hQ a b
    have h2 : 0 < ∑ a, labelProb s Q a e :=
      Finset.sum_pos' (fun a' _ => Finset.sum_nonneg fun b' _ => h0 a' b')
        ⟨a, Finset.mem_univ _, h1⟩
    exact_mod_cast h2.ne'
  rw [Fintype.card_subtype]
  simp only [ne_eq, pos, not_false_eq_true, Finset.filter_true]
  exact Finset.card_univ

end QutritSuperactivation
