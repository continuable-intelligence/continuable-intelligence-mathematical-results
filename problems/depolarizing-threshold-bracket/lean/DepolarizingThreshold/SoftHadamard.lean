import DepolarizingThreshold.SoftBitFlip

/-! Soft concatenation, third step: weighted
Pauli kernels (the flag-diagonal blocks of a flagged Pauli channel) and the Hadamard channel on the
qubit of a flagged qubit, which exchanges the eigenvalues of `X` and `Z` in every flag block. -/

set_option autoImplicit false

open Matrix

namespace DepolarizingThreshold

/-- The weighted Pauli kernel: `(t ± z)/2` when `b = b'` and `a = a'` (sign `+` for `a = b`),
`(x ± y)/2` when `b ≠ b'` and `a ≠ a'` (sign `+` for `a = b`), all other entries `0`; the
block of weight `t` of a flagged Pauli channel. -/
noncomputable def weightedPauliKer (t x y z : ℝ) (b b' a a' : Fin 2) : ℂ :=
  if b = b' then
    (if a = a' then (if a = b then (((t + z) / 2 : ℝ) : ℂ) else (((t - z) / 2 : ℝ) : ℂ)) else 0)
  else
    (if a = a' then 0 else (if a = b then (((x + y) / 2 : ℝ) : ℂ) else (((x - y) / 2 : ℝ) : ℂ)))

theorem weightedPauliKer_one (x y z : ℝ) : weightedPauliKer 1 x y z = pauliKer x y z := rfl

/-- The Hadamard channel on the qubit of a flagged qubit, the flag untouched (two equal Kraus
operators `halfHadamard ⊗ 1`). -/
noncomputable def flagHadamardKraus (F : Type*) [DecidableEq F] :
    Fin 2 → Matrix (Fin 2 × F) (Fin 2 × F) ℂ :=
  fun _ => of fun o u => if u.2 = o.2 then halfHadamard o.1 u.1 else 0

theorem flagHadamardKraus_isTracePreserving (F : Type*) [Fintype F] [DecidableEq F] :
    IsTracePreserving (flagHadamardKraus F) := by
  have hK := hadamardKraus_isTracePreserving
  rw [IsTracePreserving] at hK ⊢
  ext ⟨a, f⟩ ⟨a', f'⟩
  have hK' := congrFun (congrFun hK a) a'
  rw [Matrix.sum_apply] at hK' ⊢
  simp only [mul_apply, conjTranspose_apply, flagHadamardKraus, hadamardKraus, of_apply,
    Fintype.sum_prod_type] at hK' ⊢
  by_cases hf : f = f'
  · subst hf
    rw [one_apply] at hK' ⊢
    simp only [Prod.mk.injEq, and_true]
    rw [← hK']
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single f (fun g _ hg => by simp [Ne.symm hg]) (by simp)]
    simp
  · rw [one_apply, if_neg (fun e => hf (congrArg Prod.snd e))]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun g _ => ?_
    by_cases hg : f = g
    · subst hg
      simp [Ne.symm hf]
    · simp [hg]

/-- Conjugation by the Hadamard channel exchanges the eigenvalues of `X` and `Z` in every flag
block of a flagged Pauli channel. -/
theorem heisKernel_flagHadamardConj {F : Type*} [Fintype F] [DecidableEq F] {κ : Type*} [Fintype κ]
    {K : κ → Matrix (Fin 2 × F) (Fin 2) ℂ} {t x y z : F → ℝ}
    (h : ∀ f b b' a a', heisKernel K (b, f) (b', f) a a' =
      weightedPauliKer (t f) (x f) (y f) (z f) b b' a a') (f : F) (b b' a a' : Fin 2) :
    heisKernel (comp (flagHadamardKraus F) (comp K hadamardKraus)) (b, f) (b', f) a a' =
      weightedPauliKer (t f) (z f) (y f) (x f) b b' a a' := by
  have hH : ∀ c c' d d' : Fin 2,
      heisKernel hadamardKraus c c' d d' = 2 * (halfHadamard c d * halfHadamard c' d') := by
    intro c c' d d'
    simp only [heisKernel, hadamardKraus, halfHadamard, of_apply, Fin.sum_univ_two,
      Complex.star_def, Complex.conj_ofReal]
    ring
  have hHF : ∀ (u u' : Fin 2 × F), heisKernel (flagHadamardKraus F) (b, f) (b', f) u u' =
      if u.2 = f ∧ u'.2 = f then heisKernel hadamardKraus b b' u.1 u'.1 else 0 := by
    rintro ⟨c, g⟩ ⟨c', g'⟩
    by_cases h1 : g = f <;> by_cases h2 : g' = f <;>
      simp [heisKernel, flagHadamardKraus, hadamardKraus, h1, h2]
  have hstep : ∀ Φ : Fin 2 × F → Fin 2 × F → ℂ,
      ∑ u, ∑ u', heisKernel (flagHadamardKraus F) (b, f) (b', f) u u' * Φ u u' =
        ∑ c, ∑ c', heisKernel hadamardKraus b b' c c' * Φ (c, f) (c', f) := by
    intro Φ
    simp only [hHF, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single f (fun g _ hg => Finset.sum_eq_zero fun c' _ =>
      Finset.sum_eq_zero fun g' _ => by simp [hg]) (by simp)]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.sum_eq_single f (fun g' _ hg' => by simp [hg']) (by simp)]
    simp
  rw [heisKernel_comp, hstep]
  simp only [heisKernel_comp, h, hH]
  fin_cases b <;> fin_cases b' <;> fin_cases a <;> fin_cases a' <;>
    simp [Fin.sum_univ_two, weightedPauliKer, halfHadamard] <;> ring

end DepolarizingThreshold
