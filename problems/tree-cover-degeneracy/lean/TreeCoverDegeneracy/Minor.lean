import Mathlib

/-!
# Minors of a triangular one-parameter family

Entries of size `ε ^ (column * weight)` with rapidly decreasing weights: the diagonal term
dominates the determinant.
-/

set_option autoImplicit false

namespace GraphNullity

open Filter Asymptotics Topology

/-- A product along an injective choice of columns that is not the identity is negligible
against the diagonal. -/
theorem prod_isLittleO {m : ℕ} {M : Fin m → ℕ} (hM : ∀ s, m * ∑ t ∈ Finset.Ioi s, M t < M s)
    {f : Fin m → ℝ → ℝ} {c : Fin m → ℕ} (hinj : Function.Injective c) (hc : ∃ s : Fin m, c s ≠ s)
    (hO : ∀ s, f s =O[𝓝[>] 0] fun _ => (1 : ℝ))
    (hf : ∀ s : Fin m, (s : ℕ) ≤ c s → f s =O[𝓝[>] 0] fun ε : ℝ => ε ^ (c s * M s)) :
    (fun ε => ∏ s, f s ε) =o[𝓝[>] 0] fun ε : ℝ => ε ^ (∑ s : Fin m, (s : ℕ) * M s) := by
  classical
  obtain ⟨s₀, hs₀, hmin⟩ : ∃ s : Fin m, c s ≠ s ∧ ∀ t < s, c t = t := by
    have hne : (Finset.univ.filter fun s : Fin m => c s ≠ s).Nonempty := by
      obtain ⟨s, hs⟩ := hc
      exact ⟨s, by simpa using hs⟩
    refine ⟨_, by simpa using Finset.min'_mem _ hne, fun t ht => ?_⟩
    by_contra hct
    exact absurd (Finset.min'_le _ t (by simpa using hct)) (not_le.2 ht)
  have hlt : (s₀ : ℕ) < c s₀ := by
    rcases lt_trichotomy (c s₀) s₀ with h | h | h
    · have := hmin ⟨c s₀, h.trans s₀.2⟩ h
      exact absurd (congrArg Fin.val (hinj this)) (fun e => hs₀ e)
    · exact absurd h hs₀
    · exact h
  -- a lower exponent for each factor
  let e : Fin m → ℕ := fun s =>
    if s < s₀ then (s : ℕ) * M s else if s = s₀ then ((s : ℕ) + 1) * M s else 0
  have hfac : ∀ s ∈ Finset.univ, f s =O[𝓝[>] 0] fun ε : ℝ => ε ^ e s := by
    intro s _
    by_cases h1 : s < s₀
    · simpa [e, h1, hmin s h1] using hf s (hmin s h1).ge
    by_cases h2 : s = s₀
    · subst h2
      refine (hf s hlt.le).trans ?_
      simp only [e, lt_irrefl, if_false, if_true]
      have hle : ((s : ℕ) + 1) * M s ≤ c s * M s := Nat.mul_le_mul_right _ hlt
      refine IsBigO.of_bound 1 ?_
      have h01 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
      filter_upwards [h01] with ε hε
      rw [one_mul, Real.norm_of_nonneg (pow_nonneg hε.1.le _),
        Real.norm_of_nonneg (pow_nonneg hε.1.le _)]
      exact pow_le_pow_of_le_one hε.1.le hε.2.le hle
    · simpa [e, h1, h2] using hO s
  have hbig : (fun ε => ∏ s, f s ε) =O[𝓝[>] 0] fun ε : ℝ => ε ^ (∑ s, e s) := by
    have := IsBigO.finsetProd hfac
    simpa [Finset.prod_pow_eq_pow_sum] using this
  refine hbig.trans_isLittleO ?_
  have hexp : ∑ s : Fin m, (s : ℕ) * M s < ∑ s, e s := by
    have h1 : ∑ s : Fin m, (s : ℕ) * M s = ∑ s ∈ Finset.Iio s₀, (s : ℕ) * M s + (s₀ : ℕ) * M s₀
        + ∑ s ∈ Finset.Ioi s₀, (s : ℕ) * M s := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s₀), add_right_comm, ← Finset.sum_union]
      · congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext s; simp [lt_or_lt_iff_ne]
      · rw [Finset.disjoint_left]
        intro s hs ht
        simp only [Finset.mem_Iio, Finset.mem_Ioi] at hs ht
        exact absurd (hs.trans ht) (lt_irrefl _)
    have h2 : ∑ s, e s = ∑ s ∈ Finset.Iio s₀, (s : ℕ) * M s + ((s₀ : ℕ) + 1) * M s₀ := by
      have hsub : ∑ s, e s = ∑ s ∈ insert s₀ (Finset.Iio s₀), e s := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
        simp only [Finset.mem_insert, Finset.mem_Iio, not_or] at hs
        simp [e, hs.1, hs.2]
      rw [hsub, Finset.sum_insert (by simp), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun s hs => ?_
        simp only [Finset.mem_Iio] at hs
        simp [e, hs]
      · simp [e]
    have h3 : ∑ s ∈ Finset.Ioi s₀, (s : ℕ) * M s ≤ m * ∑ t ∈ Finset.Ioi s₀, M t := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ s.2.le
    have h4 := hM s₀
    rw [h1, h2, add_mul, one_mul]
    omega
  exact (isLittleO_pow_pow (𝕜 := ℝ) hexp).mono nhdsWithin_le_nhds

/-- The determinant of a family whose diagonal dominates. -/
theorem det_isEquivalent {m : ℕ} {M : Fin m → ℕ} (hM : ∀ s, m * ∑ t ∈ Finset.Ioi s, M t < M s)
    {N : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hO : ∀ t s, (fun ε => N ε t s) =O[𝓝[>] 0] fun _ => (1 : ℝ))
    (hN : ∀ t s, s ≤ t → (fun ε => N ε t s) =O[𝓝[>] 0] fun ε : ℝ => ε ^ ((t : ℕ) * M s))
    (hdiag : ∀ s, (fun ε => N ε s s) ~[𝓝[>] 0] fun ε : ℝ => ε ^ ((s : ℕ) * M s)) :
    (fun ε => (N ε).det) ~[𝓝[>] 0] fun ε : ℝ => ε ^ (∑ s : Fin m, (s : ℕ) * M s) := by
  classical
  have hsplit : (fun ε => (N ε).det) = (fun ε => ∏ s, N ε s s) +
      fun ε => ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ s, N ε (σ s) s := by
    funext ε
    rw [Pi.add_apply, Matrix.det_apply',
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin m)))]
    simp
  rw [hsplit]
  have hprod : (fun ε => ∏ s, N ε s s) ~[𝓝[>] 0] fun ε : ℝ => ε ^ (∑ s : Fin m, (s : ℕ) * M s) := by
    have := IsEquivalent.finsetProd (s := Finset.univ) (l := 𝓝[>] (0 : ℝ))
      (f := fun s ε => N ε s s) (g := fun (s : Fin m) (ε : ℝ) => ε ^ ((s : ℕ) * M s))
      (fun s _ => hdiag s)
    simpa [Finset.prod_pow_eq_pow_sum] using this
  refine hprod.add_isLittleO ?_
  refine IsLittleO.fun_sum fun σ hσ => ?_
  refine IsLittleO.const_mul_left ?_ _
  have hne : σ ≠ 1 := (Finset.mem_erase.1 hσ).1
  refine prod_isLittleO hM (c := fun s : Fin m => ((σ s : Fin m) : ℕ))
    (Fin.val_injective.comp σ.injective) ?_ (fun s => hO _ s) (fun s hs => hN _ s (Fin.le_def.2 hs))
  by_contra h
  push Not at h
  exact hne (Equiv.ext fun s => Fin.ext (h s))

/-- The determinant is negligible when one row is moved beyond the last column. -/
theorem det_isLittleO {m : ℕ} {M : Fin m → ℕ} (hM : ∀ s, m * ∑ t ∈ Finset.Ioi s, M t < M s)
    {N : ℝ → Matrix (Fin m) (Fin m) ℝ} (a : Fin m)
    (hO : ∀ t s, (fun ε => N ε t s) =O[𝓝[>] 0] fun _ => (1 : ℝ))
    (hN : ∀ t s, t ≠ a → s ≤ t →
      (fun ε => N ε t s) =O[𝓝[>] 0] fun ε : ℝ => ε ^ ((t : ℕ) * M s))
    (ha : ∀ s, (fun ε => N ε a s) =O[𝓝[>] 0] fun ε : ℝ => ε ^ (m * M s)) :
    (fun ε => (N ε).det) =o[𝓝[>] 0] fun ε : ℝ => ε ^ (∑ s : Fin m, (s : ℕ) * M s) := by
  classical
  have hdet : (fun ε => (N ε).det) = fun ε => ∑ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ s, N ε (σ s) s := by
    funext ε; rw [Matrix.det_apply']
  rw [hdet]
  refine IsLittleO.fun_sum fun σ _ => IsLittleO.const_mul_left ?_ _
  refine prod_isLittleO hM (c := fun s => if σ s = a then m else (σ s : ℕ)) ?_ ?_
    (fun s => hO _ s) ?_
  · intro s t hst
    have hs := (σ s).2
    have ht := (σ t).2
    by_cases h1 : σ s = a <;> by_cases h2 : σ t = a
    · exact σ.injective (h1.trans h2.symm)
    · simp [h1, h2] at hst; omega
    · simp [h1, h2] at hst; omega
    · simp only [h1, h2, if_false] at hst
      exact σ.injective (Fin.ext hst)
  · refine ⟨σ.symm a, ?_⟩
    simp only [Equiv.apply_symm_apply, if_true]
    exact (σ.symm a).2.ne'
  · intro s hs
    by_cases h1 : σ s = a
    · simpa [h1] using ha s
    · simp only [h1, if_false] at hs ⊢
      exact hN _ s h1 hs

end GraphNullity
