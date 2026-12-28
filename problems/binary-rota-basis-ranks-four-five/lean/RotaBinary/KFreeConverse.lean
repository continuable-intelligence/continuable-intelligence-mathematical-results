import RotaBinary.KFreeArrangement

/-!
# Designs are the placements of padded frames

The padded frame of `k` bases `u j` of `𝔽₂^(k+m+1)` has the rows `u j` followed by `m` copies of
the coordinate basis (`padFrame`). A placement of the padded frame with independent column normals
gives a design for `u`: `S c` is the set of coordinates of the `m` background vectors of column
`c`, pairwise distinct since the column is independent, and a coordinate `t` lies in the sets
`S c` of the `m` columns `(σ i)⁻¹ t`, pairwise distinct for the same reason
(`kFreeAt_of_columnNormal`). So a design for `k` free rows at order `k + m + 1` is the same as
independent column normals for every padded frame (`kFree_iff_padFrame`), `R2' n` gives designs
for every `k ≤ n` at order `n + 1` (`kFree_of_r2'_le`), and a family of `k` bases without a
design at an order `n + 1 ≥ k + 1` refutes `R2' n` itself (`not_r2'_of_not_kFree`). Since a
sum of two nonempty blocks has order at least `2 (n + 1)` for `n` free rows, the design of order
`n + 1` for `n` free rows, which is `R2' n`, is never a block sum
(`not_kFree_and_kFree_of_card_sum`).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The frame of `k + m` rows: the bases `u j`, then `m` copies of the coordinate basis. -/
def padFrame {k m : ℕ} (u : Fin k → Matrix (Fin (k + m + 1)) (Fin (k + m + 1)) (ZMod 2)) :
    Fin (k + m) → Fin (k + m + 1) → Fin (k + m + 1) → ZMod 2 :=
  Fin.append (fun j => u j) fun _ t => Pi.single t 1

theorem padFrame_left {k m : ℕ}
    (u : Fin k → Matrix (Fin (k + m + 1)) (Fin (k + m + 1)) (ZMod 2)) (j : Fin k) :
    padFrame u (Fin.castAdd m j) = u j := by
  unfold padFrame
  exact Fin.append_left _ _ j

theorem padFrame_right {k m : ℕ}
    (u : Fin k → Matrix (Fin (k + m + 1)) (Fin (k + m + 1)) (ZMod 2)) (i : Fin m) :
    padFrame u (Fin.natAdd k i) = fun t => Pi.single t 1 := by
  unfold padFrame
  exact Fin.append_right _ _ i

/-- **A design from a placement of the padded frame.** -/
theorem kFreeAt_of_columnNormal {k m : ℕ}
    (u : Fin k → Matrix (Fin (k + m + 1)) (Fin (k + m + 1)) (ZMod 2))
    (σ : Fin (k + m) → Equiv.Perm (Fin (k + m + 1)))
    (hσ : LinearIndependent (ZMod 2) (columnNormal (padFrame u) σ)) : KFreeAt u := by
  obtain ⟨hli, g, hg, hgA⟩ := (linearIndependent_columnNormal_iff_coord (padFrame u) σ).1 hσ
  have hRt : ∀ i c, padFrame u (Fin.natAdd k i) (σ (Fin.natAdd k i) c) =
      Pi.single (σ (Fin.natAdd k i) c) 1 := fun i c => by rw [padFrame_right]
  have hLt : ∀ j c t, padFrame u (Fin.castAdd m j) (σ (Fin.castAdd m j) c) t =
      u j (σ (Fin.castAdd m j) c) t := fun j c t => by rw [padFrame_left]
  have hRtt : ∀ i c t, padFrame u (Fin.natAdd k i) (σ (Fin.natAdd k i) c) t =
      (Pi.single (σ (Fin.natAdd k i) c) 1 : Fin (k + m + 1) → ZMod 2) t := fun i c t => by
    rw [hRt]
  have hinj : ∀ c, Function.Injective fun i : Fin m => σ (Fin.natAdd k i) c := by
    intro c i i' h
    have h' : σ (Fin.natAdd k i) c = σ (Fin.natAdd k i') c := h
    have h2 : Fin.natAdd k i = Fin.natAdd k i' := (hli c).injective
      (show padFrame u (Fin.natAdd k i) (σ (Fin.natAdd k i) c) =
        padFrame u (Fin.natAdd k i') (σ (Fin.natAdd k i') c) by rw [hRt, hRt, h'])
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  refine ⟨fun c => Finset.univ.image fun i : Fin m => σ (Fin.natAdd k i) c,
    fun j => σ (Fin.castAdd m j), g, hg, ?_, ?_, ?_, ?_, ?_⟩
  · intro c t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    have h := hgA (Fin.natAdd k i) c
    rw [hRt, mulVec_single_one] at h
    exact h
  · intro j c
    have h := hgA (Fin.castAdd m j) c
    rw [padFrame_left] at h
    exact h
  · intro c
    rw [Finset.card_image_of_injective _ (hinj c), Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin]
    omega
  · intro t
    have hfil : (Finset.univ.filter fun c =>
        t ∈ Finset.univ.image fun i : Fin m => σ (Fin.natAdd k i) c) =
        Finset.univ.image fun i : Fin m => (σ (Fin.natAdd k i)).symm t := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, by rw [← hi, Equiv.symm_apply_apply]⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, by rw [← hi, Equiv.apply_symm_apply]⟩
    have hinj' : Function.Injective fun i : Fin m => (σ (Fin.natAdd k i)).symm t := by
      intro i i' h
      have h' : (σ (Fin.natAdd k i)).symm t = (σ (Fin.natAdd k i')).symm t := h
      apply hinj ((σ (Fin.natAdd k i)).symm t)
      change σ (Fin.natAdd k i) ((σ (Fin.natAdd k i)).symm t) =
        σ (Fin.natAdd k i') ((σ (Fin.natAdd k i)).symm t)
      rw [Equiv.apply_symm_apply, h', Equiv.apply_symm_apply]
    rw [hfil, Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin]
    omega
  · intro c x hx
    have hw := Fintype.linearIndependent_iff.1 (hli c)
      (Fin.append x fun i => ∑ j, x j * u j (σ (Fin.castAdd m j) c) (σ (Fin.natAdd k i) c)) (by
        funext t
        rw [Finset.sum_apply, Fin.sum_univ_add, Pi.zero_apply]
        simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul, hLt, hRtt]
        by_cases ht : t ∈ Finset.univ.image fun i : Fin m => σ (Fin.natAdd k i) c
        · obtain ⟨i0, -, hi0⟩ := Finset.mem_image.1 ht
          rw [Finset.sum_eq_single i0]
          · rw [hi0, Pi.single_eq_same, mul_one]
            exact CharTwo.add_self_eq_zero _
          · intro i _ hi
            rw [Pi.single_eq_of_ne, mul_zero]
            intro h
            exact hi (hinj c (hi0.trans h)).symm
          · intro h
            exact absurd (Finset.mem_univ _) h
        · rw [hx t ht, zero_add]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Pi.single_eq_of_ne, mul_zero]
          intro h
          exact ht (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h.symm⟩))
    funext j
    simpa using hw (Fin.castAdd m j)

/-- **Designs are the placements of the padded frames.** -/
theorem kFree_iff_padFrame {k m : ℕ} : KFree k (Fin (k + m + 1)) ↔
    ∀ u : Fin k → Matrix (Fin (k + m + 1)) (Fin (k + m + 1)) (ZMod 2), (∀ j, (u j).det ≠ 0) →
      ∃ σ : Fin (k + m) → Equiv.Perm (Fin (k + m + 1)),
        LinearIndependent (ZMod 2) (columnNormal (padFrame u) σ) := by
  constructor
  · intro h u hu
    refine exists_columnNormal_of_single_but_free h (padFrame u) (Fin.castAdd m)
      (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)) (fun _ => 1) ?_ fun j => ?_
    · intro i hi t
      induction i using Fin.addCases with
      | left j => exact absurd rfl (hi j)
      | right i =>
        rw [padFrame_right]
        rfl
    · rw [padFrame_left]
      exact (linearIndependent_iff_det_ne_zero (u j)).2 (hu j)
  · intro h u hu
    obtain ⟨σ, hσ⟩ := h u hu
    exact kFreeAt_of_columnNormal u σ hσ

/-- **`R2' n` gives designs for every `k ≤ n` free rows at order `n + 1`.** -/
theorem kFree_of_r2'_le {n k : ℕ} (h : R2' n) (hk : k ≤ n) : KFree k (Fin (n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine kFree_iff_padFrame.2 fun u hu => h (padFrame u) fun i => ?_
  induction i using Fin.addCases with
  | left j =>
    rw [padFrame_left]
    exact (linearIndependent_iff_det_ne_zero (u j)).2 (hu j)
  | right i =>
    rw [padFrame_right]
    exact Pi.linearIndependent_single_one _ _

/-- A family of `k ≤ n` bases of `𝔽₂^(n+1)` without a design refutes `R2' n`. -/
theorem not_r2'_of_not_kFree {n k : ℕ} (hk : k ≤ n) (h : ¬ KFree k (Fin (n + 1))) : ¬ R2' n :=
  fun hr => h (kFree_of_r2'_le hr hk)

/-- **The design of `R2' n` is not a block sum.** Two nonempty blocks of total order `n + 1`
cannot both carry designs for `n` free rows. -/
theorem not_kFree_and_kFree_of_card_sum {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    (hc : Fintype.card α + Fintype.card β = n + 1) : ¬ (KFree n α ∧ KFree n β) := by
  rintro ⟨hα, hβ⟩
  have h := two_mul_succ_le_card_sum hα hβ
  rw [Fintype.card_sum] at h
  omega

end RotaBinary
