import BasesDim.Blocks

set_option autoImplicit false

/-!
# Rotating prescribed vectors into the bases
-/

namespace BasesDim

open scoped InnerProductSpace

section Stage

variable {ι : Type} [Fintype ι] {L M : ℕ}

/-- After `k` steps each basis contains the first `k` prescribed vectors, the other vectors of the
bases are almost orthogonal to the prescribed vectors, and the vectors with other indices are almost
orthogonal to each other. -/
def Stage (s : Fin L → Fin M → EuclideanSpace ℝ ι)
    (B : Fin L → OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (idx : Fin M → ι) (k : ℕ) (ε : ℝ) :
    Prop :=
  (∀ l (j : Fin M), (j : ℕ) < k → B l (idx j) = s l j) ∧
  (∀ l l' j i, (∀ j' : Fin M, (j' : ℕ) < k → i ≠ idx j') → |⟪s l' j, B l i⟫_ℝ| ≤ 2 * ε) ∧
  ∀ l l' i i', l ≠ l' → (∀ j', i ≠ idx j') → (∀ j', i' ≠ idx j') → |⟪B l i, B l' i'⟫_ℝ| ≤ ε

variable {s : Fin L → Fin M → EuclideanSpace ℝ ι} {idx : Fin M → ι}

theorem Stage.step (hs : ∀ l, Orthonormal ℝ (s l)) (hidx : Function.Injective idx)
    {B : Fin L → OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)} {k : ℕ} {ε : ℝ} (hk : k < M)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (H : Stage s B idx k ε) :
    ∃ B' : Fin L → OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι), Stage s B' idx (k + 1) (81 * ε) := by
  obtain ⟨h1, h2, h3⟩ := H
  let jk : Fin M := ⟨k, hk⟩
  have hnew : ∀ j' : Fin M, (j' : ℕ) < k → idx jk ≠ idx j' := fun j' hj' h => by
    have := hidx h
    rw [← this] at hj'
    exact lt_irrefl _ hj'
  have hold : ∀ {i : ι}, (∀ j' : Fin M, (j' : ℕ) < k + 1 → i ≠ idx j') →
      ∀ j' : Fin M, (j' : ℕ) < k → i ≠ idx j' := fun h j' hj' => h j' (by omega)
  have hf1 : ∀ l, ‖B l (idx jk)‖ = 1 := fun l => (B l).orthonormal.1 _
  have hs1 : ∀ l j, ‖s l j‖ = 1 := fun l j => (hs l).1 j
  have hfs : ∀ l, |⟪B l (idx jk), s l jk⟫_ℝ| ≤ 2 * ε := fun l => by
    rw [real_inner_comm]
    exact h2 l l jk (idx jk) hnew
  have hne : ∀ l, B l (idx jk) ≠ s l jk := fun l h => by
    have h4 := hfs l
    rw [h, real_inner_self_eq_norm_sq, hs1] at h4
    norm_num at h4
    linarith
  have hcoef : ∀ l i, (∀ j' : Fin M, (j' : ℕ) < k + 1 → i ≠ idx j') →
      |2 * (⟪B l (idx jk) - s l jk, B l i⟫_ℝ / ‖B l (idx jk) - s l jk‖ ^ 2)| ≤ 4 * ε :=
    fun l i hi => abs_coeff_le (hf1 l) (hs1 l jk) hε1 (hfs l)
      ((B l).orthonormal.2 (hi jk (Nat.lt_succ_self k)).symm) (h2 l l jk i (hold hi))
  let B' : Fin L → OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := fun l =>
    (B l).map (ℝ ∙ (B l (idx jk) - s l jk))ᗮ.reflection
  have hB : ∀ l i, B' l i = refl (B l (idx jk)) (s l jk) (B l i) := fun l i => by
    simp only [B']
    rw [OrthonormalBasis.map_apply, refl_eq]
  refine ⟨B', fun l j hj => ?_, fun l l' j i hi => ?_, fun l l' i i' hl hi hi' => ?_⟩
  · rw [hB]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
    · rw [h1 l j hj']
      have h4 : ⟪B l (idx jk) - s l jk, s l j⟫_ℝ = 0 := by
        have h5 : ⟪B l (idx jk), s l j⟫_ℝ = 0 := by
          rw [← h1 l j hj']
          exact (B l).orthonormal.2 (hnew j hj')
        have h6 : ⟪s l jk, s l j⟫_ℝ = 0 := (hs l).2 fun h => by
          rw [← h] at hj'
          exact lt_irrefl _ hj'
        rw [inner_sub_left, h5, h6, sub_zero]
      rw [refl, h4, zero_div, mul_zero, zero_smul, sub_zero]
    · have : j = jk := Fin.ext hj'
      rw [this]
      exact refl_self (hf1 l) (hs1 l jk) (hne l)
  · rw [hB]
    have := abs_inner_simplex_le (hf1 l) (hs1 l' j) (hs1 l jk) hε (hcoef l i hi)
      (h2 l l' j i (hold hi))
    linarith
  · rw [hB, hB]
    exact abs_inner_refl_le (hf1 l) (hf1 l') (hs1 l jk) (hs1 l' jk) ((B l).orthonormal.1 i)
      ((B l').orthonormal.1 i') hε (by linarith) (hcoef l i fun j' _ => hi j')
      (hcoef l' i' fun j' _ => hi' j') (h3 l l' i i' hl hi hi')

theorem Stage.iterate (hs : ∀ l, Orthonormal ℝ (s l)) (hidx : Function.Injective idx)
    {B : Fin L → OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)} {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : 81 ^ M * ε ≤ 1 / 4) (H : Stage s B idx 0 ε) :
    ∀ k ≤ M, ∃ B' : Fin L → OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι),
      Stage s B' idx k (81 ^ k * ε) := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨B, by simpa using H⟩
  | succ k ih =>
    intro hk
    obtain ⟨B', hB'⟩ := ih (by omega)
    have h1 : (81 : ℝ) ^ k * ε ≤ 1 / 4 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hε) hε1
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨B'', hB''⟩ := hB'.step hs hidx (by omega) (by positivity) h1
    refine ⟨B'', ?_⟩
    have : (81 : ℝ) ^ (k + 1) * ε = 81 * (81 ^ k * ε) := by ring
    rwa [this]

end Stage

/-- A criterion: bases with a common block of indices, whose vectors have zero sum, and inner
products between different bases bounded by `1 / ((d - 1) m)`, with equality for some pair. -/
theorem attains_of_blocks {n d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m)
    (B : Fin d → OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (idx : Fin m → Fin n)
    (hidx : Function.Injective idx) (hsum : ∑ l, ∑ j, B l (idx j) = 0)
    (heq : ∃ l l' i i', l ≠ l' ∧ ‖⟪B l i, B l' i'⟫_ℝ‖ = 1 / (((d : ℝ) - 1) * m))
    (hle : ∀ l l' i i', l ≠ l' → ‖⟪B l i, B l' i'⟫_ℝ‖ ≤ 1 / (((d : ℝ) - 1) * m)) :
    Attains n d (1 / (((d : ℝ) - 1) * m)) := by
  classical
  have hL' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < d - 1 := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hcoh : IsCoherence ℝ (union B) (1 / (((d : ℝ) - 1) * m)) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨l, l', i, i', hl, h⟩ := heq
      exact ⟨(l, i), (l', i'), fun h' => hl (congrArg Prod.fst h'), h.symm⟩
    · rintro r ⟨⟨l, i⟩, ⟨l', i'⟩, hne, rfl⟩
      by_cases hl : l = l'
      · subst hl
        have hi : i ≠ i' := fun h => hne (by rw [h])
        simp only [union]
        rw [(B l).orthonormal.2 hi, norm_zero]
        positivity
      · exact hle l l' i i' hl
  refine ⟨B, d * m, ⟨?_, ?_⟩, hcoh, ?_⟩
  · let D : Fin d × Fin m → Fin d × Fin n := fun p => (p.1, idx p.2)
    have hD : Function.Injective D := fun p p' h => by
      have e1 : (D p).1 = (D p').1 := congrArg Prod.fst h
      have e2 : (D p).2 = (D p').2 := congrArg Prod.snd h
      exact Prod.ext e1 (hidx e2)
    refine ⟨Finset.univ.map ⟨D, hD⟩, ?_, fun hli => ?_⟩
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
    · have hmem : ∀ p, D p ∈ (Finset.univ.map ⟨D, hD⟩ : Finset (Fin d × Fin n)) := fun p => by simp
      have hli2 : LinearIndependent ℝ fun p : Fin d × Fin m => B p.1 (idx p.2) := by
        have hcomp := hli.comp (fun p : Fin d × Fin m => (⟨D p, hmem p⟩ :
          (Finset.univ.map ⟨D, hD⟩ : Finset (Fin d × Fin n)))) fun p p' h =>
            hD (congrArg Subtype.val h)
        have hfun : (fun p : Fin d × Fin m => B p.1 (idx p.2)) =
            (fun c : (Finset.univ.map ⟨D, hD⟩ : Finset (Fin d × Fin n)) => union B c) ∘
              fun p : Fin d × Fin m => ⟨D p, hmem p⟩ := rfl
        rw [hfun]
        exact hcomp
      have hz : ∑ p : Fin d × Fin m, (fun _ : Fin d × Fin m => (1 : ℝ)) p • B p.1 (idx p.2) =
          0 := by
        simp only [one_smul]
        rw [Fintype.sum_prod_type]
        exact hsum
      exact one_ne_zero (Fintype.linearIndependent_iff.1 hli2 _ hz (⟨0, by omega⟩, ⟨0, hm⟩))
  · rintro k ⟨s, rfl, hdep⟩
    have h := le_coherence_mul_card hd B hcoh hdep
    have h5 : 1 + 1 / ((d : ℝ) - 1) = d / (d - 1) := by
      field_simp
      ring
    rw [h5, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hpos (by positivity)] at h
    have h6 : (d : ℝ) * m ≤ s.card := by
      have : ((d : ℝ) - 1) * (d * m) ≤ (d - 1) * s.card := by linarith
      exact le_of_mul_le_mul_left this hpos
    exact_mod_cast h6
  · push_cast
    field_simp
    ring

end BasesDim
