import Mathlib

set_option autoImplicit false

/-!
# Low-rank factorization and the count of matrices of bounded rank

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the count in the proof of Lemma lem:generic-mixers (Section 5,
"representing such a matrix as a product of a d₁-by-r and an r-by-d₂ matrix"). Definitions and
proofs are ours, from mathlib alone; the Lean code of the claim is not used.

* `exists_mul_eq_of_rank_le`: a matrix of rank at most `r` is a product `U V` through `r`
  coordinates.
* `card_rank_le_le`: over a finite field there are at most `|K| ^ ((m + n) r)` matrices of size
  `m × n` and rank at most `r`.
-/

namespace HadwigerAndPlane

section MixerRankCount

variable {K : Type*} [Field K]

/-- (Section 5): a matrix of rank at most `r` factors through `r` coordinates. -/
theorem exists_mul_eq_of_rank_le {m n r : ℕ} (M : Matrix (Fin m) (Fin n) K) (hr : M.rank ≤ r) :
    ∃ (U : Matrix (Fin m) (Fin r) K) (V : Matrix (Fin r) (Fin n) K), M = U * V := by
  set W := Submodule.span K (Set.range M.col) with hW
  have hk : Module.finrank K W ≤ r := by
    rw [hW, ← Matrix.rank_eq_finrank_span_cols]
    exact hr
  let b := Module.finBasis K W
  let g : Fin r → (Fin m → K) := fun j =>
    if hj : (j : ℕ) < Module.finrank K W then (b ⟨j, hj⟩ : Fin m → K) else 0
  have hbW : W ≤ Submodule.span K (Set.range g) := by
    intro v hv
    have e : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : Fin m → K) := by
      have := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
      rw [Submodule.coe_sum] at this
      simpa using this.symm
    rw [e]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨⟨i, lt_of_lt_of_le i.isLt hk⟩, ?_⟩
    simp only [g, i.isLt, dif_pos]
  have hsub : ∀ c, M.col c ∈ Submodule.span K (Set.range g) := fun c =>
    hbW (Submodule.subset_span ⟨c, rfl⟩)
  choose V hV using fun c => (Submodule.mem_span_range_iff_exists_fun K).1 (hsub c)
  refine ⟨Matrix.of fun i j => g j i, Matrix.of fun j c => V c j, ?_⟩
  ext i c
  rw [Matrix.mul_apply]
  have h := congrFun (hV c) i
  rw [Finset.sum_apply] at h
  simp only [Pi.smul_apply, smul_eq_mul] at h
  rw [show M i c = M.col c i from rfl, ← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- (Section 5): at most `|K| ^ ((m + n) r)` matrices of size `m × n` have rank at most `r`. -/
theorem card_rank_le_le [Fintype K] (m n r : ℕ) :
    (Finset.univ.filter (fun M : Matrix (Fin m) (Fin n) K => M.rank ≤ r)).card ≤
      Fintype.card K ^ ((m + n) * r) := by
  classical
  calc (Finset.univ.filter (fun M : Matrix (Fin m) (Fin n) K => M.rank ≤ r)).card
      ≤ (Finset.univ.image (fun UV : Matrix (Fin m) (Fin r) K × Matrix (Fin r) (Fin n) K =>
          UV.1 * UV.2)).card := by
        apply Finset.card_le_card
        intro M hM
        obtain ⟨U, V, rfl⟩ := exists_mul_eq_of_rank_le M (Finset.mem_filter.1 hM).2
        exact Finset.mem_image.2 ⟨(U, V), Finset.mem_univ _, rfl⟩
    _ ≤ (Finset.univ : Finset (Matrix (Fin m) (Fin r) K × Matrix (Fin r) (Fin n) K)).card :=
        Finset.card_image_le
    _ = Fintype.card K ^ ((m + n) * r) := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_eq_nat_card,
          Fintype.card_eq_nat_card, ← Nat.card_eq_fintype_card (α := K)]
        change Nat.card (Fin m → Fin r → K) * Nat.card (Fin r → Fin n → K) =
          Nat.card K ^ ((m + n) * r)
        rw [Nat.card_fun, Nat.card_fun, Nat.card_fun, Nat.card_fun,
          Nat.card_eq_fintype_card (α := Fin m), Nat.card_eq_fintype_card (α := Fin r),
          Nat.card_eq_fintype_card (α := Fin n),
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul,
          ← pow_add]
        congr 1
        ring

/-- Satisfiability of the hypothesis of `exists_mul_eq_of_rank_le`: it holds at `r = m` for every
matrix. -/
theorem rank_le_hyp_witness {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) : M.rank ≤ m :=
  M.rank_le_height

end MixerRankCount

end HadwigerAndPlane
