import Mathlib
import HadwigerAndPlane.MixerActive
import HadwigerAndPlane.MixerFactor

set_option autoImplicit false

/-!
# Size and polar rank of the active formal quadratic

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: "Across all indices their number is at most `m_0 = 4J(g-1)K`. Each forward
or reverse pair contributes a bilinear product with nonsingular middle matrix `H_e` or `H_f`....
Since `x ≠ 0`, for each `j` there is at least one such nonzero product, so the formal quadratic has
polar rank at least `2J`" (Section 5). Definitions and proofs are ours, from mathlib alone; the Lean
code of the claim is not used.

* `card_actRow_le`: the active formal variables number at most `4 J |ℰ| K` when `∑_e r_e ≤ K` (all
  indices counted; the source's sharper `4 J (g - 1) K` counts only the components through the tag;
  the constant enters only the threshold of "sufficiently large `n`").
* `two_J_le_rank_Pact`: one component with `rank H_e ≥ 1` and one component through the tag give
  polar rank at least `2 J` of the active formal quadratic.

No `decide`, `fin_cases` or `omega` in this module.
-/

namespace HadwigerAndPlane

open Matrix

section MixerActiveRank

variable {g n b j : ℕ}

/-- (Section 5): the active formal variables number at most `4 J |ℰ| K`. -/
theorem card_actRow_le [NeZero g] {J K : ℕ} {r : Component g → ℕ} (hK : ∑ e, r e ≤ K) (l : ZMod g) :
    Fintype.card (ActRow J r l) ≤ 4 * J * Fintype.card (Component g) * K := by
  classical
  have h1 : Fintype.card (ActRow J r l) =
      ∑ k : {k : MixIdx g J // mixActive l k}, 2 * r (mixSel k.1) := by
    simp [two_mul]
  have h2 : ∑ k : {k : MixIdx g J // mixActive l k}, 2 * r (mixSel k.1) ≤
      ∑ k : MixIdx g J, 2 * r (mixSel k) := by
    calc ∑ k : {k : MixIdx g J // mixActive l k}, 2 * r (mixSel k.1) =
        ∑ k ∈ Finset.univ.map (Function.Embedding.subtype _), 2 * r (mixSel k) := by
          rw [Finset.sum_map]
          rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 : ∑ k : MixIdx g J, 2 * r (mixSel k) =
      4 * J * Fintype.card (Component g) * ∑ e, r e := by
    simp only [MixIdx, Fintype.sum_prod_type, Fintype.sum_bool, mixSel, cond_true, cond_false,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [h1]
  calc _ ≤ _ := h2
    _ = _ := h3
    _ ≤ _ := Nat.mul_le_mul_left _ hK

/-- (Section 5): if some component has `rank H_e ≥ 1` and some component passes through the tag `l`,
the active formal quadratic has polar rank at least `2 J`: for each `j` the forward index
`(j, e, f, true)` with `l ∈ f` is active and carries `H_e`. -/
theorem two_J_le_rank_Pact [NeZero g] {J : ℕ} {r : Component g → ℕ}
    (H : (e : Component g) → Matrix (Fin (r e)) (Fin (r e)) (ZMod 2)) (l : ZMod g)
    (he : ∃ e, 1 ≤ (H e).rank) (hf : ∃ f : Component g, l ∈ f.1) :
    2 * J ≤ (formalPolar (fun k : {k : MixIdx g J // mixActive l k} => H (mixSel k.1)) :
      Matrix (ActRow J r l) (ActRow J r l) (ZMod 2)).rank := by
  obtain ⟨e, he⟩ := he
  obtain ⟨f, hf⟩ := hf
  exact formal_polar_rank _ (fun k => k.1.1) fun i => ⟨⟨(i, e, f, true), hf⟩, rfl, he⟩

theorem exists_mem_component (hg : 2 ≤ g) (l : ZMod g) : ∃ f : Component g, l ∈ f.1 := by
  have : Fact (1 < g) := ⟨hg⟩
  have h1 : (1 : ZMod g) ≠ 0 := one_ne_zero
  have hl : l ≠ l + 1 := fun h => h1 (by simpa using h.symm)
  exact ⟨⟨{l, l + 1}, Finset.card_pair hl⟩, Finset.mem_insert_self _ _⟩

theorem one_le_rank_factor {α : Type*} {r : ℕ} (M : Matrix α α (ZMod 2))
    (Z : Matrix α (Fin r) (ZMod 2)) (H : Matrix (Fin r) (Fin r) (ZMod 2)) (hdet : IsUnit H.det)
    (hM : M = Z * H * Zᵀ) (h0 : M ≠ 0) : 1 ≤ H.rank := by
  rw [Matrix.rank_of_isUnit H ((Matrix.isUnit_iff_isUnit_det H).2 hdet), Fintype.card_fin]
  refine Nat.one_le_iff_ne_zero.2 fun hr => h0 ?_
  subst hr
  rw [hM]
  ext a c
  simp [Matrix.mul_apply]

/-- Satisfiability of the hypotheses of `card_actRow_le` and `one_le_rank_factor` at one fixed
instance (regression guard, not evidence): `r = 0`, `K = 0`; `M = Z H Zᵀ = 1` on `Fin 1` with
`Z = H = 1`. -/
theorem mixer_active_rank_hyps_witness [NeZero g] :
    (∑ _e : Component g, (0 : ℕ)) ≤ 0 ∧ IsUnit (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)).det ∧
      (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) = 1 * 1 * (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))ᵀ ∧
      (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) ≠ 0 := by
  refine ⟨by simp, by simp, by simp, one_ne_zero⟩

end MixerActiveRank

end HadwigerAndPlane
