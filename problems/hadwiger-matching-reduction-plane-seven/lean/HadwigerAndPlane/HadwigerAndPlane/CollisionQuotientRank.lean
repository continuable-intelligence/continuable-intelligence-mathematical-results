import Mathlib
import HadwigerAndPlane.FramePinMove

set_option autoImplicit false

/-!
# Independence modulo a subspace and the rank of a joined span

Two facts of linear algebra used by the bridge between the frozen space of a record cell and the
rank modulo the pins: the preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23
September 2026) is read as literature and credited, Section 7 (the quotient directions `p`
independent modulo pins and keys raise the rank of the combined tuple by their number). Proofs are
ours, from mathlib alone; the Lean code of the claim is not used.

* `linearIndependent_mkQ_of_le`: independence modulo a larger subspace `V'` gives independence
  modulo every smaller `V ≤ V'` (the class map `M ⧸ V → M ⧸ V'` is linear).
* `finrank_sup_span_of_indep_mkQ`: `t` vectors independent modulo `W` raise the dimension of `W` by
  exactly `t` (rank-nullity of `W.mkQ` on `W ⊔ span (range w)`, `finrank_map_mkQ_add`).
* `linearIndependent_mkQ_hyps_witness`: the hypotheses of both are met at one fixed instance
  (`K` over itself, `V = V' = W = ⊥`, the single vector `1`).
-/

namespace HadwigerAndPlane

theorem linearIndependent_mkQ_of_le {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    (V V' : Submodule K M) (p : ι → M) :
    V ≤ V' → LinearIndependent K (V'.mkQ ∘ p) → LinearIndependent K (V.mkQ ∘ p) := by
  intro h hp
  refine LinearIndependent.of_comp (Submodule.factor h) ?_
  have hcomp : (Submodule.factor h) ∘ (V.mkQ ∘ p) = V'.mkQ ∘ p := by
    funext i
    exact Submodule.factor_mk h (p i)
  rw [hcomp]
  exact hp

theorem finrank_sup_span_of_indep_mkQ {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (W : Submodule K M) {t : ℕ} (w : Fin t → M) :
    LinearIndependent K (W.mkQ ∘ w) →
      Module.finrank K ↥(W ⊔ Submodule.span K (Set.range w)) = Module.finrank K W + t := by
  intro hw
  have key := finrank_map_mkQ_add W (W ⊔ Submodule.span K (Set.range w)) le_sup_left
  have hmap : (W ⊔ Submodule.span K (Set.range w)).map W.mkQ =
      Submodule.span K (Set.range (W.mkQ ∘ w)) := by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span,
      ← Set.range_comp]
  rw [hmap, finrank_span_eq_card hw, Fintype.card_fin] at key
  omega

/-- Satisfiability witness of the hypotheses of `linearIndependent_mkQ_of_le` and
`finrank_sup_span_of_indep_mkQ` at one fixed instance: `K` over itself, `V = V' = W = ⊥`,
`t = 1` and the single vector `1`. -/
theorem linearIndependent_mkQ_hyps_witness (K : Type*) [Field K] :
    (⊥ : Submodule K K) ≤ ⊥ ∧
      LinearIndependent K ((⊥ : Submodule K K).mkQ ∘ fun _ : Fin 1 => (1 : K)) := by
  refine ⟨le_rfl, linearIndependent_unique_iff.mpr ?_⟩
  simp

end HadwigerAndPlane
