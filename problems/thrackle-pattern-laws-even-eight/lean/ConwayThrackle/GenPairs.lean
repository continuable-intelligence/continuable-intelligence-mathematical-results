import ConwayThrackle.GenTwoReg

set_option autoImplicit false

/-!
# Condition (K2) from the instances with ordered pairs (reduction for fixed certificates)

Fix an injective labelling `lab : E → ℕ` of the edges. One instance of (K2) with the edges at `z`
exchanged, or with the edges at `w` exchanged, is equivalent to the original (`k2_swap_e`,
`k2_swap_f`). So (K2) holds as soon as it holds for the instances with `lab e₁ < lab e₂` and `lab f₁
< lab f₂` (`condK2_of_pairs`). No bound on the degrees is needed; on a graph whose vertices have at
most four edges a vertex carries at most six pairs. This generalizes `condK2_of_two` (degree two,
one pair per vertex).
-/

namespace ConwayThrackle.Gen

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- **(K2) from the instances with ordered pairs.** For an injective labelling `lab` of the edges,
(K2) follows from the instances with `lab e₁ < lab e₂` at `z` and `lab f₁ < lab f₂` at `w`. -/
theorem condK2_of_pairs (P : Pattern G) (lab : E → ℕ) (hlab : Function.Injective lab)
    (h : ∀ (r : E) (z w : V), z ≠ w → Off G r z → Off G r w →
      ∀ e₁ e₂ f₁ f₂ : E, lab e₁ < lab e₂ → G.Incident e₁ z → G.Incident e₂ z →
        lab f₁ < lab f₂ → G.Incident f₁ w → G.Incident f₂ w → K2At P r z w e₁ e₂ f₁ f₂) :
    CondK2 P := by
  intro r z w hzw hz1 hz2 hw1 hw2 e₁ e₂ f₁ f₂ he he1 he2 hf hf1 hf2
  have hz : Off G r z := ⟨hz1, hz2⟩
  have hw : Off G r w := ⟨hw1, hw2⟩
  -- the edges at `w` in label order
  have key : ∀ a b : E, lab a < lab b → G.Incident a z → G.Incident b z →
      K2At P r z w a b f₁ f₂ := by
    intro a b hab ha hb
    rcases lt_or_gt_of_ne (hlab.ne hf) with h' | h'
    · exact h r z w hzw hz hw a b f₁ f₂ hab ha hb h' hf1 hf2
    · exact (k2_swap_f P hf1 hf2).mp (h r z w hzw hz hw a b f₂ f₁ hab ha hb h' hf2 hf1)
  rcases lt_or_gt_of_ne (hlab.ne he) with h' | h'
  · exact key e₁ e₂ h' he1 he2
  · exact (k2_swap_e P hzw hz hw he he1 he2 hf1 hf2).mp (key e₂ e₁ h' he2 he1)

end ConwayThrackle.Gen
