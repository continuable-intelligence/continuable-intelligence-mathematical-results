import BCMPK1.Lower

/-!
# Case B of the lower bound for an arbitrary goal map

`caseB` in `Lower.lean` is proved for the goal map chosen from its hypothesis. Here the same
argument is stated for every goal map `T` with `a ⊑ T a` and `ans (T a) ≠ 2` (priority `≠ 3`) for
all `a`.
-/

set_option autoImplicit false

namespace BCMPK1

open BCMP

variable {M : Type} (S : MemStrategy H1.arena .eve M)

/-- Case B for every goal map `T` with `a ⊑ T a` and `ans (T a) ≠ 2`: Eve loses the play of `S`
against Adam's plan for `T`. -/
theorem caseB_of_goal [Subsingleton M] (T : List Bool → List Bool) (hT : ∀ a, a <+: T a)
    (hTans : ∀ a, ans S (T a) ≠ 2) : ¬ H1.eveWins (planPlay S T) := by
  set π := planPlay S T with hπdef
  have hπ : H1.arena.IsPlay π := planPlay_isPlay S T
  have hcA := planPlay_consistent_adam S T
  have hcE := planPlay_consistent_eve S T
  have hinv := plan_invariant T hπ hcA (fun u => ans S u ≠ 2) (fun _ _ => True)
    hT ⟨hTans [], trivial⟩ (fun _ _ _ => ⟨hTans _, trivial⟩) (fun _ _ _ _ _ => trivial)
  have heve : ∀ n, (π n).src.2 = .p → (π n).label = 1 := by
    intro n hp
    obtain ⟨u, hu, hne⟩ := (hinv n).2 hp
    have hl := step_eve S hπ hcE n u (by rw [← hu]; exact Prod.ext rfl hp)
    rcases (h1_edge_of_p hp (π n).legal).2 with ⟨h1, -⟩ | ⟨h2, -⟩
    · exact h1
    · exact absurd (hl ▸ h2) hne
  have hne2 : ∀ n, (π n).label ≠ 2 := by
    intro n
    rcases h1_state_cases (π n).src.2 with hp | hq
    · rw [heve n hp]
      decide
    · rw [h1_label_of_q hq (π n).legal]
      decide
  have hinf1 : InfOften (fun n => (π n).label) 1 := by
    refine (infOften_iff_forall_exists _ _).mpr fun N => ?_
    obtain ⟨n, hn, hp⟩ := plan_reach T hπ hcA N
    exact ⟨n, hn, heve n hp⟩
  rintro ⟨i, hi, hb⟩
  rcases fin_three_cases i with rfl | rfl | rfl
  · exact absurd (hi.2 1 hinf1) (by decide)
  · rw [h1_W1] at hb
    exact hb
  · exact not_infOften_of_eventually_ne 0 (fun n _ => hne2 n) hi.1

/-- `caseB` is the instance of `caseB_of_goal` for the chosen goal map. -/
theorem caseB_eq_instance [Subsingleton M] (hB : ∀ w1, ∃ u, w1 <+: u ∧ ans S u ≠ 2) :
    ¬ H1.eveWins (planPlay S fun a => (hB a).choose) :=
  caseB_of_goal S _ (fun a => (hB a).choose_spec.1) (fun a => (hB a).choose_spec.2)

end BCMPK1
