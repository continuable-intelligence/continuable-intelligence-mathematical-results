import CayleyPGroupTimesTwo.RemainderLiftConfig
import CayleyPGroupTimesTwo.Reduction

set_option autoImplicit false

/-!
# The remainder without a central lift at an irredundant label set

* **`centralLift_mono`**: `CentralLift P S` is monotone in `S` (a lift word over `S` is one
  over every superset).
* **`NoLiftRemainderMin`**: `NoLiftRemainder` (`RemainderLiftConfig.lean`) with the added hypothesis
  `∀ x ∈ S, ¬ (mulCayley (S \ {x})).Connected`.
* **`noLiftRemainder_of_noLiftRemainderMin`**: `NoLiftRemainderMin → NoLiftRemainder`, by
  strong induction on `S.ncard`: a connected `S \ {x}` keeps every clause
  (`(1, ζ) ∉ S`, the odd first coordinates, the central labels, `¬ CentralLift`) and its
  Hamiltonian cycle is one of `mulCayley S` (`hasHamiltonianCycle_mono`);
  **`noLiftRemainderMin_of_noLiftRemainder`**: the converse.
* **`statement_iff_noLiftRemainderMin`**: `Statement ↔ NoLiftRemainderMin`.

The induction removes one redundant label per step (an extremal choice); no
enumeration of label sets.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- **`CentralLift` is monotone in the label set.** -/
theorem centralLift_mono {P : Type} [Group P] {S T : Set (P × C2)} (hST : S ⊆ T)
    (h : CentralLift P S) : CentralLift P T := by
  obtain ⟨Q, iG, iF, φ, hφ, hker, hp, t, hS, hper, hinj, hclose, hne⟩ := h
  exact ⟨Q, iG, iF, φ, hφ, hker, hp, t,
    fun i hi => (hS i hi).imp (fun h => hST h) (fun h => hST h), hper, hinj, hclose, hne⟩

/-- **The remainder without a central lift at an irredundant label set**: `NoLiftRemainder` with the
added hypothesis that no `S \ {x}`, `x ∈ S`, gives a connected Cayley graph. -/
def NoLiftRemainderMin : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (P : Type) [Group P] [Fintype P] [DecidableEq P], IsPGroup p P →
      (∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
        Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
          AllCayleyHamiltonian (Q × C2)) →
      3 ≤ Fintype.card (P × C2) →
      ∀ S : Set (P × C2), (mulCayley S).Connected → ((1 : P), zeta) ∉ S →
        Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) ≠ ⊤ →
        (∀ x ∈ S, x.1 ∈ Subgroup.center P → x = 1) →
        ¬ (Nat.card (commutator P) ≤ p ^ 2 ∧ ∀ e ∈ commutator P, e ^ p = 1) →
        ¬ CentralLift P S →
        (∀ x ∈ S, ¬ (mulCayley (S \ {x})).Connected) →
        HasHamiltonianCycle (mulCayley S)

/-- **Reduction to irredundant label sets**: `NoLiftRemainderMin → NoLiftRemainder`. -/
theorem noLiftRemainder_of_noLiftRemainderMin (h : NoLiftRemainderMin) : NoLiftRemainder := by
  intro p hp hp2 P _ _ _ hP hIH h3 S hconn hz hodd hc hD hL
  obtain ⟨n, hn⟩ : ∃ n, S.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hmin : ∀ x ∈ S, ¬ (mulCayley (S \ {x})).Connected
    · exact h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD hL hmin
    · simp only [not_forall, not_not] at hmin
      obtain ⟨x, hxS, hxc⟩ := hmin
      have hsub : S \ {x} ⊆ S := Set.sdiff_subset
      have hss : S \ {x} ⊂ S :=
        ssubset_iff_subset_not_subset.2 ⟨hsub, fun h' => (h' hxS).2 (Set.mem_singleton x)⟩
      have hlt : (S \ {x}).ncard < n := by
        rw [← hn]
        exact Set.ncard_lt_ncard hss (Set.toFinite S)
      have hodd' : Subgroup.closure (Prod.fst '' {y ∈ S \ {x} | y.2 = zeta}) ≠ ⊤ := by
        intro htop
        apply hodd
        rw [eq_top_iff, ← htop]
        exact Subgroup.closure_mono (Set.image_mono fun y hy => ⟨hsub hy.1, hy.2⟩)
      have hH := ih _ hlt (S \ {x}) hxc (fun h' => hz (hsub h')) hodd'
        (fun y hy => hc y (hsub hy)) (fun hL' => hL (centralLift_mono hsub hL')) rfl
      exact hasHamiltonianCycle_mono (mulCayley_mono hsub) hH

/-- The converse: the added hypothesis is only dropped. -/
theorem noLiftRemainderMin_of_noLiftRemainder (h : NoLiftRemainder) : NoLiftRemainderMin := by
  intro p hp hp2 P _ _ _ hP hIH h3 S hconn hz hodd hc hD hL _
  exact h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD hL

/-- **`Statement` is equivalent to its remainder at irredundant label sets.** -/
theorem statement_iff_noLiftRemainderMin : Statement ↔ NoLiftRemainderMin :=
  statement_iff_noLiftRemainder.trans
    ⟨noLiftRemainderMin_of_noLiftRemainder, noLiftRemainder_of_noLiftRemainderMin⟩

end CayleyPGroupTimesTwo
