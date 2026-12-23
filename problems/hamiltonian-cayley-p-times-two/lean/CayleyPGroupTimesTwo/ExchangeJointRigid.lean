import CayleyPGroupTimesTwo.ExchangeJoint
import CayleyPGroupTimesTwo.ExchangeRigid

set_option autoImplicit false

/-!
# Obstruction: the joined rigid certificate

Even jump labels. Setting of `ExchangeJoint.lean` and `ExchangeRigid.lean`.

* **`closed_of_isOneCycle_switch`**: a one-cycle switch `switchLabel U κ ℓ` of a reference `κ`
  with exchange permutation `T` (`w φ(κ w) = T w φ(ℓ (T w))`) has `U` closed under `T` (the switched
  successor map is injective).
* **`jointCover_mult_eq_zero_of_sameCycle`**: in a joint family of one-cycle switched labellings
  (the data of `JointCoverAt`) whose every reference has a one-cycle exchange permutation and is
  not one cycle itself, the net multiplicity `M` is `0`: every switch set is empty, so the
  references of such a family carry no cover with `p ∤ M`. This is the certificate
  `cover_mult_eq_zero_of_sameCycle` joined over references; it refutes the joint cover restricted to
  those references at `ℓ`, not `JointCoverAt` itself (whose references are free).

Uniform in the groups, the labellings and the family; no enumeration.
-/

namespace CayleyPGroupTimesTwo

section ExchangeJointRigid

variable {G Q : Type} [Group G] [Group Q]

/-- **A one-cycle switch is closed under the exchange permutation.** -/
theorem closed_of_isOneCycle_switch [Fintype Q] [DecidableEq Q] (φ : G →* Q) (U : Finset Q)
    (κ ℓ : Q → G) (T : Equiv.Perm Q) (hT : ∀ w, w * φ (κ w) = T w * φ (ℓ (T w)))
    (hsw : IsOneCycle (succMap φ (switchLabel U κ ℓ))) : ∀ x ∈ U, T x ∈ U := by
  have hinj : Function.Injective (succMap φ (switchLabel U κ ℓ)) :=
    Finite.injective_iff_surjective.2 hsw.surjective
  intro x hx
  by_contra hTx
  have hxx : succMap φ (switchLabel U κ ℓ) (T x) = succMap φ (switchLabel U κ ℓ) x := by
    simp only [succMap, switchLabel, if_pos hx, if_neg hTx]
    exact (hT x).symm
  have hTeq : T x = x := hinj hxx
  rw [hTeq] at hTx
  exact hTx hx

/-- **Joined rigid certificate.** If every reference of a joint family of one-cycle switches has a
one-cycle exchange permutation and is not one cycle, the net multiplicity of the family is `0`. -/
theorem jointCover_mult_eq_zero_of_sameCycle [Fintype Q] [DecidableEq Q] {ι : Type}
    (φ : G →* Q) (ℓ : Q → G) (I : Finset ι) (U O : ι → Finset Q) (κi : ι → Q → G)
    (T : ι → Equiv.Perm Q) (hT : ∀ i ∈ I, ∀ w, w * φ (κi i w) = T i w * φ (ℓ (T i w)))
    (hsame : ∀ i ∈ I, ∀ x y, (T i).SameCycle x y)
    (hκ : ∀ i ∈ I, ¬ IsOneCycle (succMap φ (κi i)))
    (hsw : ∀ i ∈ I, IsOneCycle (succMap φ (switchLabel (U i) (κi i) ℓ))) (c : ι → ℤ) (M : ℤ)
    (h1 : ∀ q, ∑ i ∈ I, (if q ∈ U i ∧ q ∉ O i then c i else 0) = M) : M = 0 := by
  rw [← h1 1]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  rcases eq_empty_or_univ_of_closed (T i) (hsame i hi) (U i)
      (closed_of_isOneCycle_switch φ (U i) (κi i) ℓ (T i) (hT i hi) (hsw i hi)) with h | h
  · rw [h]
    simp
  · have h1' := hsw i hi
    rw [h, switchLabel_univ] at h1'
    exact absurd h1' (hκ i hi)

end ExchangeJointRigid

end CayleyPGroupTimesTwo
