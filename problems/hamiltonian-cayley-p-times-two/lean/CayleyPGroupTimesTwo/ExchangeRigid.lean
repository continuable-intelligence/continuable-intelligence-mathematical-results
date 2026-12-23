import CayleyPGroupTimesTwo.ExchangeEdgeCover

set_option autoImplicit false

/-!
# Rigid pairs: a one-cycle exchange permutation admits no cover

Obstruction of the single-reference form.
Setting of `ExchangeSet.lean` and `ExchangeCover.lean`: `ℓ` the base labelling, `κ` a
reference labelling, `T` a permutation of `Q`, admissible switch sets `U` (closed under `T`,
with `succMap φ (switchLabel U κ ℓ)` one cycle).

* **`eq_empty_or_univ_of_closed`**: if `T` has one cycle on `Q` (any two points in the same
  cycle), a `T`-closed set is empty or all of `Q`.
* **`switchLabel_univ`**: switching on all of `Q` gives the reference.
* **`cover_mult_eq_zero_of_sameCycle`**: if `T` has one cycle and `succMap φ κ` is not one
  cycle, every integer cover of `Q` by admissible switch sets has net multiplicity `0`: the
  indicator `1_Q` lies outside the span of the admissible indicators, over `ℤ` and over every
  `F_p` (the rigid family is `{∅}`).

Uniform in the groups and the labellings; no enumeration.
-/

namespace CayleyPGroupTimesTwo

section ExchangeRigid

variable {G Q : Type} [Group G] [Group Q]

/-- A set closed under a permutation with one cycle on the whole type is empty or everything. -/
theorem eq_empty_or_univ_of_closed {X : Type} [Fintype X] (T : Equiv.Perm X)
    (hT : ∀ x y, T.SameCycle x y) (U : Finset X) (hU : ∀ x ∈ U, T x ∈ U) :
    U = ∅ ∨ U = Finset.univ := by
  rcases U.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  · right
    have hpow : ∀ n : ℕ, (T ^ n) x ∈ U := by
      intro n
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hU _ ih
    refine Finset.eq_univ_of_forall (fun y => ?_)
    obtain ⟨n, -, hn⟩ := (hT x y).exists_pow_eq'
    rw [← hn]
    exact hpow n

omit [Group G] [Group Q] in
/-- Switching on all of `Q` gives the reference labelling. -/
theorem switchLabel_univ [Fintype Q] [DecidableEq Q] (κ ℓ : Q → G) :
    switchLabel Finset.univ κ ℓ = κ := by
  funext q
  simp [switchLabel]

/-- **Rigid pair.** A one-cycle exchange permutation and a reference that is not one cycle admit
no integer cover of `Q` by admissible switch sets with nonzero net multiplicity. -/
theorem cover_mult_eq_zero_of_sameCycle [Fintype Q] [DecidableEq Q] [Nonempty Q] (φ : G →* Q)
    (ℓ κ : Q → G) (T : Equiv.Perm Q) (hT : ∀ x y, T.SameCycle x y)
    (hκ : ¬ IsOneCycle (succMap φ κ)) (𝒰 : Finset (Finset Q))
    (h𝒰 : ∀ U ∈ 𝒰, (∀ x ∈ U, T x ∈ U) ∧ IsOneCycle (succMap φ (switchLabel U κ ℓ)))
    (c : Finset Q → ℤ) (mult : ℤ) (hcov : ∀ w, ∑ U ∈ 𝒰, (if w ∈ U then c U else 0) = mult) :
    mult = 0 := by
  obtain ⟨w⟩ := ‹Nonempty Q›
  rw [← hcov w]
  refine Finset.sum_eq_zero (fun U hU => ?_)
  rcases eq_empty_or_univ_of_closed T hT U (h𝒰 U hU).1 with h | h
  · rw [h]
    simp
  · have h1 := (h𝒰 U hU).2
    rw [h, switchLabel_univ] at h1
    exact absurd h1 hκ

end ExchangeRigid

end CayleyPGroupTimesTwo
