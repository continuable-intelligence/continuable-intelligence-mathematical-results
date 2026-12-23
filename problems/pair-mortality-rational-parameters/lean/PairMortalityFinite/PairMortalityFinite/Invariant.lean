import PairMortalityFinite.Statement
import PairMortalityOrbit.Orbit

/-!
# Immortality from an invariant set of vectors

Write `u = H w` for the vector reached by a product `w = P e₁` of members `D(1 - ρᵏ) H`. One more
member sends `u` to `H D(1 - ρᵏ) u = H (u₁, (1 - ρᵏ) u₂)` (`member_mulVec`), and the first entry of
`D(1 - ρᵏ) H w` is `u₁`. So a predicate `G` on vectors that holds at `H e₁`, is kept by every step
and forces `u₁ ≠ 0` proves that no nonempty product of members vanishes
(`not_mortal_of_invariant`), hence the pair is not mortal (copied `mortal_iff_member`).
-/

set_option autoImplicit false

namespace PairMortalityFinite

open Matrix PairMortalityThree PairMortalityOrbit

theorem vec_zero (M : Matrix (Fin 2) (Fin 2) ℚ) (w : Fin 2 → ℚ) :
    (M *ᵥ w) 0 = M 0 0 * w 0 + M 0 1 * w 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem vec_one (M : Matrix (Fin 2) (Fin 2) ℚ) (w : Fin 2 → ℚ) :
    (M *ᵥ w) 1 = M 1 0 * w 0 + M 1 1 * w 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem member_mulVec (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (k : ℕ) (w : Fin 2 → ℚ) :
    member ρ H k *ᵥ w = ![(H *ᵥ w) 0, (1 - ρ ^ k) * (H *ᵥ w) 1] := by
  rw [member, ← mulVec_mulVec]
  ext i
  fin_cases i <;> simp [diagStep, mulVec, dotProduct, Fin.sum_univ_two]

theorem not_mortal_of_invariant (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ)
    (G : (Fin 2 → ℚ) → Prop) (h0 : G (H *ᵥ ![1, 0]))
    (hstep : ∀ (k : ℕ) (u : Fin 2 → ℚ), G u → G (H *ᵥ ![u 0, (1 - ρ ^ k) * u 1]))
    (hne : ∀ u, G u → u 0 ≠ 0) :
    ¬ Mortal ({pairA ρ, pairB H} : Set (Matrix (Fin 3) (Fin 3) ℚ)) := by
  have hprod : ∀ ks : List ℕ, G (H *ᵥ ((ks.map (member ρ H)).prod *ᵥ ![1, 0])) := by
    intro ks
    induction ks with
    | nil => simpa using h0
    | cons k ks ih =>
      rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, member_mulVec]
      exact hstep k _ ih
  rw [mortal_iff_member]
  rintro ⟨ks, hks, h0'⟩
  obtain ⟨k, ks', rfl⟩ := List.exists_cons_of_ne_nil hks
  have hv : (((k :: ks').map (member ρ H)).prod *ᵥ ![1, 0]) 0 =
      (H *ᵥ ((ks'.map (member ρ H)).prod *ᵥ ![1, 0])) 0 := by
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, member_mulVec]
    simp
  rw [h0', zero_mulVec] at hv
  exact hne _ (hprod ks') (by simpa using hv.symm)

end PairMortalityFinite
