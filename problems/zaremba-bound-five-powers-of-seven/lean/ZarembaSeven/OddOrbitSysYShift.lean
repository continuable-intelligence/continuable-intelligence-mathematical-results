import ZarembaSeven.OddOrbitTower

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The shift of a tower system to the base `R = 1`.

A system with the hypotheses of `carried_levels` started at `R 0 = 1` has the levels
`R t = 7 ^ (2 ^ t - 1)`. If its words are matrices of shaped lists at one level `k` (the base
level carries no letter condition), the system read from the level `k` on meets every hypothesis
of `oddOrb_tower_of_sys` at `c₀ = 2 ^ k - 1`: the denominators, determinants and links at the
level `k` come from the conclusion of `carried_levels`, the algebraic laws do not depend on the
level, and the levels are reindexed by `t ↦ k + t`.

* `oddOrb_sysY_levels_one`: from `R 0 = 1` and `R (t + 1) = 7 R t ^ 2`, `R k = 7 ^ (2 ^ k - 1)`.
* `oddOrb_sysY_shift`: such a system with connectors from two to five, shaped words at the
  level `k` and a name of cofactor one gives `OddOrbTower (2 ^ k - 1)`.
* `oddOrb_sysY_oddTower_of_shift`: with `oddOrb_oddTower_of_tower` it gives `OddTower`.

The subject of both implications is a finite tower system in its base-one form; they are
implications towards the statement `OddTower`, not premises of any theorem here.

Decide sites: none (no `decide`, `native_decide`, `interval_cases` or `fin_cases`). -/

/-- From the base `R 0 = 1` the level `k` of a tower is `7 ^ (2 ^ k - 1)`. -/
theorem oddOrb_sysY_levels_one (R : ℕ → ℤ) (h0 : R 0 = 1) (hs : ∀ t, R (t + 1) = 7 * R t ^ 2)
    (k : ℕ) : R k = 7 ^ (2 ^ k - 1) := by
  have h := oddOrb_levels_pow 0 R (by simpa using h0) hs k
  simpa using h

/-- A system with the hypotheses of `carried_levels` at `R 0 = 1`, connectors from two to
five, words that are matrices of shaped lists at the level `k` and a name of cofactor one gives
`OddOrbTower (2 ^ k - 1)`. -/
theorem oddOrb_sysY_shift {ι : Type*} (s ε x : ι → ℤ) (X Y : ι → ι)
    (Λ : Set (ι × ι × ℤ × ℤ)) (R : ℕ → ℤ) (W : ℕ → ι → Mat) (hR0 : R 0 = 1)
    (hRs : ∀ t, R (t + 1) = 7 * R t ^ 2)
    (hW : ∀ t U, W (t + 1) U = junctionMat (W t (X U)) (x U) (-1) (W t (Y U)))
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = ε (X U) * ε (Y U))
    (hlam : ∀ U, s (Y U) * ε (Y (X U)) * s (X (X U)) * s (Y (Y U)) =
      s (X U) * ε (Y (Y U)) * s (X (Y U)) * s (Y (X U)))
    (hprod : ∀ U, (Y (X U), Y (Y U), 7 * s U - x U * s (X U) * s (Y U), s (X U) * s (Y U)) ∈ Λ)
    (hkap : ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X B) * ε (X A) * s (Y A) - s A * s (X A) * ε (X B) * s (Y B)) = 0)
    (hclosed : ∀ A B n m, (A, B, n, m) ∈ Λ → (X A, X B, n, m) ∈ Λ)
    (h0q : ∀ U, (W 0 U).q = s U * R 0) (h1q : ∀ U, (W 1 U).q = s U * R 1)
    (h0det : ∀ U, det (W 0 U) = ε U)
    (h0link : ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * (W 0 A).a - s A * (W 0 B).a) = n * s A * s B * R 0)
    (hx : ∀ U, 2 ≤ x U ∧ x U ≤ 5) (k : ℕ)
    (hk : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W k U)
    (star : ι) (hstar : s star = 1) : OddOrbTower (2 ^ k - 1) := by
  obtain ⟨hq, hq1, hdet, hlink⟩ := carried_levels s ε x X Y Λ R W (by rw [hR0]; norm_num) hRs hW
    hs hε hlam hprod hkap hclosed h0q h1q h0det h0link k
  exact oddOrb_tower_of_sys (2 ^ k - 1) s ε x X Y Λ (fun t => R (k + t)) (fun t => W (k + t))
    (oddOrb_sysY_levels_one R hR0 hRs k) (fun t => hRs (k + t)) (fun t U => hW (k + t) U)
    hs hε hlam hprod hkap hclosed hq hq1 hdet hlink hx hk star hstar

/-- The shift gives `OddTower`: a system as in `oddOrb_sysY_shift` gives `OddTower`. -/
theorem oddOrb_sysY_oddTower_of_shift {ι : Type*} (s ε x : ι → ℤ) (X Y : ι → ι)
    (Λ : Set (ι × ι × ℤ × ℤ)) (R : ℕ → ℤ) (W : ℕ → ι → Mat) (hR0 : R 0 = 1)
    (hRs : ∀ t, R (t + 1) = 7 * R t ^ 2)
    (hW : ∀ t U, W (t + 1) U = junctionMat (W t (X U)) (x U) (-1) (W t (Y U)))
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = ε (X U) * ε (Y U))
    (hlam : ∀ U, s (Y U) * ε (Y (X U)) * s (X (X U)) * s (Y (Y U)) =
      s (X U) * ε (Y (Y U)) * s (X (Y U)) * s (Y (X U)))
    (hprod : ∀ U, (Y (X U), Y (Y U), 7 * s U - x U * s (X U) * s (Y U), s (X U) * s (Y U)) ∈ Λ)
    (hkap : ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X B) * ε (X A) * s (Y A) - s A * s (X A) * ε (X B) * s (Y B)) = 0)
    (hclosed : ∀ A B n m, (A, B, n, m) ∈ Λ → (X A, X B, n, m) ∈ Λ)
    (h0q : ∀ U, (W 0 U).q = s U * R 0) (h1q : ∀ U, (W 1 U).q = s U * R 1)
    (h0det : ∀ U, det (W 0 U) = ε U)
    (h0link : ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * (W 0 A).a - s A * (W 0 B).a) = n * s A * s B * R 0)
    (hx : ∀ U, 2 ≤ x U ∧ x U ≤ 5) (k : ℕ)
    (hk : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W k U)
    (star : ι) (hstar : s star = 1) : OddTower :=
  oddOrb_oddTower_of_tower (2 ^ k - 1) (oddOrb_sysY_shift s ε x X Y Λ R W hR0 hRs hW hs hε hlam
    hprod hkap hclosed h0q h1q h0det h0link hx k hk star hstar)

end ZarembaSeven
