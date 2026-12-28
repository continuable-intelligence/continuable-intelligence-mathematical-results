import ZarembaSeven.TowerPureName

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! No tower has a set of names closed under its productions with shaped words at one level.

The contradiction of `tower_level_empty` lives at one level and uses the names below a name of
cofactor one only. Two consequences follow.

* `tower_base_empty`: a tower system with the hypotheses of `oddOrb_tower_of_sys` at any base
  `R 0 = 7 ^ c₀`, connectors from two to five and words that are matrices of shaped lists at one
  level `k` has no name of cofactor one. The level `R k = 7 ^ (2 ^ k (c₀ + 1) - 1)` is odd and one
  modulo three for every `c₀` and `k`, so the premise of `oddOrb_tower_of_sys` (the level
  `k = 0`) is empty for every `c₀`, and the level at which the shapes are asked is free.
* `tower_closed_set_empty`: the same holds when every hypothesis is asked only on a set `S` of
  names that contains the name of cofactor one and is closed under both productions, the only
  kind of set on which `oddOrb_levels_shaped` propagates shapes; the system restricted to the
  subtype `S` meets every hypothesis of `tower_base_empty`.

Decide sites: none (no `decide`, `interval_cases` or `fin_cases`). -/

/-- A tower system with the hypotheses of `oddOrb_tower_of_sys` at the base `R 0 = 7 ^ c₀`,
connectors from two to five and words that are matrices of shaped lists at one level `k` has no
name of cofactor one. -/
theorem tower_base_empty {ι : Type*} (c₀ : ℕ) (s ε x : ι → ℤ) (X Y : ι → ι)
    (Λ : Set (ι × ι × ℤ × ℤ)) (R : ℕ → ℤ) (W : ℕ → ι → Mat) (hR0 : R 0 = 7 ^ c₀)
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
    (star : ι) (hstar : s star = 1) : False := by
  obtain ⟨hq, hq1, hdet, hlink⟩ := carried_levels s ε x X Y Λ R W (by rw [hR0]; positivity) hRs
    hW hs hε hlam hprod hkap hclosed h0q h1q h0det h0link k
  have hRk := oddOrb_levels_pow c₀ R hR0 hRs k
  obtain ⟨hr2, hr3⟩ := tower_seven_pow_mod (2 ^ k * (c₀ + 1) - 1)
  rw [← hRk] at hr2 hr3
  have hr : 0 < R k := by rw [hRk]; positivity
  have win : ∀ V, (W k V).q < 5 * (W k V).a ∧ 5 * (W k V).a < 4 * (W k V).q := by
    intro V
    obtain ⟨w, hw, hwm⟩ := hk V
    obtain ⟨h1, h2⟩ := shaped_window hw
    rw [← hwm, (mat_den w).1, (mat_den w).2]
    constructor <;> exact_mod_cast (by omega)
  have hunit : ∀ U, ε U = 1 ∨ ε U = -1 := by
    intro U
    obtain ⟨w, -, hwm⟩ := hk U
    rw [← hdet U, ← hwm]
    exact det_mat_unit w
  have hwin : ∀ U, 5 * |7 * s U - x U * s (X U) * s (Y U)| < 3 * (s (X U) * s (Y U)) := by
    intro U
    exact link_window _ _ _ _ _ _ _ hr (hs _) (hs _) (hq _) (hq _) (win _) (win _)
      (mul_pos (hs _) (hs _)) (hlink _ _ _ _ (hprod U))
  have hC : ∀ U, 7 * s U * R k = x U * s (X U) * s (Y U) * R k + (W k (X U)).b * s (Y U) -
      s (X U) * (W k (Y U)).b := by
    intro U
    have h := hq1 U
    rw [hW k U, junctionMat_q, hq, hq, hRs k] at h
    have h2 : R k * (7 * s U * R k - (x U * s (X U) * s (Y U) * R k + (W k (X U)).b * s (Y U) -
        s (X U) * (W k (Y U)).b)) = 0 := by linear_combination (-1 : ℤ) * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hr.ne'
    · linarith
  exact tower_level_empty s ε x X Y (R k) (W k) hr2 hr3 hs hx hq hC hdet hunit hwin
    (fun U => hlink _ _ _ _ (hprod U)) hlam (fun U => hkap _ _ _ _ (hprod U)) star hstar

/-- The hypotheses of `tower_base_empty` asked only on a set `S` of names that is closed under
both productions and contains a name of cofactor one are contradictory: the system restricted to
the subtype `S` meets all of them. -/
theorem tower_closed_set_empty {ι : Type*} (c₀ : ℕ) (s ε x : ι → ℤ) (X Y : ι → ι)
    (Λ : Set (ι × ι × ℤ × ℤ)) (R : ℕ → ℤ) (W : ℕ → ι → Mat) (S : Set ι)
    (hSX : ∀ U ∈ S, X U ∈ S) (hSY : ∀ U ∈ S, Y U ∈ S) (hR0 : R 0 = 7 ^ c₀)
    (hRs : ∀ t, R (t + 1) = 7 * R t ^ 2)
    (hW : ∀ t, ∀ U ∈ S, W (t + 1) U = junctionMat (W t (X U)) (x U) (-1) (W t (Y U)))
    (hs : ∀ U ∈ S, 0 < s U) (hε : ∀ U ∈ S, ε U = ε (X U) * ε (Y U))
    (hlam : ∀ U ∈ S, s (Y U) * ε (Y (X U)) * s (X (X U)) * s (Y (Y U)) =
      s (X U) * ε (Y (Y U)) * s (X (Y U)) * s (Y (X U)))
    (hprod : ∀ U ∈ S,
      (Y (X U), Y (Y U), 7 * s U - x U * s (X U) * s (Y U), s (X U) * s (Y U)) ∈ Λ)
    (hkap : ∀ A ∈ S, ∀ B ∈ S, ∀ n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X B) * ε (X A) * s (Y A) - s A * s (X A) * ε (X B) * s (Y B)) = 0)
    (hclosed : ∀ A ∈ S, ∀ B ∈ S, ∀ n m, (A, B, n, m) ∈ Λ → (X A, X B, n, m) ∈ Λ)
    (h0q : ∀ U ∈ S, (W 0 U).q = s U * R 0) (h1q : ∀ U ∈ S, (W 1 U).q = s U * R 1)
    (h0det : ∀ U ∈ S, det (W 0 U) = ε U)
    (h0link : ∀ A ∈ S, ∀ B ∈ S, ∀ n m, (A, B, n, m) ∈ Λ →
      m * (s B * (W 0 A).a - s A * (W 0 B).a) = n * s A * s B * R 0)
    (hx : ∀ U ∈ S, 2 ≤ x U ∧ x U ≤ 5) (k : ℕ)
    (hk : ∀ U ∈ S, ∃ w, oddOrb_shapedList w ∧ mat w = W k U)
    (star : ι) (hstarS : star ∈ S) (hstar : s star = 1) : False :=
  tower_base_empty (ι := ↥S) c₀ (fun U => s U.1) (fun U => ε U.1) (fun U => x U.1)
    (fun U => ⟨X U.1, hSX U.1 U.2⟩) (fun U => ⟨Y U.1, hSY U.1 U.2⟩)
    {p | (p.1.1, p.2.1.1, p.2.2.1, p.2.2.2) ∈ Λ} R (fun t U => W t U.1) hR0 hRs
    (fun t U => hW t U.1 U.2) (fun U => hs U.1 U.2) (fun U => hε U.1 U.2)
    (fun U => hlam U.1 U.2) (fun U => hprod U.1 U.2)
    (fun A B n m h => hkap A.1 A.2 B.1 B.2 n m h)
    (fun A B n m h => hclosed A.1 A.2 B.1 B.2 n m h)
    (fun U => h0q U.1 U.2) (fun U => h1q U.1 U.2) (fun U => h0det U.1 U.2)
    (fun A B n m h => h0link A.1 A.2 B.1 B.2 n m h) (fun U => hx U.1 U.2) k
    (fun U => hk U.1 U.2) ⟨star, hstarS⟩ hstar

end ZarembaSeven
