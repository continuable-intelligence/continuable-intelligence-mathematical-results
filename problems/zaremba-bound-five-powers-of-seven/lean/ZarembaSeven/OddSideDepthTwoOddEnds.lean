import ZarembaSeven.OddSideDepthTwoOddEven

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The ends of the depth-two package of the gap row at an odd level.

* `depth_two_odd_ends` (law, every level, every class of the grandchildren): at a name `P` with
  `(s (X 1 P), s (Y 1 P)) = (2, 12)` the upper right entries of the halves `A' = X 1 P`,
  `A = Y 1 P` at the odd level `2 j + 1` are fixed by the lower left entries of their right odd
  halves at the level `j` (`R = 7 ^ j`):
  `s (Y 1 A') b (A') = 14 R a (Y 1 A') - ε (Y 1 A') s (X 1 A')` and
  `s (Y 1 A) b (A) = 84 R a (Y 1 A) - ε (Y 1 A) s (X 1 A)` (`fold_b_gen` with `g = 7`).
* `depth_two_odd_link` (law, every level): at a name with `(s P, s A', s A) = (2, 2, 12)` the end
  windows of `A'`, `A` force the connector `x 1 P = 1`, and the link `(Y 1 A', Y 1 A)` of
  `hprod` at `(1, 1)` reads `12 (s (Y 1 A) a (Y 1 A') - s (Y 1 A') a (Y 1 A)) =
  -5 s (Y 1 A') s (Y 1 A) R`.

With the five forms of the odd grandchildren (`depth_two_odd_forced`,
`depth_two_odd_even_forced`) every law of the odd-level package is a window condition on one
residue `a (Y 1 A')` and its inverse, as at the even level.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- (the ends at an odd level) At a name `P` with `(s (X 1 P), s (Y 1 P)) = (2, 12)` of a
binary carried system, at every level `j ≥ N₀` with `R = 7 ^ j`:
`s (Y 1 A') b (A' (2 j + 1)) = 14 R a (Y 1 A' (j)) - ε (Y 1 A') s (X 1 A')` and
`s (Y 1 A) b (A (2 j + 1)) = 84 R a (Y 1 A (j)) - ε (Y 1 A) s (X 1 A)`, where `A' = X 1 P`,
`A = Y 1 P`. -/
theorem depth_two_odd_ends {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat) (P : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hA' : s (X 1 P) = 2) (hA : s (Y 1 P) = 12) (j : ℕ) (hj : N₀ ≤ j) :
    s (Y 1 (X 1 P)) * (W (2 * j + 1) (X 1 P)).b =
        14 * 7 ^ j * (W j (Y 1 (X 1 P))).a - ε (Y 1 (X 1 P)) * s (X 1 (X 1 P)) ∧
      s (Y 1 (Y 1 P)) * (W (2 * j + 1) (Y 1 P)).b =
        84 * 7 ^ j * (W j (Y 1 (Y 1 P))).a - ε (Y 1 (Y 1 P)) * s (X 1 (Y 1 P)) := by
  have hR : (7 : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · have hF := hq (2 * j + 1) (by omega) (X 1 P)
    rw [hW j hj 1 (by norm_num) (X 1 P), pow_seven_bits, hA'] at hF
    have h := fold_b_gen (W j (X 1 (X 1 P))) (W j (Y 1 (X 1 P))) (x 1 (X 1 P)) (7 ^ j) 7 2
      (s (X 1 (X 1 P))) (s (Y 1 (X 1 P))) hR (hq j hj _) (hq j hj _) (by rw [hF]; ring)
    rw [hdet j hj] at h
    rw [hW j hj 1 (by norm_num) (X 1 P)]
    linear_combination h
  · have hF := hq (2 * j + 1) (by omega) (Y 1 P)
    rw [hW j hj 1 (by norm_num) (Y 1 P), pow_seven_bits, hA] at hF
    have h := fold_b_gen (W j (X 1 (Y 1 P))) (W j (Y 1 (Y 1 P))) (x 1 (Y 1 P)) (7 ^ j) 7 12
      (s (X 1 (Y 1 P))) (s (Y 1 (Y 1 P))) hR (hq j hj _) (hq j hj _) (by rw [hF]; ring)
    rw [hdet j hj] at h
    rw [hW j hj 1 (by norm_num) (Y 1 P)]
    linear_combination h

/-- (the odd demand link) At a name `P` with `(s P, s (X 1 P), s (Y 1 P)) = (2, 2, 12)` of a
lettered binary carried system, the connector of the odd production is `x 1 P = 1`, and at every
level `j ≥ N₀`: `12 (s (Y 1 A) a (Y 1 A') - s (Y 1 A') a (Y 1 A)) = -5 s (Y 1 A') s (Y 1 A) 7 ^ j`,
where `A' = X 1 P`, `A = Y 1 P`. -/
theorem depth_two_odd_link {ι : Type*} (N₀ : ℕ) (s : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (P : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (hP : s P = 2) (hA' : s (X 1 P) = 2) (hA : s (Y 1 P) = 12) (j : ℕ) (hj : N₀ ≤ j) :
    x 1 P = 1 ∧
      12 * (s (Y 1 (Y 1 P)) * (W j (Y 1 (X 1 P))).a - s (Y 1 (X 1 P)) * (W j (Y 1 (Y 1 P))).a) =
        -5 * s (Y 1 (X 1 P)) * s (Y 1 (Y 1 P)) * 7 ^ j := by
  have hRpos : (0 : ℤ) < 7 ^ j := by positivity
  -- the connector: the q-law of `P` at `2 j + 1` with the end windows of `A'`, `A` at `j`
  have hx1 : x 1 P = 1 := by
    have hF := hq (2 * j + 1) (by omega) P
    rw [hW j hj 1 (by norm_num) P, pow_seven_bits, hP] at hF
    have kq := junctionMat_q (W j (X 1 P)) (W j (Y 1 P)) (x 1 P) (-1)
    have qA' := hq j hj (X 1 P)
    have qA := hq j hj (Y 1 P)
    rw [hA'] at qA'
    rw [hA] at qA
    rw [hF, qA', qA] at kq
    have wA' := hends j hj (X 1 P)
    have wA := hends j hj (Y 1 P)
    rw [qA'] at wA'
    rw [qA] at wA
    have key : 7 ^ j * (14 * 7 ^ j - 24 * (x 1 P * 7 ^ j) - 12 * (W j (X 1 P)).b +
        2 * (W j (Y 1 P)).b) = 0 := by
      linear_combination kq
    have lin : 14 * 7 ^ j - 24 * (x 1 P * 7 ^ j) - 12 * (W j (X 1 P)).b +
        2 * (W j (Y 1 P)).b = 0 := (mul_eq_zero.1 key).resolve_left hRpos.ne'
    have hx0 := hx 1 P
    by_contra hne
    have h2R : 2 * 7 ^ j ≤ x 1 P * 7 ^ j :=
      mul_le_mul_of_nonneg_right (by omega) hRpos.le
    linarith [wA'.1, wA.2]
  refine ⟨hx1, ?_⟩
  have hL := hlink j hj _ _ _ _ (hprod 1 (by norm_num) 1 (by norm_num) P)
  rw [hP, hA', hA, hx1] at hL
  have h2 : 2 * (12 * (s (Y 1 (Y 1 P)) * (W j (Y 1 (X 1 P))).a -
      s (Y 1 (X 1 P)) * (W j (Y 1 (Y 1 P))).a)) =
      2 * (-5 * s (Y 1 (X 1 P)) * s (Y 1 (Y 1 P)) * 7 ^ j) := by
    linear_combination hL
  exact mul_left_cancel₀ (by norm_num) h2

end ZarembaSeven
