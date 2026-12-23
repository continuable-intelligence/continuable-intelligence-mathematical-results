import ZarembaSeven.OddSideThreeAdicSystem

set_option autoImplicit false

namespace ZarembaSeven

/-! Obstruction of the depth-one system with the three-adic law of numerators.

* `threeAdicNum_gap_P`, `threeAdicNum_gap_Q`: the numerator data of the fixed tuple at `P` and `Q`.
* `dsThree_gap_three`: the tuple of `depthOne_gap_three` (class `C_C` at `r = 3`,
  `(a, b, c) = (1, 1, 1)`) with the numerators `(5, 4, 2, 4)` at the level `7` solves `DSThree`.
* `not_dsThreeFree`: `¬ DSThreeFree`. The approach "`SideK` through the arithmetic system
  `DSThree` alone" is refuted in the kernel; `SideK` itself is not refuted (`DSThree` is a necessary system of
  a side name, not a realization of one). `ThreeAdicNum` keeps only the residue modulo `3` of
  the convolution identity `fold_prime_adic_identity`; the fixed numerators are a certificate for
  `DSThree` as defined, not numerators of a fold.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`; one fixed instance,
`norm_num` on numerals, not evidence about any family). -/

/-- The three-adic data at `P` of the fixed tuple: cofactors `(p, f₁, L₁) = (3, 3, 3)`, numerators
`(5, 4)` at the level `7`. -/
theorem threeAdicNum_gap_P : ThreeAdicNum 3 3 3 5 4 (7 ^ 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun e u w hu hw => ?_⟩
  rcases e with _ | e
  · have hu1 : u = 1 := by norm_num at hu; omega
    have hw1 : w = 1 := by norm_num at hw; omega
    subst hu1 hw1
    exact ⟨1, by norm_num, by norm_num⟩
  · exfalso
    have h9 : (9 : ℤ) ∣ 3 := ⟨3 ^ e * u, by linear_combination hu⟩
    norm_num at h9

/-- The three-adic data at `Q`: cofactors `(q, f₂, L₂) = (1, 1, 3)`, numerators `(2, 4)` at the
level `7`; the law is vacuous since `3 ∤ 1`. -/
theorem threeAdicNum_gap_Q : ThreeAdicNum 1 1 3 2 4 (7 ^ 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun e u w hu _ => ?_⟩
  exfalso
  have h3 : (3 : ℤ) ∣ 1 := ⟨3 ^ e * u, by linear_combination hu⟩
  norm_num at h3

/-- (Obstruction of `DSThree`) The tuple of `depthOne_gap_three` (class `C_C` at
`r = 3`) with the numerators `(b_A', b_A, b_B', b_B) = (5, 4, 2, 4)` at the level `7` solves
`DSThree`. -/
theorem dsThree_gap_three : DSThree 3 1 3 3 1 3 1 1 3 3 1 3 1 1 3 3 3 3 :=
  ⟨depthOne_gap_three, 1, 5, 4, 2, 4, threeAdicNum_gap_P, threeAdicNum_gap_Q⟩

/-- `DSThreeFree` fails: the three-adic law of numerators at depth two does not exclude the gap. -/
theorem not_dsThreeFree : ¬ DSThreeFree := fun h =>
  (h 3 1 3 3 1 3 1 1 3 3 1 3 1 1 3 3 3 3 dsThree_gap_three 3 (Or.inr rfl)).1
    ⟨by norm_num, by norm_num⟩

end ZarembaSeven
