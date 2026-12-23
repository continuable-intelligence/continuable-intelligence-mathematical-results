import ZarembaSeven.OddSideDepthTwoOdd

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The ends of the depth-two package of the gap row.

* `depth_two_even_ends` (law, every level): at a name `P` with
  `(s P, s (X 1 P), s (Y 1 P)) = (2, 2, 12)` the upper right entries of the halves `A' = X 1 P`,
  `A = Y 1 P` at an even level `2 j` are fixed by the lower left entries of their right even
  halves at the level `j` (`R = 7 ^ j`): `3 b (A') = 2 R a (Y 0 A') - ε (Y 0 A')` and
  `b (A) = 3 R a (Y 0 A) - 2 ε (Y 0 A)`. So the end windows of `A'`, `A` at `2 j` are windows
  of `a (Y 0 A') / R` and `a (Y 0 A) / R`; with the demand link `4 a (Y 0 A') - 3 a (Y 0 A) = -5 R`
  and the determinants, every law of the package is a window condition on one residue
  `a (Y 0 A')` modulo `3 R` and its inverse.
* `EvenTwoLaws`: the four laws of the even half at a level `n`
  (cofactors `1, 3, 8, 4`, determinants `-1, -1, 1, -1`, the end windows of the four words, the
  folds `A' = F(H₁, 1, H₂)`, `A = F(H₃, 1, H₄)` with the cofactors `2`, `12` at the level `2 n`,
  and the demand link `4 a₂ - 3 a₄ = -5 · 7 ^ n`).
* `even_two_laws_level_two` (the construction as worded is refuted): the four laws hold at
  the level `n = 2` (`R = 49`), so no contradiction for all `n` follows from them, from
  `b (H₄) ≡ -R (mod 4)` (true here: `163 ≡ -49`), from the period residues at `A` (cofactor laws
  of the forced data) or from the odd half (laws of other words). The first failing law at this
  level is the end window of `A'` at the level `4` (`4802 > 6 · 327`), a window of
  `a (H₂) / R = 10 / 49`; the window of `A` holds.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`); the fixed matrices
are checked by `norm_num` on their numerals. -/

/-- (the ends at an even level) At a name `P` with `(s P, s (X 1 P), s (Y 1 P)) = (2, 2, 12)`
of a lettered binary carried system, at every level `j ≥ N₀` with `R = 7 ^ j`:
`3 b (A' (2 j)) = 2 R a (Y 0 A' (j)) - ε (Y 0 A')` and
`b (A (2 j)) = 3 R a (Y 0 A (j)) - 2 ε (Y 0 A)`, where `A' = X 1 P`, `A = Y 1 P`. -/
theorem depth_two_even_ends {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (P : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (hP : s P = 2) (hA' : s (X 1 P) = 2) (hA : s (Y 1 P) = 12) (j : ℕ) (hj : N₀ ≤ j) :
    3 * (W (2 * j) (X 1 P)).b = 2 * 7 ^ j * (W j (Y 0 (X 1 P))).a - ε (Y 0 (X 1 P)) ∧
      (W (2 * j) (Y 1 P)).b = 3 * 7 ^ j * (W j (Y 0 (Y 1 P))).a - 2 * ε (Y 0 (Y 1 P)) := by
  obtain ⟨he1, hl1, he2, hl2, hxA', hxA, -⟩ :=
    depth_two_even_forced N₀ s ε x X Y Λ W P hW hq hdet hs hε h7 hx hends hlam hprod hlink
      hP hA' hA
  have hR : (7 : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  have e0 : (7 : ℤ) ^ (2 * j) = 7 ^ j * 7 ^ j := by rw [two_mul, pow_add]
  constructor
  · have hF := hq (2 * j) (by omega) (X 1 P)
    have hW0 := hW j hj 0 (by norm_num) (X 1 P)
    simp only [Nat.add_zero] at hW0
    rw [hW0, hxA'] at hF ⊢
    have h := fold_b_gen (W j (X 0 (X 1 P))) (W j (Y 0 (X 1 P))) 1 (7 ^ j) 1 2 1 3 hR
      (by rw [hq j hj, he1]) (by rw [hq j hj, hl1])
      (by rw [hF, hA', e0]; ring)
    rw [hdet j hj] at h
    linear_combination h
  · have hF := hq (2 * j) (by omega) (Y 1 P)
    have hW0 := hW j hj 0 (by norm_num) (Y 1 P)
    simp only [Nat.add_zero] at hW0
    rw [hW0, hxA] at hF ⊢
    have h := fold_b_gen (W j (X 0 (Y 1 P))) (W j (Y 0 (Y 1 P))) 1 (7 ^ j) 1 12 8 4 hR
      (by rw [hq j hj, he2]) (by rw [hq j hj, hl2])
      (by rw [hF, hA, e0]; ring)
    rw [hdet j hj] at h
    have h4 : (4 : ℤ) * (junctionMat (W j (X 0 (Y 1 P))) 1 (-1) (W j (Y 0 (Y 1 P)))).b =
        4 * (3 * 7 ^ j * (W j (Y 0 (Y 1 P))).a - 2 * ε (Y 0 (Y 1 P))) := by
      linear_combination h
    exact mul_left_cancel₀ (by norm_num) h4

/-- The four laws of the even half at the level `n`: the words
`H₁ = X 0 A'`, `H₂ = Y 0 A'`, `H₃ = X 0 A`, `H₄ = Y 0 A` with cofactors `1, 3, 8, 4`, signs
`-1, -1, 1, -1` and end windows; the folds `A' = F(H₁, 1, H₂)`, `A = F(H₃, 1, H₄)` with the
cofactors `2`, `12` at the level `2 n`; and the demand link `4 a₂ - 3 a₄ = -5 · 7 ^ n`. -/
structure EvenTwoLaws (n : ℕ) (H₁ H₂ H₃ H₄ : Mat) : Prop where
  /-- the cofactors `1, 3, 8, 4` at the level `n` -/
  q_words : H₁.q = 7 ^ n ∧ H₂.q = 3 * 7 ^ n ∧ H₃.q = 8 * 7 ^ n ∧ H₄.q = 4 * 7 ^ n
  /-- the determinants -/
  dets : det H₁ = -1 ∧ det H₂ = -1 ∧ det H₃ = 1 ∧ det H₄ = -1
  /-- the end windows of the four words -/
  win_words : EndWin H₁ ∧ EndWin H₂ ∧ EndWin H₃ ∧ EndWin H₄
  /-- the cofactor `2` of `A'` at the level `2 n` -/
  q_A' : (junctionMat H₁ 1 (-1) H₂).q = 2 * 7 ^ (2 * n)
  /-- the cofactor `12` of `A` at the level `2 n` -/
  q_A : (junctionMat H₃ 1 (-1) H₄).q = 12 * 7 ^ (2 * n)
  /-- the demand link `(Y 0 A', Y 0 A)` of `hprod` at `P`, `(β, γ) = (1, 0)` -/
  link : 4 * H₂.a - 3 * H₄.a = -5 * 7 ^ n

/-- (The construction as worded is refuted; fixed certificate) The four laws of the even
half hold at the level `n = 2`, with `b (H₄) = 163 ≡ -49 (mod 4)`; the end window of
`A = F(H₃, 1, H₄)` at the level `4` holds and that of `A' = F(H₁, 1, H₂)` fails. Checked by
`norm_num`. -/
theorem even_two_laws_level_two :
    EvenTwoLaws 2 ⟨49, 18, 30, 11⟩ ⟨147, 103, 10, 7⟩ ⟨392, 81, 271, 56⟩ ⟨196, 163, 95, 79⟩ ∧
      (4 : ℤ) ∣ 163 + 49 ∧
      EndWin (junctionMat ⟨392, 81, 271, 56⟩ 1 (-1) ⟨196, 163, 95, 79⟩) ∧
      ¬ EndWin (junctionMat ⟨49, 18, 30, 11⟩ 1 (-1) ⟨147, 103, 10, 7⟩) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨53, by norm_num⟩, ?_, ?_⟩ <;>
    norm_num [junctionMat, junction, mul, tr, det, EndWin]

end ZarembaSeven
