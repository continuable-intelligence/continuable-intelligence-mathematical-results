import ZarembaSeven.OddSideDefect

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The odd package of the gap row at two levels.

The gap row `odd_row_side_gap_two` has the cofactors `(s U; s P, s Q; s A', s A, s B', s B) =
(1; 2, 3; 2, 12, 1, 4)` with `P = X 1 U`, `Q = Y 1 U`, `A' = X 1 P`, `A = Y 1 P`, `B' = X 1 Q`,
`B = Y 1 Q`. Its odd package at a level `n` collects every law of a lettered binary carried
system that ties the words of these names at the levels `n`, `2 n + 1` (`P`, `Q`) and
`4 n + 3` (`U`): the cofactors of the halves, their determinants (signs fixed across levels),
the fold denominators of `P`, `Q` (connectors `1`, `5`) and of `U` (connector `x U`), the
demand link `(Y 1 P, Y 1 Q)` of `hprod` at `(β, γ) = (1, 1)` in the form of `hlink`, and the end
windows of all seven words. The end laws `fold_a_gen`, `fold_b_gen` and the residue identities of
the period law at these levels are consequences of the fold denominators.

* `EndWin`: the end window `q ≤ 6 b`, `7 b ≤ 6 q` of one word.
* `GapPackage`: the odd package at one level.
* `gap_package_two_levels` (construction by end residues refuted for the gap row): the package
  exists at the two consecutive levels `n = 1` and `n = 2` with one set of signs
  (`ε A' = ε B' = 1`, `ε A = ε B = -1`) and one connector `x U = 1`. So the residues of the
  ends modulo `4` and `9` at two levels of the same production do not exclude the gap row.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`); the two fixed
packages are checked by `norm_num` on their numerals. -/

/-- The end window of a word: `q ≤ 6 b` and `7 b ≤ 6 q`. -/
def EndWin (W : Mat) : Prop := W.q ≤ 6 * W.b ∧ 7 * W.b ≤ 6 * W.q

/-- The odd package of the gap row `(1; 2, 3; 2, 12, 1, 4)` at the level `n`: the halves `A'`,
`A` of `P` and `B'`, `B` of `Q` at the level `n`, the folds `P = F(A', 1, A)`,
`Q = F(B', 5, B)` at the level `2 n + 1` and `U = F(P, x U, Q)` at the level `4 n + 3`. -/
structure GapPackage (n : ℕ) (xU εA' εA εB' εB : ℤ) (A' A B' B : Mat) : Prop where
  /-- the cofactors `2, 12, 1, 4` of the halves at the level `n` -/
  q_halves : A'.q = 2 * 7 ^ n ∧ A.q = 12 * 7 ^ n ∧ B'.q = 7 ^ n ∧ B.q = 4 * 7 ^ n
  /-- the determinants of the halves -/
  dets : det A' = εA' ∧ det A = εA ∧ det B' = εB' ∧ det B = εB
  /-- the signs are `± 1` -/
  signs : (εA' = 1 ∨ εA' = -1) ∧ (εA = 1 ∨ εA = -1) ∧ (εB' = 1 ∨ εB' = -1) ∧ (εB = 1 ∨ εB = -1)
  /-- the cofactor `2` of `P` at the level `2 n + 1` -/
  q_P : (junctionMat A' 1 (-1) A).q = 2 * 7 ^ (2 * n + 1)
  /-- the cofactor `3` of `Q` at the level `2 n + 1` -/
  q_Q : (junctionMat B' 5 (-1) B).q = 3 * 7 ^ (2 * n + 1)
  /-- the cofactor `1` of `U` at the level `4 n + 3` -/
  q_U : (junctionMat (junctionMat A' 1 (-1) A) xU (-1) (junctionMat B' 5 (-1) B)).q =
    7 ^ (4 * n + 3)
  /-- the connector of `U` is a letter -/
  conn_U : 1 ≤ xU ∧ xU ≤ 5
  /-- the demand link `(Y 1 P, Y 1 Q)`: `m (s_B a_A - s_A a_B) = n s_A s_B 7 ^ n` with
  `m = s P s Q = 6` and `n = 7 s U - x U s P s Q = 7 - 6 x U` -/
  link : 6 * (4 * A.a - 12 * B.a) = (7 - 6 * xU) * 12 * 4 * 7 ^ n
  /-- the end windows of the four halves -/
  win_halves : EndWin A' ∧ EndWin A ∧ EndWin B' ∧ EndWin B
  /-- the end windows of `P`, `Q` and `U` -/
  win_folds : EndWin (junctionMat A' 1 (-1) A) ∧ EndWin (junctionMat B' 5 (-1) B) ∧
    EndWin (junctionMat (junctionMat A' 1 (-1) A) xU (-1) (junctionMat B' 5 (-1) B))

/-- (Construction by end residues refuted for the gap row) The odd package of the gap row exists at
the two consecutive levels `n = 1` and `n = 2` with the same signs and connectors. Fixed
certificate, checked by `norm_num`. -/
theorem gap_package_two_levels :
    GapPackage 1 1 1 (-1) 1 (-1) ⟨14, 3, 9, 2⟩ ⟨84, 53, 65, 41⟩ ⟨7, 3, 2, 1⟩ ⟨28, 5, 17, 3⟩ ∧
      GapPackage 2 1 1 (-1) 1 (-1) ⟨98, 23, 17, 4⟩ ⟨588, 383, 479, 312⟩ ⟨49, 30, 31, 19⟩
        ⟨196, 71, 127, 46⟩ := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    norm_num [junctionMat, junction, mul, tr, det, EndWin]

end ZarembaSeven
