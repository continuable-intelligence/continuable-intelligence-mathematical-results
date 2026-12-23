import ZarembaSeven.OddSideGapClass

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The even package of the gap row.

At a name `U` with `(s U, s P, s Q) = (1, 2, 3)` (`P = X 1 U`, `Q = Y 1 U`; this contains the gap
row `(1; 2, 3; 2, 12, 1, 4)` of `odd_row_side_gap_two`) the even productions of `P` and `Q` are
forced, and the forced data are realized at two consecutive levels.

* `even_gap_forced` (the law side): `s (X 0 P) = 1`, `s (Y 0 P) = 3`, `s (X 0 Q) = 1`,
  `s (Y 0 Q) = 2`, `x 0 P = 1`, `x 1 U = 1`, `ε (Y 0 P) = ε (Y 0 Q) = 1`, `ε (X 0 Q) = ε Q`,
  `ε (X 0 P) = ε P`. From the even row (`even_demand_at`, `row_square_law`), the even law
  `even_gap_law` at the divisor `2` of `s P`, the exact residue `period_residue_right` modulo `3`,
  the end windows, `λ` at `(1, 0)` and the determinants of the folds.
* `EvenPackage`: the even package at one level `n`: the halves `X 0 P`, `Y 0 P`, `X 0 Q`, `Y 0 Q` at
  the level `n`, the folds `P`, `Q` at the level `2 n`, `U` at the level `4 n + 1`, the demand link
  `(Y 0 P, Y 0 Q)` of `hprod` at `(β, γ) = (1, 0)` in the form of `hlink`, the end windows of all
  seven words.
* `even_package_two_levels` (obstruction, certificate): the package exists at `n = 1` and
  `n = 2` with `x 0 Q = 1` and the signs `ε (X 0 P) = ε (X 0 Q) = -1`, `ε (Y 0 P) = ε (Y 0 Q) = 1`,
  i.e. `ε P = ε Q = -1`, the signs of `gap_package_two_levels` (`ε A' ε A = ε B' ε B = -1`).
* `depth_one_package_two_levels`: the odd package of `gap_package_two_levels` and the even package
  together, at `n = 1` and `n = 2`.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). The case analysis of
`even_gap_forced` is by laws: the branch `3 ∣ s (Y 0 Q)` (closed by the parity law) and the sign
pairs `(ε (X 0 Q), ε Q)` (closed modulo `3`); the fixed packages are checked by `norm_num` on their
numerals. -/

/-- (EP, the law side) At a name `U` with `(s U, s (X 1 U), s (Y 1 U)) = (1, 2, 3)` of a lettered
binary carried system the even productions of `P = X 1 U` and `Q = Y 1 U` are forced:
cofactors `(s (X 0 P), s (Y 0 P), s (X 0 Q), s (Y 0 Q)) = (1, 3, 1, 2)`, connectors
`x 0 P = x 1 U = 1`, signs `ε (Y 0 P) = ε (Y 0 Q) = 1`, `ε (X 0 Q) = ε Q`, `ε (X 0 P) = ε P`. -/
theorem even_gap_forced {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (U : ι)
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
    (hU : s U = 1) (hP : s (X 1 U) = 2) (hQ : s (Y 1 U) = 3) :
    s (X 0 (X 1 U)) = 1 ∧ s (Y 0 (X 1 U)) = 3 ∧ s (X 0 (Y 1 U)) = 1 ∧ s (Y 0 (Y 1 U)) = 2 ∧
      x 0 (X 1 U) = 1 ∧ x 1 U = 1 ∧ ε (Y 0 (X 1 U)) = 1 ∧ ε (Y 0 (Y 1 U)) = 1 ∧
      ε (X 0 (Y 1 U)) = ε (Y 1 U) ∧ ε (X 0 (X 1 U)) = ε (X 1 U) := by
  have hUc : IsCoprime (s (X 1 U) * s (Y 1 U)) (s U) := by rw [hU]; exact isCoprime_one_right
  have hPQ : IsCoprime (s (X 1 U)) (s (Y 1 U)) := by
    rw [hP, hQ]; exact ⟨-1, 1, by norm_num⟩
  have hrow := even_demand_at N₀ s ε x X Y Λ W U hW hq hdet hs hε h7 hx hends hlam hprod hlink hUc
  have hpar := (even_gap_law N₀ s ε x X Y W hW hq hdet hε h7 U hUc hPQ).1 2 (by rw [hP])
  have hres := period_residue_right N₀ s ε x X Y W hW hq hdet U 1 0 (by norm_num) (by norm_num)
    N₀ le_rfl
  have hlm := hlam 1 (by norm_num) 0 (by norm_num) U
  set P := X 1 U with hPdef
  set Q := Y 1 U with hQdef
  rw [hP, hQ] at hrow
  rw [hQ, hU, hP] at hres
  rw [hP, hQ] at hlm
  obtain ⟨k', t', -, -, -, h1, h2, hk1, hk3⟩ := row_square_law hrow
  obtain ⟨⟨-, -, -, hp0, hl0, hq0, hm0⟩, -, hden, -, -, hlo, hro, -, -, -, hg⟩ := hrow
  -- the branch `3 ∣ s (Y 0 Q)` is excluded by the parity law
  have hm3 : ¬ (3 : ℤ) ∣ s (Y 0 Q) := by
    intro hm
    have h3q : (3 : ℤ) ∣ s (X 0 Q) := by
      have hd : (3 : ℤ) ∣ ε Q * 2 * s (X 0 Q) :=
        (dvd_sub_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm _) _)).1 hres
      have hc : IsCoprime (3 : ℤ) (ε Q * 2) :=
        (isCoprime_sign 3 _ (hε Q)).mul_right ⟨1, -1, by norm_num⟩
      exact hc.dvd_of_dvd_mul_left hd
    obtain ⟨a, ha⟩ := h3q
    obtain ⟨b, hb⟩ := hm
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have hab : a * b ≤ 1 := by rw [ha, hb] at hro; nlinarith
    have ha' : a = 1 := by nlinarith
    have hb' : b = 1 := by nlinarith
    rw [ha, ha'] at h1
    rw [hb, hb'] at h2
    have hp2 : 2 ∣ s (X 0 P) := by omega
    have := hpar.1 hp2
    omega
  have h3l : (3 : ℤ) ∣ s (Y 0 P) := by
    have h6 : (3 : ℤ) ∣ s (Y 0 P) * s (Y 0 Q) := dvd_trans ⟨2, by norm_num⟩ hden
    rcases Int.prime_three.dvd_or_dvd h6 with h | h
    · exact h
    · exact absurd h hm3
  obtain ⟨c, hc⟩ := h3l
  have hc0 : 1 ≤ c := by omega
  have hX : 13 * (3 * (s (X 0 P) * c)) ≤ 84 := by rw [hc] at hlo; linarith
  have hX2 : s (X 0 P) * c ≤ 2 := by
    have h := hX
    generalize s (X 0 P) * c = Z at h ⊢
    omega
  have hpc : s (X 0 P) + c ≤ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.2 (show (1 : ℤ) ≤ s (X 0 P) by omega)) (sub_nonneg.2 hc0)]
  have hpar' : 2 ∣ s (X 0 P) ↔ 2 ∣ 3 * c := by rw [← hc]; exact hpar
  have hp1 : s (X 0 P) = 1 := by omega
  have hc1 : c = 1 := by omega
  rw [hc, hc1] at h1
  rw [hp1] at h2
  have hq3 : s (X 0 Q) ∣ 3 := (hg (s (X 0 Q))).2.2 dvd_rfl ⟨2, by linarith⟩
  have hq1 : s (X 0 Q) = 1 := by
    have hle := Int.le_of_dvd (by norm_num) hq3
    have hm2' : s (Y 0 Q) = 2 * s (X 0 Q) := by linarith
    have hn3 : ¬ (3 : ℤ) ∣ s (X 0 Q) := fun h => hm3 (by rw [hm2']; exact dvd_mul_of_dvd_right h 2)
    rcases (show s (X 0 Q) = 1 ∨ s (X 0 Q) = 2 by omega) with h | h
    · exact h
    · rw [h] at hq3; norm_num at hq3
  have hm2 : s (Y 0 Q) = 2 := by rw [hq1] at h1; linarith
  -- the connector of `P` at the even level
  have hR : (0 : ℤ) < 7 ^ N₀ := by positivity
  have hFP := hq (2 * N₀ + 0) (by omega) P
  rw [hW N₀ le_rfl 0 (by norm_num) P, pow_seven_bits, pow_zero, hP] at hFP
  have kP := junctionMat_q (W N₀ (X 0 P)) (W N₀ (Y 0 P)) (x 0 P) (-1)
  have qXP := hq N₀ le_rfl (X 0 P)
  have qYP := hq N₀ le_rfl (Y 0 P)
  rw [hp1] at qXP
  rw [hc, hc1] at qYP
  rw [hFP, qXP, qYP] at kP
  have wXP := hends N₀ le_rfl (X 0 P)
  have wYP := hends N₀ le_rfl (Y 0 P)
  rw [qXP] at wXP
  rw [qYP] at wYP
  have hxP0 := hx 0 P
  have hxP : x 0 P = 1 := by
    by_contra hne
    have h2R : 2 * 7 ^ N₀ ≤ x 0 P * 7 ^ N₀ := mul_le_mul_of_nonneg_right (by omega) hR.le
    nlinarith
  -- the connector of `U` at the level `4 N₀ + 1`
  have hR' : (0 : ℤ) < 7 ^ (2 * N₀ + 0) := by positivity
  have hFU := hq (2 * (2 * N₀ + 0) + 1) (by omega) U
  rw [hW (2 * N₀ + 0) (by omega) 1 (by norm_num) U, pow_seven_bits, pow_one, hU] at hFU
  have kU := junctionMat_q (W (2 * N₀ + 0) P) (W (2 * N₀ + 0) Q) (x 1 U) (-1)
  have qP' := hq (2 * N₀ + 0) (by omega) P
  have qQ' := hq (2 * N₀ + 0) (by omega) Q
  rw [hP] at qP'
  rw [hQ] at qQ'
  rw [hFU, qP', qQ'] at kU
  have wP := hends (2 * N₀ + 0) (by omega) P
  have wQ := hends (2 * N₀ + 0) (by omega) Q
  rw [qP'] at wP
  rw [qQ'] at wQ
  have hxU0 := hx 1 U
  have hxU : x 1 U = 1 := by
    by_contra hne
    have h2R : 2 * 7 ^ (2 * N₀ + 0) ≤ x 1 U * 7 ^ (2 * N₀ + 0) :=
      mul_le_mul_of_nonneg_right (by omega) hR'.le
    nlinarith
  -- signs
  rw [hp1, hc, hc1, hq1, hm2] at hlm
  have hYY : ε (Y 0 P) = ε (Y 0 Q) := by linarith
  have hXQ : ε (X 0 Q) = ε Q := by
    rw [hm2, hq1] at hres
    obtain ⟨k, hk⟩ := pow_seven_mod_six (2 * N₀ + 0)
    rw [hk] at hres
    obtain ⟨d, hd⟩ := hres
    rcases hε (X 0 Q) with e1 | e1 <;> rcases hε Q with e2 | e2 <;> rw [e1, e2] at hd ⊢ <;> omega
  have dQ := hdet (2 * N₀ + 0) (by omega) Q
  rw [hW N₀ le_rfl 0 (by norm_num) Q, det_junctionMat, hdet N₀ le_rfl, hdet N₀ le_rfl, hXQ] at dQ
  have hYQ : ε (Y 0 Q) = 1 := by
    rcases hε Q with e | e <;> rw [e] at dQ <;> linarith
  have dP := hdet (2 * N₀ + 0) (by omega) P
  rw [hW N₀ le_rfl 0 (by norm_num) P, det_junctionMat, hdet N₀ le_rfl, hdet N₀ le_rfl, hYY,
    hYQ, mul_one] at dP
  exact ⟨hp1, by rw [hc, hc1, mul_one], hq1, hm2, hxP, hxU, by rw [hYY, hYQ], hYQ, hXQ, dP⟩

/-- The even package of the gap row at the level `n`: the halves `XP = X 0 P`, `YP = Y 0 P`,
`XQ = X 0 Q`, `YQ = Y 0 Q` at the level `n` with the forced cofactors `1, 3, 1, 2`, the folds
`P = F(XP, 1, YP)`, `Q = F(XQ, x Q, YQ)` at the level `2 n` and `U = F(P, 1, Q)` at the level
`4 n + 1`. -/
structure EvenPackage (n : ℕ) (xQ εXP εYP εXQ εYQ : ℤ) (XP YP XQ YQ : Mat) : Prop where
  /-- the cofactors `1, 3, 1, 2` of the halves at the level `n` -/
  q_halves : XP.q = 7 ^ n ∧ YP.q = 3 * 7 ^ n ∧ XQ.q = 7 ^ n ∧ YQ.q = 2 * 7 ^ n
  /-- the determinants of the halves -/
  dets : det XP = εXP ∧ det YP = εYP ∧ det XQ = εXQ ∧ det YQ = εYQ
  /-- the signs are `± 1` -/
  signs : (εXP = 1 ∨ εXP = -1) ∧ (εYP = 1 ∨ εYP = -1) ∧ (εXQ = 1 ∨ εXQ = -1) ∧
    (εYQ = 1 ∨ εYQ = -1)
  /-- the cofactor `2` of `P` at the level `2 n` (connector `1`) -/
  q_P : (junctionMat XP 1 (-1) YP).q = 2 * 7 ^ (2 * n)
  /-- the cofactor `3` of `Q` at the level `2 n` -/
  q_Q : (junctionMat XQ xQ (-1) YQ).q = 3 * 7 ^ (2 * n)
  /-- the cofactor `1` of `U` at the level `4 n + 1` (connector `1`) -/
  q_U : (junctionMat (junctionMat XP 1 (-1) YP) 1 (-1) (junctionMat XQ xQ (-1) YQ)).q =
    7 ^ (4 * n + 1)
  /-- the connector of `Q` is a letter -/
  conn_Q : 1 ≤ xQ ∧ xQ ≤ 5
  /-- the demand link `(Y 0 P, Y 0 Q)`: `m (s_B a_A - s_A a_B) = n s_A s_B 7 ^ n` with
  `m = s P s Q = 6` and `n = 7 s U - x U s P s Q = 1` -/
  link : 6 * (2 * YP.a - 3 * YQ.a) = 1 * 3 * 2 * 7 ^ n
  /-- the end windows of the four halves -/
  win_halves : EndWin XP ∧ EndWin YP ∧ EndWin XQ ∧ EndWin YQ
  /-- the end windows of `P`, `Q` and `U` -/
  win_folds : EndWin (junctionMat XP 1 (-1) YP) ∧ EndWin (junctionMat XQ xQ (-1) YQ) ∧
    EndWin (junctionMat (junctionMat XP 1 (-1) YP) 1 (-1) (junctionMat XQ xQ (-1) YQ))

/-- (Obstruction, certificate) The even package of the gap row exists at the two
consecutive levels `n = 1` and `n = 2` with the connector `x 0 Q = 1` and the signs
`(ε (X 0 P), ε (Y 0 P), ε (X 0 Q), ε (Y 0 Q)) = (-1, 1, -1, 1)`. Fixed certificate, checked by
`norm_num`. -/
theorem even_package_two_levels :
    EvenPackage 1 1 (-1) 1 (-1) 1 ⟨7, 3, 5, 2⟩ ⟨21, 16, 17, 13⟩ ⟨7, 5, 3, 2⟩ ⟨14, 3, 9, 2⟩ ∧
      EvenPackage 2 1 (-1) 1 (-1) 1 ⟨49, 16, 46, 15⟩ ⟨147, 97, 50, 33⟩ ⟨49, 36, 15, 11⟩
        ⟨98, 23, 17, 4⟩ := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    norm_num [junctionMat, junction, mul, tr, det, EndWin]

/-- (Depth one, both packages) The odd package of `gap_package_two_levels` and the even package of
`even_package_two_levels` hold together at `n = 1` and `n = 2`, with
`ε P = ε A' ε A = ε (X 0 P) ε (Y 0 P)` and `ε Q = ε B' ε B = ε (X 0 Q) ε (Y 0 Q)` equal to `-1` in
both. So every law of the depth-one package of the gap row (odd and even productions of `P`, `Q`,
both demand links, all windows) is met at two consecutive levels. -/
theorem depth_one_package_two_levels :
    (GapPackage 1 1 1 (-1) 1 (-1) ⟨14, 3, 9, 2⟩ ⟨84, 53, 65, 41⟩ ⟨7, 3, 2, 1⟩ ⟨28, 5, 17, 3⟩ ∧
      EvenPackage 1 1 (-1) 1 (-1) 1 ⟨7, 3, 5, 2⟩ ⟨21, 16, 17, 13⟩ ⟨7, 5, 3, 2⟩ ⟨14, 3, 9, 2⟩) ∧
    (GapPackage 2 1 1 (-1) 1 (-1) ⟨98, 23, 17, 4⟩ ⟨588, 383, 479, 312⟩ ⟨49, 30, 31, 19⟩
        ⟨196, 71, 127, 46⟩ ∧
      EvenPackage 2 1 (-1) 1 (-1) 1 ⟨49, 16, 46, 15⟩ ⟨147, 97, 50, 33⟩ ⟨49, 36, 15, 11⟩
        ⟨98, 23, 17, 4⟩) ∧
    ((1 : ℤ) * (-1) = (-1) * 1 ∧ (1 : ℤ) * (-1) = (-1) * 1) :=
  ⟨⟨gap_package_two_levels.1, even_package_two_levels.1⟩,
    ⟨gap_package_two_levels.2, even_package_two_levels.2⟩, by norm_num, by norm_num⟩

end ZarembaSeven
