import ZarembaSeven.OddSideGapPackage

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The forced data of the gap row.

* `pow_seven_mod_six`: `7 ^ n = 6 k + 1`.
* `gap_row_forced`: at the gap row `(s U; s P, s Q; s A', s A, s B', s B) = (1; 2, 3; 2, 12, 1, 4)`
  of a lettered binary carried system, `x 1 P = 1`, `x 1 Q = 5`, `ε A = -1`, `ε B = -1`. These are
  exactly the connectors and signs of the two packages of `gap_package_two_levels`: the end
  residues modulo `4` and `3` force them and admit the gap row at every level parity.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- `7 ^ n` is `1` modulo `6`. -/
theorem pow_seven_mod_six (n : ℕ) : ∃ k : ℤ, (7 : ℤ) ^ n = 6 * k + 1 := by
  obtain ⟨k, hk⟩ : (6 : ℤ) ∣ 7 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (7 : ℤ) 1 n
  exact ⟨k, by linear_combination hk⟩

/-- (the law side) At the gap row `(s U; s P, s Q; s A', s A, s B', s B) =
(1; 2, 3; 2, 12, 1, 4)` of a lettered binary carried system the connectors and the signs are
forced: `x 1 P = 1`, `x 1 Q = 5` (end windows), `ε A = -1` (end law of `P` and the demand link,
modulo `3`) and `ε B = -1` (end law of `Q`, determinant of `A` and the demand link, modulo `4`;
the level enters through `7 ^ n` modulo `4` and cancels). -/
theorem gap_row_forced {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U) (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (U : ι) (hU : s U = 1) (hP : s (X 1 U) = 2) (hQ : s (Y 1 U) = 3)
    (hA' : s (X 1 (X 1 U)) = 2) (hA : s (Y 1 (X 1 U)) = 12) (hB' : s (X 1 (Y 1 U)) = 1)
    (hB : s (Y 1 (Y 1 U)) = 4) :
    x 1 (X 1 U) = 1 ∧ x 1 (Y 1 U) = 5 ∧ ε (Y 1 (X 1 U)) = -1 ∧ ε (Y 1 (Y 1 U)) = -1 := by
  set P := X 1 U with hPdef
  set Q := Y 1 U with hQdef
  have hR : (0 : ℤ) < 7 ^ N₀ := by positivity
  have qA' := hq N₀ le_rfl (X 1 P)
  have qA := hq N₀ le_rfl (Y 1 P)
  have qB' := hq N₀ le_rfl (X 1 Q)
  have qB := hq N₀ le_rfl (Y 1 Q)
  rw [hA'] at qA'
  rw [hA] at qA
  rw [hB'] at qB'
  rw [hB] at qB
  have hFP := hq (2 * N₀ + 1) (by omega) P
  rw [hW N₀ le_rfl 1 (by norm_num) P, pow_seven_bits, pow_one, hP] at hFP
  have hFQ := hq (2 * N₀ + 1) (by omega) Q
  rw [hW N₀ le_rfl 1 (by norm_num) Q, pow_seven_bits, pow_one, hQ] at hFQ
  have endP := fold_b_gen _ _ (x 1 P) (7 ^ N₀) 7 2 2 12 hR.ne' qA' qA hFP
  have endQ := fold_b_gen _ _ (x 1 Q) (7 ^ N₀) 7 3 1 4 hR.ne' qB' qB hFQ
  have kP := junctionMat_q (W N₀ (X 1 P)) (W N₀ (Y 1 P)) (x 1 P) (-1)
  have kQ := junctionMat_q (W N₀ (X 1 Q)) (W N₀ (Y 1 Q)) (x 1 Q) (-1)
  rw [hFP, qA', qA] at kP
  rw [hFQ, qB', qB] at kQ
  have wA' := hends N₀ le_rfl (X 1 P)
  have wA := hends N₀ le_rfl (Y 1 P)
  have wB' := hends N₀ le_rfl (X 1 Q)
  have wB := hends N₀ le_rfl (Y 1 Q)
  rw [qA'] at wA'
  rw [qA] at wA
  rw [qB'] at wB'
  rw [qB] at wB
  have dA := hdet N₀ le_rfl (Y 1 P)
  have dA' := hdet N₀ le_rfl (X 1 P)
  rw [det, qA] at dA
  rw [det, qA'] at dA'
  have hl := hlink N₀ le_rfl _ _ _ _ (hprod 1 (by norm_num) 1 (by norm_num) U)
  rw [← hPdef, ← hQdef, hU, hP, hQ, hA, hB] at hl
  rw [hdet N₀ le_rfl] at endP endQ
  have x1 := hx 1 P
  have x2 := hx 1 Q
  have xU := hx 1 U
  obtain ⟨k, hk⟩ := pow_seven_mod_six N₀
  generalize (junctionMat (W N₀ (X 1 P)) (x 1 P) (-1) (W N₀ (Y 1 P))).b = FbP at *
  generalize (junctionMat (W N₀ (X 1 Q)) (x 1 Q) (-1) (W N₀ (Y 1 Q))).b = FbQ at *
  generalize (7 : ℤ) ^ N₀ = R at *
  generalize x 1 P = xP at *
  generalize x 1 Q = xQ at *
  generalize x 1 U = xu at *
  generalize (W N₀ (Y 1 P)).a = aA at *
  generalize (W N₀ (Y 1 P)).b = bA at *
  generalize (W N₀ (Y 1 P)).s = sA at *
  generalize (W N₀ (X 1 P)).a = aA' at *
  generalize (W N₀ (X 1 P)).b = bA' at *
  generalize (W N₀ (X 1 P)).s = sA' at *
  generalize (W N₀ (Y 1 Q)).a = aB at *
  generalize (W N₀ (Y 1 Q)).b = bB at *
  generalize (W N₀ (X 1 Q)).b = bB' at *
  have hbA : bA = 12 * xP * R + 6 * bA' - 7 * R := by
    have h0 : 2 * R * (bA - (12 * xP * R + 6 * bA' - 7 * R)) = 0 := by linear_combination kP
    rcases mul_eq_zero.1 h0 with h | h
    · omega
    · linear_combination h
  have hbB : bB = 4 * xQ * R + 4 * bB' - 21 * R := by
    have h0 : R * (bB - (4 * xQ * R + 4 * bB' - 21 * R)) = 0 := by linear_combination kQ
    rcases mul_eq_zero.1 h0 with h | h
    · omega
    · linear_combination h
  have hxP : xP = 1 := by
    by_contra hne
    have h2 : 2 * R ≤ xP * R := mul_le_mul_of_nonneg_right (by omega) hR.le
    nlinarith
  have hxQ : xQ = 5 := by
    by_contra hne
    have h4 : xQ * R ≤ 4 * R := mul_le_mul_of_nonneg_right (by omega) hR.le
    nlinarith
  have hεA : ε (Y 1 P) = -1 := by
    rcases hε (Y 1 P) with h | h
    · exfalso
      rw [h] at endP
      have e : 72 * (2 * FbP - 7 * R * aB + 28 * xu * R ^ 2 - 392 * k * (3 * k + 1)) = 2328 := by
        linear_combination 12 * endP + 7 * R * hl + 2352 * (R + 6 * k + 1) * hk
      omega
    · exact h
  refine ⟨hxP, hxQ, hεA, ?_⟩
  rcases hε (Y 1 Q) with h | h
  · exfalso
    rw [h] at endQ
    rw [hεA] at dA
    obtain ⟨d, hd⟩ : Odd bA' := by
      have ho : Odd (aA' * bA') := by
        rcases hε (X 1 P) with h' | h' <;> rw [h'] at dA'
        · exact ⟨R * sA' - 1, by linear_combination -dA'⟩
        · exact ⟨R * sA', by linear_combination -dA'⟩
      exact (Int.odd_mul.mp ho).2
    have haA : aA = 3 * aB + 2 * (7 - 6 * xu) * R := by linarith
    subst haA hbA hd hk hxP
    ring_nf at dA endQ
    omega
  · exact h

end ZarembaSeven
