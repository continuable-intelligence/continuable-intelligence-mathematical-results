import ZarembaSeven.ConnectorOneLift
import ZarembaSeven.ConnectorOneMerge

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The merged letter of the connector one in the rows with `s_D = 1`.

In the row `(4, 3, 4, 1, 3, 5)` of `connector_one_unit_lift_rows` the windows place the reversed
value of `B` in `(2/3, 3/4)` and the reversed value of `A` in `(1/4, 1/3)`: `B` ends with
`[2, 1]` and `A` with `3`, so the fold `A [[1, -1], [1, 0]] Bᵀ` is the matrix of
`α ++ [6] ++ γ.reverse` (`junction_one_merge`) and of no word with letters from one to five
(`connector_one_row_four_not_letters`). A translate pair of folds whose pure member is a word
with letters from one to five therefore lies in the rows `(3, 2, 5)` and `(5, 2, 3)`, both with
`s = 2`. There `b_B` is odd (`mat_b_odd_of_q_even`), so the residue of `b_D` modulo four
decides the row, the sign `ε` is fixed by `7 ^ a < 2 a_D` (`pair_sign_iff`), and the window of
`C` gives `8 · 7 ^ a ≤ 15 b_D` or `2 · 7 ^ a ≤ 5 b_D` (`connector_one_unit_lift_letters`; at
the level `18`, `b_D ≡ 1` or `b_D ≡ 0 (mod 4)`, `connector_one_unit_lift_letters_thirty_seven`).

Decide sites: none. -/

/-- A word whose denominator is even has an odd upper right entry. -/
theorem mat_b_odd_of_q_even (w : List ℕ) (Q : ℤ) (hq : (mat w).q = 2 * Q) :
    Odd (mat w).b := by
  have hd := det_mat_unit w
  simp only [det] at hd
  rw [hq] at hd
  have hodd : Odd ((mat w).a * (mat w).b) := by
    rcases hd with h | h
    · exact ⟨Q * (mat w).s - 1, by linear_combination (-1 : ℤ) * h⟩
    · exact ⟨Q * (mat w).s, by linear_combination (-1 : ℤ) * h⟩
  exact (Int.odd_mul.mp hodd).2

/-- With `a_B = 2 a_D - ε Q`, `0 ≤ a_B ≤ 2 Q`, `Q` odd and `ε = ± 1`, the sign is `1` exactly
when `Q < 2 a_D`. -/
theorem pair_sign_iff (Q aB aD ε : ℤ) (hQ : Odd Q) (hε : ε = 1 ∨ ε = -1) (h0 : 0 ≤ aB)
    (h1 : aB ≤ 2 * Q) (hp : aB = 2 * aD - ε * Q) : ε = 1 ↔ Q < 2 * aD := by
  obtain ⟨m, rfl⟩ := hQ
  rcases hε with rfl | rfl
  · constructor
    · intro _
      omega
    · intro _
      rfl
  · constructor
    · intro h
      omega
    · intro h
      omega

/-- In the row `(4, 3, 5)` the fold with the connector one of `A` and `B` is the matrix of no
word with letters from one to five: `B` ends with `[2, 1]`, `A` with `3`, and the merged
letter is `6`. -/
theorem connector_one_row_four_not_letters (Q bD : ℤ) (A B : List ℕ) (hA : Letters A)
    (hB : Letters B) (hqA : (mat A).q = 4 * Q) (hqB : (mat B).q = 3 * Q)
    (h1 : 3 * (mat A).b = 4 * (mat B).b - 5 * Q) (hj : 3 * (mat B).b - bD = 6 * Q)
    (hD0 : 0 < bD) (hD1 : 20 * bD ≤ 11 * Q) :
    ¬ ∃ p, Letters p ∧ mat p = junctionMat (mat A) 1 (-1) (mat B) := by
  rintro ⟨p, hp, hmp⟩
  have hA0 : A ≠ [] := by
    rintro rfl
    simp [mat] at hqA
    omega
  obtain ⟨α, k, rfl⟩ : ∃ α k, A = α ++ [k] :=
    ⟨A.dropLast, A.getLast hA0, (List.dropLast_append_getLast hA0).symm⟩
  have hα : Pos α := fun z hz => (hA z (List.mem_append_left _ hz)).1
  obtain ⟨qα1, bα0, bαq, -, -⟩ := pos_word_facts α hα
  have e1 : (mat (α ++ [k])).q = k * (mat α).q + (mat α).b := by simp [mat_snoc]
  have e2 : (mat (α ++ [k])).b = (mat α).q := by simp [mat_snoc]
  rw [e1] at hqA
  rw [e2] at h1
  have hB0 : B ≠ [] := by
    rintro rfl
    simp [mat] at hqB
    omega
  obtain ⟨β, j, rfl⟩ : ∃ β j, B = β ++ [j] :=
    ⟨B.dropLast, B.getLast hB0, (List.dropLast_append_getLast hB0).symm⟩
  have hβ : Pos β := fun z hz => (hB z (List.mem_append_left _ hz)).1
  have hj1 : 1 ≤ j := (hB j (by simp)).1
  obtain ⟨qβ1, bβ0, -, -, -⟩ := pos_word_facts β hβ
  have e3 : (mat (β ++ [j])).q = j * (mat β).q + (mat β).b := by simp [mat_snoc]
  have e4 : (mat (β ++ [j])).b = (mat β).q := by simp [mat_snoc]
  rw [e3] at hqB
  rw [e4] at hj h1
  have hj' : j = 1 := by
    by_contra hne
    have hj2 : (2 : ℤ) ≤ j := by
      have h2 : 2 ≤ j := Nat.lt_of_le_of_ne hj1 (Ne.symm hne)
      exact_mod_cast h2
    have a1 : 2 * (mat β).q ≤ (j : ℤ) * (mat β).q :=
      mul_le_mul_of_nonneg_right hj2 (by linarith [qβ1])
    linarith [qβ1, bβ0, a1, hqB, hj, hD0]
  subst hj'
  have hβ0 : β ≠ [] := by
    rintro rfl
    simp [mat] at hqB
    omega
  obtain ⟨γ, m, rfl⟩ : ∃ γ m, β = γ ++ [m] :=
    ⟨β.dropLast, β.getLast hβ0, (List.dropLast_append_getLast hβ0).symm⟩
  have hγ : Pos γ := fun z hz => hβ z (List.mem_append_left _ hz)
  have hm1 : 1 ≤ m := hβ m (by simp)
  obtain ⟨qγ1, bγ0, bγq, -, -⟩ := pos_word_facts γ hγ
  have e5 : (mat (γ ++ [m])).q = m * (mat γ).q + (mat γ).b := by simp [mat_snoc]
  have e6 : (mat (γ ++ [m])).b = (mat γ).q := by simp [mat_snoc]
  rw [Nat.cast_one, one_mul, e5, e6] at hqB
  rw [e5] at hj h1
  have hm2 : m = 2 := by
    by_contra hne
    rcases Nat.lt_or_ge m 2 with h | h
    · have hm : (m : ℤ) = 1 := by
        have h' : m = 1 := by omega
        exact_mod_cast h'
      have hmq : (m : ℤ) * (mat γ).q = (mat γ).q := by rw [hm, one_mul]
      linarith [hmq, hqB, hj, hD0, bγq]
    · have hm3 : (3 : ℤ) ≤ m := by
        have h' : 3 ≤ m := by omega
        exact_mod_cast h'
      have a2 : 3 * (mat γ).q ≤ (m : ℤ) * (mat γ).q :=
        mul_le_mul_of_nonneg_right hm3 (by linarith [qγ1])
      linarith [a2, hqB, hj, hD1, qγ1, bγ0]
  subst hm2
  have hk3 : k = 3 := by
    by_contra hne
    rcases Nat.lt_or_ge k 3 with h | h
    · have hk2 : (k : ℤ) ≤ 2 := by
        have h' : k ≤ 2 := by omega
        exact_mod_cast h'
      have a3 : (k : ℤ) * (mat α).q ≤ 2 * (mat α).q :=
        mul_le_mul_of_nonneg_right hk2 (by linarith [qα1])
      linarith [a3, hqA, h1, hj, hD0, hD1, bαq]
    · have hk4 : (4 : ℤ) ≤ k := by
        have h' : 4 ≤ k := by omega
        exact_mod_cast h'
      have a4 : 4 * (mat α).q ≤ (k : ℤ) * (mat α).q :=
        mul_le_mul_of_nonneg_right hk4 (by linarith [qα1])
      linarith [a4, hqA, h1, hj, hD0, bα0]
  subst hk3
  have hw : γ ++ [2] ++ [1] = γ ++ [2, 1] := by simp
  rw [hw, junction_one_merge] at hmp
  have hpos : Pos (α ++ [3 + 1 + 2] ++ γ.reverse) := by
    intro z hz
    simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hz
    rcases hz with (hz | hz) | hz
    · exact hα z hz
    · omega
    · exact hγ z hz
  have hpp : Pos p := fun z hz => (hp z hz).1
  have hpe := mat_injective_pos p _ hpp hpos hmp
  have hmem : 3 + 1 + 2 ∈ p := by
    rw [hpe]
    simp
  have hL := (hp _ hmem).2
  omega

/-- The rows of the lift whose pure member is a word with letters from one to five: in the rows
of `ConnectorOneRow` with `s_D = 1` only `(3, 2, 5)` and `(5, 2, 3)` remain, both with `s = 2`;
the residue of `b_D` modulo four decides the row, the sign is fixed by `7 ^ a < 2 a_D`, and the
window of `C` bounds `b_D` from below. -/
theorem connector_one_unit_lift_letters (a : ℕ) (ha : 4 ≤ a) {A B C D : List ℕ}
    (sA sB sC sD s y' : ℕ) (ε : ℤ) (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B)
    (hCl : oddOrb_shapedList C) (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ a) (hB : den B = sB * 7 ^ a) (hC : den C = sC * 7 ^ a)
    (hD : den D = sD * 7 ^ a) (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) 1 (-1) (mat B)).q = 7 ^ (2 * a + 1))
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ (2 * a + 1))
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) 1 (-1) (mat B)).b + ε * 7 ^ (2 * a + 1)) (hD1 : sD = 1)
    (hp : ∃ p, Letters p ∧ mat p = junctionMat (mat A) 1 (-1) (mat B)) :
    sC = sA ∧ sB = 2 ∧ s = 2 ∧ (mat B).a = 2 * (mat D).a - ε * 7 ^ a ∧
      det (mat B) = det (mat D) ∧ (ε = 1 ↔ 7 ^ a < 2 * (mat D).a) ∧
      ((sA = 3 ∧ y' = 5 ∧ 2 * (mat A).b = 3 * (mat B).b + 7 ^ a ∧
          (mat C).b = 3 * (mat D).b - 7 ^ a ∧ 2 * (mat B).b - (mat D).b = 7 ^ a ∧
          (4 : ℤ) ∣ (mat D).b + 7 ^ a - 2 ∧ 8 * 7 ^ a ≤ 15 * (mat D).b) ∨
        (sA = 5 ∧ y' = 3 ∧ 2 * (mat A).b = 5 * (mat B).b - 3 * 7 ^ a ∧
          (mat C).b = 5 * (mat D).b - 7 ^ a ∧ 2 * (mat B).b - (mat D).b = 2 * 7 ^ a ∧
          (4 : ℤ) ∣ (mat D).b ∧ 2 * 7 ^ a ≤ 5 * (mat D).b)) := by
  obtain ⟨hCA, hBs, hpair, hdet, hrows⟩ := connector_one_unit_lift_rows a ha sA sB sC sD s y' ε
    hAl hBl hCl hDl hA hB hC hD hy'1 hy'5 hs2 hs4 hε hP hR hT hD1
  have lA : Letters A := by
    obtain ⟨_, _, _, l⟩ := hAl
    exact l
  have lB : Letters B := by
    obtain ⟨_, _, _, l⟩ := hBl
    exact l
  have hqD : (mat D).q = 7 ^ a := by
    have h := mat_q_of_den hD
    rw [hD1] at h
    simpa using h
  have hqC : (mat C).q = (sA : ℤ) * 7 ^ a := by
    rw [mat_q_of_den hC, hCA]
  obtain ⟨wC1, wC2⟩ := shaped_reverse_window hCl
  obtain ⟨wD1, -⟩ := shaped_reverse_window hDl
  rw [hqC] at wC1 wC2
  rw [hqD] at wD1
  have hQ : (1 : ℤ) ≤ 7 ^ a := one_le_pow₀ (by norm_num)
  have hD0 : 0 < (mat D).b := by linarith [wD1, hQ]
  obtain ⟨-, -, -, haB0, haBq⟩ := pos_word_facts B (fun z hz => (lB z hz).1)
  have h7 : Odd ((7 : ℤ) ^ a) := Odd.pow (⟨3, by norm_num⟩ : Odd (7 : ℤ))
  rcases hrows with ⟨e1, e2, e3, hA1, hC1, hj⟩ | ⟨e1, e2, -, hA1, hC1, hj, -⟩ |
      ⟨e1, e2, e3, hA1, hC1, hj⟩
  · have hs : (s : ℤ) = 2 := by exact_mod_cast e2
    have hsA : (sA : ℤ) = 3 := by exact_mod_cast e1
    have hqB : (mat B).q = 2 * 7 ^ a := by
      have h := mat_q_of_den hB
      rw [hBs, e2] at h
      exact_mod_cast h
    rw [hs] at hpair
    rw [hsA] at wC1
    have hsign := pair_sign_iff (7 ^ a) (mat B).a (mat D).a ε h7 hε haB0
      (by rw [← hqB]; exact haBq) hpair
    obtain ⟨k, hk⟩ := mat_b_odd_of_q_even B (7 ^ a) hqB
    refine ⟨hCA, hBs.trans e2, e2, hpair, hdet, hsign, Or.inl ⟨e1, e3, hA1, hC1, hj, ?_, ?_⟩⟩
    · exact ⟨k, by linear_combination (-1 : ℤ) * hj + 2 * hk⟩
    · linarith [wC1, hC1]
  · exfalso
    have hsA : (sA : ℤ) = 4 := by exact_mod_cast e1
    have hqA' : (mat A).q = 4 * 7 ^ a := by
      have h := mat_q_of_den hA
      rw [e1] at h
      exact_mod_cast h
    have hqB' : (mat B).q = 3 * 7 ^ a := by
      have h := mat_q_of_den hB
      rw [hBs, e2] at h
      exact_mod_cast h
    rw [hsA] at wC2
    exact connector_one_row_four_not_letters (7 ^ a) (mat D).b A B lA lB hqA' hqB' hA1 hj
      hD0 (by linarith [wC2, hC1]) hp
  · have hs : (s : ℤ) = 2 := by exact_mod_cast e2
    have hsA : (sA : ℤ) = 5 := by exact_mod_cast e1
    have hqB : (mat B).q = 2 * 7 ^ a := by
      have h := mat_q_of_den hB
      rw [hBs, e2] at h
      exact_mod_cast h
    rw [hs] at hpair
    rw [hsA] at wC1
    have hsign := pair_sign_iff (7 ^ a) (mat B).a (mat D).a ε h7 hε haB0
      (by rw [← hqB]; exact haBq) hpair
    obtain ⟨k, hk⟩ := mat_b_odd_of_q_even B (7 ^ a) hqB
    obtain ⟨n, hn⟩ := h7
    refine ⟨hCA, hBs.trans e2, e2, hpair, hdet, hsign, Or.inr ⟨e1, e3, hA1, hC1, hj, ?_, ?_⟩⟩
    · exact ⟨k - n, by linear_combination (-1 : ℤ) * hj + 2 * hk - 2 * hn⟩
    · linarith [wC1, hC1]

/-- The rows of the lift at the level `18` whose pure member is a word with letters from one to
five: `s = 2`, the sign fixed by `7 ^ 18 < 2 a_D`, and `b_D ≡ 1 (mod 4)` in the row
`(3, 2, 5)`, `b_D ≡ 0 (mod 4)` in the row `(5, 2, 3)`. -/
theorem connector_one_unit_lift_letters_thirty_seven {A B C D : List ℕ} (sA sB sC sD s y' : ℕ)
    (ε : ℤ) (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B)
    (hCl : oddOrb_shapedList C) (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ 18) (hB : den B = sB * 7 ^ 18) (hC : den C = sC * 7 ^ 18)
    (hD : den D = sD * 7 ^ 18) (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) 1 (-1) (mat B)).q = 7 ^ 37)
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ 37)
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) 1 (-1) (mat B)).b + ε * 7 ^ 37) (hD1 : sD = 1)
    (hp : ∃ p, Letters p ∧ mat p = junctionMat (mat A) 1 (-1) (mat B)) :
    sC = sA ∧ sB = 2 ∧ s = 2 ∧ (mat B).a = 2 * (mat D).a - ε * 7 ^ 18 ∧
      det (mat B) = det (mat D) ∧ (ε = 1 ↔ 7 ^ 18 < 2 * (mat D).a) ∧
      ((sA = 3 ∧ y' = 5 ∧ 2 * (mat B).b - (mat D).b = 7 ^ 18 ∧ (mat D).b % 4 = 1 ∧
          8 * 7 ^ 18 ≤ 15 * (mat D).b) ∨
        (sA = 5 ∧ y' = 3 ∧ 2 * (mat B).b - (mat D).b = 2 * 7 ^ 18 ∧ (mat D).b % 4 = 0 ∧
          2 * 7 ^ 18 ≤ 5 * (mat D).b)) := by
  have e2 : 2 * 18 + 1 = 37 := by norm_num
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := connector_one_unit_lift_letters 18 (by norm_num) sA sB
    sC sD s y' ε hAl hBl hCl hDl hA hB hC hD hy'1 hy'5 hs2 hs4 hε (by rw [e2]; exact hP)
    (by rw [e2]; exact hR) (by rw [e2]; exact hT) hD1 hp
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  have hq : (7 : ℤ) ^ 18 = 1628413597910449 := by norm_num
  rcases h7 with ⟨r1, r2, -, -, r5, r6, r7⟩ | ⟨r1, r2, -, -, r5, r6, r7⟩
  · refine Or.inl ⟨r1, r2, r5, ?_, r7⟩
    rw [hq] at r6
    omega
  · refine Or.inr ⟨r1, r2, r5, ?_, r7⟩
    omega

end ZarembaSeven
