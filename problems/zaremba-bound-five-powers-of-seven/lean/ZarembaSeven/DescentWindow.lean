import ZarembaSeven.ConvergentCut

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The letter window of a junction and the convergent descent of a translate pair whose upper
member is a square.

* `junction_letters_upper`: if `U [[x, e], [1, 0]] Vᵀ`, `x ≥ 1`, `e = ± 1`, of two words with
  letters from one to five and denominators at least two is the matrix of a word with letters from
  one to five, then `q_r < 7 q_U q_V`: the connector `x` (at `e = 1`) or `x - 1` (at
  `e = -1`, `x ≥ 2`) is a letter of that word (`junction_fold_snoc_succ`,
  `junction_fold_snoc_one`).
* `descent_window`: for such a pair at the level `2 c` whose upper member is the square of a word
  of `7 ^ c`, the descent condition `2 S |K| 7 ^ (2 a) < g ^ 2 7 ^ c` of `conv_cut` with
  `S = σ_u` or `S = s σ_v` forces `28 s ^ 2 < 98 g ^ 2 + g ^ 4`; at `g = 1` it never holds
  (`band_of_letters`, at the level `18` `band_of_letters_eighteen`, at `a = 4`
  `band_of_letters_four`).
* `left_descent_factor`, `right_descent_factor`: a convergent descent of such a pair needs a
  reduction factor `g ≥ 2`, and `s` shares a prime with the cofactor of its side; on the left
  `g ∣ s ^ 2` and the numerator is `det r (s ^ 2 a_U - κ q_U)`.

Decide sites: none. -/

/-- A fold with the connector `y + 1` and the last letter `m + 1` of the right word is the matrix
of `u ++ [y, 1, m] ++ reverse β`. -/
theorem junction_fold_snoc_succ (u β : List ℕ) (y m : ℕ) :
    junctionMat (mat u) ((y + 1 : ℕ) : ℤ) (-1) (mat (β ++ [m + 1])) =
      mat (u ++ [y, 1, m] ++ β.reverse) := by
  simp only [junctionMat, mat_append, mat_reverse]
  ext <;> simp only [mul, tr, mat, junction] <;> push_cast <;> ring

/-- A fold with the connector `y + 1` and the last letters `m, 1` of the right word is the matrix
of `u ++ [y, m + 1] ++ reverse γ`. -/
theorem junction_fold_snoc_one (u γ : List ℕ) (y m : ℕ) :
    junctionMat (mat u) ((y + 1 : ℕ) : ℤ) (-1) (mat (γ ++ [m, 1])) =
      mat (u ++ [y, m + 1] ++ γ.reverse) := by
  simp only [junctionMat, mat_append, mat_reverse]
  ext <;> simp only [mul, tr, mat, junction] <;> push_cast <;> ring

/-- The upper window of a junction of letter words whose matrix is a letter word:
`q_r < 7 q_U q_V` once both denominators are at least two. -/
theorem junction_letters_upper (u v r : List ℕ) (x e : ℤ) (hu : Letters u) (hv : Letters v)
    (hr : Letters r) (hqu : 2 ≤ (mat u).q) (hqv : 2 ≤ (mat v).q) (hx : 1 ≤ x)
    (he : e = 1 ∨ e = -1) (hmr : mat r = junctionMat (mat u) x e (mat v)) :
    (mat r).q < 7 * ((mat u).q * (mat v).q) := by
  have hup : Pos u := fun y hy => (hu y hy).1
  have hvp : Pos v := fun y hy => (hv y hy).1
  have hrp : Pos r := fun y hy => (hr y hy).1
  have hu0 : u ≠ [] := by
    rintro rfl
    simp [mat] at hqu
  have hv0 : v ≠ [] := by
    rintro rfl
    simp [mat] at hqv
  obtain ⟨qU1, -, -, -, -⟩ := pos_word_facts u hup
  obtain ⟨qV1, bV0, bVq, -, -⟩ := pos_word_facts v hvp
  have bUlt := mat_b_lt u hu0 hup hqu
  have hq : (mat r).q = x * ((mat u).q * (mat v).q) + (mat u).b * (mat v).q +
      e * ((mat u).q * (mat v).b) := by
    rw [hmr, junctionMat_q]
    ring
  have p1 : 0 < (mat u).q * (mat v).q := mul_pos (by linarith) (by linarith)
  have p2 : (mat u).b * (mat v).q < (mat u).q * (mat v).q :=
    mul_lt_mul_of_pos_right bUlt (by linarith)
  have p3 : 0 ≤ (mat u).q * (mat v).b := mul_nonneg (by linarith) bV0
  have p4 : (mat u).q * (mat v).b ≤ (mat u).q * (mat v).q :=
    mul_le_mul_of_nonneg_left bVq (by linarith)
  rcases he with rfl | rfl
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = (n : ℤ) :=
      ⟨x.toNat, (Int.toNat_of_nonneg (by linarith)).symm⟩
    have hm := hmr
    rw [← junctionMat_concat] at hm
    have hpos : Pos (u ++ [n] ++ v.reverse) := by
      intro z hz
      simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hz
      rcases hz with (hz | hz) | hz
      · exact hup z hz
      · rw [hz]
        exact_mod_cast hx
      · exact hvp z hz
    have hpe := mat_injective_pos r _ hrp hpos hm
    have hmem : n ∈ r := by
      rw [hpe]
      simp
    have h5 : (n : ℤ) ≤ 5 := by exact_mod_cast (hr n hmem).2
    have h5' : (n : ℤ) * ((mat u).q * (mat v).q) ≤ 5 * ((mat u).q * (mat v).q) :=
      mul_le_mul_of_nonneg_right h5 p1.le
    linarith
  · by_cases hx1 : x = 1
    · subst hx1
      linarith
    have hx6 : x ≤ 6 := by
      have hx0 : (0 : ℤ) ≤ x - 1 := by omega
      obtain ⟨y, hy⟩ : ∃ y : ℕ, x = ((y + 1 : ℕ) : ℤ) :=
        ⟨(x - 1).toNat, by push_cast [Int.toNat_of_nonneg hx0]; ring⟩
      have hy' : x = (y : ℤ) + 1 := by
        rw [hy]
        push_cast
        ring
      have hy1 : 1 ≤ y := by omega
      obtain ⟨β, j, rfl⟩ : ∃ β j, v = β ++ [j] :=
        ⟨v.dropLast, v.getLast hv0, (List.dropLast_append_getLast hv0).symm⟩
      have hβ : Pos β := fun z hz => hvp z (List.mem_append_left _ hz)
      have hj1 : 1 ≤ j := hvp j (by simp)
      have hmemy : y ∈ r := by
        by_cases hj : j = 1
        · subst hj
          have hβ0 : β ≠ [] := by
            rintro rfl
            simp [mat] at hqv
          obtain ⟨γ, m, rfl⟩ : ∃ γ m, β = γ ++ [m] :=
            ⟨β.dropLast, β.getLast hβ0, (List.dropLast_append_getLast hβ0).symm⟩
          have hγ : Pos γ := fun z hz => hβ z (List.mem_append_left _ hz)
          have hw : γ ++ [m] ++ [1] = γ ++ [m, 1] := by simp
          have hm := hmr
          rw [hw, hy, junction_fold_snoc_one] at hm
          have hpos : Pos (u ++ [y, m + 1] ++ γ.reverse) := by
            intro z hz
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_reverse] at hz
            rcases hz with (hz | hz | hz) | hz
            · exact hup z hz
            · omega
            · omega
            · exact hγ z hz
          have hpe := mat_injective_pos r _ hrp hpos hm
          rw [hpe]
          simp
        · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
          have hm := hmr
          rw [hy, junction_fold_snoc_succ] at hm
          have hpos : Pos (u ++ [y, 1, m] ++ β.reverse) := by
            intro z hz
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_reverse] at hz
            rcases hz with (hz | hz | hz | hz) | hz
            · exact hup z hz
            · omega
            · omega
            · omega
            · exact hβ z hz
          have hpe := mat_injective_pos r _ hrp hpos hm
          rw [hpe]
          simp
      have h5 : (y : ℤ) ≤ 5 := by exact_mod_cast (hr y hmemy).2
      linarith
    have h6 : x * ((mat u).q * (mat v).q) ≤ 6 * ((mat u).q * (mat v).q) :=
      mul_le_mul_of_nonneg_right hx6 p1.le
    linarith

/-- The two sides of a cut value: `e A d_V + B d_W = Q K` with units `e`, `d_V`, `d_W`,
`Q ≥ 0` and `A, B ≥ 0` gives `A ≤ Q |K| + B` and `B ≤ Q |K| + A`. -/
theorem cut_value_sides (A B Q K e dV dW : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (he : e = 1 ∨ e = -1) (hdV : dV = 1 ∨ dV = -1) (hdW : dW = 1 ∨ dW = -1)
    (h : e * A * dV + B * dW = Q * K) : A ≤ Q * |K| + B ∧ B ≤ Q * |K| + A := by
  have hQK : |Q * K| = Q * |K| := by rw [abs_mul, abs_of_nonneg hQ]
  have h1 : Q * K ≤ Q * |K| := by
    rw [← hQK]
    exact le_abs_self _
  have h2 : -(Q * |K|) ≤ Q * K := by
    rw [← hQK]
    exact neg_abs_le _
  rcases he with rfl | rfl <;> rcases hdV with rfl | rfl <;> rcases hdW with rfl | rfl <;>
    constructor <;> linarith

/-- The integer law of the descent window: with `T ≥ 49`, `Q > 0`, `S ≥ 1`, `|K| ≥ 1`,
`A B ≤ S (Q |K| + S)`, the letter window `s ^ 2 Q ^ 2 < 7 T A B` and the descent condition
`2 S |K| T < g ^ 2 Q`: `28 s ^ 2 < 98 g ^ 2 + g ^ 4`. -/
theorem descent_window_core (s A B S K g T Q : ℤ) (hT : 49 ≤ T) (hQ : 0 < Q) (hS : 1 ≤ S)
    (hK : 1 ≤ |K|) (hAB : A * B ≤ S * (Q * |K| + S))
    (hrow : s ^ 2 * Q ^ 2 < 7 * T * (A * B)) (hcut : 2 * S * |K| * T < g ^ 2 * Q) :
    28 * s ^ 2 < 98 * g ^ 2 + g ^ 4 := by
  have hT0 : 0 < T := by linarith
  obtain ⟨X, hXdef⟩ : ∃ X : ℤ, X = S * |K| * T := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℤ, G = g ^ 2 * Q := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hXdef]
    exact mul_nonneg (mul_nonneg (by linarith) (abs_nonneg K)) hT0.le
  have hXG : 2 * X < G := by
    rw [hXdef, hGdef]
    linarith
  have h1 : s ^ 2 * Q ^ 2 < 7 * Q * X + 7 * T * S ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hAB (by linarith : (0 : ℤ) ≤ 7 * T)
    calc s ^ 2 * Q ^ 2 < 7 * T * (A * B) := hrow
      _ ≤ 7 * T * (S * (Q * |K| + S)) := h
      _ = 7 * Q * X + 7 * T * S ^ 2 := by rw [hXdef]; ring
  have h2 : T * (T * S ^ 2) ≤ X ^ 2 := by
    have hK2 : (1 : ℤ) ≤ |K| ^ 2 := one_le_pow₀ hK
    have hTS : 0 ≤ T ^ 2 * S ^ 2 := by positivity
    calc T * (T * S ^ 2) = T ^ 2 * S ^ 2 * 1 := by ring
      _ ≤ T ^ 2 * S ^ 2 * |K| ^ 2 := mul_le_mul_of_nonneg_left hK2 hTS
      _ = X ^ 2 := by rw [hXdef]; ring
  have h3 : 4 * X ^ 2 ≤ G ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hXG) (by linarith : (0 : ℤ) < G + 2 * X)]
  have hTQ : (0 : ℤ) ≤ 98 * T * Q := (mul_pos (mul_pos (by norm_num) hT0) hQ).le
  have h4 : 98 * T * Q * (2 * X) ≤ 98 * T * Q * G := mul_le_mul_of_nonneg_left hXG.le hTQ
  have h5 : 28 * T * (s ^ 2 * Q ^ 2) < 28 * T * (7 * Q * X + 7 * T * S ^ 2) :=
    mul_lt_mul_of_pos_left h1 (by linarith)
  have h6 : 49 * G ^ 2 ≤ T * G ^ 2 := mul_le_mul_of_nonneg_right hT (sq_nonneg G)
  have key : (T * Q ^ 2) * (28 * s ^ 2) < (T * Q ^ 2) * (98 * g ^ 2 + g ^ 4) := by
    have e1 : (T * Q ^ 2) * (98 * g ^ 2 + g ^ 4) = 98 * T * Q * G + T * G ^ 2 := by
      rw [hGdef]
      ring
    rw [e1]
    linarith
  exact lt_of_mul_lt_mul_left key (mul_pos hT0 (pow_pos hQ 2)).le

/-- The descent window of a letter pair at the level `2 c`: for a translate pair whose upper
member is the square of a word of `7 ^ c` and whose lower member `r`, a word with letters from one
to five, is a junction of two words of the level `a`, `1 ≤ a ≤ c`, the descent condition
`2 S |K| 7 ^ (2 a) < g ^ 2 7 ^ c` with `S = σ_u` or `S = s σ_v` gives
`28 s ^ 2 < 98 g ^ 2 + g ^ 4`. -/
theorem descent_window (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (p r w u v : List ℕ)
    (s su sv : ℕ) (z x e ε K S g : ℤ) (hrL : Letters r) (hqp : den p = 7 ^ (2 * c))
    (hqr : den r = s * 7 ^ (2 * c)) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * c)) (hw : den w = 7 ^ c)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u) (hv : Letters v)
    (hqu : den u = su * 7 ^ a) (hqv : den v = sv * 7 ^ a) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ c * sv - s * (mat v).a * 7 ^ (c - a))
    (hS : S = su ∨ S = s * sv) (hcond : 2 * S * |K| * 7 ^ (2 * a) < g ^ 2 * 7 ^ c) :
    28 * (s : ℤ) ^ 2 < 98 * g ^ 2 + g ^ 4 := by
  obtain ⟨hcut, -⟩ := mixed_left_row c a hac p r w u v s su sv z x e ε hqp hqr hb hw hp hqu hqv
    hr
  rw [← hK] at hcut
  obtain ⟨-, -, hne, -⟩ := mixed_square_pair_cut c a ha hac p r w u v s su sv z x e ε hqp hqr hs2
    hs4 hε hb hw hp hu hv hqu hqv hx he hr
  have hQpos : (0 : ℤ) < 7 ^ c := by positivity
  have hK0 : K ≠ 0 := by
    intro h0
    apply hne
    rw [hcut, h0, mul_zero]
  have hK1 : 1 ≤ |K| := Int.one_le_abs hK0
  obtain ⟨hqU, hsu1, -, -, -⟩ := level_word_facts a ha u su hu hqu
  obtain ⟨hqV, hsv1, -, -, -⟩ := level_word_facts a ha v sv hv hqv
  have hT7 : (7 : ℤ) ≤ 7 ^ a := by
    calc (7 : ℤ) = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hqU2 : 2 ≤ (mat u).q := by
    rw [hqU]
    nlinarith
  have hqV2 : 2 ≤ (mat v).q := by
    rw [hqV]
    nlinarith
  have hup := junction_letters_upper u v r x e hu hv hrL hqU2 hqV2 hx he hr
  have hqR : (mat r).q = (s : ℤ) * 7 ^ (2 * c) := mat_q_of_den hqr
  rw [hqR, hqU, hqV] at hup
  have hs0 : (0 : ℤ) < s := by exact_mod_cast (show 0 < s by omega)
  have hsu0 : (0 : ℤ) ≤ su := by positivity
  have hsv0 : (0 : ℤ) ≤ (s : ℤ) * sv := by positivity
  obtain ⟨hA, hB⟩ := cut_value_sides su (s * sv) (7 ^ c) K e (det (mat v)) (det (mat w)) hsu0
    hsv0 hQpos.le he (det_mat_unit v) (det_mat_unit w) hcut
  have hT : (49 : ℤ) ≤ 7 ^ (2 * a) := by
    calc (49 : ℤ) = 7 ^ 2 := by norm_num
      _ ≤ 7 ^ (2 * a) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hrow : (s : ℤ) ^ 2 * (7 ^ c) ^ 2 < 7 * 7 ^ (2 * a) * (su * (s * sv)) := by
    have h := mul_lt_mul_of_pos_left hup hs0
    have e1 : (7 : ℤ) ^ (2 * c) = 7 ^ c * 7 ^ c := by rw [two_mul, pow_add]
    have e2 : (7 : ℤ) ^ (2 * a) = 7 ^ a * 7 ^ a := by rw [two_mul, pow_add]
    rw [e1] at h
    rw [e2]
    linarith
  have hS1 : (1 : ℤ) ≤ (s : ℤ) * sv := by nlinarith
  generalize hBdef : (s : ℤ) * (sv : ℤ) = B at hA hB hsv0 hrow hS hS1
  generalize hTdef : (7 : ℤ) ^ (2 * a) = T at hT hrow hcond
  generalize hQdef : (7 : ℤ) ^ c = Q at hQpos hA hB hrow hcond
  rcases hS with rfl | rfl
  · have hAB : (su : ℤ) * B ≤ su * (Q * |K| + su) := mul_le_mul_of_nonneg_left hB hsu0
    exact descent_window_core s su B su K g T Q hT hQpos hsu1 hK1 hAB hrow hcond
  · have hAB : (su : ℤ) * S ≤ S * (Q * |K| + S) := by
      have h := mul_le_mul_of_nonneg_right hA hsv0
      linarith
    exact descent_window_core s su S S K g T Q hT hQpos hS1 hK1 hAB hrow hcond

/-- The band of a letter pair at the level `2 c`: under the hypotheses of `descent_window` the
condition of `conv_cut` with `g = 1` fails, `7 ^ c ≤ 2 S |K| 7 ^ (2 a)` for `S = σ_u` and for
`S = s σ_v`. -/
theorem band_of_letters (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (p r w u v : List ℕ)
    (s su sv : ℕ) (z x e ε K S : ℤ) (hrL : Letters r) (hqp : den p = 7 ^ (2 * c))
    (hqr : den r = s * 7 ^ (2 * c)) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * c)) (hw : den w = 7 ^ c)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u) (hv : Letters v)
    (hqu : den u = su * 7 ^ a) (hqv : den v = sv * 7 ^ a) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ c * sv - s * (mat v).a * 7 ^ (c - a))
    (hS : S = su ∨ S = s * sv) : 7 ^ c ≤ 2 * S * |K| * 7 ^ (2 * a) := by
  by_contra hlt
  have hlt' := not_le.mp hlt
  have h := descent_window c a ha hac p r w u v s su sv z x e ε K S 1 hrL hqp hqr hs2 hs4 hε hb
    hw hp hu hv hqu hqv hx he hr hK hS (by rw [one_pow, one_mul]; exact hlt')
  have hs : (2 : ℤ) ≤ s := by exact_mod_cast hs2
  norm_num at h
  nlinarith

/-- At the level `18`: for every letter pair whose upper member is the square of a word of `7 ^ 9`
and whose lower member is a junction of two words of the level `a`, `1 ≤ a ≤ 9`, the conditions
of `left_convergent_cut_eighteen` and `right_convergent_cut_eighteen` fail:
`7 ^ 9 ≤ 2 σ_u |K| 7 ^ (2 a)` and `7 ^ 9 ≤ 2 s σ_v |K| 7 ^ (2 a)`. -/
theorem band_of_letters_eighteen (a : ℕ) (ha : 1 ≤ a) (h9 : a ≤ 9) (p r w u v : List ℕ)
    (s su sv : ℕ) (z x e ε K : ℤ) (hrL : Letters r) (hqp : den p = 7 ^ 18)
    (hqr : den r = s * 7 ^ 18) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 18) (hw : den w = 7 ^ 9)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u) (hv : Letters v)
    (hqu : den u = su * 7 ^ a) (hqv : den v = sv * 7 ^ a) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ 9 * sv - s * (mat v).a * 7 ^ (9 - a)) :
    7 ^ 9 ≤ 2 * su * |K| * 7 ^ (2 * a) ∧ 7 ^ 9 ≤ 2 * (s * sv) * |K| * 7 ^ (2 * a) := by
  have hqp' : den p = 7 ^ (2 * 9) := by simpa using hqp
  have hqr' : den r = s * 7 ^ (2 * 9) := by simpa using hqr
  have hb' : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * 9) := by simpa using hb
  exact ⟨band_of_letters 9 a ha h9 p r w u v s su sv z x e ε K su hrL hqp' hqr' hs2 hs4 hε hb'
    hw hp hu hv hqu hqv hx he hr hK (Or.inl rfl),
    band_of_letters 9 a ha h9 p r w u v s su sv z x e ε K (s * sv) hrL hqp' hqr' hs2 hs4 hε hb'
    hw hp hu hv hqu hqv hx he hr hK (Or.inr rfl)⟩

/-- At the level `18` and `a = 4`: on letter pairs `σ_u |K| ≥ 4` and `s σ_v |K| ≥ 4`, so the
hypotheses `σ_u |K| ≤ 3` of `left_convergent_cut_eighteen_four` and `s σ_v |K| ≤ 3` of
`right_convergent_cut_eighteen_four` are never met by a letter pair. -/
theorem band_of_letters_four (p r w u v : List ℕ) (s su sv : ℕ) (z x e ε K : ℤ)
    (hrL : Letters r) (hqp : den p = 7 ^ 18) (hqr : den r = s * 7 ^ 18) (hs2 : 2 ≤ s)
    (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1) (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 18)
    (hw : den w = 7 ^ 9) (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u)
    (hv : Letters v) (hqu : den u = su * 7 ^ 4) (hqv : den v = sv * 7 ^ 4) (hx : 1 ≤ x)
    (he : e = 1 ∨ e = -1) (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ 9 * sv - s * (mat v).a * 7 ^ (9 - 4)) :
    4 ≤ su * |K| ∧ 4 ≤ s * sv * |K| := by
  obtain ⟨h1, h2⟩ := band_of_letters_eighteen 4 (by norm_num) (by norm_num) p r w u v s su sv z x
    e ε K hrL hqp hqr hs2 hs4 hε hb hw hp hu hv hqu hqv hx he hr hK
  obtain ⟨m1, hm1⟩ : ∃ m : ℤ, m = su * |K| := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m : ℤ, m = s * sv * |K| := ⟨_, rfl⟩
  have e1 : 2 * (su : ℤ) * |K| * 7 ^ (2 * 4) = 2 * 7 ^ 8 * m1 := by rw [hm1]; ring
  have e2 : 2 * ((s : ℤ) * sv) * |K| * 7 ^ (2 * 4) = 2 * 7 ^ 8 * m2 := by rw [hm2]; ring
  rw [e1] at h1
  rw [e2] at h2
  rw [← hm1, ← hm2]
  constructor <;> omega

/-- The reduction factor of the left cut: if `g` divides `d (s ^ 2 a_U - 7 ^ a κ σ_u)`,
`d = ± 1`, and `σ_u 7 ^ a`, for a word `U` of `σ_u 7 ^ a` and `s` prime to seven, then
`g ∣ s ^ 2` and `g ∣ σ_u`; when `s` is prime to `σ_u`, `g` is a unit. -/
theorem left_descent_gcd (a : ℕ) (u : List ℕ) (su : ℕ) (hqu : den u = su * 7 ^ a)
    (s d κ g : ℤ) (hs7 : IsCoprime s 7) (hd : d = 1 ∨ d = -1)
    (hgn : g ∣ d * (s ^ 2 * (mat u).a - 7 ^ a * κ * su)) (hgS : g ∣ su * 7 ^ a) :
    g ∣ s ^ 2 ∧ g ∣ su ∧ (IsCoprime s su → IsUnit g) := by
  have hqU : (mat u).q = (su : ℤ) * 7 ^ a := mat_q_of_den hqu
  have haU : IsCoprime (mat u).a ((su : ℤ) * 7 ^ a) := by
    rw [← hqU]
    exact a_coprime_q u
  have hgaU : IsCoprime g (mat u).a := haU.symm.of_isCoprime_of_dvd_left hgS
  have hdd : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have h1 : g ∣ s ^ 2 * (mat u).a := by
    have e : s ^ 2 * (mat u).a =
        d * (d * (s ^ 2 * (mat u).a - 7 ^ a * κ * su)) + κ * ((su : ℤ) * 7 ^ a) := by
      linear_combination (-(s ^ 2 * (mat u).a - 7 ^ a * κ * su)) * hdd
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hgn d) (dvd_mul_of_dvd_right hgS κ)
  have hgs : g ∣ s ^ 2 := hgaU.dvd_of_dvd_mul_right h1
  have hs27 : IsCoprime (s ^ 2) ((7 : ℤ) ^ a) := hs7.pow_left.pow_right
  have hg7 : IsCoprime g ((7 : ℤ) ^ a) := hs27.of_isCoprime_of_dvd_left hgs
  have hgsu : g ∣ (su : ℤ) := hg7.dvd_of_dvd_mul_right hgS
  refine ⟨hgs, hgsu, fun hcop => ?_⟩
  have hc2 : IsCoprime (s ^ 2) (su : ℤ) := hcop.pow_left
  exact hc2.isUnit_of_dvd' hgs hgsu

/-- The reduction factor of the right cut: if `g` divides `s a_V - ε σ_v 7 ^ a` and `s σ_v 7 ^ a`
for a word `V` of `σ_v 7 ^ a`, `ε = ± 1`, and `s` is prime to `7` and to `σ_v`, then `g` is a
unit. -/
theorem right_descent_gcd_unit (a : ℕ) (v : List ℕ) (sv : ℕ) (hqv : den v = sv * 7 ^ a)
    (s ε g : ℤ) (hs7 : IsCoprime s 7) (hsv : IsCoprime s sv) (hε : ε = 1 ∨ ε = -1)
    (hgn : g ∣ s * (mat v).a - ε * sv * 7 ^ a) (hgS : g ∣ s * sv * 7 ^ a) : IsUnit g := by
  have hqV : (mat v).q = (sv : ℤ) * 7 ^ a := mat_q_of_den hqv
  have haV : IsCoprime (mat v).a ((sv : ℤ) * 7 ^ a) := by
    rw [← hqV]
    exact a_coprime_q v
  have hsQ : IsCoprime s ((sv : ℤ) * 7 ^ a) := hsv.mul_right hs7.pow_right
  have hn : IsCoprime (s * (mat v).a - ε * sv * 7 ^ a) ((sv : ℤ) * 7 ^ a) := by
    have h1 : IsCoprime (s * (mat v).a) ((sv : ℤ) * 7 ^ a) := hsQ.mul_left haV
    have e : s * (mat v).a - ε * sv * 7 ^ a = s * (mat v).a + (sv : ℤ) * 7 ^ a * (-ε) := by
      ring
    rw [e]
    exact h1.add_mul_left_left (-ε)
  have hg : IsCoprime g ((sv : ℤ) * 7 ^ a) := hn.of_isCoprime_of_dvd_left hgn
  have hgs : g ∣ s := by
    have h : g ∣ s * ((sv : ℤ) * 7 ^ a) := by
      rw [← _root_.mul_assoc]
      exact hgS
    exact hg.dvd_of_dvd_mul_right h
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h2 : g ∣ (sv : ℤ) * 7 ^ a := by
    have h3 : g ∣ s * (mat v).a := dvd_mul_of_dvd_left hgs _
    have e : (sv : ℤ) * 7 ^ a = ε * (s * (mat v).a - (s * (mat v).a - ε * sv * 7 ^ a)) := by
      linear_combination (-((sv : ℤ) * 7 ^ a)) * hεε
    rw [e]
    exact dvd_mul_of_dvd_right (dvd_sub h3 hgn) ε
  exact hg.isUnit_of_dvd' dvd_rfl h2

/-- The left convergent descent of a letter pair at the level `2 c`: every reduced form
`g q' = σ_u 7 ^ a`, `g p' = n` of the left cut identity with `2 σ_u |K| 7 ^ (2 a) < g ^ 2 7 ^ c`
has `n = det r (s ^ 2 a_U - κ q_U)`, `g ≥ 2`, `g ∣ s ^ 2`, `s` not prime to `σ_u` and
`28 s ^ 2 < 98 g ^ 2 + g ^ 4`. -/
theorem left_descent_factor (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (p r w u v : List ℕ)
    (s su sv : ℕ) (z x e ε K : ℤ) (hrL : Letters r) (hqp : den p = 7 ^ (2 * c))
    (hqr : den r = s * 7 ^ (2 * c)) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * c)) (hw : den w = 7 ^ c)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u) (hv : Letters v)
    (hqu : den u = su * 7 ^ a) (hqv : den v = sv * 7 ^ a) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ c * sv - s * (mat v).a * 7 ^ (c - a)) :
    ∀ n g q' p' : ℤ,
      su * (mat w).a - n * 7 ^ (c - a) = det (mat r) * det (mat u) * det (mat w) * K →
      1 ≤ g → g * q' = su * 7 ^ a → g * p' = n → 2 * su * |K| * 7 ^ (2 * a) < g ^ 2 * 7 ^ c →
      (∃ κ : ℤ, n = det (mat r) * (s ^ 2 * (mat u).a - κ * (mat u).q)) ∧ 2 ≤ g ∧
        g ∣ (s : ℤ) ^ 2 ∧ ¬ IsCoprime (s : ℤ) su ∧ 28 * (s : ℤ) ^ 2 < 98 * g ^ 2 + g ^ 4 := by
  intro n g q' p' hn hg hgq hgp hlt
  obtain ⟨-, κ, hκ⟩ := mixed_left_row c a hac p r w u v s su sv z x e ε hqp hqr hb hw hp hqu
    hqv hr
  have hQ : (7 : ℤ) ^ c = 7 ^ a * 7 ^ (c - a) := by rw [← pow_add, Nat.add_sub_cancel' hac]
  have hrr : det (mat r) * det (mat r) = 1 := by
    rcases det_mat_unit r with h | h <;> rw [h] <;> norm_num
  have hid : (su : ℤ) * (mat w).a -
      det (mat r) * (s ^ 2 * (mat u).a - 7 ^ a * κ * su) * 7 ^ (c - a) =
      det (mat r) * det (mat u) * det (mat w) * K := by
    linear_combination (det (mat r)) * hκ + (-((su : ℤ) * (mat w).a)) * hrr +
      (-(det (mat r) * κ * su)) * hQ + (-(det (mat r) * det (mat u) * det (mat w))) * hK
  have hnn : n = det (mat r) * (s ^ 2 * (mat u).a - 7 ^ a * κ * su) := by
    have hR : (0 : ℤ) < 7 ^ (c - a) := by positivity
    have h2 : (n - det (mat r) * (s ^ 2 * (mat u).a - 7 ^ a * κ * su)) * 7 ^ (c - a) = 0 := by
      linear_combination hid - hn
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · exact absurd h hR.ne'
  have hqU : (mat u).q = (su : ℤ) * 7 ^ a := mat_q_of_den hqu
  have hs7 : IsCoprime (s : ℤ) 7 := by
    have hs : s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hs with rfl | rfl | rfl <;> exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)
  have hgn : g ∣ det (mat r) * ((s : ℤ) ^ 2 * (mat u).a - 7 ^ a * κ * su) :=
    ⟨p', by rw [← hnn, ← hgp]⟩
  have hgS : g ∣ (su : ℤ) * 7 ^ a := ⟨q', hgq.symm⟩
  obtain ⟨hgs, -, hunit⟩ := left_descent_gcd a u su hqu s (det (mat r)) κ g hs7
    (det_mat_unit r) hgn hgS
  have hwin := descent_window c a ha hac p r w u v s su sv z x e ε K su g hrL hqp hqr hs2 hs4 hε
    hb hw hp hu hv hqu hqv hx he hr hK (Or.inl rfl) hlt
  have hs2' : (2 : ℤ) ≤ s := by exact_mod_cast hs2
  have hg2 : 2 ≤ g := by
    by_contra h
    have hg1 : g = 1 := by omega
    rw [hg1] at hwin
    norm_num at hwin
    nlinarith
  refine ⟨⟨κ, by rw [hnn, hqU]; ring⟩, hg2, hgs, fun hcop => ?_, hwin⟩
  rcases Int.isUnit_iff.mp (hunit hcop) with h | h <;> omega

/-- The right convergent descent of a letter pair at the level `2 c`: every reduced form
`g q' = s σ_v 7 ^ a`, `g p' = s a_V - ε σ_v 7 ^ a` with `2 s σ_v |K| 7 ^ (2 a) < g ^ 2 7 ^ c` has
`g ≥ 2`, `s` not prime to `σ_v` and `28 s ^ 2 < 98 g ^ 2 + g ^ 4`. -/
theorem right_descent_factor (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (p r w u v : List ℕ)
    (s su sv : ℕ) (z x e ε K : ℤ) (hrL : Letters r) (hqp : den p = 7 ^ (2 * c))
    (hqr : den r = s * 7 ^ (2 * c)) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * c)) (hw : den w = 7 ^ c)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u) (hv : Letters v)
    (hqu : den u = su * 7 ^ a) (hqv : den v = sv * 7 ^ a) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ c * sv - s * (mat v).a * 7 ^ (c - a)) :
    ∀ g q' p' : ℤ, 1 ≤ g → g * q' = s * sv * 7 ^ a → g * p' = s * (mat v).a - ε * sv * 7 ^ a →
      2 * (s * sv) * |K| * 7 ^ (2 * a) < g ^ 2 * 7 ^ c →
      2 ≤ g ∧ ¬ IsCoprime (s : ℤ) sv ∧ 28 * (s : ℤ) ^ 2 < 98 * g ^ 2 + g ^ 4 := by
  intro g q' p' hg hgq hgp hlt
  have hs7 : IsCoprime (s : ℤ) 7 := by
    have hs : s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hs with rfl | rfl | rfl <;> exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)
  have hwin := descent_window c a ha hac p r w u v s su sv z x e ε K (s * sv) g hrL hqp hqr hs2
    hs4 hε hb hw hp hu hv hqu hqv hx he hr hK (Or.inr rfl) hlt
  have hs2' : (2 : ℤ) ≤ s := by exact_mod_cast hs2
  have hg2 : 2 ≤ g := by
    by_contra h
    have hg1 : g = 1 := by omega
    rw [hg1] at hwin
    norm_num at hwin
    nlinarith
  refine ⟨hg2, fun hcop => ?_, hwin⟩
  have hu1 := right_descent_gcd_unit a v sv hqv s ε g hs7 hcop hε ⟨p', hgp.symm⟩ ⟨q', hgq.symm⟩
  rcases Int.isUnit_iff.mp hu1 with h | h <;> omega

end ZarembaSeven
