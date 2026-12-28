import ZarembaSeven.MixedSquarePairs

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The window of a junction of letter words and the level five of a translate pair whose upper
member is a square.

* `junction_letters_window`: if `U [[x, e], [1, 0]] Vᵀ`, `x ≥ 1`, `e = ± 1`, of two nonempty words
  with letters from one to five is the matrix of a word with letters from one to five, then
  `7 q_U q_V ≤ 12 q_r`. With `e = 1` or `x ≥ 2` already `q_U q_V ≤ q_r`; at `x = 1`, `e = -1` the
  last letter of `V` is one and the junction merges the two end letters into `k + 1 + m ≤ 5`
  (`junction_one_merge`), which keeps `q_r / (q_U q_V) ≥ 1 / (k + 1) + 1 / (m + 2) ≥ 7 / 12`.
* `level_five_core`, `mixed_square_level_five`: at the level `18`, for a square `p` of a word of
  `7 ^ 9` and a junction `r` of words of the level `5`, the cut law `7 ^ 9 ≤ σ_u + s σ_v`
  (`mixed_square_cut_eighteen`) and the window `7 σ_u σ_v ≤ 12 s 7 ^ 8` leave only `σ_u < s σ_v`
  with `s = 3`, `σ_u ≤ 2` or `s = 4`, `σ_u ≤ 3`.

Decide sites: none. -/

/-- The window of a junction of letter words whose matrix is a letter word:
`7 q_U q_V ≤ 12 q_r`. -/
theorem junction_letters_window (u v r : List ℕ) (x e : ℤ) (hu : Letters u) (hv : Letters v)
    (hr : Letters r) (hu0 : u ≠ []) (hv0 : v ≠ []) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hmr : mat r = junctionMat (mat u) x e (mat v)) :
    7 * ((mat u).q * (mat v).q) ≤ 12 * (mat r).q := by
  have hup : Pos u := fun y hy => (hu y hy).1
  have hvp : Pos v := fun y hy => (hv y hy).1
  have hrp : Pos r := fun y hy => (hr y hy).1
  obtain ⟨qU1, bU0, bUq, -, -⟩ := pos_word_facts u hup
  obtain ⟨qV1, bV0, bVq, -, -⟩ := pos_word_facts v hvp
  have h6 := den_le_six u hu0 hu
  have hq : (mat r).q = x * (mat u).q * (mat v).q + (mat u).b * (mat v).q +
      e * (mat u).q * (mat v).b := by rw [hmr, junctionMat_q]
  have p1 : 0 ≤ (mat u).q * (mat v).q := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (mat u).b * (mat v).q := mul_nonneg bU0 (by linarith)
  have p3 : 0 ≤ (mat u).q * (mat v).b := mul_nonneg (by linarith) bV0
  have p4 : (mat u).q * (mat v).b ≤ (mat u).q * (mat v).q :=
    mul_le_mul_of_nonneg_left bVq (by linarith)
  have p5 : 0 ≤ (x - 1) * ((mat u).q * (mat v).q) := mul_nonneg (by linarith) p1
  rcases he with rfl | rfl
  · nlinarith
  by_cases hx2 : 2 ≤ x
  · have p6 : 0 ≤ (x - 2) * ((mat u).q * (mat v).q) := mul_nonneg (by linarith) p1
    nlinarith
  have hx1 : x = 1 := by omega
  subst hx1
  obtain ⟨β, j, rfl⟩ : ∃ β j, v = β ++ [j] :=
    ⟨v.dropLast, v.getLast hv0, (List.dropLast_append_getLast hv0).symm⟩
  have hβ : Pos β := fun z hz => hvp z (List.mem_append_left _ hz)
  have hj1 : 1 ≤ j := hvp j (by simp)
  obtain ⟨qβ1, bβ0, bβq, -, -⟩ := pos_word_facts β hβ
  have e3 : (mat (β ++ [j])).q = j * (mat β).q + (mat β).b := by simp [mat_snoc]
  have e4 : (mat (β ++ [j])).b = (mat β).q := by simp [mat_snoc]
  by_cases hj : j = 1
  swap
  · have hj2 : (2 : ℤ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    have h2b : 2 * (mat (β ++ [j])).b ≤ (mat (β ++ [j])).q := by
      rw [e3, e4]
      nlinarith [mul_le_mul_of_nonneg_right hj2 (by linarith : (0 : ℤ) ≤ (mat β).q)]
    nlinarith [mul_le_mul_of_nonneg_right h6 (by linarith : (0 : ℤ) ≤ (mat (β ++ [j])).q),
      mul_le_mul_of_nonneg_left h2b (by linarith : (0 : ℤ) ≤ (mat u).q)]
  subst hj
  by_cases hβ0 : β = []
  · subst hβ0
    exfalso
    have hb := (b_le_q r hrp).2
    rw [hmr] at hb
    simp only [junctionMat_q, junctionMat_b, List.nil_append] at hb
    simp [mat] at hb
    linarith
  obtain ⟨γ, m, rfl⟩ : ∃ γ m, β = γ ++ [m] :=
    ⟨β.dropLast, β.getLast hβ0, (List.dropLast_append_getLast hβ0).symm⟩
  have hγ : Pos γ := fun z hz => hβ z (List.mem_append_left _ hz)
  have hm1 : 1 ≤ m := hβ m (by simp)
  obtain ⟨qγ1, bγ0, bγq, -, -⟩ := pos_word_facts γ hγ
  obtain ⟨α, k, rfl⟩ : ∃ α k, u = α ++ [k] :=
    ⟨u.dropLast, u.getLast hu0, (List.dropLast_append_getLast hu0).symm⟩
  have hα : Pos α := fun z hz => hup z (List.mem_append_left _ hz)
  have hk1 : 1 ≤ k := hup k (by simp)
  obtain ⟨qα1, bα0, bαq, -, -⟩ := pos_word_facts α hα
  have hmr' := hmr
  have hw : γ ++ [m] ++ [1] = γ ++ [m, 1] := by simp
  rw [hw, junction_one_merge] at hmr'
  have hpos : Pos (α ++ [k + 1 + m] ++ γ.reverse) := by
    intro z hz
    simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hz
    rcases hz with (hz | hz) | hz
    · exact hα z hz
    · omega
    · exact hγ z hz
  have hpe := mat_injective_pos r _ hrp hpos hmr'
  have hmem : k + 1 + m ∈ r := by
    rw [hpe]
    simp
  have hL : k + 1 + m ≤ 5 := (hr _ hmem).2
  have hk3 : k ≤ 3 := by omega
  have hm3 : m ≤ 3 := by omega
  rw [hq]
  simp only [mat_snoc]
  have t1 : 0 ≤ ((mat α).q - (mat α).b) * (mat γ).q := mul_nonneg (by linarith) (by linarith)
  have t2 : 0 ≤ ((mat α).q - (mat α).b) * (mat γ).b := mul_nonneg (by linarith) bγ0
  have t3 : 0 ≤ (mat α).q * ((mat γ).q - (mat γ).b) := mul_nonneg (by linarith) (by linarith)
  have t4 : 0 ≤ (mat α).b * ((mat γ).q - (mat γ).b) := mul_nonneg bα0 (by linarith)
  have t5 : 0 ≤ (mat α).b * (mat γ).b := mul_nonneg bα0 bγ0
  have t6 : 0 ≤ (mat α).q * (mat γ).b := mul_nonneg (by linarith) bγ0
  have t7 : 0 ≤ (mat α).b * (mat γ).q := mul_nonneg bα0 (by linarith)
  have t8 : 0 ≤ (mat α).q * (mat γ).q := mul_nonneg (by linarith) (by linarith)
  interval_cases k <;> interval_cases m <;> first | omega | (push_cast; nlinarith)

/-- The integer law of the level five: with `7 ^ 9 ≤ A + s B` and `7 A B ≤ 12 s 7 ^ 8`,
`1 ≤ A, B`, `2 ≤ s ≤ 4`: `A < s B` and `s = 3`, `A ≤ 2` or `s = 4`, `A ≤ 3`. -/
theorem level_five_core (A B s : ℤ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (hsum : 7 ^ 9 ≤ A + s * B) (hwin : 7 * (A * B) ≤ 12 * s * 7 ^ 8) :
    A < s * B ∧ ((s = 3 ∧ A ≤ 2) ∨ (s = 4 ∧ A ≤ 3)) := by
  norm_num at hsum hwin
  have hAB : A * B ≤ 39530064 := by nlinarith
  have hAle : A ≤ A * B := by nlinarith
  have hlt : A < s * B := by
    by_contra hge'
    have hge : s * B ≤ A := not_lt.1 hge'
    rcases eq_or_lt_of_le hB with hB1 | hB2
    · subst hB1
      nlinarith
    · have h2 : 2 * A ≤ A * B := by nlinarith
      nlinarith
  refine ⟨hlt, ?_⟩
  have h1 : 40353607 - A ≤ s * B := by linarith
  have h2 : 7 * A * (40353607 - A) ≤ 7 * A * (s * B) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : s * (7 * (A * B)) ≤ s * (12 * s * 5764801) :=
    mul_le_mul_of_nonneg_left hwin (by linarith)
  have key : 7 * A * (40353607 - A) ≤ 12 * s * s * 5764801 := by nlinarith
  have hss : s * s ≤ 16 := by nlinarith
  have h5 : 7 * A * (40353607 - 39530064) ≤ 7 * A * (40353607 - A) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hA192 : A ≤ 192 := by nlinarith
  have h6 : 7 * A * (40353607 - 192) ≤ 7 * A * (40353607 - A) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hlin : 7 * A * 40353415 ≤ 12 * s * s * 5764801 := by linarith
  rcases (by omega : s = 2 ∨ s = 3 ∨ s = 4) with rfl | rfl | rfl
  · omega
  · left
    omega
  · right
    omega

/-- At the level `18`, for a translate pair whose upper member is the square of a word of `7 ^ 9`
and whose lower member `r`, a word with letters from one to five, is a junction of two words of the
level `5`: `σ_u < s σ_v`, and `s = 3`, `σ_u ≤ 2` or `s = 4`, `σ_u ≤ 3`. -/
theorem mixed_square_level_five (p r w u v : List ℕ) (s su sv : ℕ) (z x e ε : ℤ)
    (hrL : Letters r) (hqp : den p = 7 ^ 18) (hqr : den r = s * 7 ^ 18) (hs2 : 2 ≤ s)
    (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1) (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 18)
    (hw : den w = 7 ^ 9) (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u)
    (hv : Letters v) (hqu : den u = su * 7 ^ 5) (hqv : den v = sv * 7 ^ 5) (hx : 1 ≤ x)
    (he : e = 1 ∨ e = -1) (hr : mat r = junctionMat (mat u) x e (mat v)) :
    (su : ℤ) < s * sv ∧ ((s = 3 ∧ su ≤ 2) ∨ (s = 4 ∧ su ≤ 3)) := by
  obtain ⟨-, -, -, hQ⟩ := mixed_square_cut_eighteen 5 (by norm_num) (by norm_num) p r w u v s su
    sv z x e ε hqp hqr hs2 hs4 hε hb hw hp hu hv hqu hqv hx he hr
  obtain ⟨hqU, hsu1, -, -, -⟩ := level_word_facts 5 (by norm_num) u su hu hqu
  obtain ⟨hqV, hsv1, -, -, -⟩ := level_word_facts 5 (by norm_num) v sv hv hqv
  have hu0 : u ≠ [] := by
    rintro rfl
    simp [mat] at hqU
    nlinarith
  have hv0 : v ≠ [] := by
    rintro rfl
    simp [mat] at hqV
    nlinarith
  have hwin := junction_letters_window u v r x e hu hv hrL hu0 hv0 hx he hr
  have hqr' : (mat r).q = (s : ℤ) * 7 ^ 18 := mat_q_of_den hqr
  rw [hqU, hqV, hqr'] at hwin
  have hwin' : 7 * ((su : ℤ) * sv) ≤ 12 * s * 7 ^ 8 := by
    have h : (7 : ℤ) ^ 10 * (7 * ((su : ℤ) * sv)) ≤ 7 ^ 10 * (12 * s * 7 ^ 8) := by
      calc (7 : ℤ) ^ 10 * (7 * ((su : ℤ) * sv)) =
            7 * ((su : ℤ) * 7 ^ 5 * ((sv : ℤ) * 7 ^ 5)) := by ring
        _ ≤ 12 * ((s : ℤ) * 7 ^ 18) := hwin
        _ = (7 : ℤ) ^ 10 * (12 * (s : ℤ) * 7 ^ 8) := by ring
    exact le_of_mul_le_mul_left h (by positivity)
  obtain ⟨h1, h2⟩ := level_five_core su sv s hsu1 hsv1 (by exact_mod_cast hs2)
    (by exact_mod_cast hs4) hQ hwin'
  exact ⟨h1, by omega⟩

end ZarembaSeven
