import ZarembaSeven.EvenJunctionRows

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The merged letter of a fold with the connector one, and the even split.

The fold of a word `α ++ [k]` and a word `γ ++ [m, 1]` with the connector one is the matrix of
the word `α ++ [k + 1 + m] ++ γ.reverse`: the product
`[[k, 1], [1, 0]] [[1, -1], [1, 0]] [[1, 1], [1, 0]] [[m, 1], [1, 0]]` is `[[k + 1 + m, 1], [1, 0]]`
(`junction_one_merge`). The matrix of a word with positive letters determines the word
(`mat_injective_pos`), so the merged letter is a letter of every word with that matrix.

* `connector_one_fold_not_letters`: let `W₁` have the denominator `Q ≥ 2`, `W₂` the
  denominator `s Q`, `s ≥ 2`, letters from one to five, and `b_W₂ = s b_W₁ + (s - 1) Q`. Then
  `W₂` ends with a one, the one-letter windows `k b_W₁ ≤ Q ≤ (k + 1) b_W₁` and
  `b_W₂ ≤ (m + 1) (q_W₂ - b_W₂)` give `2 (m + 2) ≤ m (k + 1)`, so the merged letter `k + 1 + m`
  is at least six, and no word with letters from one to five has the matrix of the fold.
* `pure_left_split_not_letters`: a word with letters from one to five and the denominator
  `7 ^ (2 c)` is never a junction `W₁ [[y, e'], [1, 0]] W₂ᵀ` of words with letters from one to
  five and the denominators `7 ^ c` and `t 7 ^ c`, `t ≥ 2`: the windows force `e' = -1`, `y = 1`
  and the row above.
* `even_junction_pairs_empty`, `even_cross_pairs_empty`, `even_cross_pairs_eighteen_empty`:
  with `even_junction_rows` (`t₁ = 1`, `t₂ ∈ {2, 3}`), no translate pair at the level `2 c`,
  `c ≥ 3`, has both members junctions of words with letters from one to five at the level `c`;
  at `c = 9` the level `18`.
* `ascent_eighteen_empty`: the system of words `W₁`, `U`, `V` of `7 ^ 9` and `W₂` of `s 7 ^ 9`,
  `s ∈ {2, 3}`, with the four rows of the even step and shaped folds `p`, `r` has no solution.

Decide sites: none. -/

/-- The matrix of a word with one more letter at its end. -/
theorem mat_snoc (t : List ℕ) (j : ℕ) :
    mat (t ++ [j]) =
      ⟨j * (mat t).q + (mat t).b, (mat t).q, j * (mat t).a + (mat t).s, (mat t).a⟩ := by
  rw [mat_append]
  ext <;> simp [mat, mul] <;> ring

/-- The entries of a word with positive letters: `1 ≤ q`, `0 ≤ b ≤ q`, `0 ≤ a ≤ q`. -/
theorem pos_word_facts (t : List ℕ) (ht : Pos t) :
    1 ≤ (mat t).q ∧ 0 ≤ (mat t).b ∧ (mat t).b ≤ (mat t).q ∧ 0 ≤ (mat t).a ∧
      (mat t).a ≤ (mat t).q := by
  rcases t with _ | ⟨k, l⟩
  · simp [mat]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := mat_bounds (k :: l) (List.cons_ne_nil _ _) ht
    exact ⟨by linarith, by linarith, h2, by linarith, h5⟩

/-- The lower left entry of a nonempty word with positive letters is at least one. -/
theorem mat_a_pos (l : List ℕ) (hl : l ≠ []) (hp : Pos l) : 1 ≤ (mat l).a := by
  obtain ⟨x, m, rfl⟩ := List.exists_cons_of_ne_nil hl
  have hm : Pos m := fun z hz => hp z (List.mem_cons_of_mem _ hz)
  exact (pos_word_facts m hm).1

/-- The matrix of a word with positive letters determines the word. -/
theorem mat_injective_pos : ∀ (u v : List ℕ), Pos u → Pos v → mat u = mat v → u = v
  | [], [], _, _, _ => rfl
  | [], k :: l, _, hv, h => by
    have h1 := (mat_bounds (k :: l) (List.cons_ne_nil _ _) hv).1
    rw [← h] at h1
    simp [mat] at h1
  | k :: l, [], hu, _, h => by
    have h1 := (mat_bounds (k :: l) (List.cons_ne_nil _ _) hu).1
    rw [h] at h1
    simp [mat] at h1
  | k :: l, k' :: l', hu, hv, h => by
    have hl : Pos l := fun z hz => hu z (List.mem_cons_of_mem _ hz)
    have hl' : Pos l' := fun z hz => hv z (List.mem_cons_of_mem _ hz)
    have eq := congrArg Mat.q h
    have eb := congrArg Mat.b h
    have ea := congrArg Mat.a h
    have es := congrArg Mat.s h
    simp only [mat] at eq eb ea es
    have hk : k = k' := by
      by_cases hl0 : l = []
      · subst hl0
        have hl'0 : l' = [] := by
          by_contra hne
          have h1 := (mat_bounds l' hne hl').1
          simp only [mat] at es
          omega
        subst hl'0
        simp only [mat] at eq
        exact_mod_cast (by linarith : (k : ℤ) = k')
      · have hl'0 : l' ≠ [] := by
          rintro rfl
          have h1 := (mat_bounds l hl0 hl).1
          simp only [mat] at es
          omega
        have a1 := mat_a_pos l hl0 hl
        have a1' := mat_a_pos l' hl'0 hl'
        have a2 := (pos_word_facts l hl).2.2.2.2
        have a2' := (pos_word_facts l' hl').2.2.2.2
        rcases lt_trichotomy k k' with hlt | heq | hgt
        · exfalso
          have hkk : (k : ℤ) + 1 ≤ k' := by exact_mod_cast hlt
          have hq0 : (0 : ℤ) ≤ (mat l).q := by linarith
          have := mul_le_mul_of_nonneg_right hkk hq0
          rw [ea] at this a2
          nlinarith
        · exact heq
        · exfalso
          have hkk : (k' : ℤ) + 1 ≤ k := by exact_mod_cast hgt
          have hq0 : (0 : ℤ) ≤ (mat l).q := by linarith
          have := mul_le_mul_of_nonneg_right hkk hq0
          rw [ea] at this a2
          nlinarith
    subst hk
    have hml : mat l = mat l' := by
      ext
      · exact ea
      · exact es
      · rw [ea] at eq
        linarith
      · rw [es] at eb
        linarith
    rw [mat_injective_pos l l' hl hl' hml]

/-- The fold with the connector one of `α ++ [k]` and `γ ++ [m, 1]` is the matrix of
`α ++ [k + 1 + m] ++ γ.reverse`. -/
theorem junction_one_merge (α γ : List ℕ) (k m : ℕ) :
    junctionMat (mat (α ++ [k])) 1 (-1) (mat (γ ++ [m, 1])) =
      mat (α ++ [k + 1 + m] ++ γ.reverse) := by
  simp only [junctionMat, mat_append, mat_reverse]
  ext <;> simp only [mul, tr, mat, junction] <;> push_cast <;> ring

/-- The integer law of the merged letter: the windows of the last letters and the row
`s b₁ + (s - 1) Q ≤ (m + 1) (Q - s b₁)` exclude a merged letter `k + 1 + m ≤ 5`. -/
theorem connector_one_letter_core (Q s B₁ k m : ℤ) (hB₁ : 1 ≤ B₁) (hQ : 0 ≤ Q) (hs : 2 ≤ s)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hkm : k + 1 + m ≤ 5) (hQk : Q ≤ (k + 1) * B₁)
    (hrow : s * B₁ + (s - 1) * Q ≤ (m + 1) * (Q - s * B₁)) : False := by
  have hS : 2 * ((m + 2) * B₁ + Q) ≤ s * ((m + 2) * B₁ + Q) :=
    mul_le_mul_of_nonneg_right hs (by nlinarith)
  have key : 2 * (m + 2) * B₁ ≤ m * Q := by linarith
  have key2 : m * Q ≤ m * ((k + 1) * B₁) := mul_le_mul_of_nonneg_left hQk (by linarith)
  have hk3 : k ≤ 3 := by linarith
  have hm3 : m ≤ 3 := by linarith
  interval_cases k <;> interval_cases m <;> linarith

/-- A fold with the connector one of a word of the denominator `Q` and a word of the
denominator `s Q`, `s ≥ 2`, with letters from one to five and `b_W₂ = s b_W₁ + (s - 1) Q`, is the
matrix of no word with letters from one to five. -/
theorem connector_one_fold_not_letters (w₁ w₂ : List ℕ) (Q s : ℤ) (hQ : 2 ≤ Q) (hs : 2 ≤ s)
    (h₁ : Letters w₁) (h₂ : Letters w₂) (hq₁ : (mat w₁).q = Q) (hq₂ : (mat w₂).q = s * Q)
    (hA : (mat w₂).b = s * (mat w₁).b + (s - 1) * Q) :
    ¬ ∃ p, Letters p ∧ mat p = junctionMat (mat w₁) 1 (-1) (mat w₂) := by
  rintro ⟨p, hp, hmp⟩
  have hw₁0 : w₁ ≠ [] := by
    rintro rfl
    simp [mat] at hq₁
    omega
  obtain ⟨α, k, rfl⟩ : ∃ α k, w₁ = α ++ [k] :=
    ⟨w₁.dropLast, w₁.getLast hw₁0, (List.dropLast_append_getLast hw₁0).symm⟩
  have hα : Pos α := fun z hz => (h₁ z (List.mem_append_left _ hz)).1
  have hk1 : 1 ≤ k := (h₁ k (by simp)).1
  obtain ⟨qα1, bα0, bαq, -, -⟩ := pos_word_facts α hα
  have e1 : (mat (α ++ [k])).q = k * (mat α).q + (mat α).b := by simp [mat_snoc]
  have e2 : (mat (α ++ [k])).b = (mat α).q := by simp [mat_snoc]
  rw [e1] at hq₁
  rw [e2] at hA
  have hw₂0 : w₂ ≠ [] := by
    rintro rfl
    simp [mat] at hq₂
    nlinarith
  obtain ⟨β, j, rfl⟩ : ∃ β j, w₂ = β ++ [j] :=
    ⟨w₂.dropLast, w₂.getLast hw₂0, (List.dropLast_append_getLast hw₂0).symm⟩
  have hβ : Pos β := fun z hz => (h₂ z (List.mem_append_left _ hz)).1
  have hj1 : 1 ≤ j := (h₂ j (by simp)).1
  obtain ⟨qβ1, bβ0, bβq, -, -⟩ := pos_word_facts β hβ
  have e3 : (mat (β ++ [j])).q = j * (mat β).q + (mat β).b := by simp [mat_snoc]
  have e4 : (mat (β ++ [j])).b = (mat β).q := by simp [mat_snoc]
  rw [e3] at hq₂
  rw [e4] at hA
  have hj : j = 1 := by
    by_contra hne
    have hj2 : (2 : ℤ) ≤ j := by
      have : 2 ≤ j := by omega
      exact_mod_cast this
    have a1 : 2 * (mat β).q ≤ (j : ℤ) * (mat β).q := mul_le_mul_of_nonneg_right hj2 (by linarith)
    have a2 : 2 * 1 ≤ s * (mat α).q := mul_le_mul hs qα1 (by norm_num) (by linarith)
    have a3 : 0 ≤ (s - 2) * Q := mul_nonneg (by linarith) (by linarith)
    nlinarith
  subst hj
  have hβ0 : β ≠ [] := by
    rintro rfl
    simp [mat] at hq₂
    nlinarith
  obtain ⟨γ, m, rfl⟩ : ∃ γ m, β = γ ++ [m] :=
    ⟨β.dropLast, β.getLast hβ0, (List.dropLast_append_getLast hβ0).symm⟩
  have hγ : Pos γ := fun z hz => hβ z (List.mem_append_left _ hz)
  have hm1 : 1 ≤ m := hβ m (by simp)
  obtain ⟨-, bγ0, bγq, -, -⟩ := pos_word_facts γ hγ
  have e5 : (mat (γ ++ [m])).q = m * (mat γ).q + (mat γ).b := by simp [mat_snoc]
  have e6 : (mat (γ ++ [m])).b = (mat γ).q := by simp [mat_snoc]
  rw [e5, e6] at hq₂
  rw [e5] at hA
  have hw : γ ++ [m] ++ [1] = γ ++ [m, 1] := by simp
  rw [hw, junction_one_merge] at hmp
  have hpos : Pos (α ++ [k + 1 + m] ++ γ.reverse) := by
    intro z hz
    simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hz
    rcases hz with (hz | hz) | hz
    · exact hα z hz
    · omega
    · exact hγ z hz
  have hpp : Pos p := fun z hz => (hp z hz).1
  have hpe := mat_injective_pos p _ hpp hpos hmp
  have hmem : k + 1 + m ∈ p := by
    rw [hpe]
    simp
  have hL : k + 1 + m ≤ 5 := (hp _ hmem).2
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm1
  have hL' : (k : ℤ) + 1 + m ≤ 5 := by exact_mod_cast hL
  have hQk : Q ≤ ((k : ℤ) + 1) * (mat α).q := by linarith
  have hrow : s * (mat α).q + (s - 1) * Q ≤ ((m : ℤ) + 1) * (Q - s * (mat α).q) := by
    have h1 : (mat γ).q = Q - s * (mat α).q := by
      rw [Nat.cast_one, one_mul] at hq₂
      linarith
    rw [← h1]
    linarith
  exact connector_one_letter_core Q s (mat α).q k m qα1 (by linarith) hs hk' hm' hL' hQk hrow

/-- A word with letters from one to five and the denominator `7 ^ (2 c)` is never a junction
`W₁ [[y, e'], [1, 0]] W₂ᵀ` of words with letters from one to five and the denominators `7 ^ c` and
`t 7 ^ c`, `t ≥ 2`. -/
theorem pure_left_split_not_letters (c : ℕ) (hc : 1 ≤ c) (p w₁ w₂ : List ℕ) (t : ℕ) (y e' : ℤ)
    (hp : Letters p) (hw₁ : Letters w₁) (hw₂ : Letters w₂) (hq₁ : den w₁ = 7 ^ c)
    (hq₂ : den w₂ = t * 7 ^ c) (ht : 2 ≤ t) (hy : 1 ≤ y) (he' : e' = 1 ∨ e' = -1)
    (hP : (junctionMat (mat w₁) y e' (mat w₂)).q = 7 ^ (2 * c))
    (hmp : mat p = junctionMat (mat w₁) y e' (mat w₂)) : False := by
  have hq₁' : den w₁ = 1 * 7 ^ c := by rw [hq₁, one_mul]
  obtain ⟨hQ1, -, w₁a, w₁0, -⟩ := level_word_facts c hc w₁ 1 hw₁ hq₁'
  obtain ⟨hQ2, -, -, w₂0, w₂b⟩ := level_word_facts c hc w₂ t hw₂ hq₂
  simp only [Nat.cast_one, one_mul] at hQ1 w₁a
  have hQ7 : (7 : ℤ) ≤ 7 ^ c := by
    calc (7 : ℤ) = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ c := pow_le_pow_right₀ (by norm_num) hc
  have hQ0 : (0 : ℤ) < 7 ^ c := by omega
  have ht' : (2 : ℤ) ≤ t := by exact_mod_cast ht
  have hQ2c : (7 : ℤ) ^ (2 * c) = 7 ^ c * 7 ^ c := by rw [two_mul, pow_add]
  have hrow : y * t * 7 ^ c + (mat w₁).b * t + e' * (mat w₂).b = 7 ^ c := by
    have hP2 := hP
    rw [junctionMat_q, hQ1, hQ2, hQ2c] at hP2
    have h2 : (7 : ℤ) ^ c * (y * t * 7 ^ c + (mat w₁).b * t + e' * (mat w₂).b) =
        7 ^ c * 7 ^ c := by linear_combination hP2
    exact mul_left_cancel₀ hQ0.ne' h2
  have hB₁ : 0 ≤ (mat w₁).b := by linarith
  have hyt : 2 * 7 ^ c ≤ y * t * 7 ^ c := by
    have h1 : (2 : ℤ) ≤ y * t := by nlinarith
    nlinarith
  have hB₁t : 0 ≤ (mat w₁).b * t := mul_nonneg hB₁ (by linarith)
  rcases he' with rfl | rfl
  · linarith
  · have hy1 : y = 1 := by
      by_contra hne
      have hy2 : 2 ≤ y := by omega
      have h1 : 2 * t * 7 ^ c ≤ y * t * 7 ^ c := by
        have := mul_le_mul_of_nonneg_right hy2 (by positivity : (0 : ℤ) ≤ t * 7 ^ c)
        linarith
      have h3 : 2 * 7 ^ c ≤ (t : ℤ) * 7 ^ c := mul_le_mul_of_nonneg_right ht' hQ0.le
      linarith
    subst hy1
    have hA : (mat w₂).b = t * (mat w₁).b + (t - 1) * 7 ^ c := by linarith
    exact connector_one_fold_not_letters w₁ w₂ (7 ^ c) t (by linarith) ht' hw₁ hw₂ hQ1 hQ2 hA
      ⟨p, hp, hmp⟩

/-- A translate pair at the level `2 c`, `c ≥ 3`, whose members are junctions of words with letters
from one to five at the level `c` has no upper member with letters from one to five. -/
theorem even_junction_pairs_empty (c : ℕ) (hc : 3 ≤ c) (p w₁ w₂ u v : List ℕ)
    (t₁ t₂ su sv s : ℕ) (y x e' e ε : ℤ) (hp : Letters p) (hw₁ : Letters w₁)
    (hw₂ : Letters w₂) (hu : Letters u) (hv : Letters v) (hq₁ : den w₁ = t₁ * 7 ^ c)
    (hq₂ : den w₂ = t₂ * 7 ^ c) (hqu : den u = su * 7 ^ c) (hqv : den v = sv * 7 ^ c)
    (hy : 1 ≤ y) (hx : 1 ≤ x) (he' : e' = 1 ∨ e' = -1) (he : e = 1 ∨ e = -1)
    (hε : ε = 1 ∨ ε = -1) (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (hP : (junctionMat (mat w₁) y e' (mat w₂)).q = 7 ^ (2 * c))
    (hR : (junctionMat (mat u) x e (mat v)).q = s * 7 ^ (2 * c))
    (hT : (junctionMat (mat u) x e (mat v)).b =
      s * (junctionMat (mat w₁) y e' (mat w₂)).b + ε * 7 ^ (2 * c))
    (hmp : mat p = junctionMat (mat w₁) y e' (mat w₂)) : False := by
  obtain ⟨hrows, -, -⟩ := even_junction_rows c hc w₁ w₂ u v t₁ t₂ su sv s y x e' e ε hw₁ hw₂
    hu hv hq₁ hq₂ hqu hqv hy hx he' he hε hs2 hs4 hP hR hT
  have ht₁ : t₁ = 1 := by omega
  have ht₂ : 2 ≤ t₂ := by omega
  subst ht₁
  exact pure_left_split_not_letters c (by omega) p w₁ w₂ t₂ y e' hp hw₁ hw₂
    (by rw [hq₁, one_mul]) hq₂ ht₂ hy he' hP hmp

/-- In the form of `fold_translate_iff`: no translate pair at the level `2 c`, `c ≥ 3`, has both
members junctions of words with letters from one to five at the level `c`. -/
theorem even_cross_pairs_empty (c : ℕ) (hc : 3 ≤ c) :
    ¬ ∃ (p r w₁ w₂ u v : List ℕ) (t₁ t₂ su sv s : ℕ) (y x e' e ε : ℤ),
      oddOrb_shapedList p ∧ oddOrb_shapedList r ∧ den p = 7 ^ (2 * c) ∧
      den r = s * 7 ^ (2 * c) ∧ 2 ≤ s ∧ s ≤ 4 ∧ (ε = 1 ∨ ε = -1) ∧
      (mat r).b = s * (mat p).b + ε * 7 ^ (2 * c) ∧ Letters w₁ ∧ Letters w₂ ∧ Letters u ∧
      Letters v ∧ den w₁ = t₁ * 7 ^ c ∧ den w₂ = t₂ * 7 ^ c ∧ den u = su * 7 ^ c ∧
      den v = sv * 7 ^ c ∧ 1 ≤ y ∧ 1 ≤ x ∧ (e' = 1 ∨ e' = -1) ∧ (e = 1 ∨ e = -1) ∧
      mat p = junctionMat (mat w₁) y e' (mat w₂) ∧ mat r = junctionMat (mat u) x e (mat v) := by
  rintro ⟨p, r, w₁, w₂, u, v, t₁, t₂, su, sv, s, y, x, e', e, ε, hp, -, hdp, hdr, hs2, hs4, hε,
    hb, hw₁, hw₂, hu, hv, hq₁, hq₂, hqu, hqv, hy, hx, he', he, hmp, hmr⟩
  obtain ⟨_, _, _, hpL⟩ := hp
  have hpq : (mat p).q = 7 ^ (2 * c) := by
    have h := (mat_den p).1
    rw [hdp] at h
    exact_mod_cast h
  have hrq : (mat r).q = s * 7 ^ (2 * c) := by
    have h := (mat_den r).1
    rw [hdr] at h
    exact_mod_cast h
  rw [hmp] at hpq hb
  rw [hmr] at hrq hb
  exact even_junction_pairs_empty c hc p w₁ w₂ u v t₁ t₂ su sv s y x e' e ε hpL hw₁ hw₂ hu hv
    hq₁ hq₂ hqu hqv hy hx he' he hε hs2 hs4 hpq hrq hb hmp

/-- The level `18`: no translate pair of `7 ^ 18` and `s 7 ^ 18` has both members junctions of
words with letters from one to five at the level `9`. -/
theorem even_cross_pairs_eighteen_empty :
    ¬ ∃ (p r w₁ w₂ u v : List ℕ) (t₁ t₂ su sv s : ℕ) (y x e' e ε : ℤ),
      oddOrb_shapedList p ∧ oddOrb_shapedList r ∧ den p = 7 ^ 18 ∧ den r = s * 7 ^ 18 ∧
      2 ≤ s ∧ s ≤ 4 ∧ (ε = 1 ∨ ε = -1) ∧ (mat r).b = s * (mat p).b + ε * 7 ^ 18 ∧
      Letters w₁ ∧ Letters w₂ ∧ Letters u ∧ Letters v ∧ den w₁ = t₁ * 7 ^ 9 ∧
      den w₂ = t₂ * 7 ^ 9 ∧ den u = su * 7 ^ 9 ∧ den v = sv * 7 ^ 9 ∧ 1 ≤ y ∧ 1 ≤ x ∧
      (e' = 1 ∨ e' = -1) ∧ (e = 1 ∨ e = -1) ∧ mat p = junctionMat (mat w₁) y e' (mat w₂) ∧
      mat r = junctionMat (mat u) x e (mat v) :=
  even_cross_pairs_empty 9 (by norm_num)

/-- The even step to the level `18` in the rows `σ_u = σ_v = 1`: words `W₁`, `U`, `V` of `7 ^ 9`
and `W₂` of `s 7 ^ 9`, `s ∈ {2, 3}`, with letters from one to five, the rows
`b_W₂ = s b_W₁ + (s - 1) 7 ^ 9`, `a_W₂ = s a_V - ε 7 ^ 9`, the connector row of `U` and `V` and
the sign row `e det V = - det W₂`, with shaped lists `p`, `r` whose matrices are the folds, do not
exist. -/
theorem ascent_eighteen_empty :
    ¬ ∃ (s : ℕ) (ε e x : ℤ) (w₁ u v w₂ p r : List ℕ), (s = 2 ∨ s = 3) ∧ (ε = 1 ∨ ε = -1) ∧
      (e = 1 ∨ e = -1) ∧ Letters w₁ ∧ Letters u ∧ Letters v ∧ Letters w₂ ∧ den w₁ = 7 ^ 9 ∧
      den u = 7 ^ 9 ∧ den v = 7 ^ 9 ∧ den w₂ = s * 7 ^ 9 ∧
      (mat w₂).b = s * (mat w₁).b + (s - 1) * 7 ^ 9 ∧ (mat w₂).a = s * (mat v).a - ε * 7 ^ 9 ∧
      ((e = -1 ∧ x = s ∧ (mat u).b = (mat v).b) ∨
        (e = 1 ∧ x = s - 1 ∧ (mat u).b + (mat v).b = 7 ^ 9)) ∧
      e * det (mat v) = - det (mat w₂) ∧ oddOrb_shapedList p ∧ oddOrb_shapedList r ∧
      mat p = junctionMat (mat w₁) 1 (-1) (mat w₂) ∧ mat r = junctionMat (mat u) x e (mat v) := by
  rintro ⟨s, _, _, _, w₁, _, _, w₂, p, _, hs, -, -, hw₁, -, -, hw₂, hq₁, -, -, hq₂, hA, -, -, -,
    hp, -, hmp, -⟩
  obtain ⟨_, _, _, hpL⟩ := hp
  have hq₁' : (mat w₁).q = 7 ^ 9 := by
    have h := (mat_den w₁).1
    rw [hq₁] at h
    exact_mod_cast h
  have hq₂' : (mat w₂).q = s * 7 ^ 9 := by
    have h := (mat_den w₂).1
    rw [hq₂] at h
    exact_mod_cast h
  have hs' : (2 : ℤ) ≤ s := by
    rcases hs with rfl | rfl <;> norm_num
  exact connector_one_fold_not_letters w₁ w₂ (7 ^ 9) s (by norm_num) hs' hw₁ hw₂ hq₁' hq₂' hA
    ⟨p, hpL, hmp⟩

end ZarembaSeven
