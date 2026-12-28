import ZarembaSeven.TranslateTransducer

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The transducer of the translate by `1 / s` on the translate pairs of the odd fold rows.

A translate pair of `fold_translate_iff` at the level `a` has `den p = 7 ^ a`, `den r = s 7 ^ a` and
`b_r = s b_p + ε 7 ^ a`. The reversed words carry the columns `(7 ^ a, b_p)` and `(s 7 ^ a, b_r)`
(`mat_reverse`), so `shiftMat s 1` sends the column of the reversed lower word to `lam` times the
column of the reversed upper word: for `ε = 1` the lower word is `p` and `lam = 1`, for `ε = -1` it
is `r` and `lam = s ^ 2`. The twin `t ++ [k - 1, 1]` of `t ++ [k]` has the same column and the
opposite determinant (`twin_column`), so one of the two has the parity of the lower word and
`translate_run` applies (`translate_pair_run`). Every fold of `7 ^ (2 a + 1)` at the level `a` with
a connector from two to five is read by this transducer (`fold_transducer`).

Decide sites: none. -/

/-- The twin of a word: `t ++ [k - 1, 1]` and `t ++ [k]` have the same first column and opposite
determinants. -/
theorem twin_column (t : List ℕ) (k : ℕ) (hk : 1 ≤ k) :
    (mat (t ++ [k - 1, 1])).q = (mat (t ++ [k])).q ∧
      (mat (t ++ [k - 1, 1])).a = (mat (t ++ [k])).a ∧
      det (mat (t ++ [k - 1, 1])) = -det (mat (t ++ [k])) := by
  have hc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [Nat.cast_sub hk]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [mat_append, mat_append]
    simp only [mat, mul, hc, Nat.cast_one]
    ring
  · rw [mat_append, mat_append]
    simp only [mat, mul, hc, Nat.cast_one]
    ring
  · rw [det_mat, det_mat, List.length_append, List.length_append]
    simp only [List.length_cons, List.length_nil]
    ring

/-- The transducer reads a word `X` into a word `Y` with the column of a given nonempty word
`Y0` of positive letters: `Y` is `Y0` or its twin, whichever has the parity of `X`. -/
theorem run_of_column (n m lam : ℤ) (hn : 1 ≤ n) (hm : 0 ≤ m) (hlam : 0 < lam) (X Y0 : List ℕ)
    (hY0 : Y0 ≠ []) (hpos : ∀ x ∈ Y0, 1 ≤ x) (hq : n * (mat X).q = lam * (mat Y0).q)
    (ha : m * (mat X).q + n * (mat X).a = lam * (mat Y0).a) :
    ∃ Y : List ℕ, (mat Y).q = (mat Y0).q ∧ (mat Y).a = (mat Y0).a ∧
      ∀ U V : List Bool, lrWord true X = U ++ V →
        ∃ O B, Run (shiftMat n m) U O B ∧ det B = n ^ 2 ∧ B.a < B.q ∧ B.b < B.s ∧
          B.q + B.s ≤ n ^ 2 + 1 ∧
          ∃ (c : Bool) (j : ℕ) (Z : List Bool), lrWord true Y ++ List.replicate j c = O ++ Z := by
  obtain ⟨t, k, rfl⟩ : ∃ t k, Y0 = t ++ [k] := by
    cases h : Y0.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.1 h) hY0
    | cons k t' =>
      refine ⟨t'.reverse, k, ?_⟩
      rw [← List.reverse_reverse Y0, h, List.reverse_cons]
  have hk : 1 ≤ k := hpos k (by simp)
  have hX1 := neg_one_pow_eq_or ℤ X.length
  have hY1 := neg_one_pow_eq_or ℤ (t ++ [k]).length
  rw [← det_mat] at hX1 hY1
  by_cases hd : det (mat X) = det (mat (t ++ [k]))
  · exact ⟨t ++ [k], rfl, rfl, fun U V hUV =>
      translate_run n m lam hn hm hlam X _ hq ha hd U V hUV⟩
  · obtain ⟨e1, e2, e3⟩ := twin_column t k hk
    have hd' : det (mat X) = det (mat (t ++ [k - 1, 1])) := by
      rw [e3]
      rcases hX1 with h1 | h1 <;> rcases hY1 with h2 | h2 <;> rw [h1, h2] at hd ⊢ <;>
        first | exact absurd rfl hd | norm_num
    refine ⟨t ++ [k - 1, 1], e1, e2, fun U V hUV => ?_⟩
    exact translate_run n m lam hn hm hlam X _ (by rw [e1]; exact hq) (by rw [e2]; exact ha) hd'
      U V hUV

/-- The transducer of the translate by `1 / s` on a translate pair of the odd fold rows: it reads
the reversed lower word (`p` for `ε = 1`, `r` for `ε = -1`) through states of determinant `s ^ 2`
and writes a word `Y` with the column of the reversed upper word. -/
theorem translate_pair_run (a s : ℕ) (ε : ℤ) (p r : List ℕ) (ha1 : 1 ≤ a) (hs : 1 ≤ s)
    (hp : oddOrb_shapedList p) (hr : oddOrb_shapedList r) (hqp : den p = 7 ^ a)
    (hqr : den r = s * 7 ^ a) (hε : ε = 1 ∨ ε = -1)
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ a) :
    ∃ (X Y : List ℕ) (lam : ℤ),
      ((ε = 1 ∧ X = p.reverse ∧ lam = 1 ∧ (mat Y).q = (mat r).q ∧ (mat Y).a = (mat r).b) ∨
        (ε = -1 ∧ X = r.reverse ∧ lam = (s : ℤ) ^ 2 ∧ (mat Y).q = (mat p).q ∧
          (mat Y).a = (mat p).b)) ∧
      ∀ U V : List Bool, lrWord true X = U ++ V →
        ∃ O B, Run (shiftMat s 1) U O B ∧ det B = (s : ℤ) ^ 2 ∧ B.a < B.q ∧ B.b < B.s ∧
          B.q + B.s ≤ (s : ℤ) ^ 2 + 1 ∧
          ∃ (c : Bool) (j : ℕ) (Z : List Bool), lrWord true Y ++ List.replicate j c = O ++ Z := by
  have h7 : 7 ≤ 7 ^ a := by
    calc 7 = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
  have hpq : (mat p).q = 7 ^ a := by rw [(mat_den p).1, hqp]; push_cast; ring
  have hrq : (mat r).q = (s : ℤ) * 7 ^ a := by rw [(mat_den r).1, hqr]; push_cast; ring
  have pos : ∀ {w : List ℕ}, oddOrb_shapedList w → ∀ x ∈ w.reverse, 1 ≤ x := by
    intro w hw x hx
    obtain ⟨_, _, _, lw⟩ := hw
    exact (lw x (List.mem_reverse.1 hx)).1
  have ne : ∀ {w : List ℕ} {c : ℕ}, 1 ≤ c → den w = c * 7 ^ a → w.reverse ≠ [] := by
    intro w c hc hw h
    rw [List.reverse_eq_nil_iff] at h
    subst h
    have : 7 ^ a ≤ c * 7 ^ a := Nat.le_mul_of_pos_left _ hc
    simp only [den] at hw
    omega
  have hsZ : (1 : ℤ) ≤ s := by exact_mod_cast hs
  rcases hε with rfl | rfl
  · obtain ⟨Y, e1, e2, hrun⟩ := run_of_column s 1 1 hsZ zero_le_one one_pos p.reverse r.reverse
      (ne hs hqr) (pos hr)
      (by rw [mat_reverse, mat_reverse]; simp only [tr]; rw [hpq, hrq]; ring)
      (by rw [mat_reverse, mat_reverse]; simp only [tr]; rw [hpq, hb]; ring)
    refine ⟨p.reverse, Y, 1, Or.inl ⟨rfl, rfl, rfl, ?_, ?_⟩, hrun⟩
    · rw [e1, mat_reverse]; rfl
    · rw [e2, mat_reverse]; rfl
  · obtain ⟨Y, e1, e2, hrun⟩ := run_of_column s 1 ((s : ℤ) ^ 2) hsZ zero_le_one (by positivity)
      r.reverse p.reverse (ne le_rfl (by rw [hqp, one_mul])) (pos hp)
      (by rw [mat_reverse, mat_reverse]; simp only [tr]; rw [hpq, hrq]; ring)
      (by rw [mat_reverse, mat_reverse]; simp only [tr]; rw [hrq, hb]; ring)
    refine ⟨r.reverse, Y, (s : ℤ) ^ 2, Or.inr ⟨rfl, rfl, rfl, ?_, ?_⟩, hrun⟩
    · rw [e1, mat_reverse]; rfl
    · rw [e2, mat_reverse]; rfl

/-- Every fold of `7 ^ (2 a + 1)` at the level `a ≥ 1` with a connector from two to five carries a
translate pair whose reversed upper word is written by the transducer of `1 / s` from the reversed
lower word, letter by letter, through states of determinant `s ^ 2`. -/
theorem fold_transducer (a : ℕ) (ha1 : 1 ≤ a)
    (h : ∃ (u v : List ℕ) (su sv x : ℕ), oddOrb_shapedList u ∧ oddOrb_shapedList v ∧
      den u = su * 7 ^ a ∧ den v = sv * 7 ^ a ∧ 2 ≤ x ∧ x ≤ 5 ∧
      (junctionMat (mat u) (x : ℤ) (-1) (mat v)).q = 7 ^ (2 * a + 1)) :
    ∃ (p r : List ℕ) (s : ℕ) (ε : ℤ), oddOrb_shapedList p ∧ oddOrb_shapedList r ∧
      den p = 7 ^ a ∧ den r = s * 7 ^ a ∧ 2 ≤ s ∧ s ≤ 4 ∧ (ε = 1 ∨ ε = -1) ∧
      (mat r).b = s * (mat p).b + ε * 7 ^ a ∧
      ∃ (X Y : List ℕ) (lam : ℤ),
        ((ε = 1 ∧ X = p.reverse ∧ lam = 1 ∧ (mat Y).q = (mat r).q ∧ (mat Y).a = (mat r).b) ∨
          (ε = -1 ∧ X = r.reverse ∧ lam = (s : ℤ) ^ 2 ∧ (mat Y).q = (mat p).q ∧
            (mat Y).a = (mat p).b)) ∧
        ∀ U V : List Bool, lrWord true X = U ++ V →
          ∃ O B, Run (shiftMat s 1) U O B ∧ det B = (s : ℤ) ^ 2 ∧ B.a < B.q ∧ B.b < B.s ∧
            B.q + B.s ≤ (s : ℤ) ^ 2 + 1 ∧
            ∃ (c : Bool) (j : ℕ) (Z : List Bool), lrWord true Y ++ List.replicate j c = O ++ Z := by
  obtain ⟨p, r, s, ε, hp, hr, hqp, hqr, hs2, hs4, hε, hb⟩ := (fold_translate_iff a).1 h
  exact ⟨p, r, s, ε, hp, hr, hqp, hqr, hs2, hs4, hε, hb,
    translate_pair_run a s ε p r ha1 (by omega) hp hr hqp hqr hε hb⟩

end ZarembaSeven
