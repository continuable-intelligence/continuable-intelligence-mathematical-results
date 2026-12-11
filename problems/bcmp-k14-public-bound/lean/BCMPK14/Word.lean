import BCMPK14.Statement

/-!
# The public bound of a word

The bound `λ(w)` of `H_s^pub` (`pubBound`) changes, when one letter is appended, only by the pair
that this letter completes.

* `pubBound_append_pair`, `pubBound_append_noPair`: `λ(u a d)` is the level of the pair `a d` if
  `a d` is a pair, and `λ(u a)` otherwise; `λ(d) = λ(ε)`.
* `lambda_change` (Lemma 7 (a) of the note): if `λ(w d) ≠ λ(w)`, then `w = u c_{2k−1}`,
  `d ∈ {c_{2k}, c_1}` and `λ(w d) = k`.
* `lambda_rise_public` (Lemma 7 (b) of the note): if `λ(w d) > λ(w)`, then `w = u c_{2k−1}` with
  `k ≥ 2` (the index `k.val ≥ 1`), `λ(u) = λ(w) < k` and `λ(w d) = k`. So the letter `c_{2k−1}`
  was appended at a node whose bound is below `k`.
-/

set_option autoImplicit false

namespace BCMPK14

open BCMP

variable {s : ℕ}

theorem pairLevel_req_ans (j : Fin s) : pairLevel (reqDir j) (ansDir j) = some j := by
  unfold pairLevel
  rw [if_pos (by simp [reqDir, ansDir])]
  congr 1
  exact Fin.ext (by simp [reqDir])

theorem pairLevel_req_first (j : Fin s) : pairLevel (reqDir j) (firstDir j) = some j := by
  unfold pairLevel
  rw [if_pos (by simp [reqDir, firstDir])]
  congr 1
  exact Fin.ext (by simp [reqDir])

/-- A pair of level `k` is `c_{2k−1}` followed by `c_{2k}` or `c_1`. -/
theorem pairLevel_eq_some {a b : Fin (2 * s)} {k : Fin s} (h : pairLevel a b = some k) :
    a = reqDir k ∧ (b = ansDir k ∨ b.val = 0) := by
  unfold pairLevel at h
  split_ifs at h with hc
  obtain ⟨h1, h2⟩ := hc
  have hk := (Option.some_inj.mp h).symm
  subst hk
  refine ⟨Fin.ext (by simp [reqDir]; omega), ?_⟩
  rcases h2 with h2 | h2
  · exact Or.inl (Fin.ext (by simp [ansDir]; omega))
  · exact Or.inr h2

/-- A request letter of a level other than the first one completes no pair. -/
theorem pairLevel_req_right (a : Fin (2 * s)) {k : Fin s} (hk : k.val ≠ 0) :
    pairLevel a (reqDir k) = none := by
  unfold pairLevel
  rw [if_neg]
  rintro ⟨h1, h2⟩
  simp only [reqDir] at h2
  omega

variable {hs : 0 < s}

theorem pubBound_append_last (u : List (Fin (2 * s))) (a d : Fin (2 * s)) :
    pubBound s hs (u ++ [a] ++ [d]) = (pairLevel a d).getD (pubBound s hs (u ++ [a])) := by
  unfold pubBound
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  rcases hp : pairLevel a d with _ | k <;> simp [lastPairRev, hp]

/-- `λ(u a d)` is the level of the pair `a d`. -/
theorem pubBound_append_pair {u : List (Fin (2 * s))} {a d : Fin (2 * s)} {k : Fin s}
    (h : pairLevel a d = some k) : pubBound s hs (u ++ [a] ++ [d]) = k := by
  rw [pubBound_append_last, h]
  rfl

/-- `λ(u a d) = λ(u a)` when `a d` is no pair. -/
theorem pubBound_append_noPair {u : List (Fin (2 * s))} {a d : Fin (2 * s)}
    (h : pairLevel a d = none) : pubBound s hs (u ++ [a] ++ [d]) = pubBound s hs (u ++ [a]) := by
  rw [pubBound_append_last, h]
  rfl

theorem pubBound_single (d : Fin (2 * s)) : pubBound s hs [d] = pubBound s hs [] := rfl

/-- Lemma 7 (a) of the note: the bound changes only when the appended letter completes a pair,
and then it becomes the level of that pair. -/
theorem lambda_change {w : List (Fin (2 * s))} {d : Fin (2 * s)}
    (h : pubBound s hs (w ++ [d]) ≠ pubBound s hs w) :
    ∃ (u : List (Fin (2 * s))) (k : Fin s), w = u ++ [reqDir k] ∧
      (d = ansDir k ∨ d.val = 0) ∧ pubBound s hs (w ++ [d]) = k := by
  rcases List.eq_nil_or_concat w with rfl | ⟨u, a, rfl⟩
  · exact absurd (pubBound_single d) h
  · rw [List.concat_eq_append] at h ⊢
    rcases hp : pairLevel a d with _ | k
    · exact absurd (pubBound_append_noPair hp) h
    · obtain ⟨ha, hd⟩ := pairLevel_eq_some hp
      exact ⟨u, k, by rw [ha], hd, pubBound_append_pair hp⟩

/-- Lemma 7 (b) of the note: a rise of the bound is an answer to a request `c_{2k−1}` of a level
`k ≥ 2` appended at a node whose bound is below `k`. -/
theorem lambda_rise_public {w : List (Fin (2 * s))} {d : Fin (2 * s)}
    (h : pubBound s hs w < pubBound s hs (w ++ [d])) :
    ∃ (u : List (Fin (2 * s))) (k : Fin s), w = u ++ [reqDir k] ∧ 0 < k.val ∧
      pubBound s hs u = pubBound s hs w ∧ pubBound s hs w < k ∧
      pubBound s hs (w ++ [d]) = k := by
  obtain ⟨u, k, rfl, -, hk⟩ := lambda_change (ne_of_gt h)
  rw [hk] at h
  have hk0 : 0 < k.val := by
    have : (pubBound s hs (u ++ [reqDir k])).val < k.val := h
    omega
  refine ⟨u, k, rfl, hk0, ?_, h, hk⟩
  rcases List.eq_nil_or_concat u with rfl | ⟨v, a, rfl⟩
  · exact (pubBound_single _).symm
  · rw [List.concat_eq_append]
    exact (pubBound_append_noPair (pairLevel_req_right a (Nat.pos_iff_ne_zero.mp hk0))).symm

end BCMPK14
