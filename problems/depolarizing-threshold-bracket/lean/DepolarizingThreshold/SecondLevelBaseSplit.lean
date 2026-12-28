import DepolarizingThreshold.SecondLevelBaseChecker

/-! The tables of a pair of columns computed in pieces of rows.

The tables of a pair of columns are a left fold over the rows of the first column
(`pairTablesW`), so the fold over a concatenation is the fold over the second part started from
the tables of the first part (`pairTablesW_append`). Rows taken in consecutive pieces
`drop s`, `take n` therefore give the tables of the whole column from stated intermediate tables
(`pairTablesW_drop_step`), and an entry whose tables are reached by such a chain passes the
entries check (`entries_single_ok`).
-/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem pairTablesW_append (w : ℕ → ℕ) (v : SixColumn) :
    ∀ (t : List (ℕ × ℤ) × List (ℕ × ℤ)) (u₁ u₂ : SixColumn),
      pairTablesW w v t (u₁ ++ u₂) = pairTablesW w v (pairTablesW w v t u₁) u₂
  | _, [], _ => rfl
  | t, (a, x) :: l, u₂ => by
    simp only [List.cons_append, pairTablesW]
    exact pairTablesW_append w v _ l u₂

/-- One piece of rows: the tables from `t` over the rows `[s, s + n)` are `t'`, so the tables over
the rows from `s` on are those from `t'` over the rows from `s + n` on. -/
theorem pairTablesW_drop_step {w : ℕ → ℕ} {v u : SixColumn} {s n : ℕ}
    {t t' : List (ℕ × ℤ) × List (ℕ × ℤ)} (s' : ℕ) (hs : s + n = s')
    (h : pairTablesW w v t ((u.drop s).take n) = t') :
    pairTablesW w v t (u.drop s) = pairTablesW w v t' (u.drop s') := by
  rw [← List.take_append_drop n (u.drop s), pairTablesW_append, h, List.drop_drop]
  subst hs
  congr 2

/-- An entry whose tables are those of its pair of columns passes the entries check. -/
theorem entries_single_ok {w : ℕ → ℕ} {cols : List SixColumn} {i j : ℕ}
    {T : List (ℕ × ℤ) × List (ℕ × ℤ)}
    (h : pairTablesW w (cols.getD j []) ([], []) ((cols.getD i []).drop 0) = T) :
    [(i, j, T.1, T.2)].all (entryOkW w cols) = true := by
  rw [List.drop_zero] at h
  have h2 : entryOkW w cols (i, j, T.1, T.2) = true := by
    change (decide ((pairTablesW w (cols.getD j []) ([], []) (cols.getD i [])).1 = T.1) &&
      decide ((pairTablesW w (cols.getD j []) ([], []) (cols.getD i [])).2 = T.2)) = true
    rw [h]
    simp
  simp [h2]

end DepolarizingThreshold
