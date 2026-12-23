import ConwayThrackle.GenHubSwitch

set_option autoImplicit false

/-!
# The cut-side law of the adjacent-pair law

The adjacent-pair law (`adjacent_pair_law`) at a directed path `a → b → c` (all three edges
independent of the cut `r`) equates the right side `R(r) = s_b ([s_a = s_b] β(b; a; c) + [s_b = s_c]
β(b; c; a))` (`aplVal`, `s_x = sgn(x, r)`) with the left side `W(r) = [a ∥ c ∧ r <_a c ∧ a <_c r]
sgn(a, c)` (`aplWin`): `sgn(a, c)` on the window of cuts crossed on `a` before `c` and on `c` after
`a`, `0` off it. Read at two cuts `r`, `r'`:

* (CSL) `cut_side_law`: `R(r) - R(r') = W(r) - W(r')`, for any two cuts, whatever their sides;
* (CSL-0) `cut_side_outside`: cuts off the window (after `c` along `a`, or before `a` along `c`) all
  give `R = 0`, also when they lie on different sides of `a` or of `c`; the cut transfer
  `apl_cut_transfer` (GenBlock) needs the same sides of both;
* (CSL-a) `cut_cross_a`: one transition across `a` along `c` changes `R` by `[a ∥ c ∧ r <_a c]
  sgn(a, c)`; (CSL-c) `cut_cross_c`: the same across `c` along `a`;
* (CSL-J) `cut_jump_a`, `cut_jump_c`: inside `Bef_a(c)` (resp. `Aft_c(a)`) a transition forces `R(r)
  ≠ R(r')`;
* (CSL-H) `aplVal_first`, `aplVal_last`, `cut_side_first_first`, `cut_side_first_last`,
  `cut_side_last_first`, `cut_side_last_last`: where `c` is extreme on the cuts the closed forms of
  GenHubSwitch enter;

All statements are laws for every pattern with (K2) and every pair of cuts; no size parameter.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt prv)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- The right side of the adjacent-pair law at the cut `r` for the path `a → b → c`. -/
def aplVal (P : Pattern G) (r a b c : E) : ℤ :=
  P.sgn b r * ((if P.sgn a r = P.sgn b r then beta P r b a c else 0) +
    (if P.sgn b r = P.sgn c r then beta P r b c a else 0))

/-- The left side of the adjacent-pair law at the cut `r`: `sgn(a, c)` on the window, `0` off it. -/
def aplWin (P : Pattern G) (r a c : E) : ℤ :=
  if G.Indep a c ∧ P.lt a r c = true ∧ P.lt c a r = true then P.sgn a c else 0

section CSL

variable (P : Pattern G) {a b c r r' : E} {u v : V}

/-- The adjacent-pair law in the names of this module. -/
theorem aplVal_eq (hK : CondK2 P) (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v)
    (hc : G.tl c = v) (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r) (hac : a ≠ c) :
    aplVal P r a b c = aplWin P r a c :=
  (adjacent_pair_law P hK ha hb hb' hc ia ib ic hac).symm

/-- Off the window the left side vanishes. -/
theorem aplWin_off (h : P.lt a r c = false ∨ P.lt c a r = false) : aplWin P r a c = 0 := by
  unfold aplWin
  rw [if_neg]
  rintro ⟨-, h1, h2⟩
  rcases h with h | h
  · rw [h] at h1; exact Bool.false_ne_true h1
  · rw [h] at h2; exact Bool.false_ne_true h2

/-- **(CSL) The cut-side law.** For two cuts `r`, `r'` with no condition on their sides,
`R(r) - R(r') = W(r) - W(r')`. -/
theorem cut_side_law (hK : CondK2 P) (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v)
    (hc : G.tl c = v) (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r)
    (ia' : G.Indep a r') (ib' : G.Indep b r') (ic' : G.Indep c r') (hac : a ≠ c) :
    aplVal P r a b c - aplVal P r' a b c = aplWin P r a c - aplWin P r' a c := by
  rw [aplVal_eq P hK ha hb hb' hc ia ib ic hac, aplVal_eq P hK ha hb hb' hc ia' ib' ic' hac]

/-- **(CSL-0) Transfer across `a` or `c` off the window.** Two cuts, each after `c` along `a` or
before `a` along `c`, give `R = 0` at both, whatever sides of `a` and `c` they lie on. -/
theorem cut_side_outside (hK : CondK2 P) (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v)
    (hc : G.tl c = v) (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r)
    (ia' : G.Indep a r') (ib' : G.Indep b r') (ic' : G.Indep c r') (hac : a ≠ c)
    (h : P.lt a r c = false ∨ P.lt c a r = false)
    (h' : P.lt a r' c = false ∨ P.lt c a r' = false) :
    aplVal P r a b c = aplVal P r' a b c ∧ aplVal P r' a b c = 0 := by
  rw [aplVal_eq P hK ha hb hb' hc ia ib ic hac, aplVal_eq P hK ha hb hb' hc ia' ib' ic' hac,
    aplWin_off P h, aplWin_off P h']
  exact ⟨rfl, rfl⟩

/-- **(CSL-a) One transition across `a` along `c`.** -/
theorem cut_cross_a (hK : CondK2 P) (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v)
    (hc : G.tl c = v) (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r)
    (ia' : G.Indep a r') (ib' : G.Indep b r') (ic' : G.Indep c r') (hac : a ≠ c)
    (h1 : P.lt a r c = P.lt a r' c) (h2 : P.lt c a r = false) (h3 : P.lt c a r' = true) :
    aplVal P r' a b c - aplVal P r a b c =
      if G.Indep a c ∧ P.lt a r c = true then P.sgn a c else 0 := by
  rw [aplVal_eq P hK ha hb hb' hc ia ib ic hac, aplVal_eq P hK ha hb hb' hc ia' ib' ic' hac]
  unfold aplWin
  rw [← h1, h2, h3]
  by_cases hi : G.Indep a c ∧ P.lt a r c = true
  · rw [if_pos ⟨hi.1, hi.2, rfl⟩, if_neg (fun h => Bool.false_ne_true h.2.2), if_pos hi, sub_zero]
  · rw [if_neg (fun h => hi ⟨h.1, h.2.1⟩), if_neg (fun h => Bool.false_ne_true h.2.2),
      if_neg hi, sub_zero]

/-- **(CSL-c) One transition across `c` along `a`.** -/
theorem cut_cross_c (hK : CondK2 P) (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v)
    (hc : G.tl c = v) (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r)
    (ia' : G.Indep a r') (ib' : G.Indep b r') (ic' : G.Indep c r') (hac : a ≠ c)
    (h1 : P.lt c a r = P.lt c a r') (h2 : P.lt a r c = true) (h3 : P.lt a r' c = false) :
    aplVal P r a b c - aplVal P r' a b c =
      if G.Indep a c ∧ P.lt c a r = true then P.sgn a c else 0 := by
  rw [aplVal_eq P hK ha hb hb' hc ia ib ic hac, aplVal_eq P hK ha hb hb' hc ia' ib' ic' hac]
  unfold aplWin
  rw [← h1, h2, h3]
  by_cases hi : G.Indep a c ∧ P.lt c a r = true
  · rw [if_pos ⟨hi.1, rfl, hi.2⟩, if_neg (fun h => Bool.false_ne_true h.2.1), if_pos hi, sub_zero]
  · rw [if_neg (fun h => hi ⟨h.1, h.2.2⟩), if_neg (fun h => Bool.false_ne_true h.2.1),
      if_neg hi, sub_zero]

/-- **(CSL-J) A transition across `a` inside `Bef_a(c)` forces a jump of `R`.** -/
theorem cut_jump_a (hK : CondK2 P) (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v)
    (hc : G.tl c = v) (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r)
    (ia' : G.Indep a r') (ib' : G.Indep b r') (ic' : G.Indep c r') (iac : G.Indep a c)
    (h1 : P.lt a r c = true) (h1' : P.lt a r' c = true) (h2 : P.lt c a r ≠ P.lt c a r') :
    aplVal P r a b c ≠ aplVal P r' a b c := by
  intro heq
  have k := cut_side_law P hK ha hb hb' hc ia ib ic ia' ib' ic' iac.1
  rw [heq, sub_self] at k
  unfold aplWin at k
  rcases P.sgn_unit a c iac with s | s <;>
    cases x : P.lt c a r <;> cases y : P.lt c a r' <;> simp_all

/-- **(CSL-J) A transition across `c` inside `Aft_c(a)` forces a jump of `R`.** -/
theorem cut_jump_c (hK : CondK2 P) (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v)
    (hc : G.tl c = v) (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r)
    (ia' : G.Indep a r') (ib' : G.Indep b r') (ic' : G.Indep c r') (iac : G.Indep a c)
    (h1 : P.lt c a r = true) (h1' : P.lt c a r' = true) (h2 : P.lt a r c ≠ P.lt a r' c) :
    aplVal P r a b c ≠ aplVal P r' a b c := by
  intro heq
  have k := cut_side_law P hK ha hb hb' hc ia ib ic ia' ib' ic' iac.1
  rw [heq, sub_self] at k
  unfold aplWin at k
  rcases P.sgn_unit a c iac with s | s <;>
    cases x : P.lt a r c <;> cases y : P.lt a r' c <;> simp_all

end CSL

section Extreme

variable (P : Pattern G) {a b c r r' : E} {u v : V}

/-- The closed form of `R(r)` when `c` is crossed first along `r`. -/
def firstVal (P : Pattern G) (r a b : E) : ℤ :=
  -(P.sgn b r * (if P.sgn a r = P.sgn b r then (if P.lt r a b = true then 1 else 0) else 0))

/-- The closed form of `R(r)` when `c` is crossed last along `r`. -/
def lastVal (P : Pattern G) (r a b : E) : ℤ :=
  P.sgn b r * (if P.sgn a r = P.sgn b r then (if P.lt r b a = true then 1 else 0) else 0)

omit [DecidableEq V] [DecidableEq E] in
/-- `R(r)` with `c` first on `r`. -/
theorem aplVal_first (hca : P.lt r c a = true) (hcb : P.lt r c b = true) :
    aplVal P r a b c = firstVal P r a b := by
  obtain ⟨e1, e2⟩ := beta_first P hca hcb
  unfold aplVal firstVal
  rw [e1, e2]
  split_ifs <;> ring

omit [DecidableEq V] [DecidableEq E] in
/-- `R(r)` with `c` last on `r`. -/
theorem aplVal_last (hac : P.lt r a c = true) (hbc : P.lt r b c = true) :
    aplVal P r a b c = lastVal P r a b := by
  obtain ⟨e1, e2⟩ := beta_last P hac hbc
  unfold aplVal lastVal
  rw [e1, e2]
  split_ifs <;> ring

/-- **(CSL-H)** `c` first on both cuts. -/
theorem cut_side_first_first (hK : CondK2 P) (ha : G.hd a = u) (hb : G.tl b = u)
    (hb' : G.hd b = v) (hc : G.tl c = v) (ia : G.Indep a r) (ib : G.Indep b r)
    (ic : G.Indep c r) (ia' : G.Indep a r') (ib' : G.Indep b r') (ic' : G.Indep c r')
    (hac : a ≠ c) (hca : P.lt r c a = true) (hcb : P.lt r c b = true)
    (hca' : P.lt r' c a = true) (hcb' : P.lt r' c b = true) :
    firstVal P r a b - firstVal P r' a b = aplWin P r a c - aplWin P r' a c := by
  rw [← aplVal_first P hca hcb, ← aplVal_first P hca' hcb']
  exact cut_side_law P hK ha hb hb' hc ia ib ic ia' ib' ic' hac

/-- **(CSL-H)** `c` first on `r`, last on `r'`. -/
theorem cut_side_first_last (hK : CondK2 P) (ha : G.hd a = u) (hb : G.tl b = u)
    (hb' : G.hd b = v) (hc : G.tl c = v) (ia : G.Indep a r) (ib : G.Indep b r)
    (ic : G.Indep c r) (ia' : G.Indep a r') (ib' : G.Indep b r') (ic' : G.Indep c r')
    (hac : a ≠ c) (hca : P.lt r c a = true) (hcb : P.lt r c b = true)
    (hac' : P.lt r' a c = true) (hbc' : P.lt r' b c = true) :
    firstVal P r a b - lastVal P r' a b = aplWin P r a c - aplWin P r' a c := by
  rw [← aplVal_first P hca hcb, ← aplVal_last P hac' hbc']
  exact cut_side_law P hK ha hb hb' hc ia ib ic ia' ib' ic' hac

/-- **(CSL-H)** `c` last on `r`, first on `r'`. -/
theorem cut_side_last_first (hK : CondK2 P) (ha : G.hd a = u) (hb : G.tl b = u)
    (hb' : G.hd b = v) (hc : G.tl c = v) (ia : G.Indep a r) (ib : G.Indep b r)
    (ic : G.Indep c r) (ia' : G.Indep a r') (ib' : G.Indep b r') (ic' : G.Indep c r')
    (hac : a ≠ c) (hac0 : P.lt r a c = true) (hbc : P.lt r b c = true)
    (hca' : P.lt r' c a = true) (hcb' : P.lt r' c b = true) :
    lastVal P r a b - firstVal P r' a b = aplWin P r a c - aplWin P r' a c := by
  rw [← aplVal_last P hac0 hbc, ← aplVal_first P hca' hcb']
  exact cut_side_law P hK ha hb hb' hc ia ib ic ia' ib' ic' hac

/-- **(CSL-H)** `c` last on both cuts. -/
theorem cut_side_last_last (hK : CondK2 P) (ha : G.hd a = u) (hb : G.tl b = u)
    (hb' : G.hd b = v) (hc : G.tl c = v) (ia : G.Indep a r) (ib : G.Indep b r)
    (ic : G.Indep c r) (ia' : G.Indep a r') (ib' : G.Indep b r') (ic' : G.Indep c r')
    (hac : a ≠ c) (hac0 : P.lt r a c = true) (hbc : P.lt r b c = true)
    (hac' : P.lt r' a c = true) (hbc' : P.lt r' b c = true) :
    lastVal P r a b - lastVal P r' a b = aplWin P r a c - aplWin P r' a c := by
  rw [← aplVal_last P hac0 hbc, ← aplVal_last P hac' hbc']
  exact cut_side_law P hK ha hb hb' hc ia ib ic ia' ib' ic' hac

end Extreme

section Cycle

variable (P : Pattern G) {n : ℕ} {r r' : E}

theorem cycle_cut_side (hK : CondK2 P) (A : GCycle G n) (hA : Directed A) (hn : 3 ≤ n)
    (x : Fin n) (ia : G.Indep (A.a (prv x)) r) (ib : G.Indep (A.a x) r)
    (ic : G.Indep (A.a (nxt x)) r) (ia' : G.Indep (A.a (prv x)) r')
    (ib' : G.Indep (A.a x) r') (ic' : G.Indep (A.a (nxt x)) r') :
    aplVal P r (A.a (prv x)) (A.a x) (A.a (nxt x)) -
        aplVal P r' (A.a (prv x)) (A.a x) (A.a (nxt x)) =
      aplWin P r (A.a (prv x)) (A.a (nxt x)) - aplWin P r' (A.a (prv x)) (A.a (nxt x)) := by
  have hac : A.a (prv x) ≠ A.a (nxt x) := by
    intro h
    have e := A.a_inj hn h
    apply nxt_nxt_ne hn (prv x)
    rw [RankParity.nxt_prv, ← e]
  have ha : G.hd (A.a (prv x)) = A.v x := by rw [(hA _).2, RankParity.nxt_prv]
  exact cut_side_law P hK ha (hA x).1 (hA x).2 (hA (nxt x)).1 ia ib ic ia' ib' ic' hac

end Cycle

end ConwayThrackle.Gen
