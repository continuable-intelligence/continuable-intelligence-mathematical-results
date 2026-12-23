import ConwayThrackle.GenCutSide

set_option autoImplicit false

/-!
# Two exits of one vertex: the window of an exit read through another

The adjacent-pair law (`adjacent_pair_law`, in the names `aplVal`, `aplWin` of GenCutSide) at a
directed path `a → b → c` and a cut `r` independent of the three edges reads `R_r(a, b, c) = W_r(a,
c)`, with `W_r(a, c) = [a ∥ c ∧ r <_a c ∧ a <_c r] sgn(a, c)` (the window of `r`). When the head `v`
of `b` is left by two edges `c`, `c'`, the two instances share `a` and `b`:

* (EXT) `exit_transfer`: `W_r(a, c) - W_r(a, c') = R_r(a, b, c) - R_r(a, b, c')`;
* `aplVal_first_eq`, `aplVal_last_eq`, `aplVal_congr`: `R_r(a, b, c) = R_r(a, b, c')` when along `r`
  the crossings of `c` and `c'` lie in the same gap of `{a, b}` (both first, both last, or the same
  comparisons with `a`, `b` and the same sign against `r`);
* `exit_sign`: in the same gap an active window of `c'` makes the window of `c` active, with `sgn(a,
  c) = sgn(a, c')`;
* `pin_exit_eight`, `pin_of_self_eight`: the reading on a figure-eight (directed cycles `A`, `B`,
  hub `A.v i₀ = B.v j₀`, the hub left by `A_{i₀}` and `B_{j₀}`): at a cut `r` where `A_{i₀}` and
  `B_{j₀}` share the gap of `{B_{j₀-2}, B_{j₀-1}}`, the window of `σ' = sgn(B_{j₀-2}, A_{i₀})` is
  the self window of `(B_{j₀-2}, B_{j₀})`, and an active self window pins `σ' = sgn(B_{j₀-2},
  B_{j₀})`. The mirror (family, `σ`) is the same theorem with the cycles exchanged.

All statements are laws for every pattern with (K2), every pair of exits and every cut; no size
parameter.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt prv)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

section Exit

variable (P : Pattern G) {a b c c' r : E} {u v : V}

/-- **(EXT) Exit transfer.** Two exits `c`, `c'` of the head of `b`: the difference of the windows
 equals the difference of the right sides of the adjacent-pair law. -/
theorem exit_transfer (hK : CondK2 P) (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v)
    (hc : G.tl c = v) (hc' : G.tl c' = v) (ia : G.Indep a r) (ib : G.Indep b r)
    (ic : G.Indep c r) (ic' : G.Indep c' r) (hac : a ≠ c) (hac' : a ≠ c') :
    aplWin P r a c - aplWin P r a c' = aplVal P r a b c - aplVal P r a b c' := by
  rw [aplVal_eq P hK ha hb hb' hc ia ib ic hac, aplVal_eq P hK ha hb hb' hc' ia ib ic' hac']

omit [DecidableEq V] [DecidableEq E] in
/-- Both exits crossed first along `r`: equal right sides. -/
theorem aplVal_first_eq (hca : P.lt r c a = true) (hcb : P.lt r c b = true)
    (hca' : P.lt r c' a = true) (hcb' : P.lt r c' b = true) :
    aplVal P r a b c = aplVal P r a b c' := by
  rw [aplVal_first P hca hcb, aplVal_first P hca' hcb']

omit [DecidableEq V] [DecidableEq E] in
/-- Both exits crossed last along `r`: equal right sides. -/
theorem aplVal_last_eq (hac : P.lt r a c = true) (hbc : P.lt r b c = true)
    (hac' : P.lt r a c' = true) (hbc' : P.lt r b c' = true) :
    aplVal P r a b c = aplVal P r a b c' := by
  rw [aplVal_last P hac hbc, aplVal_last P hac' hbc']

omit [DecidableEq V] [DecidableEq E] in
/-- **Same gap, same sign.** If along `r` the exits `c`, `c'` compare alike with `a` and `b` and have
 the same sign against `r`, the right sides of the adjacent-pair law agree (this covers the middle
 gap). -/
theorem aplVal_congr (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r)
    (ic' : G.Indep c' r) (hca : c ≠ a) (hcb : c ≠ b) (hca' : c' ≠ a) (hcb' : c' ≠ b)
    (h1 : P.lt r c a = P.lt r c' a) (h2 : P.lt r c b = P.lt r c' b)
    (hs : P.sgn c r = P.sgn c' r) :
    aplVal P r a b c = aplVal P r a b c' := by
  have ra := indep_comm.mp ia
  have rb := indep_comm.mp ib
  have rc := indep_comm.mp ic
  have rc' := indep_comm.mp ic'
  have e1 : P.lt r a c = P.lt r a c' := by
    rw [lt_flip P rc ra hca, lt_flip P rc' ra hca', h1]
  have e2 : P.lt r b c = P.lt r b c' := by
    rw [lt_flip P rc rb hcb, lt_flip P rc' rb hcb', h2]
  unfold aplVal beta
  rw [h1, h2, e1, e2, hs]

/-- **Sign corollary.** With equal right sides, an active window of `c'` makes the window of `c`
active, and the two signs agree. -/
theorem exit_sign (hK : CondK2 P) (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v)
    (hc : G.tl c = v) (hc' : G.tl c' = v) (ia : G.Indep a r) (ib : G.Indep b r)
    (ic : G.Indep c r) (ic' : G.Indep c' r) (hac : a ≠ c) (hac' : a ≠ c')
    (hgap : aplVal P r a b c = aplVal P r a b c') (hW : aplWin P r a c' ≠ 0) :
    (G.Indep a c ∧ P.lt a r c = true ∧ P.lt c a r = true) ∧ P.sgn a c = P.sgn a c' := by
  have e := exit_transfer P hK ha hb hb' hc hc' ia ib ic ic' hac hac'
  rw [hgap, sub_self, sub_eq_zero] at e
  have hcond : G.Indep a c ∧ P.lt a r c = true ∧ P.lt c a r = true := by
    by_contra h
    apply hW
    rw [← e]
    unfold aplWin
    rw [if_neg h]
  have hcond' : G.Indep a c' ∧ P.lt a r c' = true ∧ P.lt c' a r = true := by
    by_contra h
    apply hW
    unfold aplWin
    rw [if_neg h]
  have h1 : aplWin P r a c = P.sgn a c := by
    unfold aplWin
    rw [if_pos hcond]
  have h2 : aplWin P r a c' = P.sgn a c' := by
    unfold aplWin
    rw [if_pos hcond']
  exact ⟨hcond, by rw [← h1, ← h2, e]⟩

end Exit

section Eight

variable (P : Pattern G) {n m : ℕ} (A : GCycle G n) (B : GCycle G m) {i₀ : Fin n} {j₀ : Fin m}
  {r : E}

/-- **(EXT) on a figure-eight.** The hub `A.v i₀ = B.v j₀` is left by `A_{i₀}` and `B_{j₀}`; at a cut
 `r` independent of `B_{j₀-2}`, `B_{j₀-1}` and both exits, the window of `σ' = sgn(B_{j₀-2},
 A_{i₀})` minus the self window of `(B_{j₀-2}, B_{j₀})` is the difference of the two right sides of
 the adjacent-pair law. -/
theorem pin_exit_eight (hK : CondK2 P) (hA : Directed A) (hB : Directed B)
    (hh : A.v i₀ = B.v j₀) (ia : G.Indep (B.a (prv (prv j₀))) r)
    (ib : G.Indep (B.a (prv j₀)) r) (ic : G.Indep (A.a i₀) r) (ic' : G.Indep (B.a j₀) r)
    (hac : B.a (prv (prv j₀)) ≠ A.a i₀) (hac' : B.a (prv (prv j₀)) ≠ B.a j₀) :
    aplWin P r (B.a (prv (prv j₀))) (A.a i₀) - aplWin P r (B.a (prv (prv j₀))) (B.a j₀) =
      aplVal P r (B.a (prv (prv j₀))) (B.a (prv j₀)) (A.a i₀)
        - aplVal P r (B.a (prv (prv j₀))) (B.a (prv j₀)) (B.a j₀) := by
  obtain ⟨h1, h2, h3, h4⟩ := hub_path B hB A hA hh.symm
  exact exit_transfer P hK h1 h2 h3 h4 ((hB j₀).1.trans hh.symm) ia ib ic ic' hac hac'

/-- **PIN from the self window.** Where `A_{i₀}` and `B_{j₀}` share the gap of `{B_{j₀-2}, B_{j₀-1}}`
 along the cut `r` (equal right sides of the adjacent-pair law) and the self window of `(B_{j₀-2},
 B_{j₀})` is active at `r`, the window of `σ'` is active at `r` and `σ' = sgn(B_{j₀-2}, A_{i₀}) =
 sgn(B_{j₀-2}, B_{j₀})`. -/
theorem pin_of_self_eight (hK : CondK2 P) (hA : Directed A) (hB : Directed B)
    (hh : A.v i₀ = B.v j₀) (ia : G.Indep (B.a (prv (prv j₀))) r)
    (ib : G.Indep (B.a (prv j₀)) r) (ic : G.Indep (A.a i₀) r) (ic' : G.Indep (B.a j₀) r)
    (hac : B.a (prv (prv j₀)) ≠ A.a i₀) (hac' : B.a (prv (prv j₀)) ≠ B.a j₀)
    (hgap : aplVal P r (B.a (prv (prv j₀))) (B.a (prv j₀)) (A.a i₀)
      = aplVal P r (B.a (prv (prv j₀))) (B.a (prv j₀)) (B.a j₀))
    (hself : aplWin P r (B.a (prv (prv j₀))) (B.a j₀) ≠ 0) :
    (G.Indep (B.a (prv (prv j₀))) (A.a i₀) ∧ P.lt (B.a (prv (prv j₀))) r (A.a i₀) = true ∧
        P.lt (A.a i₀) (B.a (prv (prv j₀))) r = true) ∧
      P.sgn (B.a (prv (prv j₀))) (A.a i₀) = P.sgn (B.a (prv (prv j₀))) (B.a j₀) := by
  obtain ⟨h1, h2, h3, h4⟩ := hub_path B hB A hA hh.symm
  exact exit_sign P hK h1 h2 h3 h4 ((hB j₀).1.trans hh.symm) ia ib ic ic' hac hac' hgap hself

end Eight

end ConwayThrackle.Gen
