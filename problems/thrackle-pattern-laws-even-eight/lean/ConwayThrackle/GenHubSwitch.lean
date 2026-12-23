import ConwayThrackle.GenAdjPair
import ConwayThrackle.GenRegime

set_option autoImplicit false

/-!
# The adjacent-pair law at the hub-switch paths of a figure-eight

The adjacent-pair law (`adjacent_pair_law`) at a directed path `a → b → c` with all three edges
independent of the cut `r` has the right side `s_b ([s_a = s_b] β(b; a; c) + [s_b = s_c] β(b; c;
a))`, `s_x = sgn(x, r)`. When the crossing of `c` is extreme along `r` the two `β` have closed forms
(`beta_first`, `beta_last`), and the adjacent-pair law reads (`apl_first`, `apl_last`):

* `c` first on `r`: `[a ∥ c ∧ r <_a c ∧ a <_c r] sgn(a, c) = - s_b [s_a = s_b] [a <_r b]`;
* `c` last on `r`: `[a ∥ c ∧ r <_a c ∧ a <_c r] sgn(a, c) = s_b [s_a = s_b] [b <_r a]`.

On a figure-eight (directed cycles `A`, `B` of any lengths `n`, `m`, hub `A.v i₀ = B.v j₀`) the two
paths that switch cycles at the hub, `A_{i₀-2} → A_{i₀-1} → B_{j₀}` (`hub_path`) and `A_{i₀-1} →
B_{j₀} → B_{j₀+1}` (`hub_path'`), are directed paths, so these closed forms hold there
(`hub_switch_first`, `hub_switch_last`, `hub_switch_first'`, `hub_switch_last'`); the other two
hub-switch paths are the same theorems with `A` and `B` exchanged. With `r = A_i` and `c = B_{j₀}`
first on `r` (the cross block first on `A_i`) the first of them couples the self order on `A_i`
(`[A_{i₀-2} <_{A_i} A_{i₀-1}]`) to the cross order on `B_{j₀}` (`[A_{i₀-2} <_{B_{j₀}} A_i]`), which
the alternating sums do not see.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt prv)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

section Extreme

variable (P : Pattern G) {r a b c : E}

omit [DecidableEq V] [DecidableEq E] in
/-- `β` when `c` is crossed first along `r`: `β(b; a; c) = -[a <ᵣ b]`, `β(b; c; a) = 0`. -/
theorem beta_first (hca : P.lt r c a = true) (hcb : P.lt r c b = true) :
    beta P r b a c = -(if P.lt r a b = true then 1 else 0) ∧ beta P r b c a = 0 := by
  have h1 : P.lt r a c = false := lt_asymm P hca
  have h2 : P.lt r b c = false := lt_asymm P hcb
  exact ⟨by simp [beta, h1, hca], by simp [beta, h1, h2]⟩

omit [DecidableEq V] [DecidableEq E] in
/-- `β` when `c` is crossed last along `r`: `β(b; a; c) = [b <ᵣ a]`, `β(b; c; a) = 0`. -/
theorem beta_last (hac : P.lt r a c = true) (hbc : P.lt r b c = true) :
    beta P r b a c = (if P.lt r b a = true then 1 else 0) ∧ beta P r b c a = 0 := by
  have h1 : P.lt r c a = false := lt_asymm P hac
  have h2 : P.lt r c b = false := lt_asymm P hbc
  exact ⟨by simp [beta, h1, hac], by simp [beta, h1, h2]⟩

/-- **The adjacent-pair law with `c` crossed first along `r`.** -/
theorem apl_first (hK : CondK2 P) {u v : V} (ha : G.hd a = u) (hb : G.tl b = u)
    (hb' : G.hd b = v) (hc : G.tl c = v) (ia : G.Indep a r) (ib : G.Indep b r)
    (ic : G.Indep c r) (hac : a ≠ c) (hca : P.lt r c a = true) (hcb : P.lt r c b = true) :
    (if G.Indep a c ∧ P.lt a r c = true ∧ P.lt c a r = true then P.sgn a c else 0) =
      -(P.sgn b r * (if P.sgn a r = P.sgn b r then
        (if P.lt r a b = true then 1 else 0) else 0)) := by
  rw [adjacent_pair_law P hK ha hb hb' hc ia ib ic hac]
  obtain ⟨e1, e2⟩ := beta_first P hca hcb
  rw [e1, e2]
  split_ifs <;> ring

/-- **The adjacent-pair law with `c` crossed last along `r`.** -/
theorem apl_last (hK : CondK2 P) {u v : V} (ha : G.hd a = u) (hb : G.tl b = u)
    (hb' : G.hd b = v) (hc : G.tl c = v) (ia : G.Indep a r) (ib : G.Indep b r)
    (ic : G.Indep c r) (hac : a ≠ c) (hac' : P.lt r a c = true) (hbc : P.lt r b c = true) :
    (if G.Indep a c ∧ P.lt a r c = true ∧ P.lt c a r = true then P.sgn a c else 0) =
      P.sgn b r * (if P.sgn a r = P.sgn b r then
        (if P.lt r b a = true then 1 else 0) else 0) := by
  rw [adjacent_pair_law P hK ha hb hb' hc ia ib ic hac]
  obtain ⟨e1, e2⟩ := beta_last P hac' hbc
  rw [e1, e2]
  split_ifs <;> ring

end Extreme

section Eight

variable {n m : ℕ}

omit [DecidableEq V] [DecidableEq E] in
/-- The hub-switch path `A_{i₀-2} → A_{i₀-1} → B_{j₀}` of a figure-eight is a directed path. -/
theorem hub_path (A : GCycle G n) (hA : Directed A) (B : GCycle G m) (hB : Directed B)
    {i₀ : Fin n} {j₀ : Fin m} (hh : A.v i₀ = B.v j₀) :
    G.hd (A.a (prv (prv i₀))) = A.v (prv i₀) ∧ G.tl (A.a (prv i₀)) = A.v (prv i₀) ∧
      G.hd (A.a (prv i₀)) = B.v j₀ ∧ G.tl (B.a j₀) = B.v j₀ := by
  refine ⟨?_, (hA _).1, ?_, (hB _).1⟩
  · rw [(hA _).2, RankParity.nxt_prv]
  · rw [(hA _).2, RankParity.nxt_prv, hh]

omit [DecidableEq V] [DecidableEq E] in
/-- The hub-switch path `A_{i₀-1} → B_{j₀} → B_{j₀+1}` of a figure-eight is a directed path. -/
theorem hub_path' (A : GCycle G n) (hA : Directed A) (B : GCycle G m) (hB : Directed B)
    {i₀ : Fin n} {j₀ : Fin m} (hh : A.v i₀ = B.v j₀) :
    G.hd (A.a (prv i₀)) = B.v j₀ ∧ G.tl (B.a j₀) = B.v j₀ ∧
      G.hd (B.a j₀) = B.v (nxt j₀) ∧ G.tl (B.a (nxt j₀)) = B.v (nxt j₀) :=
  ⟨by rw [(hA _).2, RankParity.nxt_prv, hh], (hB _).1, (hB _).2, (hB _).1⟩

variable (P : Pattern G) (A : GCycle G n) (B : GCycle G m) {i₀ : Fin n} {j₀ : Fin m} {r : E}

/-- **The adjacent-pair law at the hub switch, `c = B_{j₀}` first on `r`** (path `A_{i₀-2} → A_{i₀-1} →
 B_{j₀}`). -/
theorem hub_switch_first (hK : CondK2 P) (hA : Directed A) (hB : Directed B)
    (hAB : ∀ k t, A.a k ≠ B.a t) (hh : A.v i₀ = B.v j₀)
    (ia : G.Indep (A.a (prv (prv i₀))) r) (ib : G.Indep (A.a (prv i₀)) r)
    (ic : G.Indep (B.a j₀) r) (hca : P.lt r (B.a j₀) (A.a (prv (prv i₀))) = true)
    (hcb : P.lt r (B.a j₀) (A.a (prv i₀)) = true) :
    (if G.Indep (A.a (prv (prv i₀))) (B.a j₀) ∧ P.lt (A.a (prv (prv i₀))) r (B.a j₀) = true ∧
        P.lt (B.a j₀) (A.a (prv (prv i₀))) r = true
      then P.sgn (A.a (prv (prv i₀))) (B.a j₀) else 0) =
      -(P.sgn (A.a (prv i₀)) r *
        (if P.sgn (A.a (prv (prv i₀))) r = P.sgn (A.a (prv i₀)) r then
          (if P.lt r (A.a (prv (prv i₀))) (A.a (prv i₀)) = true then 1 else 0) else 0)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hub_path A hA B hB hh
  exact apl_first P hK h1 h2 h3 h4 ia ib ic (hAB _ _) hca hcb

/-- **The adjacent-pair law at the hub switch, `c = B_{j₀}` last on `r`** (path `A_{i₀-2} → A_{i₀-1} →
 B_{j₀}`). -/
theorem hub_switch_last (hK : CondK2 P) (hA : Directed A) (hB : Directed B)
    (hAB : ∀ k t, A.a k ≠ B.a t) (hh : A.v i₀ = B.v j₀)
    (ia : G.Indep (A.a (prv (prv i₀))) r) (ib : G.Indep (A.a (prv i₀)) r)
    (ic : G.Indep (B.a j₀) r) (hac : P.lt r (A.a (prv (prv i₀))) (B.a j₀) = true)
    (hbc : P.lt r (A.a (prv i₀)) (B.a j₀) = true) :
    (if G.Indep (A.a (prv (prv i₀))) (B.a j₀) ∧ P.lt (A.a (prv (prv i₀))) r (B.a j₀) = true ∧
        P.lt (B.a j₀) (A.a (prv (prv i₀))) r = true
      then P.sgn (A.a (prv (prv i₀))) (B.a j₀) else 0) =
      P.sgn (A.a (prv i₀)) r *
        (if P.sgn (A.a (prv (prv i₀))) r = P.sgn (A.a (prv i₀)) r then
          (if P.lt r (A.a (prv i₀)) (A.a (prv (prv i₀))) = true then 1 else 0) else 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := hub_path A hA B hB hh
  exact apl_last P hK h1 h2 h3 h4 ia ib ic (hAB _ _) hac hbc

/-- **The adjacent-pair law at the hub switch, `c = B_{j₀+1}` first on `r`** (path `A_{i₀-1} → B_{j₀} →
 B_{j₀+1}`). -/
theorem hub_switch_first' (hK : CondK2 P) (hA : Directed A) (hB : Directed B)
    (hAB : ∀ k t, A.a k ≠ B.a t) (hh : A.v i₀ = B.v j₀)
    (ia : G.Indep (A.a (prv i₀)) r) (ib : G.Indep (B.a j₀) r)
    (ic : G.Indep (B.a (nxt j₀)) r) (hca : P.lt r (B.a (nxt j₀)) (A.a (prv i₀)) = true)
    (hcb : P.lt r (B.a (nxt j₀)) (B.a j₀) = true) :
    (if G.Indep (A.a (prv i₀)) (B.a (nxt j₀)) ∧ P.lt (A.a (prv i₀)) r (B.a (nxt j₀)) = true ∧
        P.lt (B.a (nxt j₀)) (A.a (prv i₀)) r = true
      then P.sgn (A.a (prv i₀)) (B.a (nxt j₀)) else 0) =
      -(P.sgn (B.a j₀) r *
        (if P.sgn (A.a (prv i₀)) r = P.sgn (B.a j₀) r then
          (if P.lt r (A.a (prv i₀)) (B.a j₀) = true then 1 else 0) else 0)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hub_path' A hA B hB hh
  exact apl_first P hK h1 h2 h3 h4 ia ib ic (hAB _ _) hca hcb

/-- **The adjacent-pair law at the hub switch, `c = B_{j₀+1}` last on `r`** (path `A_{i₀-1} → B_{j₀} →
 B_{j₀+1}`). -/
theorem hub_switch_last' (hK : CondK2 P) (hA : Directed A) (hB : Directed B)
    (hAB : ∀ k t, A.a k ≠ B.a t) (hh : A.v i₀ = B.v j₀)
    (ia : G.Indep (A.a (prv i₀)) r) (ib : G.Indep (B.a j₀) r)
    (ic : G.Indep (B.a (nxt j₀)) r) (hac : P.lt r (A.a (prv i₀)) (B.a (nxt j₀)) = true)
    (hbc : P.lt r (B.a j₀) (B.a (nxt j₀)) = true) :
    (if G.Indep (A.a (prv i₀)) (B.a (nxt j₀)) ∧ P.lt (A.a (prv i₀)) r (B.a (nxt j₀)) = true ∧
        P.lt (B.a (nxt j₀)) (A.a (prv i₀)) r = true
      then P.sgn (A.a (prv i₀)) (B.a (nxt j₀)) else 0) =
      P.sgn (B.a j₀) r *
        (if P.sgn (A.a (prv i₀)) r = P.sgn (B.a j₀) r then
          (if P.lt r (B.a j₀) (A.a (prv i₀)) = true then 1 else 0) else 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := hub_path' A hA B hB hh
  exact apl_last P hK h1 h2 h3 h4 ia ib ic (hAB _ _) hac hbc

end Eight

end ConwayThrackle.Gen
