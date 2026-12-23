import ConwayThrackle.GenBlock
import ConwayThrackle.GenCutSide

set_option autoImplicit false

/-!
* `two_read` (any graph, any two edge families): at a directed path `a → b → c` with `a, c ∈ S` and
  a cut `r ∈ T`, the adjacent-pair law and BT1 (`block_side'`) give `R_r(a, b, c) = [r <_a c] [a <_c
  r₀] sgn(a, c)` for every `T`-edge `r₀` independent of `c`; the side factor is read at `r₀` instead
  of `r`;
* `hub_read`: on a figure-eight with directed `B` and a block table, the hub self path `B_{j₀-1} →
  B_{j₀} → B_{j₀+1}` cut by `A_x` has `R_{A_x} = [A_x <_{B_{j₀-1}} B_{j₀+1}] [B_{j₀-1} <_{B_{j₀+1}}
  A_y] sgn(B_{j₀-1}, B_{j₀+1})` for every `A_y` independent of `B_{j₀+1}`, in particular for the
  exit `A_y = A_{i₀}` that the hub path `(B_{j₀-2}, B_{j₀-1}, A_{i₀}; B_{j₀+1})` reads;
* `zero_gap`: where the right side `R_r(a, b, c)` of the adjacent-pair law vanishes and `b <_r c`,
  either `c` is last on `r` and `¬(s_a = s_b ∧ b <_r a)`, or `b <_r c <_r a` and `s_b ≠ s_c` (`s_x =
  sgn(x, r)`); read at the hub path with `r = B_{j₀+1}` this is the gap of `A_{i₀}` behind
  `B_{j₀-1}` in which the hub-path right side vanishes;
* `hub_two_read`: the two together on the eight: a vanishing hub-path right side at the cut
  `B_{j₀+1}` and a nonzero hub self value at some `A_x` put `A_{i₀}` behind `B_{j₀-1}` along
  `B_{j₀+1}` in one of the two gaps of `zero_gap`, and the hub self value is `sgn(B_{j₀-1},
  B_{j₀+1})` at that cut.

All statements are laws for every pattern with (K2) and every block table; no size parameter.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt prv)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

section Read

variable (P : Pattern G) {a b c r r₀ : E} {u v : V}

/-- **Two readings at one cut.** On a block table (`Block P S T`), for a directed path `a → b → c` with
 `a, c ∈ S` and a cut `r ∈ T`, the right side of the adjacent-pair law is the window read with the
 side of `a` along `c` taken at any other `T`-edge `r₀` independent of `c`. -/
theorem two_read (hK : CondK2 P) {S T : E → Prop} (hB : Block P S T)
    (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v) (hc : G.tl c = v)
    (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r) (hac : a ≠ c)
    (sa : S a) (sc : S c) (tr : T r) (tr₀ : T r₀) (ic₀ : G.Indep c r₀) (iac : G.Indep a c)
    (hr₀ : r₀ ≠ a) :
    aplVal P r a b c =
      if P.lt a r c = true ∧ P.lt c a r₀ = true then P.sgn a c else 0 := by
  rw [aplVal_eq P hK ha hb hb' hc ia ib ic hac]
  have hs : P.lt c a r = P.lt c a r₀ :=
    block_side' P hB sc tr tr₀ sa ic ic₀ (indep_comm.mp iac) (fun h => ia.1 h.symm) hr₀
  unfold aplWin
  rw [hs]
  by_cases h : P.lt a r c = true ∧ P.lt c a r₀ = true
  · rw [if_pos ⟨iac, h⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.2), if_neg h]

omit [DecidableEq V] [DecidableEq E] in
/-- ** The gaps of a vanishing right side.** If `R_r(a, b, c) = 0` and `b <_r c`, then either `c` is
 last and `¬(s_a = s_b ∧ b <_r a)`, or `c` lies between `b` and `a` and `s_b ≠ s_c`. -/
theorem zero_gap (ia : G.Indep a r) (ib : G.Indep b r) (hac : a ≠ c) (ica : G.Indep c r)
    (hbc : P.lt r b c = true) (h0 : aplVal P r a b c = 0) :
    (P.lt r a c = true ∧ ¬ (P.sgn a r = P.sgn b r ∧ P.lt r b a = true)) ∨
      (P.lt r c a = true ∧ P.sgn b r ≠ P.sgn c r) := by
  have hsb : P.sgn b r ≠ 0 := by
    rcases P.sgn_unit b r ib with h | h <;> rw [h] <;> norm_num
  by_cases hl : P.lt r a c = true
  · left
    refine ⟨hl, ?_⟩
    rintro ⟨h1, h2⟩
    rw [aplVal_last P hl hbc] at h0
    unfold lastVal at h0
    rw [if_pos h1, if_pos h2, mul_one] at h0
    exact hsb h0
  · right
    have hca : P.lt r c a = true := by
      rcases P.lt_total r c a (indep_comm.mp ica) (indep_comm.mp ia) (Ne.symm hac) with h | h
      · exact h
      · exact absurd h hl
    refine ⟨hca, ?_⟩
    intro hs
    have hba : P.lt r b a = true := P.lt_trans r b c a hbc hca
    have hab : P.lt r a b = false := lt_asymm P hba
    have hac' : P.lt r a c = false := lt_asymm P hca
    have hcb : P.lt r c b = false := lt_asymm P hbc
    have e1 : beta P r b a c = 0 := by simp [beta, hac', hab]
    have e2 : beta P r b c a = 1 := by simp [beta, hbc, hca, hcb]
    unfold aplVal at h0
    rw [e1, e2, if_pos hs] at h0
    simp only [ite_self, zero_add, mul_one] at h0
    exact hsb h0

end Read

section Eight

variable (P : Pattern G) {n m : ℕ} (A : GCycle G n) (B : GCycle G m) {i₀ : Fin n} {j₀ : Fin m}

/-- ** The hub self path on a block table.** The right side of the adjacent-pair law at `B_{j₀-1} →
 B_{j₀} → B_{j₀+1}` cut by `A_x` is the window with the side of `B_{j₀-1}` along `B_{j₀+1}` read at
 any `A_y` independent of `B_{j₀+1}`. -/
theorem hub_read (hK : CondK2 P) (hB : Directed B)
    (hT : Block P (fun e => ∃ t, B.a t = e) (fun e => ∃ k, A.a k = e)) {x y : Fin n}
    (ia : G.Indep (B.a (prv j₀)) (A.a x)) (ib : G.Indep (B.a j₀) (A.a x))
    (ic : G.Indep (B.a (nxt j₀)) (A.a x)) (ic₀ : G.Indep (B.a (nxt j₀)) (A.a y))
    (iac : G.Indep (B.a (prv j₀)) (B.a (nxt j₀))) (hy : A.a y ≠ B.a (prv j₀)) :
    aplVal P (A.a x) (B.a (prv j₀)) (B.a j₀) (B.a (nxt j₀)) =
      if P.lt (B.a (prv j₀)) (A.a x) (B.a (nxt j₀)) = true ∧
          P.lt (B.a (nxt j₀)) (B.a (prv j₀)) (A.a y) = true
        then P.sgn (B.a (prv j₀)) (B.a (nxt j₀)) else 0 := by
  have h1 : G.hd (B.a (prv j₀)) = B.v j₀ := by rw [(hB _).2, RankParity.nxt_prv]
  exact two_read P hK hT h1 (hB j₀).1 (hB j₀).2 (hB (nxt j₀)).1 ia ib ic iac.1 ⟨_, rfl⟩
    ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ic₀ iac hy

/-- **The two readings together.** A vanishing hub-path right side `R_{B_{j₀+1}}(B_{j₀-2}, B_{j₀-1},
 A_{i₀})` and a nonzero hub self value at a cut `A_x` force: `A_{i₀}` behind `B_{j₀-1}` along
 `B_{j₀+1}`, either last with `¬(s_{j₀-2} = s_{j₀-1} ∧ B_{j₀-1} < B_{j₀-2})` or between `B_{j₀-1}`
 and `B_{j₀-2}` with `s_{j₀-1} ≠ sgn(A_{i₀}, B_{j₀+1})`, and the hub self value is `sgn(B_{j₀-1},
 B_{j₀+1})`. -/
theorem hub_two_read (hK : CondK2 P) (hB : Directed B)
    (hT : Block P (fun e => ∃ t, B.a t = e) (fun e => ∃ k, A.a k = e)) {x : Fin n}
    (ia : G.Indep (B.a (prv j₀)) (A.a x)) (ib : G.Indep (B.a j₀) (A.a x))
    (ic : G.Indep (B.a (nxt j₀)) (A.a x)) (ic₀ : G.Indep (B.a (nxt j₀)) (A.a i₀))
    (iac : G.Indep (B.a (prv j₀)) (B.a (nxt j₀))) (hy : A.a i₀ ≠ B.a (prv j₀))
    (ja : G.Indep (B.a (prv (prv j₀))) (B.a (nxt j₀)))
    (hne : B.a (prv (prv j₀)) ≠ A.a i₀)
    (hS1 : aplVal P (B.a (nxt j₀)) (B.a (prv (prv j₀))) (B.a (prv j₀)) (A.a i₀) = 0)
    (hH : aplVal P (A.a x) (B.a (prv j₀)) (B.a j₀) (B.a (nxt j₀)) ≠ 0) :
    ((P.lt (B.a (nxt j₀)) (B.a (prv (prv j₀))) (A.a i₀) = true ∧
        ¬ (P.sgn (B.a (prv (prv j₀))) (B.a (nxt j₀)) = P.sgn (B.a (prv j₀)) (B.a (nxt j₀)) ∧
          P.lt (B.a (nxt j₀)) (B.a (prv j₀)) (B.a (prv (prv j₀))) = true)) ∨
      (P.lt (B.a (nxt j₀)) (A.a i₀) (B.a (prv (prv j₀))) = true ∧
        P.sgn (B.a (prv j₀)) (B.a (nxt j₀)) ≠ P.sgn (A.a i₀) (B.a (nxt j₀)))) ∧
      P.lt (B.a (nxt j₀)) (B.a (prv j₀)) (A.a i₀) = true ∧
      aplVal P (A.a x) (B.a (prv j₀)) (B.a j₀) (B.a (nxt j₀)) =
        P.sgn (B.a (prv j₀)) (B.a (nxt j₀)) := by
  have hr := hub_read P A B hK hB hT ia ib ic ic₀ iac hy
  have hw : P.lt (B.a (prv j₀)) (A.a x) (B.a (nxt j₀)) = true ∧
      P.lt (B.a (nxt j₀)) (B.a (prv j₀)) (A.a i₀) = true := by
    by_contra hc
    apply hH
    rw [hr, if_neg hc]
  refine ⟨?_, hw.2, by rw [hr, if_pos hw]⟩
  exact zero_gap P ja iac hne (indep_comm.mp ic₀) hw.2 hS1

end Eight

end ConwayThrackle.Gen
