import ConwayThrackle.GenReverse

set_option autoImplicit false

/-!
# The alternating sums on a figure-eight

Let `A`, `B` be cycles of lengths `n` (even) and `m`, both at least `3`, whose only common vertex is
the hub `h = A.v i₀ = B.v j₀`, with the rotation `ρ₀` at the hub (`A_{i₀-1}, A_{i₀}, B_{j₀-1}` and
`A_{i₀-1}, B_{j₀-1}, B_{j₀}` in this cyclic order of `rot(h)`). For every cut `r = B_j` that does
not end at the hub (`j ≠ j₀`, `j + 1 ≠ j₀`; on the eight `C_{2p} ∨ C_{2q}` with `j₀ = 0` these are
`1 ≤ j ≤ 2q - 2`), the law `mal` holds for the pattern `P.rev (dirSet A B)`, which satisfies (K)
whenever `P` does and has the same rotations (`mal_eight`). The hypotheses of `mal_any` (no common
edge, every `A_k` independent of `r`, `ρ₀` at every common vertex) are read off the one-hub
hypothesis.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt prv)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

omit [DecidableEq V] [DecidableEq E] in
/-- Two cycles whose only common vertex is the hub have no common edge. -/
theorem eight_no_common_edge {n m : ℕ} (h2 : 2 ≤ n) (A : GCycle G n) (B : GCycle G m)
    (i₀ : Fin n) (j₀ : Fin m) (hAB : ∀ k y, A.v k = B.v y → k = i₀ ∧ y = j₀) :
    ∀ k t, A.a k ≠ B.a t := by
  intro k t h
  obtain ⟨y, hy⟩ := B.ends_in t (h ▸ A.inc_v k)
  obtain ⟨y', hy'⟩ := B.ends_in t (h ▸ (A.incident_iff k _).mpr (Or.inr rfl))
  have e1 := (hAB k y hy).1
  have e2 := (hAB (nxt k) y' hy').1
  exact nxt_ne_self h2 k (e2.trans e1.symm)

omit [DecidableEq V] [DecidableEq E] in
/-- A cut `B_j` that does not end at the hub is independent of every edge of `A`. -/
theorem eight_cut_indep {n m : ℕ} (h2 : 2 ≤ n) (A : GCycle G n) (B : GCycle G m)
    (i₀ : Fin n) (j₀ : Fin m) (hAB : ∀ k y, A.v k = B.v y → k = i₀ ∧ y = j₀) (j : Fin m)
    (hj : j ≠ j₀) (hj' : nxt j ≠ j₀) (k : Fin n) : G.Indep (B.a j) (A.a k) := by
  refine indep_of (fun h => eight_no_common_edge h2 A B i₀ j₀ hAB k j h.symm) ?_
  intro x h1 h2'
  obtain ⟨k', hk'⟩ := A.ends_in k h2'
  rcases (B.incident_iff j x).mp h1 with hx | hx
  · exact hj (hAB k' j (hk'.symm.trans hx)).2
  · exact hj' (hAB k' (nxt j) (hk'.symm.trans hx)).2

/-- **The alternating sums on a figure-eight** (`mal_eight`). For a (K)-pattern `P`, two cycles `A`
 (even length `n ≥ 3`) and `B` (length `m ≥ 3`) whose only common vertex is the hub `A.v i₀ = B.v
 j₀`, `ρ₀` at the hub, and a cut `r = B_j` not ending at the hub: `mal` holds for `P.rev (dirSet A
 B)`. -/
theorem mal_eight (P : Pattern G) (hK : CondK P) {n m : ℕ} (hn : Even n) (h3 : 3 ≤ n)
    (hm : 3 ≤ m) (A : GCycle G n) (B : GCycle G m) (i₀ : Fin n) (j₀ : Fin m)
    (hAB : ∀ k y, A.v k = B.v y → k = i₀ ∧ y = j₀)
    (hρ : P.rot (B.v j₀) (A.a (prv i₀)) (A.a i₀) (B.a (prv j₀)) = true ∧
      P.rot (B.v j₀) (A.a (prv i₀)) (B.a (prv j₀)) (B.a j₀) = true)
    (j : Fin m) (hj : j ≠ j₀) (hj' : nxt j ≠ j₀) :
    ∑ t : Fin m, (if t = j then 0 else
        lamB (P.rev (dirSet A B)) (B.a j) A.a (B.a t)) =
      ∑ t : Fin m, (if nxt t = j ∨ t = j ∨ t = nxt j then 0 else
        2 * (P.rev (dirSet A B)).sgn (B.a t) (B.a j) *
          altRank (P.rev (dirSet A B)) (B.a j) A.a (B.a t)) := by
  have h2 : 2 ≤ n := by omega
  refine mal_any P hK hn h3 hm A B j
    (eight_cut_indep h2 A B i₀ j₀ hAB j hj hj') (eight_no_common_edge h2 A B i₀ j₀ hAB) ?_
  intro k y hky
  obtain ⟨rfl, rfl⟩ := hAB k y hky
  exact hρ

end ConwayThrackle.Gen
