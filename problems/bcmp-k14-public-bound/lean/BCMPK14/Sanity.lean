import BCMPK14.Instance

/-!
# Sanity of `BCMPK14.Statement`

* `H_s^pub` has two states; for `s = 0` there is no direction, so no arena; an empty memory set
  never wins, so the bound `Fintype.card M ≤ 1` is met by `M = Unit` and contains `M = ∅`.
* The class is not empty: `H_s^pub` belongs to it for every `s ≥ 1` (`isPublicBound`), and the
  class contains no constraint on Eve's strategies or on the memory.
* Every edge of `H_s^pub` at `q` has priority 1; `p` is entered only by a request `c_{2j−1}`; at a
  node whose last letter is `c_{2j−1}` the edges of `p` are exactly the two answers of `p_j` in
  `G_s` (target `q`). All for every `s`.
* The bound at the root is the level `s`; an answer of Eve to a request of level `j` sets it to `j`.
* The case `s = 1`: the bound is the only level, so at `q` every direction is a filler and the
  only request is `c_1` (`pEdge_one_q`), and `W3` is "`c_2` occurs infinitely often"
  (`gsW3_one`).
* The clauses of the class are read at reached positions: at the unreached position
  `(c_1 c_1 c_3, q)` of `H_2^pub` the filler `c_1` raises the bound from 1 to 2.
* Regression guards at the fixed size `s = 2` (four directions `c_1, …, c_4`).
* The telescope of `Statement` has a model.
-/

set_option autoImplicit false

namespace BCMPK14

open BCMP

theorem card_pState : Fintype.card PState = 2 := rfl

/-- For `s = 0` the tree has no direction, so no arena exists on it (every position needs an
outgoing edge, p. 9 of arXiv:2611.10136v1). -/
theorem no_arena_zero (Q Λ : Type) : IsEmpty (Arena (Fin (2 * 0)) Q Λ) :=
  ⟨fun A => by
    obtain ⟨_, d, _, _⟩ := A.total A.init
    exact absurd d.isLt (by omega)⟩

/-- A memory set with no element carries no strategy (it has no initial memory state). -/
theorem not_winsWithMemory_empty {D Q Λ : Type} (G : Game D Q Λ) (pl : Player) :
    ¬ WinsWithMemory G pl Empty :=
  fun ⟨S, _⟩ => S.init.elim

/-- Every edge of `H_s^pub` at `q` has label 0 (priority 1). -/
theorem pEdge_q_label {s : ℕ} {hs : 0 < s} {w : Node (Fin (2 * s))} {l : Fin 3}
    {d : Fin (2 * s)} {t : PState} (h : PEdge s hs (w, .q) l d t) : l = 0 :=
  h.1

/-- Every edge into `p` is a request: it starts at `q`, has label 0, and its direction is some
`c_{2j−1}`. -/
theorem pEdge_into_p {s : ℕ} {hs : 0 < s} {w : Node (Fin (2 * s))} {x : PState} {l : Fin 3}
    {d : Fin (2 * s)} (h : PEdge s hs (w, x) l d .p) :
    x = .q ∧ l = 0 ∧ ∃ j : Fin s, d.val = 2 * j.val := by
  cases x with
  | p =>
    rcases h with ⟨j, -, ht, -⟩ | ⟨-, -, -, ht⟩ <;> cases ht
  | q =>
    obtain ⟨hl, ⟨-, ht⟩ | ⟨j, hd, -⟩⟩ := h
    · cases ht
    · exact ⟨rfl, hl, j, hd⟩

/-- At a node whose last letter is `c_{2j−1}`, the edges of `p` are exactly the edges of `p_j` in
`G_s` (p. 29 of arXiv:2611.10136v1), with target `q`: label 1 (priority 2) with direction
`c_{2j}`, or label 2 (priority 3) with direction `c_1`. -/
theorem pEdge_p_request {s : ℕ} {hs : 0 < s} (u : Node (Fin (2 * s))) (j : Fin s) (l : Fin 3)
    (d : Fin (2 * s)) (t : PState) :
    PEdge s hs (u ++ [reqDir j], .p) l d t ↔
      t = .q ∧ ((l = 1 ∧ d.val = 2 * j.val + 1) ∨ (l = 2 ∧ d.val = 0)) := by
  have h := getLast_req u j
  constructor
  · rintro (⟨k, hk, ht, hl⟩ | ⟨hn, -⟩)
    · have hkj : k = j := by
        rw [hk] at h
        exact Fin.ext (by have := Option.some_inj.mp h; omega)
      subst hkj
      exact ⟨ht, hl⟩
    · exact absurd h (hn j)
  · rintro ⟨ht, hl⟩
    exact Or.inl ⟨j, h, ht, hl⟩

/-- From `q`, the request of every level is an edge. -/
theorem pEdge_request {s : ℕ} {hs : 0 < s} (w : Node (Fin (2 * s))) (j : Fin s) :
    PEdge s hs (w, .q) 0 (reqDir j) .p :=
  ⟨rfl, Or.inr ⟨j, rfl, rfl⟩⟩

/-- The bound at the root is the level `s`. -/
theorem pubBound_nil (s : ℕ) (hs : 0 < s) : (pubBound s hs []).val = s - 1 := rfl

/-- An answer of Eve to a request of level `j` sets the bound to `j`, whatever the bound was. -/
theorem pubBound_answer {s : ℕ} {hs : 0 < s} (u : Node (Fin (2 * s))) (j : Fin s) :
    pubBound s hs (u ++ [reqDir j] ++ [ansDir j]) = j ∧
      pubBound s hs (u ++ [reqDir j] ++ [firstDir j]) = j :=
  ⟨pubBound_append_pair (pairLevel_req_ans j), pubBound_append_pair (pairLevel_req_first j)⟩

/-- `H_s^pub` has `W1` full and `W2` empty, and starts at `(ε, q)`. -/
theorem hsPub_W (s : ℕ) (hs : 0 < s) :
    (HsPub s hs).W 0 = Set.univ ∧ (HsPub s hs).W 1 = ∅ ∧ (HsPub s hs).arena.init = ([], .q) :=
  ⟨rfl, rfl, rfl⟩

/-- The case `s = 1`: at `q`, label 0, and either any direction with target `q` (filler)
or the direction `c_1` with target `p` (request). -/
theorem pEdge_one_q (w : Node (Fin (2 * 1))) (l : Fin 3) (d : Fin (2 * 1)) (t : PState) :
    PEdge 1 Nat.one_pos (w, .q) l d t ↔ l = 0 ∧ (t = .q ∨ (d.val = 0 ∧ t = .p)) := by
  have hb : (pubBound 1 Nat.one_pos w).val = 0 := by have := (pubBound 1 Nat.one_pos w).isLt; omega
  have hd := d.isLt
  simp only [PEdge, hb]
  constructor
  · rintro ⟨hl, ⟨-, ht⟩ | ⟨j, hdj, ht⟩⟩
    · exact ⟨hl, Or.inl ht⟩
    · have := j.isLt
      exact ⟨hl, Or.inr ⟨by omega, ht⟩⟩
  · rintro ⟨hl, ht | ⟨hd0, ht⟩⟩
    · exact ⟨hl, Or.inl ⟨by omega, ht⟩⟩
    · exact ⟨hl, Or.inr ⟨0, by simp [hd0], ht⟩⟩

/-- The case `s = 1`: `W3` is the set of branches in which `c_2` occurs infinitely often. -/
theorem gsW3_one : GsW3 1 = {b | InfOften b (⟨1, by omega⟩ : Fin (2 * 1))} := by
  ext b
  constructor
  · rintro ⟨j, ⟨hj, -⟩, he⟩
    have hj1 : j = ⟨1, by omega⟩ := by
      have := j.isLt
      have hne : j.val ≠ 0 := fun h0 => by rw [h0] at he; exact Nat.not_even_one he
      exact Fin.ext (show j.val = 1 by omega)
    subst hj1
    exact hj
  · intro hb
    refine ⟨⟨1, by omega⟩, ⟨hb, fun c _ => ?_⟩, ⟨1, rfl⟩⟩
    have := c.isLt
    exact Fin.le_def.mpr (by simp; omega)

/-- Regression guard, `s = 2`: the bound of `c_1 c_1` is the level 1, so `c_3` is no filler at
`(c_1 c_1, q)`, while the requests of both levels are edges. -/
example : (pubBound 2 (by omega) [⟨0, by omega⟩, ⟨0, by omega⟩]).val = 0 ∧
    ¬ PEdge 2 (by omega) ([⟨0, by omega⟩, ⟨0, by omega⟩], .q) 0 ⟨2, by omega⟩ .q ∧
    PEdge 2 (by omega) ([⟨0, by omega⟩, ⟨0, by omega⟩], .q) 0 ⟨2, by omega⟩ .p := by
  refine ⟨rfl, ?_, ⟨rfl, Or.inr ⟨1, rfl, rfl⟩⟩⟩
  rintro ⟨-, ⟨hd, -⟩ | ⟨j, -, ht⟩⟩
  · exact absurd hd (by decide)
  · cases ht

/-- Regression guard, `s = 2`: the clauses of the class are read at reached positions. At the
position `(c_1 c_1 c_3, q)`, which no play from `(ε, q)` visits, the bound is the level 1 and the
filler `c_1` completes the pair `c_3 c_1` of level 2. -/
example : (pubBound 2 (by omega) [⟨0, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩]).val = 0 ∧
    (pubBound 2 (by omega) [⟨0, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩]).val = 1 ∧
    PEdge 2 (by omega) ([⟨0, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩], .q) 0 ⟨0, by omega⟩ .q :=
  ⟨rfl, rfl, ⟨rfl, Or.inl ⟨by decide, rfl⟩⟩⟩

/-- Why the clauses of the class are read at reached positions (Lemma 10 of the note): in
`H_2^pub` the position `(c_1 c_1 c_3, q)` is the end of no history, the bound there is the level 1,
and the filler `c_1` from it is an edge to a node whose bound is the level 2. -/
theorem unreached_filler_raises :
    (∀ h : List (HsPub 2 (by omega)).arena.Edge, (HsPub 2 (by omega)).arena.IsHistory h →
      (HsPub 2 (by omega)).arena.endPos h ≠
        ([⟨0, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩], .q)) ∧
    (pubBound 2 (by omega) [⟨0, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩]).val = 0 ∧
    (pubBound 2 (by omega) [⟨0, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩]).val = 1 ∧
    PEdge 2 (by omega) ([⟨0, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩], .q) 0 ⟨0, by omega⟩ .q := by
  refine ⟨fun h hh heq => ?_, rfl, rfl, ⟨rfl, Or.inl ⟨by decide, rfl⟩⟩⟩
  have hinv := reached_inv h hh
  rw [heq] at hinv
  have hle := hinv [⟨0, by omega⟩, ⟨0, by omega⟩] ⟨1, by omega⟩ rfl
  have h0 : (pubBound 2 (by omega) [⟨0, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩]).val = 0 := rfl
  rw [Fin.le_def, h0] at hle
  exact absurd hle (by decide)

/-- Regression guard, `s = 2`: at `(c_3, p)` Eve answers with priority 2 by `c_4` or with
priority 3 by `c_1`. -/
example : PEdge 2 (by omega) ([⟨2, by omega⟩], .p) 1 ⟨3, by omega⟩ .q ∧
    PEdge 2 (by omega) ([⟨2, by omega⟩], .p) 2 ⟨0, by omega⟩ .q :=
  ⟨(pEdge_p_request (s := 2) [] 1 _ _ _).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩,
    (pEdge_p_request (s := 2) [] 1 _ _ _).mpr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- Satisfiability of the telescope of `Statement`: the class contains `H_1^pub`; `s = 1` meets
`0 < s`, and `M = Unit` meets `Fintype.card M ≤ 1`. -/
theorem statement_witness :
    (∃ (s : ℕ) (Q : Type) (G : PrioritizedGame (Fin (2 * s)) Q 3) (pE : Q)
      (lam : Node (Fin (2 * s)) → Fin s), ∃ _ : IsPublicBound G pE lam, True) ∧
    ∃ s : ℕ, ∃ _ : 0 < s, (∃ _ : Fin 3, True) ∧
      ∃ M : Type, ∃ _ : Fintype M, ∃ _ : Fintype.card M ≤ 1, True :=
  ⟨⟨1, PState, HsPub 1 Nat.one_pos, .p, pubBound 1 Nat.one_pos,
      isPublicBound 1 Nat.one_pos, trivial⟩,
    1, Nat.one_pos, ⟨0, trivial⟩, Unit, inferInstance, le_rfl, trivial⟩

end BCMPK14
