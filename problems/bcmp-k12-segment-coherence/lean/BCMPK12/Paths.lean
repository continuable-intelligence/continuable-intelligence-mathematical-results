import BCMPK12.Statement
import BCMPK12.K8.Backward

/-!
# Paths from a position and segment strategies

* `edge_ext`: an edge record is determined by its source, label, direction and target state.
* `endFrom_append`, `endFrom_snoc`: the end of a concatenation.
* `IsPathInf.src_eq`: along an infinite path from `y`, edge `n` leaves the end of the first `n`
  edges read from `y`.
* `someEdge`: an edge leaving a given position (the arena is total).
* `exists_consistent_extension`: a finite path from `y` that is consistent with a segment strategy
  `τ` at `y` is the beginning of an infinite path from `y` consistent with `τ` at `y`; with the
  empty path, there is an infinite path from `y` consistent with `τ` at `y`
  (`exists_consistent_path`).
* `Hland_finite`, `repEps`, `repEps_isRepChoice`: with finitely many directions and states,
  `Hland σ y` is finite, and `Classical.epsilon` gives a choice of lexicographically greatest
  landing histories.
* `Hland_init`: the only landing history at the initial position is the empty one.
-/

set_option autoImplicit false

namespace BCMPK12

open BCMP BCMPK8

section Paths

variable {D Q : Type} {A : Arena D Q (Fin 3)}

theorem edge_ext {e e' : A.Edge} (h1 : e.src = e'.src) (h2 : e.label = e'.label)
    (h3 : e.dir = e'.dir) (h4 : e.tgt = e'.tgt) : e = e' := by
  cases e
  cases e'
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem endFrom_append (y : Pos D Q) (g c : List A.Edge) :
    endFrom A y (g ++ c) = endFrom A (endFrom A y g) c := by
  unfold endFrom
  rw [List.getLast?_append]
  cases c.getLast? <;> cases g.getLast? <;> rfl

theorem endFrom_snoc (y : Pos D Q) (g : List A.Edge) (e : A.Edge) :
    endFrom A y (g ++ [e]) = e.target := by
  simp [endFrom]

theorem endFrom_nil (y : Pos D Q) : endFrom A y [] = y := rfl

/-- Along an infinite path from `y`, edge `n` leaves the end of the first `n` edges. -/
theorem IsPathInf.src_eq {y : Pos D Q} {ξ : ℕ → A.Edge} (hξ : IsPathInf A y ξ) :
    ∀ n, (ξ n).src = endFrom A y (A.hist ξ n)
  | 0 => by simpa [endFrom, Arena.hist] using hξ.1
  | n + 1 => by rw [hξ.2 n, BCMPK8.hist_succ, endFrom_snoc]

/-- An edge leaving the position `x`; it exists since every position has an outgoing edge. -/
noncomputable def someEdge (A : Arena D Q (Fin 3)) (x : Pos D Q) : A.Edge :=
  ⟨x, Classical.choose (A.total x), Classical.choose (Classical.choose_spec (A.total x)),
    Classical.choose (Classical.choose_spec (Classical.choose_spec (A.total x))),
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (A.total x)))⟩

theorem someEdge_src (x : Pos D Q) : (someEdge A x).src = x := rfl

section Extension

variable (τ : SegStrategy A) (y : Pos D Q) (g : List A.Edge)

/-- The move after the list `l` read from `y`: `τ.move y l` at a position of Eve, `someEdge` at a
position of Adam. -/
noncomputable def nextEdge (l : List A.Edge) : A.Edge := by
  classical
  exact if A.owner (endFrom A y l) = .eve then τ.move y l else someEdge A (endFrom A y l)

theorem nextEdge_src (l : List A.Edge) : (nextEdge τ y l).src = endFrom A y l := by
  unfold nextEdge
  split_ifs
  · exact τ.move_src y l
  · rfl

/-- Edge `n` of the extension of `g`: edge `n` of `g` while `n < |g|`, then `nextEdge`. -/
noncomputable def extStep (n : ℕ) (l : List A.Edge) : A.Edge :=
  if hn : n < g.length then g[n]'hn else nextEdge τ y l

/-- The first `n` edges of the extension of `g`. -/
noncomputable def extPre : ℕ → List A.Edge
  | 0 => []
  | n + 1 => extPre n ++ [extStep τ y g n (extPre n)]

/-- The extension of `g`. -/
noncomputable def ext (n : ℕ) : A.Edge := extStep τ y g n (extPre τ y g n)

theorem extPre_eq_hist : ∀ n, extPre τ y g n = A.hist (ext τ y g) n
  | 0 => rfl
  | n + 1 => by
    rw [BCMPK8.hist_succ, ← extPre_eq_hist n]
    rfl

theorem extPre_eq_take : ∀ n, n ≤ g.length → extPre τ y g n = g.take n
  | 0, _ => by simp [extPre]
  | n + 1, hn => by
    have hlt : n < g.length := by omega
    rw [extPre, extPre_eq_take n hlt.le, extStep, dif_pos hlt, List.take_add_one,
      List.getElem?_eq_getElem hlt]
    rfl

theorem ext_lt (n : ℕ) (hn : n < g.length) : ext τ y g n = g[n]'hn := by
  simp [ext, extStep, hn]

theorem ext_ge (n : ℕ) (hn : g.length ≤ n) :
    ext τ y g n = nextEdge τ y (A.hist (ext τ y g) n) := by
  rw [ext, extStep, dif_neg (by omega), extPre_eq_hist]

variable {τ y g}

theorem ext_src (hp : IsPathFrom A y g) (n : ℕ) :
    (ext τ y g n).src = endFrom A y (A.hist (ext τ y g) n) := by
  rcases Nat.lt_or_ge n g.length with hn | hn
  · rw [ext_lt τ y g n hn, hp n hn, ← extPre_eq_take τ y g n hn.le, extPre_eq_hist]
  · rw [ext_ge τ y g n hn, nextEdge_src]

theorem ext_isPathInf (hp : IsPathFrom A y g) : IsPathInf A y (ext τ y g) := by
  refine ⟨by rw [ext_src hp 0]; rfl, fun n => ?_⟩
  rw [ext_src hp (n + 1), BCMPK8.hist_succ, endFrom_snoc]

theorem ext_consistent (hp : IsPathFrom A y g)
    (hc : ∀ (i : ℕ) (hi : i < g.length), A.owner (g[i]'hi).src = .eve →
      g[i]'hi = τ.move y (g.take i)) :
    τ.Consistent y (ext τ y g) := by
  intro n ho
  rcases Nat.lt_or_ge n g.length with hn | hn
  · have ho' : A.owner (g[n]'hn).src = .eve := by rwa [ext_lt τ y g n hn] at ho
    rw [ext_lt τ y g n hn, hc n hn ho', ← extPre_eq_take τ y g n hn.le, extPre_eq_hist]
  · rw [ext_src hp n] at ho
    rw [ext_ge τ y g n hn]
    unfold nextEdge
    rw [if_pos ho]

/-- **Extension.** A finite path from `y` consistent with `τ` at `y` is the beginning of an infinite
path from `y` consistent with `τ` at `y`. -/
theorem exists_consistent_extension (hp : IsPathFrom A y g)
    (hc : ∀ (i : ℕ) (hi : i < g.length), A.owner (g[i]'hi).src = .eve →
      g[i]'hi = τ.move y (g.take i)) :
    ∃ ξ : ℕ → A.Edge, IsPathInf A y ξ ∧ τ.Consistent y ξ ∧
      ∀ (i : ℕ) (hi : i < g.length), ξ i = g[i]'hi :=
  ⟨ext τ y g, ext_isPathInf hp, ext_consistent hp hc, fun i hi => ext_lt τ y g i hi⟩

end Extension

/-- From every position there is an infinite path consistent with any segment strategy. -/
theorem exists_consistent_path (τ : SegStrategy A) (y : Pos D Q) :
    ∃ ξ : ℕ → A.Edge, IsPathInf A y ξ ∧ τ.Consistent y ξ := by
  obtain ⟨ξ, h1, h2, -⟩ := exists_consistent_extension (τ := τ) (y := y) (g := [])
    (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun i hi => absurd hi (Nat.not_lt_zero i))
  exact ⟨ξ, h1, h2⟩

end Paths

section Rep

variable {D Q : Type} {A : Arena D Q (Fin 3)}

theorem Hland_finite [Finite D] [Finite Q] (σ : Strategy A .eve) (y : Pos D Q) :
    (Hland σ y).Finite :=
  (BCMPK10.histories_endPos_finite A y).subset fun _ hh => ⟨hh.1.1, hh.2.1⟩

/-- A choice of lexicographically greatest landing histories by `Classical.epsilon`. -/
noncomputable def repEps (σ : Strategy A .eve) (y : Pos D Q) : List A.Edge :=
  Classical.epsilon (BCMPK10.IsLexGreatest (Hland σ y))

/-- `repEps` is a choice of lexicographically greatest landing histories: the hypothesis
`IsRepChoice` of the statement is satisfiable. -/
theorem repEps_isRepChoice [Finite D] [Finite Q] : IsRepChoice (repEps (A := A)) := by
  intro σ y hne
  obtain ⟨h, hmem, hmax⟩ := Set.exists_max_image _
    (fun h : List A.Edge => toLex (BCMPK10.topProf (k := 2) h)) (Hland_finite σ y) hne
  exact Classical.epsilon_spec (p := BCMPK10.IsLexGreatest (Hland σ y)) ⟨h, hmem, hmax⟩

/-- The only landing history at the initial position is the empty one: a nonempty history ends at
a node strictly below the node of the initial position. -/
theorem Hland_init (σ : Strategy A .eve) : Hland σ A.init = {[]} := by
  ext h
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, he, -⟩
    have := congrArg List.length (BCMPK10.endPos_node A h.length h hs.1 rfl)
    rw [he] at this
    simp only [List.length_append, List.length_map] at this
    exact List.length_eq_zero_iff.mp (by omega)
  · rintro rfl
    exact ⟨isSigmaHistory_nil σ, rfl, Or.inl rfl⟩

theorem init_mem_Dom (σ : Strategy A .eve) : A.init ∈ Dom σ := by
  change (Hland σ A.init).Nonempty
  rw [Hland_init]
  exact Set.singleton_nonempty _

end Rep

end BCMPK12
