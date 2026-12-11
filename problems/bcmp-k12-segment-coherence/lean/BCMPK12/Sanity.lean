import BCMPK12.Paths

/-!
# Sanity of `BCMPK12.Statement`

* Hypotheses. `repEps_isRepChoice` (module `BCMPK12.Paths`): the choice `rep` of lexicographically
  greatest landing histories exists. `topGame` is a game of the class (`topGame_W0`, `topGame_W1`).
* A model of the right side. In `topGame` (one direction, one state, Eve owns every position, every
  edge has label `Fin.last 2`) the strategy `topSigma` wins (`topSigma_winning`), the segment
  strategy `topTau` wins the segment game from every landing for every choice `rep`
  (`topTau_winsSeg`), and its coherence is at most `1` (`topTau_coh_le`): the right side holds at
  `c = 1` (`topGame_rhs`). In that model every `T rep topSigma y` with `y` a landing is nonempty
  (`topGame_T_nonempty`).
* Coherence of a positional segment strategy (one whose move depends only on the position reached)
  is at most `1` (`coh_le_one_of_positional`); coherence at the initial position is at least `1`
  (`one_le_coh_init`).
* `c = 0`: both sides of the theorem are false for every game of the class and every `rep`
  (`statement_zero`).
* The segment condition is not met by every segment strategy: in `oneGame` (Eve owns every position;
  every edge has label `0` or `1`) the segment strategy `oneTau`, which always takes an edge of
  label `1`, does not win the segment game from the initial position (`oneTau_not_winsSeg`), and
  every segment strategy has an infinite consistent path from every position
  (`exists_consistent_path`, module `BCMPK12.Paths`).
* `statement_witness`: the hypotheses of `Statement` hold in `topGame` with `rep := repEps`.
-/

set_option autoImplicit false

namespace BCMPK12

open BCMP BCMPK8

/-! ## General -/

section General

variable {D Q : Type} {A : Arena D Q (Fin 3)}

/-- The residual of a positional segment strategy: on a continuation `c` from `u` that ends at a
position of Eve it is `f` of the end of `c`. -/
noncomputable def posResidual (f : Pos D Q → A.Edge) (u : Pos D Q) :
    List A.Edge → Option A.Edge := by
  classical
  exact fun c =>
    if IsPathFrom A u c ∧ A.owner (endFrom A u c) = .eve then some (f (endFrom A u c)) else none

/-- **A positional segment strategy has coherence at most `1`.** -/
theorem coh_le_one_of_positional (τ : SegStrategy A) (f : Pos D Q → A.Edge)
    (hf : ∀ y g, τ.move y g = f (endFrom A y g)) (u : Pos D Q) : coh τ u ≤ 1 := by
  classical
  have hsub : {r | ∃ h : List A.Edge, BCMPK8.IsSigmaHistory A (sigmaStar τ) h ∧ A.endPos h = u ∧
      segResidual τ (lnd h) (BCMPK10.suf h) = r} ⊆ {posResidual f u} := by
    rintro r ⟨h, -, hu, rfl⟩
    have he : endFrom A (lnd h) (BCMPK10.suf h) = u := (endFrom_lnd_suf h).trans hu
    simp only [Set.mem_singleton_iff]
    funext c
    simp only [segResidual, posResidual, he, hf, endFrom_append]
  exact (Set.encard_le_encard hsub).trans (by simp)

/-- Coherence at the initial position is at least `1`: the empty history is a history of
`sigmaStar τ` that ends there. -/
theorem one_le_coh_init (τ : SegStrategy A) : 1 ≤ coh τ A.init := by
  rw [Order.one_le_iff_ne_zero, coh, Ne, Set.encard_eq_zero, ← Ne,
    ← Set.nonempty_iff_ne_empty]
  exact ⟨_, [], isSigmaHistory_nil _, rfl, rfl⟩

/-- **`c = 0`.** Both sides of the theorem are false, for every game of the class and every
`rep`. -/
theorem statement_zero {D Q : Type} (G : PrioritizedGame D Q 3)
    (rep : Strategy G.toGame.arena .eve → Pos D Q → List G.toGame.arena.Edge) :
    ¬ WinsWithMemoryBound G.toGame .eve 0 ∧
      ¬ ∃ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ ∧
        ∃ τ : SegStrategy G.toGame.arena,
          (∀ y ∈ Dom σ, WinsSeg rep σ τ y) ∧ ∀ u : Pos D Q, coh τ u ≤ ((0 : ℕ) : ℕ∞) := by
  refine ⟨not_winsWithMemoryBound_zero G.toGame .eve, ?_⟩
  rintro ⟨σ, -, τ, -, hc⟩
  have h1 := (one_le_coh_init τ).trans (hc G.toGame.arena.init)
  exact absurd h1 (by simp)

end General

/-! ## A model of the right side -/

section Top

/-- One direction, one state, Eve owns every position, every edge has label `Fin.last 2`
(priority 3). -/
def topArena : Arena Unit Unit (Fin 3) where
  edge _ l _ _ := l = Fin.last 2
  owner _ := .eve
  init := ([], ())
  total _ := ⟨Fin.last 2, (), (), rfl⟩

/-- The game on `topArena` with `W_1 = 2^ω`, `W_2 = ∅`, `W_3 = 2^ω`. -/
def topGame : PrioritizedGame Unit Unit 3 where
  arena := topArena
  W i := if i = 1 then ∅ else Set.univ

theorem topGame_W0 : topGame.W 0 = Set.univ := by simp [topGame]

theorem topGame_W1 : topGame.W 1 = ∅ := by simp [topGame]

/-- The edge leaving `x`. -/
def topEdge (x : Pos Unit Unit) : topGame.toGame.arena.Edge := ⟨x, Fin.last 2, (), (), rfl⟩

theorem topEdge_eq (e : topGame.toGame.arena.Edge) : e = topEdge e.src :=
  edge_ext rfl e.legal rfl rfl

/-- The strategy of Eve in `topGame`: the only edge. -/
def topSigma : Strategy topGame.toGame.arena .eve where
  move h _ := topEdge (topGame.toGame.arena.endPos h)
  move_src _ _ := rfl

/-- The segment strategy in `topGame`: the only edge. -/
def topTau : SegStrategy topGame.toGame.arena where
  move y g := topEdge (endFrom topGame.toGame.arena y g)
  move_src _ _ := rfl

theorem topSigma_winning : topGame.toGame.IsWinning topSigma := by
  intro π _ _
  refine ⟨Fin.last 2, BCMPK10.isMaxInfOften_top ?_, ?_⟩
  · have hl : ∀ n, (π n).label = Fin.last 2 := fun n => (π n).legal
    simp only [InfOften, hl, Set.ofPred_true]
    exact Set.infinite_univ
  · simp [topGame]

theorem topGame_T_nonempty (rep : Strategy topGame.toGame.arena .eve → Pos Unit Unit →
    List topGame.toGame.arena.Edge) (hrep : IsRepChoice rep) {y : Pos Unit Unit}
    (hy : y ∈ Dom topSigma) :
    (topEdge y).target ∈ T rep topSigma y := by
  obtain ⟨hs, he, -⟩ := (hrep topSigma y hy).1
  refine ⟨[], topEdge y, by simp, rfl, ?_, rfl⟩
  rw [List.append_nil]
  exact isSigmaHistory_snoc topSigma _ _ hs he.symm fun _ => by
    change topEdge y = topEdge _
    rw [he]

theorem topTau_winsSeg (rep : Strategy topGame.toGame.arena .eve → Pos Unit Unit →
    List topGame.toGame.arena.Edge) (hrep : IsRepChoice rep) :
    ∀ y ∈ Dom topSigma, WinsSeg rep topSigma topTau y := by
  intro y hy ξ hξ _
  refine Or.inl ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i), (ξ 0).legal, ?_⟩
  rw [topEdge_eq (ξ 0), hξ.1]
  exact topGame_T_nonempty rep hrep hy

theorem topTau_coh_le (u : Pos Unit Unit) : coh topTau u ≤ 1 :=
  coh_le_one_of_positional topTau topEdge (fun _ _ => rfl) u

/-- **The right side at `c = 1` in `topGame`, for every choice `rep`.** -/
theorem topGame_rhs (rep : Strategy topGame.toGame.arena .eve → Pos Unit Unit →
    List topGame.toGame.arena.Edge) (hrep : IsRepChoice rep) :
    ∃ σ : Strategy topGame.toGame.arena .eve, topGame.toGame.IsWinning σ ∧
      ∃ τ : SegStrategy topGame.toGame.arena,
        (∀ y ∈ Dom σ, WinsSeg rep σ τ y) ∧ ∀ u : Pos Unit Unit, coh τ u ≤ ((1 : ℕ) : ℕ∞) :=
  ⟨topSigma, topSigma_winning, topTau, topTau_winsSeg rep hrep, fun u => by
    simpa using topTau_coh_le u⟩

end Top

/-! ## A segment strategy that loses the segment game -/

section One

/-- One direction, one state, Eve owns every position, the edges have labels `0` and `1`. -/
def oneArena : Arena Unit Unit (Fin 3) where
  edge _ l _ _ := l ≠ Fin.last 2
  owner _ := .eve
  init := ([], ())
  total _ := ⟨1, (), (), by decide⟩

/-- The game on `oneArena` with `W_1 = 2^ω`, `W_2 = ∅`, `W_3 = 2^ω`. -/
def oneGame : PrioritizedGame Unit Unit 3 where
  arena := oneArena
  W i := if i = 1 then ∅ else Set.univ

theorem oneGame_W0 : oneGame.W 0 = Set.univ := by simp [oneGame]

theorem oneGame_W1 : oneGame.W 1 = ∅ := by simp [oneGame]

/-- The segment strategy that always takes the edge of label `1`. -/
def oneTau : SegStrategy oneGame.toGame.arena where
  move y g := ⟨endFrom oneGame.toGame.arena y g, 1, (), (), show (1 : Fin 3) ≠ Fin.last 2 by decide⟩
  move_src _ _ := rfl

/-- `oneTau` does not win the segment game from the initial position, for any `rep` and `σ`. -/
theorem oneTau_not_winsSeg (rep : Strategy oneGame.toGame.arena .eve → Pos Unit Unit →
    List oneGame.toGame.arena.Edge) (σ : Strategy oneGame.toGame.arena .eve) :
    ¬ WinsSeg rep σ oneTau oneGame.toGame.arena.init := by
  intro hw
  obtain ⟨ξ, hξ, hc⟩ := exists_consistent_path oneTau oneGame.toGame.arena.init
  have hl : ∀ n, (ξ n).label = 1 := fun n => by rw [hc n rfl]; rfl
  rcases hw ξ hξ hc with ⟨t, -, ht, -⟩ | ⟨-, hfin⟩
  · rw [hl t] at ht
    exact absurd ht (by decide)
  · simp only [hl, Set.ofPred_true] at hfin
    exact Set.infinite_univ hfin

end One

/-! ## The witness -/

/-- The hypotheses of `Statement` are satisfiable: `topGame` is a game of the class, and `repEps`
is a choice of lexicographically greatest landing histories. -/
theorem statement_witness :
    ∃ (D Q : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Fintype Q) (_ : DecidableEq Q)
      (G : PrioritizedGame D Q 3) (_ : G.W 0 = Set.univ) (_ : G.W 1 = ∅)
      (rep : Strategy G.toGame.arena .eve → Pos D Q → List G.toGame.arena.Edge)
      (_ : IsRepChoice rep) (_ : ℕ), True :=
  ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance, topGame, topGame_W0,
    topGame_W1, repEps, repEps_isRepChoice, 1, trivial⟩

end BCMPK12
