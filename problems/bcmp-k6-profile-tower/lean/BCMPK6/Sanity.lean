import BCMPK6.Statement

/-!
# Sanity of `BCMPK6.Statement`

* `LexLt` unfolded: the first differing bit is `false` on the left and `true` on the right.
* Degenerate classes: with no state or no direction there is no arena, so `Statement` is vacuous
  for such `Q` or `D`.
* `BoolFsigma`: with `m = 0` only `∅` and `2^ω` are Boolean combinations; the notion is monotone
  in `m` ("at most `m`" sets); closed sets and `∅` are Fσ.
* `λ` never reads the arbitrary value of `Classical.choose`: it is the lexicographic maximum when
  one exists and the constant `false` otherwise, in particular at positions that are not
  σ-reachable.
* The root `w0` is a witness.
* In a game where Adam owns every position, Eve's strategy is never consulted: there is a strategy
  of Eve, and σ-histories are exactly the histories.
* The hypotheses of `Statement` have a model (`statement_witness`): one state, one direction, every
  edge of label `2` (priority 3), Eve owns every position. In that model every node is a witness
  and `W3' σ = 2^ω` (`w3'_twoSigma`), so the tower is not empty by construction.
-/

set_option autoImplicit false

namespace BCMPK6

open BCMP Topology

/-! ## The lexicographic order -/

theorem lexLt_iff (f g : ℕ → Bool) :
    LexLt f g ↔ ∃ i, (∀ j < i, f j = g j) ∧ f i = false ∧ g i = true := by
  change (∃ i, (∀ j, j < i → f j = g j) ∧ f i < g i) ↔ _
  refine exists_congr fun i => and_congr Iff.rfl ?_
  cases f i <;> cases g i <;> decide

/-! ## Degenerate classes -/

/-- With no state there is no arena: it needs an initial position. -/
theorem arena_isEmpty_of_states (D Q Λ : Type) [IsEmpty Q] : IsEmpty (Arena D Q Λ) :=
  ⟨fun A => isEmptyElim A.init.2⟩

/-- With no direction there is no arena: every position needs an outgoing edge to a child. -/
theorem arena_isEmpty_of_directions (D Q Λ : Type) [IsEmpty D] : IsEmpty (Arena D Q Λ) :=
  ⟨fun A => by
    obtain ⟨-, d, -, -⟩ := A.total A.init
    exact isEmptyElim d⟩

/-! ## Boolean combinations of Fσ sets -/

section Bool

variable {D : Type}

theorem isFsigma_of_isClosed {X : Set (Branch D)} (h : IsClosed[branchTopology D] X) :
    IsFsigma X :=
  ⟨fun _ => X, fun _ => h, (Set.iUnion_const X).symm⟩

theorem isFsigma_empty : IsFsigma (∅ : Set (Branch D)) :=
  isFsigma_of_isClosed (@isClosed_empty _ (branchTopology D))

/-- A Boolean combination of no set is `∅` or `2^ω`. -/
theorem boolFsigma_zero_iff (X : Set (Branch D)) : BoolFsigma 0 X ↔ X = ∅ ∨ X = Set.univ := by
  have e : ∀ T : Set (Fin 0), T = ∅ := fun T => Set.eq_empty_of_isEmpty T
  constructor
  · rintro ⟨F, -, S, rfl⟩
    by_cases h : (∅ : Set (Fin 0)) ∈ S
    · right
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [e {j | x ∈ F j}]
      exact h
    · left
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [e {j | x ∈ F j}]
      exact h
  · rintro (rfl | rfl)
    · refine ⟨fun j => j.elim0, fun j => j.elim0, ∅, Set.ext fun x => ?_⟩
      exact ⟨fun h => absurd h (Set.notMem_empty _), fun h => absurd h (Set.notMem_empty _)⟩
    · exact ⟨fun j => j.elim0, fun j => j.elim0, Set.univ,
        Set.ext fun _ => ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩⟩

/-- A Boolean combination of `m` Fσ sets is one of `m'` Fσ sets for every `m' ≥ m`: the new sets
are `∅`. So "at most `m`" and "exactly `m`" give the same class. -/
theorem boolFsigma_mono {m m' : ℕ} (hm : m ≤ m') {X : Set (Branch D)} (h : BoolFsigma m X) :
    BoolFsigma m' X := by
  classical
  obtain ⟨F, hF, S, rfl⟩ := h
  refine ⟨fun j => if hj : (j : ℕ) < m then F ⟨j, hj⟩ else ∅, fun j => ?_,
    {T | {j : Fin m | Fin.castLE hm j ∈ T} ∈ S}, ?_⟩
  · dsimp only
    split_ifs
    · exact hF _
    · exact isFsigma_empty
  · ext x
    simp only [Set.mem_ofPred_eq, Fin.val_castLE, Fin.is_lt, dite_true, Fin.eta]

end Bool

/-! ## The maximal profile does not depend on the choice -/

section Lam

variable {D Q : Type} {A : Arena D Q (Fin 3)} (σ : Strategy A .eve) (q : Q) (w : Node D)

/-- When the profiles of the σ-histories at `(w, q)` have a lexicographic maximum `f`, then
`λ q w = f`. -/
theorem lam_eq_of_isLexGreatest (f : ℕ → Bool) (hf : IsLexGreatest (prof 2 '' Hq σ w q) f) :
    lam σ q w = f := by
  classical
  have hex : ∃ f, IsLexGreatest (prof 2 '' Hq σ w q) f := ⟨f, hf⟩
  unfold lam
  rw [dif_pos hex]
  have hc := Classical.choose_spec hex
  exact toLex.injective (le_antisymm (hf.2 _ hc.1) (hc.2 _ hf.1))

/-- Without a lexicographic maximum, `λ q w` is the constant `false`. -/
theorem lam_eq_of_not_exists (h : ¬ ∃ f, IsLexGreatest (prof 2 '' Hq σ w q) f) :
    lam σ q w = fun _ => false := by
  classical
  unfold lam
  rw [dif_neg h]

/-- At a position that is not σ-reachable, `λ q w` is the constant `false`. -/
theorem lam_eq_of_not_reach (h : ¬ Reach σ q w) : lam σ q w = fun _ => false := by
  refine lam_eq_of_not_exists σ q w ?_
  rintro ⟨f, ⟨g, hg, -⟩, -⟩
  exact h ⟨g, hg⟩

/-- The root is a witness: "The root is a witness" (Proposition 24). -/
theorem isWitness_root : IsWitness σ A.init.1 :=
  ⟨List.prefix_refl _, by simp [lastWit]⟩

end Lam

/-! ## Games in which Adam owns every position -/

section Adam

variable {D Q Λ : Type} (A : Arena D Q Λ) (hA : ∀ x, A.owner x = .adam)

include hA in
/-- Eve's strategy when Adam owns every position: it is never asked for a move. -/
def idleSigma : Strategy A .eve where
  move h ho := nomatch ho.symm.trans (hA (A.endPos h))
  move_src h ho := nomatch ho.symm.trans (hA (A.endPos h))

include hA in
/-- When Adam owns every position, the σ-histories of every strategy σ are the histories. -/
theorem isSigmaHistory_iff_of_adam (σ : Strategy A .eve) (h : List A.Edge) :
    IsSigmaHistory A σ h ↔ A.IsHistory h :=
  ⟨And.left, fun hh => ⟨hh, fun _ _ ho => nomatch ho.symm.trans (hA _)⟩⟩

end Adam

/-! ## Plays and histories

The next three lemmas restate `Arena.hist_succ`, `Arena.endPos_hist_succ` and
`Arena.IsPlay.src_eq_endPos` of the shared sanity file of the game notions. -/

section Plays

variable {D Q Λ : Type} (A : Arena D Q Λ)

theorem hist_succ (π : ℕ → A.Edge) (n : ℕ) : A.hist π (n + 1) = A.hist π n ++ [π n] := by
  simp [Arena.hist, List.range_succ]

theorem endPos_hist_succ (π : ℕ → A.Edge) (n : ℕ) :
    A.endPos (A.hist π (n + 1)) = (π n).target := by
  simp [Arena.endPos, hist_succ]

/-- Along a play, edge `n` starts where the history of length `n` ends. -/
theorem src_eq_endPos {π : ℕ → A.Edge} (hπ : A.IsPlay π) :
    ∀ n, (π n).src = A.endPos (A.hist π n)
  | 0 => by simpa [Arena.endPos, Arena.hist] using hπ.1
  | n + 1 => by rw [hπ.2 n, endPos_hist_succ]

end Plays

/-! ## A model of the hypotheses, with a nonempty tower -/

/-- One state, one direction, every edge has label `2` (priority 3), Eve owns every position. -/
def twoArena : Arena Unit Unit (Fin 3) where
  edge _ l _ _ := l = 2
  owner _ := .eve
  init := ([], ())
  total _ := ⟨2, (), (), rfl⟩

/-- The game of the class on `twoArena`: `W1 = 2^ω`, `W2 = ∅`, `W3 = 2^ω`. -/
def twoGame : PrioritizedGame Unit Unit 3 :=
  ⟨twoArena, fun i => if i = 1 then ∅ else Set.univ⟩

theorem twoGame_W0 : twoGame.W 0 = Set.univ := by simp [twoGame]

theorem twoGame_W1 : twoGame.W 1 = ∅ := by simp [twoGame]

/-- In `twoArena` an edge is determined by its source. -/
theorem twoArena_edge_eq (e e' : twoArena.Edge) (h : e.src = e'.src) : e = e' := by
  obtain ⟨s, l, d, p, hl⟩ := e
  obtain ⟨s', l', d', p', hl'⟩ := e'
  have hl2 : l = 2 := hl
  have hl2' : l' = 2 := hl'
  simp only at h
  subst h hl2 hl2'
  rfl

/-- Eve wins every infinite path of `twoGame`: the only label is `2`, and `W3 = 2^ω`. -/
theorem twoGame_eveWins (π : ℕ → twoArena.Edge) : twoGame.eveWins π := by
  have hl : ∀ n, (π n).label = 2 := fun n => (π n).legal
  refine ⟨2, ⟨?_, fun b _ => Fin.le_last b⟩, ?_⟩
  · simp [InfOften, hl, Set.infinite_univ]
  · simp [twoGame]

/-- The memoryless strategy of Eve in `twoGame`. -/
def twoSigma : Strategy twoGame.toGame.arena .eve where
  move h _ := ⟨twoArena.endPos h, 2, (), (), rfl⟩
  move_src _ _ := rfl

theorem twoSigma_winning : twoGame.toGame.IsWinning twoSigma :=
  fun π _ _ => twoGame_eveWins π

/-- The play along the unique branch. -/
def twoPlay : ℕ → twoGame.toGame.arena.Edge :=
  fun n => ⟨(List.replicate n (), ()), 2, (), (), rfl⟩

theorem twoPlay_isPlay : twoGame.toGame.arena.IsPlay twoPlay :=
  ⟨rfl, fun n => by simp [twoPlay, Arena.Edge.target, List.replicate_succ']⟩

theorem twoPlay_consistent : twoSigma.Consistent twoPlay := fun n _ =>
  twoArena_edge_eq _ _ (by rw [src_eq_endPos _ twoPlay_isPlay n]; rfl)

/-- In `twoArena`, a node of depth at least `d + 1` is reached only through an edge of label `2`
leaving a node of depth at least `d`: the last edge. -/
theorem seesTopFrom_two (σ : Strategy twoGame.toGame.arena .eve) (u : Node Unit) (d : ℕ)
    (hu : d + 1 ≤ u.length) : SeesTopFrom σ u d := by
  intro h _ hv
  obtain rfl | ⟨L, b, rfl⟩ := List.eq_nil_or_concat h
  · have hu0 : u = [] := hv.symm
    subst hu0
    simp at hu
  · rw [List.concat_eq_append] at hv ⊢
    refine ⟨L.length, by simp, ?_, ?_⟩
    · have hb : (twoGame.toGame.arena.endPos (L ++ [b])).1 = b.src.1 ++ [b.dir] := by
        simp [Arena.endPos, Arena.Edge.target]
      rw [hv] at hb
      rw [List.getElem_concat_length rfl]
      have := congrArg List.length hb
      simp only [List.length_append, List.length_singleton] at this
      omega
    · rw [List.getElem_concat_length rfl]
      exact b.legal

/-- In `twoGame`, every node is a witness for every strategy. -/
theorem isWitness_two (σ : Strategy twoGame.toGame.arena .eve) (v : Node Unit) :
    IsWitness σ v := by
  have h0 : twoGame.toGame.arena.init.1 = [] := rfl
  have key : ∀ k, k ≤ v.length → lastWit σ v k = k := by
    intro k
    induction k with
    | zero => intro _; simp [lastWit, h0]
    | succ k ih =>
      intro hk
      rw [lastWit, h0, ih (by omega)]
      simp only [List.length_nil, Nat.zero_add]
      rw [if_pos (seesTopFrom_two σ _ k (by simp; omega))]
  refine ⟨by rw [h0]; exact List.nil_prefix, ?_⟩
  rw [h0, List.length_nil, Nat.sub_zero]
  exact key _ le_rfl

/-- In `twoGame`, `Wσ = 2^ω`: the unique branch is the branch of the play `twoPlay`. -/
theorem wsigma_twoSigma : Wsigma twoSigma = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ⟨twoPlay, twoPlay_isPlay, twoPlay_consistent, ?_⟩
  funext n
  rfl

/-- Regression: in `twoGame` the profile tower is all of `2^ω`. -/
theorem w3'_twoSigma : W3' twoSigma = Set.univ := by
  have hw : witSet twoSigma = Set.univ :=
    Set.eq_univ_of_forall fun v => isWitness_two twoSigma v
  have hi : InfNodes (witSet twoSigma) = (Set.univ : Set (Branch Unit)) := by
    refine Set.eq_univ_of_forall fun x => ?_
    simp only [InfNodes, hw, Set.mem_univ, Set.ofPred_true, Set.mem_ofPred_eq]
    exact Set.infinite_univ
  rw [W3', wsigma_twoSigma, hi, Set.univ_union, Set.univ_inter]

/-- The hypotheses of `Statement` are satisfiable: they hold together in `twoGame`. -/
theorem statement_witness :
    ∃ (D Q : Type) (_ : Fintype D) (_ : Fintype Q) (G : PrioritizedGame D Q 3)
      (_ : G.W 0 = Set.univ) (_ : G.W 1 = ∅) (σ : Strategy G.toGame.arena .eve)
      (_ : G.toGame.IsWinning σ), True :=
  ⟨Unit, Unit, inferInstance, inferInstance, twoGame, twoGame_W0, twoGame_W1, twoSigma,
    twoSigma_winning, trivial⟩

end BCMPK6
