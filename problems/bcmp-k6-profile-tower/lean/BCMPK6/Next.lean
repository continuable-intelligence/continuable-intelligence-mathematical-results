import BCMPK6.Main

/-!
# Scope of the main theorem and the next question

* `tower_general`: the conclusion of `Statement` holds for every prioritized game with three
  priorities, with no condition on `W1` and `W2` (Theorem 7 of the note).
* With one state, the previous `q`-reachable node of a node of depth `> |w0|` on a branch of `Wσ`
  is its parent (`isPrevReach_parent`), so the increases and decreases of the maximal profile are
  read from a node to its child (`mem_incrSet_iff_parent`, `mem_decrSet_iff_parent`).
* `withW3 G X`: the game `G` with `W3` replaced by `X`. When `X ⊆ W3`, a strategy of Eve that wins
  `withW3 G X` wins `G`, with the same memory (`isWinning_of_withW3`,
  `winsWithMemoryBound_of_withW3`). For `X = W3' σ` the three sets of `withW3 G (W3' σ)` are
  Boolean combinations of `2 |Q| + 2` Fσ sets (`withW3_tower`).
* `NextQuestion`, stated and not asserted: does Eve, whenever she wins, win `withW3 G (W3' σ)` for
  some winning `σ`?
-/

set_option autoImplicit false

namespace BCMPK6

open BCMP

/-! ## The conclusion without the conditions on `W1` and `W2` -/

/-- The conclusion of `Statement` for every prioritized game with three priorities on finite `D`
and `Q`: no condition on `W1 = G.W 0` and `W2 = G.W 1`. -/
theorem tower_general {D Q : Type} [Finite D] [Fintype Q] (G : PrioritizedGame D Q 3)
    (σ : Strategy G.toGame.arena .eve) (hσ : G.toGame.IsWinning σ) :
    W3' σ ⊆ G.W 2 ∧ BoolFsigma (2 * Fintype.card Q + 2) (W3' σ) := by
  refine ⟨fun x hx => ?_, boolFsigma_W3' σ⟩
  obtain ⟨hxw, hx | hx⟩ := hx
  · exact witness_mem_W2 G σ hσ x hxw hx
  · obtain ⟨q, hdq, hiq⟩ := Set.mem_iUnion.1 hx
    exact tower_mem_W2 G σ hσ x hxw q hdq hiq

/-- `Statement` is the case `W1 = 2^ω`, `W2 = ∅` of `tower_general`. -/
theorem statement_of_general : Statement :=
  fun _ _ _ _ G _ _ σ hσ => tower_general G σ hσ

/-! ## One state: from a node to its child -/

section OneState

variable {D Q : Type} [Subsingleton Q] {A : Arena D Q (Fin 3)} (σ : Strategy A .eve)

/-- With one state, every prefix of depth `≥ |w0|` of a branch of `Wσ` is σ-reachable. -/
theorem reach_of_mem_wsigma {x : Branch D} (hx : x ∈ Wsigma σ) (q : Q) {m : ℕ}
    (hm : A.init.1.length ≤ m) : Reach σ q (prefixNode x m) := by
  obtain ⟨π, hπ, hc, rfl⟩ := hx
  refine ⟨A.hist π (m - A.init.1.length), isSigmaHistory_hist σ hπ hc _, ?_⟩
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  rw [endPos_hist_node hπ]
  congr 1
  omega

/-- With one state, the previous `q`-reachable node of a node of depth `n > |w0|` on a branch of
`Wσ` is its parent, of depth `n - 1`. -/
theorem isPrevReach_parent {x : Branch D} (hx : x ∈ Wsigma σ) (q : Q) {n : ℕ}
    (hn : A.init.1.length < n) : IsPrevReach σ q (prefixNode x n) (n - 1) := by
  refine ⟨by rw [prefixNode_length]; omega, ?_, fun j h1 h2 => ?_⟩
  · rw [prefixNode_take x (by omega)]
    exact reach_of_mem_wsigma σ hx q (by omega)
  · rw [prefixNode_length] at h2
    omega

/-- With one state, on a branch of `Wσ` below the root, the maximal profile increases at a node
iff it is lexicographically greater there than at the parent. -/
theorem mem_incrSet_iff_parent {x : Branch D} (hx : x ∈ Wsigma σ) (q : Q) {n : ℕ}
    (hn : A.init.1.length < n) :
    prefixNode x n ∈ incrSet σ q ↔
      LexLt (lam σ q (prefixNode x (n - 1))) (lam σ q (prefixNode x n)) := by
  have hp := isPrevReach_parent σ hx q hn
  constructor
  · rintro ⟨-, k, hk, hlt⟩
    rw [isPrevReach_unique hk hp, prefixNode_take x (by omega)] at hlt
    exact hlt
  · intro hlt
    refine ⟨reach_of_mem_wsigma σ hx q hn.le, n - 1, hp, ?_⟩
    rw [prefixNode_take x (by omega)]
    exact hlt

/-- With one state, on a branch of `Wσ` below the root, the maximal profile decreases at a node
iff it is lexicographically smaller there than at the parent. -/
theorem mem_decrSet_iff_parent {x : Branch D} (hx : x ∈ Wsigma σ) (q : Q) {n : ℕ}
    (hn : A.init.1.length < n) :
    prefixNode x n ∈ decrSet σ q ↔
      LexLt (lam σ q (prefixNode x n)) (lam σ q (prefixNode x (n - 1))) := by
  have hp := isPrevReach_parent σ hx q hn
  constructor
  · rintro ⟨-, k, hk, hlt⟩
    rw [isPrevReach_unique hk hp, prefixNode_take x (by omega)] at hlt
    exact hlt
  · intro hlt
    refine ⟨reach_of_mem_wsigma σ hx q hn.le, n - 1, hp, ?_⟩
    rw [prefixNode_take x (by omega)]
    exact hlt

end OneState

/-! ## Replacing `W3` by a subset -/

section Replace

variable {D Q : Type}

/-- The game `G` with `W3 = G.W 2` replaced by `X`; arena, `W1` and `W2` unchanged. -/
def withW3 (G : PrioritizedGame D Q 3) (X : Set (Branch D)) : PrioritizedGame D Q 3 :=
  ⟨G.arena, fun i => if i = 2 then X else G.W i⟩

/-- When `X ⊆ W3`, every strategy of Eve that wins `withW3 G X` wins `G`. -/
theorem isWinning_of_withW3 (G : PrioritizedGame D Q 3) {X : Set (Branch D)}
    (hX : X ⊆ G.W 2) (τ : Strategy G.toGame.arena .eve)
    (hτ : (withW3 G X).toGame.IsWinning τ) : G.toGame.IsWinning τ := by
  intro π hπ hc
  have h : (withW3 G X).eveWins π := hτ π hπ hc
  obtain ⟨i, hi, hb⟩ := h
  change G.eveWins π
  refine ⟨i, hi, ?_⟩
  change G.arena.branch π ∈ (if i = 2 then X else G.W i) at hb
  split_ifs at hb with h2
  · subst h2
    exact hX hb
  · exact hb

/-- When `X ⊆ W3`, Eve wins `G` with every memory with which she wins `withW3 G X`. -/
theorem winsWithMemory_of_withW3 (G : PrioritizedGame D Q 3) {X : Set (Branch D)}
    (hX : X ⊆ G.W 2) (M : Type) (h : WinsWithMemory (withW3 G X).toGame .eve M) :
    WinsWithMemory G.toGame .eve M := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, isWinning_of_withW3 G hX S.toStrategy hS⟩

/-- When `X ⊆ W3`, Eve wins `G` with at most `c` memory states if she wins `withW3 G X` with at
most `c` memory states. -/
theorem winsWithMemoryBound_of_withW3 (G : PrioritizedGame D Q 3) {X : Set (Branch D)}
    (hX : X ⊆ G.W 2) (c : ℕ) (h : WinsWithMemoryBound (withW3 G X).toGame .eve c) :
    WinsWithMemoryBound G.toGame .eve c := by
  obtain ⟨M, hM, hc, hw⟩ := h
  exact ⟨M, hM, hc, winsWithMemory_of_withW3 G hX M hw⟩

theorem boolFsigma_univ (m : ℕ) : BoolFsigma m (Set.univ : Set (Branch D)) :=
  boolFsigma_mono (Nat.zero_le m) ((boolFsigma_zero_iff _).2 (Or.inr rfl))

theorem boolFsigma_emptyset (m : ℕ) : BoolFsigma m (∅ : Set (Branch D)) :=
  boolFsigma_mono (Nat.zero_le m) ((boolFsigma_zero_iff _).2 (Or.inl rfl))

/-- For a winning `σ` in a game with `W1 = 2^ω` and `W2 = ∅`, the game `withW3 G (W3' σ)` has the
same arena, `W1 = 2^ω`, `W2 = ∅`, `W3' σ ⊆ W3` in place of `W3`, and each of its three sets is a
Boolean combination of `2 |Q| + 2` Fσ sets. -/
theorem withW3_tower [Finite D] [Fintype Q] (G : PrioritizedGame D Q 3)
    (h0 : G.W 0 = Set.univ) (h1 : G.W 1 = ∅) (σ : Strategy G.toGame.arena .eve)
    (hσ : G.toGame.IsWinning σ) :
    (withW3 G (W3' σ)).arena = G.arena ∧ (withW3 G (W3' σ)).W 0 = Set.univ ∧
      (withW3 G (W3' σ)).W 1 = ∅ ∧ (withW3 G (W3' σ)).W 2 = W3' σ ∧ W3' σ ⊆ G.W 2 ∧
      ∀ i, BoolFsigma (2 * Fintype.card Q + 2) ((withW3 G (W3' σ)).W i) := by
  have hT := tower_general G σ hσ
  refine ⟨rfl, ?_, ?_, ?_, hT.1, fun i => ?_⟩
  · simpa [withW3] using h0
  · simpa [withW3] using h1
  · simp [withW3]
  · fin_cases i
    · simpa [withW3, h0] using boolFsigma_univ (D := D) (2 * Fintype.card Q + 2)
    · simpa [withW3, h1] using boolFsigma_emptyset (D := D) (2 * Fintype.card Q + 2)
    · simpa [withW3] using hT.2

end Replace

/-! ## The next question -/

/-- The next question, stated and not asserted: in every prioritized Borel game with three
priorities on finite `D` and `Q`, with `W1 = 2^ω` and `W2 = ∅`, that Eve wins, is there a winning
strategy `σ` of Eve such that Eve wins the game `withW3 G (W3' σ)`, in which `W3` is replaced by the
profile tower of `σ`? -/
def NextQuestion : Prop :=
  ∀ (D Q : Type) [Fintype D] [Fintype Q] (G : PrioritizedGame D Q 3), G.IsBorel →
    G.W 0 = Set.univ → G.W 1 = ∅ → G.toGame.Wins .eve →
    ∃ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ ∧
      (withW3 G (W3' σ)).toGame.Wins .eve

end BCMPK6
