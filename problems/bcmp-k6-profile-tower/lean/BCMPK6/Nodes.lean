import BCMPK6.Konig
import BCMPK6.LexLimit

/-!
# Nodes along a branch, `FinNodes` is Fσ, `Wσ` is closed (Lemmas 9, 12 and 13 of the note)

1. Prefix nodes of a branch; the end node of a history is `w0` followed by its directions, so a
   history ending at a prefix node of `x` follows the directions of `x`; the histories of a play
   are σ-histories ending at the prefix nodes of its branch.
2. With finite `D` and `Q`, every `Hq σ w q` is finite, so at a σ-reachable `(w, q)` the maximal
   profile `λ q w` is the profile of some σ-history ending there; the previous `q`-reachable depth
   is unique.
3. Lemmas 12 and 13: `FinNodes N` is Fσ (a countable union of the closed sets "no prefix of depth
   `≥ k` lies in `N`"), and `Wσ` is closed (by Kőnig's lemma it is the intersection over `L` of the
   clopen sets "the prefix of depth `|w0| + L` is the end node of a σ-history of length `L`"; the
   sentence after the proof of Proposition 23: "the set `Wσ` in the proof above is topologically
   closed").
-/

set_option autoImplicit false

namespace BCMPK6

open BCMP Topology

variable {D : Type}

/-! ## 1. Prefix nodes and histories -/

theorem prefixNode_length (x : Branch D) (n : ℕ) : (prefixNode x n).length = n := by
  simp [prefixNode]

theorem prefixNode_succ (x : Branch D) (n : ℕ) :
    prefixNode x (n + 1) = prefixNode x n ++ [x n] := by
  simp [prefixNode, List.range_succ]

theorem prefixNode_take (x : Branch D) {m n : ℕ} (h : m ≤ n) :
    (prefixNode x n).take m = prefixNode x m := by
  apply List.ext_getElem
  · rw [List.length_take, prefixNode_length, prefixNode_length]
    omega
  · intro i h1 h2
    simp [prefixNode]

section Hist

variable {Q : Type} {A : Arena D Q (Fin 3)}

/-- The end node of a history is the initial node followed by the directions of its edges. -/
theorem endPos_node (k : ℕ) : ∀ h : List A.Edge, A.IsHistory h → h.length = k →
    (A.endPos h).1 = A.init.1 ++ h.map Arena.Edge.dir := by
  induction k with
  | zero =>
    intro h _ hl
    rw [List.length_eq_zero_iff.mp hl]
    simp [Arena.endPos]
  | succ k ih =>
    intro h' hh hl
    obtain ⟨h, e, rfl, hh0, hl0, he⟩ := history_snoc A h' k hh hl
    have h1 : A.endPos (h ++ [e]) = e.target := by simp [Arena.endPos]
    rw [h1]
    change e.src.1 ++ [e.dir] = _
    rw [he, ih h hh0 hl0]
    simp

/-- A history ending at the prefix node of depth `n` of `x` follows the directions of `x`. -/
theorem dir_of_endPos (x : Branch D) (n : ℕ) (h : List A.Edge) (hh : A.IsHistory h)
    (hv : (A.endPos h).1 = prefixNode x n) (i : ℕ) (hi : i < h.length) :
    (h[i]'hi).dir = x (A.init.1.length + i) := by
  have e := endPos_node h.length h hh rfl
  rw [hv] at e
  have hlen : n = A.init.1.length + h.length := by
    have := congrArg List.length e
    simpa [prefixNode_length] using this
  have hj : A.init.1.length + i < (prefixNode x n).length := by
    rw [prefixNode_length]
    omega
  have := List.getElem_of_eq e hj
  rw [List.getElem_append_right (by simp)] at this
  simpa [prefixNode] using this.symm

theorem hist_length (π : ℕ → A.Edge) (n : ℕ) : (A.hist π n).length = n := by
  simp [Arena.hist]

theorem hist_take (π : ℕ → A.Edge) {m n : ℕ} (h : m ≤ n) : (A.hist π n).take m = A.hist π m := by
  apply List.ext_getElem
  · rw [List.length_take, hist_length, hist_length]
    omega
  · intro i h1 h2
    simp [Arena.hist]

theorem hist_getElem (π : ℕ → A.Edge) {n i : ℕ} (hi : i < (A.hist π n).length) :
    (A.hist π n)[i]'hi = π i := by
  simp [Arena.hist]

/-- The histories of a play consistent with `σ` are σ-histories. -/
theorem isSigmaHistory_hist (σ : Strategy A .eve) {π : ℕ → A.Edge} (hπ : A.IsPlay π)
    (hc : σ.Consistent π) (n : ℕ) : IsSigmaHistory A σ (A.hist π n) := by
  refine ⟨fun i hi => ?_, fun i hi ho => ?_⟩
  · have hi' : i < n := by rwa [hist_length] at hi
    rw [hist_take π hi'.le, hist_getElem]
    exact src_eq_endPos A hπ i
  · have hi' : i < n := by rwa [hist_length] at hi
    have e := hist_take π hi'.le
    have ho' : A.owner (A.endPos (A.hist π i)) = .eve := by rw [← e]; exact ho
    rw [hist_getElem, hc i ho']
    exact move_congr σ _ _ e.symm _ _

/-- Along a play, the history of length `n` ends at the prefix node of depth `|w0| + n` of the
branch of the play. -/
theorem endPos_hist_node {π : ℕ → A.Edge} (hπ : A.IsPlay π) (n : ℕ) :
    (A.endPos (A.hist π n)).1 = prefixNode (A.branch π) (A.init.1.length + n) := by
  induction n with
  | zero =>
    apply List.ext_getElem
    · simp [Arena.endPos, Arena.hist, prefixNode_length]
    · intro i h1 h2
      have hi : i < A.init.1.length := by simpa [prefixNode_length] using h2
      simp [Arena.endPos, Arena.hist, prefixNode, Arena.branch, hi]
  | succ n ih =>
    rw [endPos_hist_succ, show A.init.1.length + (n + 1) = A.init.1.length + n + 1 by omega,
      prefixNode_succ, ← ih, ← src_eq_endPos A hπ n]
    simp [Arena.Edge.target, Arena.branch]

/-! ## 2. Finiteness of `Hq`, attained maxima, the previous reachable depth -/

theorem hq_finite [Finite D] [Finite Q] (σ : Strategy A .eve) (w : Node D) (q : Q) :
    (Hq σ w q).Finite := by
  refine (histories_finite A (w.length - A.init.1.length)).subset ?_
  rintro h ⟨⟨hh, -⟩, hv⟩
  refine ⟨hh, ?_⟩
  have := endPos_length A h.length h hh rfl
  simp only [hv] at this
  omega

/-- At a σ-reachable `(w, q)` the maximal profile is the profile of a σ-history ending there. -/
theorem lam_attained [Finite D] [Finite Q] (σ : Strategy A .eve) (q : Q) (w : Node D)
    (hr : Reach σ q w) : ∃ h ∈ Hq σ w q, lam σ q w = prof 2 h := by
  obtain ⟨h, hmem, hmax⟩ :=
    Set.exists_max_image _ (fun h => toLex (prof (2 : Fin 3) h)) (hq_finite σ w q) hr
  refine ⟨h, hmem, lam_eq_of_isLexGreatest σ q w _ ⟨⟨h, hmem, rfl⟩, ?_⟩⟩
  rintro g ⟨h', hh', rfl⟩
  exact hmax h' hh'

theorem isPrevReach_unique {σ : Strategy A .eve} {q : Q} {w : Node D} {k k' : ℕ}
    (h1 : IsPrevReach σ q w k) (h2 : IsPrevReach σ q w k') : k = k' := by
  rcases lt_trichotomy k k' with h | h | h
  · exact absurd h2.2.1 (h1.2.2 k' h h2.1)
  · exact h
  · exact absurd h1.2.1 (h2.2.2 k h h1.1)

end Hist

/-! ## 3. Lemmas 12 and 13: `FinNodes N` is Fσ, `Wσ` is closed -/

theorem prefixNode_eq_ofFn (x : Branch D) (n : ℕ) :
    prefixNode x n = List.ofFn (fun i : Fin n => x i) := by
  apply List.ext_getElem
  · simp [prefixNode]
  · intro i h1 h2
    simp [prefixNode]

/-- Every set of nodes of depth `n` has a closed (indeed clopen) preimage. -/
theorem isClosed_prefixNode_preimage (n : ℕ) (T : Set (Node D)) :
    IsClosed[branchTopology D] {x | prefixNode x n ∈ T} := by
  let _ : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  change IsClosed {x : ℕ → D | prefixNode x n ∈ T}
  have hc : Continuous (fun x : ℕ → D => (fun i : Fin n => x i)) :=
    continuous_pi fun i => continuous_apply (i : ℕ)
  have : {x : ℕ → D | prefixNode x n ∈ T} =
      (fun x : ℕ → D => (fun i : Fin n => x i)) ⁻¹' {r | List.ofFn r ∈ T} := by
    ext x
    simp [prefixNode_eq_ofFn]
  rw [this]
  exact (isClosed_discrete _).preimage hc

/-- **Lemma 12.** The co-Büchi set `FinNodes N` is Fσ. -/
theorem finNodes_isFsigma (N : Set (Node D)) : IsFsigma (FinNodes N) := by
  refine ⟨fun k => {x | ∀ n, k ≤ n → prefixNode x n ∉ N}, fun k => ?_, ?_⟩
  · dsimp only
    have : {x : Branch D | ∀ n, k ≤ n → prefixNode x n ∉ N} =
        ⋂ n, {x | k ≤ n → prefixNode x n ∉ N} := by
      ext x; simp
    rw [this]
    refine @isClosed_iInter _ _ (branchTopology D) _ fun n => ?_
    by_cases hk : k ≤ n
    · simpa [hk] using isClosed_prefixNode_preimage n Nᶜ
    · simp [hk]
  · ext x
    simp only [FinNodes, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h.bddAbove
      exact ⟨k + 1, fun n hn hN => by have := hk hN; omega⟩
    · rintro ⟨k, hk⟩
      refine (Set.finite_lt_nat k).subset fun n hn => ?_
      by_contra h
      exact hk n (by simpa using h) hn

section Closed

variable {Q : Type} {A : Arena D Q (Fin 3)}

/-- The end nodes of the σ-histories of length `L`. -/
def endNodes (σ : Strategy A .eve) (L : ℕ) : Set (Node D) :=
  {v | ∃ h, IsSigmaHistory A σ h ∧ h.length = L ∧ (A.endPos h).1 = v}

/-- `Wσ` is the set of branches whose prefix of depth `|w0| + L` is the end node of a σ-history
of length `L`, for every `L` (Kőnig's lemma for `⊇`). -/
theorem wsigma_eq [Finite D] [Finite Q] (σ : Strategy A .eve) :
    Wsigma σ = ⋂ L, {x | prefixNode x (A.init.1.length + L) ∈ endNodes σ L} := by
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨π, hπ, hc, rfl⟩ L
    exact ⟨A.hist π L, isSigmaHistory_hist σ hπ hc L, hist_length π L, endPos_hist_node hπ L⟩
  · intro hx
    obtain ⟨ρ, hρ, hc, hd⟩ := konig_play σ (fun i => x (A.init.1.length + i)) (fun _ _ => True)
      (fun L => by
        obtain ⟨h, hs, hl, hv⟩ := hx L
        exact ⟨h, hs, hl, fun i hi => ⟨dir_of_endPos x _ h hs.1 hv i hi, trivial⟩⟩)
    refine ⟨ρ, hρ, hc, funext fun n => ?_⟩
    by_cases hn : n < A.init.1.length
    · obtain ⟨h, -, hl, hv⟩ := hx 0
      rw [List.length_eq_zero_iff.mp hl] at hv
      have h0 : A.init.1 = prefixNode x A.init.1.length := by simpa [Arena.endPos] using hv
      have := List.getElem_of_eq h0 hn
      simp only [Arena.branch, dif_pos hn]
      simpa [prefixNode] using this
    · simp only [Arena.branch, dif_neg hn]
      rw [(hd (n - A.init.1.length)).1]
      congr 1
      omega

/-- **Lemma 13.** `Wσ` is closed ("the set `Wσ` in the proof above is topologically closed",
after the proof of Proposition 23, p. 17). -/
theorem wsigma_isClosed [Finite D] [Finite Q] (σ : Strategy A .eve) :
    IsClosed[branchTopology D] (Wsigma σ) := by
  rw [wsigma_eq σ]
  exact @isClosed_iInter _ _ (branchTopology D) _ fun L => isClosed_prefixNode_preimage _ _

end Closed

end BCMPK6
