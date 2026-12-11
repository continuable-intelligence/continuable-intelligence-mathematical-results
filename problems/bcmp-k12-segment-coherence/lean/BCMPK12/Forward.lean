import BCMPK12.Coherence

/-!
# From a strategy with memory to segment strategies of bounded coherence

Fix a strategy with memory `S = (M, m0, δ, choice)` of Eve and a choice `rep` of lexicographically
greatest landing histories, and let `σ := S.toStrategy`.

* `memTau S rep`: the segment strategy that, at `y`, starts `S` in the memory state reached after
  `rep σ y` and plays `S` along the segment.
* `segResidual_memTau`: its segment residual at `y` after `g` is a function of the memory state
  after `g` and of the end of `g`; hence its coherence is at most `|M|` (`coh_memTau_le`).
* `play_of_hist`: a sequence of edges whose prefixes are σ-histories is a play consistent with `σ`.
* `winsSeg_memTau`: if `σ` wins a game of the class, `memTau S rep` wins the segment game from every
  landing of `σ`. After `rep σ y` the segment strategy is the strategy `σ` itself: a first edge of
  label `Fin.last 2` lands in `T rep σ y` by definition, and with no such edge the play of `σ` that
  begins with `rep σ y` sees priority 3 finitely often, so it is won only with finitely many edges
  of label `1`.
* `forward`: the direction from memory to coherence.
-/

set_option autoImplicit false

namespace BCMPK12

open BCMP BCMPK8

section Mem

variable {D Q : Type} {A : Arena D Q (Fin 3)} {M : Type} (S : MemStrategy A .eve M)

/-- The move of `S` started in the memory state `m` at `u`, after the list `c` read from `u`. -/
noncomputable def mv (m : M) (u : Pos D Q) (c : List A.Edge) : A.Edge :=
  if ho : A.owner (endFrom A u c) = .eve then S.choose (c.foldl S.update m) (endFrom A u c) ho
  else someEdge A (endFrom A u c)

theorem mv_src (m : M) (u : Pos D Q) (c : List A.Edge) : (mv S m u c).src = endFrom A u c := by
  unfold mv
  split_ifs with ho
  · exact S.choose_src _ _ ho
  · rfl

theorem mv_append (m : M) (u : Pos D Q) (g c : List A.Edge) :
    mv S m u (g ++ c) = mv S (g.foldl S.update m) (endFrom A u g) c := by
  simp only [mv, endFrom_append, List.foldl_append]

/-- The segment strategy given by `S`: at `y` it starts `S` in the memory state after `rep σ y`. -/
noncomputable def memTau (rep : Strategy A .eve → Pos D Q → List A.Edge) : SegStrategy A where
  move y g := mv S (S.memory (rep S.toStrategy y)) y g
  move_src y g := mv_src S _ y g

/-- The residual of `S` started in `m` at `u`. -/
noncomputable def memResidual (m : M) (u : Pos D Q) : List A.Edge → Option A.Edge := by
  classical
  exact fun c =>
    if IsPathFrom A u c ∧ A.owner (endFrom A u c) = .eve then some (mv S m u c) else none

theorem segResidual_memTau (rep : Strategy A .eve → Pos D Q → List A.Edge) (y : Pos D Q)
    (g : List A.Edge) :
    segResidual (memTau S rep) y g =
      memResidual S (g.foldl S.update (S.memory (rep S.toStrategy y))) (endFrom A y g) := by
  funext c
  simp only [segResidual, memResidual, memTau, mv_append]

/-- **Coherence at most `|M|`.** -/
theorem coh_memTau_le [Fintype M] (rep : Strategy A .eve → Pos D Q → List A.Edge)
    (u : Pos D Q) : coh (memTau S rep) u ≤ Fintype.card M := by
  have hsub : {r | ∃ h : List A.Edge,
      BCMPK8.IsSigmaHistory A (sigmaStar (memTau S rep)) h ∧ A.endPos h = u ∧
      segResidual (memTau S rep) (lnd h) (BCMPK10.suf h) = r} ⊆
      Set.range fun m => memResidual S m u := by
    rintro r ⟨h, -, hu, rfl⟩
    refine ⟨(BCMPK10.suf h).foldl S.update (S.memory (rep S.toStrategy (lnd h))), ?_⟩
    rw [segResidual_memTau, endFrom_lnd_suf, hu]
  refine (Set.encard_le_encard hsub).trans ?_
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]

end Mem

section Plays

variable {D Q : Type} {A : Arena D Q (Fin 3)}

/-- A sequence of edges whose prefixes are σ-histories is a play consistent with `σ`. -/
theorem play_of_hist {pl : Player} (σ : Strategy A pl) (ζ : ℕ → A.Edge)
    (h : ∀ n, BCMPK8.IsSigmaHistory A σ (A.hist ζ n)) : A.IsPlay ζ ∧ σ.Consistent ζ := by
  have htake : ∀ n, (A.hist ζ (n + 1)).take n = A.hist ζ n := fun n => by
    rw [BCMPK8.hist_succ, List.take_left' (by simp [Arena.hist])]
  have hget : ∀ n (hn : n < (A.hist ζ (n + 1)).length), (A.hist ζ (n + 1))[n]'hn = ζ n :=
    fun n hn => by simp [Arena.hist]
  have hlen : ∀ n, n < (A.hist ζ (n + 1)).length := fun n => by simp [Arena.hist]
  have key : ∀ n, (ζ n).src = A.endPos (A.hist ζ n) := fun n => by
    have := (h (n + 1)).1 n (hlen n)
    rwa [hget, htake] at this
  refine ⟨⟨key 0, fun n => by rw [key (n + 1), BCMPK8.endPos_hist_succ]⟩, fun n ho => ?_⟩
  have ho' : A.owner (A.endPos ((A.hist ζ (n + 1)).take n)) = pl := by rwa [htake]
  have := (h (n + 1)).2 n (hlen n) ho'
  rw [hget] at this
  rw [this]
  exact move_congr σ (htake n) _ _

end Plays

section SegmentGame

variable {D Q : Type} (G : PrioritizedGame D Q 3)

/-- The infinite path `ξ` from the end of `ρ`, read after `ρ`. -/
def concat (ρ : List G.toGame.arena.Edge) (ξ : ℕ → G.toGame.arena.Edge) (n : ℕ) :
    G.toGame.arena.Edge :=
  if hn : n < ρ.length then ρ[n]'hn else ξ (n - ρ.length)

theorem hist_concat (ρ : List G.toGame.arena.Edge) (ξ : ℕ → G.toGame.arena.Edge) (n : ℕ) :
    G.toGame.arena.hist (concat G ρ ξ) n = (ρ ++ G.toGame.arena.hist ξ n).take n := by
  apply List.ext_getElem
  · simp [Arena.hist]
  · intro i h1 h2
    have hi : i < n := by simpa [Arena.hist] using h1
    simp only [Arena.hist, List.getElem_map, List.getElem_range, List.getElem_take, concat]
    split_ifs with hr
    · rw [List.getElem_append_left hr]
    · rw [List.getElem_append_right (by omega)]
      simp

theorem concat_add (ρ : List G.toGame.arena.Edge) (ξ : ℕ → G.toGame.arena.Edge) (m : ℕ) :
    concat G ρ ξ (ρ.length + m) = ξ m := by
  simp [concat]

variable {G}

/-- After a σ-history `ρ` ending at `y`, a path from `y` consistent with the segment strategy given
by `S` from the memory state after `ρ` extends `ρ` to σ-histories. -/
theorem append_hist_isSigmaHistory {M : Type} (S : MemStrategy G.toGame.arena .eve M)
    {ρ : List G.toGame.arena.Edge} {y : Pos D Q}
    (hρ : BCMPK8.IsSigmaHistory G.toGame.arena S.toStrategy ρ) (hy : G.toGame.arena.endPos ρ = y)
    {ξ : ℕ → G.toGame.arena.Edge} (hξ : IsPathInf G.toGame.arena y ξ)
    (hc : ∀ n, G.toGame.arena.owner (ξ n).src = .eve →
      ξ n = mv S (S.memory ρ) y (G.toGame.arena.hist ξ n)) :
    ∀ m, BCMPK8.IsSigmaHistory G.toGame.arena S.toStrategy (ρ ++ G.toGame.arena.hist ξ m)
  | 0 => by simpa [Arena.hist] using hρ
  | m + 1 => by
    rw [BCMPK8.hist_succ, ← List.append_assoc]
    have hend : G.toGame.arena.endPos (ρ ++ G.toGame.arena.hist ξ m) =
        endFrom G.toGame.arena y (G.toGame.arena.hist ξ m) := by
      rw [BCMPK8.endPos_append, hy]
    refine isSigmaHistory_snoc _ _ _ (append_hist_isSigmaHistory S hρ hy hξ hc m)
      ((hξ.src_eq m).trans hend.symm) fun ho => ?_
    have ho' : G.toGame.arena.owner (ξ m).src = .eve := by
      rw [hξ.src_eq m, ← hend]; exact ho
    rw [hc m ho']
    unfold mv
    rw [dif_pos (by rw [← hend]; exact ho)]
    refine choose_congr S ?_ hend.symm _ _
    simp [MemStrategy.memory, List.foldl_append]

/-- **Segment games from memory.** If `S.toStrategy` wins a game of the class, the segment strategy
`memTau S rep` wins the segment game from every landing of `S.toStrategy`. -/
theorem winsSeg_memTau (hW1 : G.W 1 = ∅) {M : Type} (S : MemStrategy G.toGame.arena .eve M)
    (hS : G.toGame.IsWinning S.toStrategy)
    (rep : Strategy G.toGame.arena .eve → Pos D Q → List G.toGame.arena.Edge)
    (hrep : IsRepChoice rep) :
    ∀ y ∈ Dom S.toStrategy, WinsSeg rep S.toStrategy (memTau S rep) y := by
  classical
  intro y hy ξ hξ hc
  obtain ⟨hρ, hρy, -⟩ := (hrep S.toStrategy y hy).1
  set ρ := rep S.toStrategy y with hρdef
  have hall := append_hist_isSigmaHistory S hρ hρy hξ (fun n ho => hc n ho)
  by_cases htop : ∃ t, (ξ t).label = Fin.last 2
  · left
    refine ⟨Nat.find htop, fun i hi => Nat.find_min htop hi, Nat.find_spec htop, ?_⟩
    refine ⟨G.toGame.arena.hist ξ (Nat.find htop), ξ (Nat.find htop), fun x hx => ?_,
      Nat.find_spec htop, ?_, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact Nat.find_min htop (List.mem_range.1 hi)
    · have := hall (Nat.find htop + 1)
      rwa [BCMPK8.hist_succ, ← List.append_assoc] at this
  · right
    simp only [not_exists] at htop
    refine ⟨htop, ?_⟩
    obtain ⟨hplay, hcons⟩ := play_of_hist S.toStrategy (concat G ρ ξ) fun n => by
      rw [hist_concat]
      exact BCMPK10.isSigmaHistory_take G.toGame.arena _ (hall n) n
    obtain ⟨i, hmax, hb⟩ := hS _ hplay hcons
    have hfin2 : {n | (concat G ρ ξ n).label = Fin.last 2}.Finite := by
      refine (Set.finite_lt_nat ρ.length).subset fun n hn => ?_
      by_contra hge
      simp only [Set.mem_ofPred_eq, not_lt] at hge hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [concat_add] at hn
      exact htop m hn
    have hpre : {m | (ξ m).label = 1} =
        (fun m => ρ.length + m) ⁻¹' {n | (concat G ρ ξ n).label = 1} := by
      ext m
      simp [concat_add]
    rw [hpre]
    refine Set.Finite.preimage (fun a _ b _ hab => by simpa using hab) ?_
    fin_cases i
    · by_contra hinf
      exact absurd (hmax.2 1 hinf) (by decide)
    · change G.toGame.arena.branch _ ∈ G.W 1 at hb
      rw [hW1] at hb
      exact absurd hb (Set.notMem_empty _)
    · exact absurd hmax.1 (Set.not_infinite.2 hfin2)

end SegmentGame

/-- **Memory to coherence.** In a game of the class, if Eve wins with at most `c` memory states,
then there are a winning strategy `σ` and a segment strategy that wins the segment game from every
landing of `σ` and has coherence at most `c` everywhere. -/
theorem forward {D Q : Type} (G : PrioritizedGame D Q 3) (hW1 : G.W 1 = ∅)
    (rep : Strategy G.toGame.arena .eve → Pos D Q → List G.toGame.arena.Edge)
    (hrep : IsRepChoice rep) (c : ℕ) (hw : WinsWithMemoryBound G.toGame .eve c) :
    ∃ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ ∧
      ∃ τ : SegStrategy G.toGame.arena,
        (∀ y ∈ Dom σ, WinsSeg rep σ τ y) ∧ ∀ u : Pos D Q, coh τ u ≤ c := by
  obtain ⟨M, hM, hcard, S, hS⟩ := hw
  exact ⟨S.toStrategy, hS, memTau S rep, winsSeg_memTau hW1 S hS rep hrep,
    fun u => (coh_memTau_le S rep u).trans (by exact_mod_cast hcard)⟩

end BCMPK12
