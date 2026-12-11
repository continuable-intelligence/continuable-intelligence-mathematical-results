import BCMPK12.Forward

/-!
# Composition of segment strategies

Let `σ` be a winning strategy of Eve in a game of the class, `rep` a choice of lexicographically
greatest landing histories, and `τ` a segment strategy that wins the segment game from every
landing of `σ`. Then `sigmaStar τ` is winning (`sigmaStar_winning`).

Along a play `π` consistent with `sigmaStar τ`, write `y n` for the last landing of the first `n`
edges and `s n` for the part after it.

* `segInv`: `y n` is a landing of `σ`, and `s n` is a path from `y n` consistent with `τ` at `y n`
  and with no edge of label `Fin.last 2`. At an edge of label `Fin.last 2` the segment `s n`
  extended by that edge extends to an infinite path from `y n` consistent with `τ`
  (`exists_consistent_extension`), whose first edge of label `Fin.last 2` is that edge; so its
  target lies in `T rep σ (y n)` (`step_mem_T`), and `T rep σ y` consists of landings of `σ`
  (`T_subset_Dom`).
* Finitely many edges of label `Fin.last 2` (`finite_case`): from the step after the last of them,
  the play is an infinite path from the last landing consistent with `τ`; it has no edge of label
  `Fin.last 2`, so it has finitely many edges of label `1`. The maximal label seen infinitely often
  is `0`, and `W_1 = 2^ω`.
* Infinitely many (`infinite_case`): the top profiles of `rep σ (y n)` do not decrease and increase
  strictly at every edge of label `Fin.last 2` (`prof_rep_lt_succ`); their limit has infinitely many
  `true`, and Kőnig's lemma gives a play of `σ` on the branch of `π` with infinitely many edges of
  label `Fin.last 2`. That play is won by Eve, so the branch lies in `W_3`.
-/

set_option autoImplicit false

namespace BCMPK12

open BCMP BCMPK8

/-! ## Finite segments -/

section Seg

variable {D Q : Type} {A : Arena D Q (Fin 3)}

/-- The finite list `g` from `y` is consistent with `τ` at `y`. -/
def SegCons (τ : SegStrategy A) (y : Pos D Q) (g : List A.Edge) : Prop :=
  ∀ (i : ℕ) (hi : i < g.length), A.owner (g[i]'hi).src = .eve → g[i]'hi = τ.move y (g.take i)

theorem isPathFrom_snoc {y : Pos D Q} {g : List A.Edge} {e : A.Edge} (hp : IsPathFrom A y g)
    (he : e.src = endFrom A y g) : IsPathFrom A y (g ++ [e]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i g.length with hlt | hge
  · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
    exact hp i hlt
  · have : i = g.length := by omega
    subst this
    simp [he]

theorem segCons_snoc {τ : SegStrategy A} {y : Pos D Q} {g : List A.Edge} {e : A.Edge}
    (hc : SegCons τ y g) (he : A.owner e.src = .eve → e = τ.move y g) :
    SegCons τ y (g ++ [e]) := by
  intro i hi ho
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i g.length with hlt | hge
  · rw [List.getElem_append_left hlt] at ho ⊢
    rw [List.take_append_of_le_length hlt.le]
    exact hc i hlt ho
  · have : i = g.length := by omega
    subst this
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_singleton] at ho ⊢
    simpa using he ho

theorem T_subset_Dom (rep : Strategy A .eve → Pos D Q → List A.Edge) (σ : Strategy A .eve)
    (y : Pos D Q) : T rep σ y ⊆ Dom σ := by
  rintro z ⟨g, e, -, he, hs, rfl⟩
  exact ⟨_, hs, BCMPK10.endPos_snoc _ e, Or.inr ⟨e, by simp, he⟩⟩

/-- **The next landing lies in `T`.** A finite segment from a landing `y`, with no edge of label
`Fin.last 2`, consistent with `τ`, followed by an edge `e` of label `Fin.last 2` that `τ` allows,
lands in `T rep σ y` when `τ` wins the segment game from `y`. -/
theorem step_mem_T {rep : Strategy A .eve → Pos D Q → List A.Edge} {σ : Strategy A .eve}
    {τ : SegStrategy A} {y : Pos D Q} (hw : WinsSeg rep σ τ y) {g : List A.Edge}
    (hg : ∀ x ∈ g, x.label ≠ Fin.last 2) (hp : IsPathFrom A y g) (hc : SegCons τ y g)
    {e : A.Edge} (hl : e.label = Fin.last 2) (hsrc : e.src = endFrom A y g)
    (hmv : A.owner e.src = .eve → e = τ.move y g) : e.target ∈ T rep σ y := by
  obtain ⟨ξ, hξ, hξc, hξg⟩ :=
    exists_consistent_extension (τ := τ) (isPathFrom_snoc hp hsrc) (segCons_snoc hc hmv)
  have hlen : g.length < (g ++ [e]).length := by simp
  have hξe : ξ g.length = e := by
    rw [hξg g.length hlen]
    simp
  have hξi : ∀ i < g.length, (ξ i).label ≠ Fin.last 2 := fun i hi => by
    rw [hξg i (by simp; omega), List.getElem_append_left hi]
    exact hg _ (List.getElem_mem hi)
  rcases hw ξ hξ hξc with ⟨t, hlt, ht, hT⟩ | ⟨hno, -⟩
  · have htg : t = g.length := by
      rcases lt_trichotomy t g.length with h | h | h
      · exact absurd ht (hξi t h)
      · exact h
      · exact absurd (hξe ▸ hl) (hlt g.length h)
    rw [htg, hξe] at hT
    exact hT
  · exact absurd (hξe ▸ hl) (hno g.length)

/-- The part of a list after its last edge of label `Fin.last 2` has no edge of that label. -/
theorem suf_noTop (h : List A.Edge) : ∀ x ∈ BCMPK10.suf h, x.label ≠ Fin.last 2 := by
  rcases hs : (BCMPK10.topSplit h).1 with _ | e
  · obtain ⟨h1, h2⟩ := BCMPK10.topSplit_none hs
    unfold BCMPK10.suf
    rw [h1]
    exact h2
  · exact (BCMPK10.topSplit_some hs).2.2

end Seg

/-! ## Along a play of `sigmaStar τ` -/

section Along

variable {D Q : Type} {A : Arena D Q (Fin 3)}

theorem hist_top (π : ℕ → A.Edge) (n : ℕ) (hl : (π n).label = Fin.last 2) :
    lnd (A.hist π (n + 1)) = (π n).target ∧ BCMPK10.suf (A.hist π (n + 1)) = [] := by
  have h := BCMPK10.topSplit_append_cons (A.hist π n) (π n) [] hl (by simp)
  rw [← BCMPK8.hist_succ] at h
  simp [lnd, BCMPK10.landing, BCMPK10.suf, h]

theorem hist_noTop (π : ℕ → A.Edge) (n : ℕ) (hl : (π n).label ≠ Fin.last 2) :
    lnd (A.hist π (n + 1)) = lnd (A.hist π n) ∧
      BCMPK10.suf (A.hist π (n + 1)) = BCMPK10.suf (A.hist π n) ++ [π n] := by
  have hc : ∀ x ∈ [π n], x.label ≠ Fin.last 2 := by simpa using hl
  rw [BCMPK8.hist_succ]
  exact ⟨lnd_append_of_noTop _ _ hc, suf_append_of_noTop _ _ hc⟩

variable (rep : Strategy A .eve → Pos D Q → List A.Edge) (σ : Strategy A .eve)
  (τ : SegStrategy A) (hseg : ∀ y ∈ Dom σ, WinsSeg rep σ τ y)
  {π : ℕ → A.Edge} (hπ : A.IsPlay π) (hc : (sigmaStar τ).Consistent π)

include hπ hc in
/-- Edge `n` leaves the end of `s n` read from `y n`, and `τ` chooses it at a position of Eve. -/
theorem edge_src_move (n : ℕ) :
    (π n).src = endFrom A (lnd (A.hist π n)) (BCMPK10.suf (A.hist π n)) ∧
      (A.owner (π n).src = .eve →
        π n = τ.move (lnd (A.hist π n)) (BCMPK10.suf (A.hist π n))) := by
  have hs := BCMPK8.src_eq_endPos A hπ n
  refine ⟨hs.trans (endFrom_lnd_suf _).symm, fun ho => ?_⟩
  rw [hs] at ho
  exact hc n ho

include hseg hπ hc in
/-- **The invariant.** -/
theorem segInv : ∀ n, lnd (A.hist π n) ∈ Dom σ ∧
    IsPathFrom A (lnd (A.hist π n)) (BCMPK10.suf (A.hist π n)) ∧
    SegCons τ (lnd (A.hist π n)) (BCMPK10.suf (A.hist π n))
  | 0 => ⟨init_mem_Dom σ, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1 => by
    obtain ⟨hd, hp, hcs⟩ := segInv n
    obtain ⟨hsrc, hmv⟩ := edge_src_move τ hπ hc n
    by_cases hl : (π n).label = Fin.last 2
    · obtain ⟨e1, e2⟩ := hist_top π n hl
      rw [e1, e2]
      refine ⟨T_subset_Dom rep σ _
        (step_mem_T (hseg _ hd) (suf_noTop _) hp hcs hl hsrc hmv),
        fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · obtain ⟨e1, e2⟩ := hist_noTop π n hl
      rw [e1, e2]
      exact ⟨hd, isPathFrom_snoc hp hsrc, segCons_snoc hcs hmv⟩

include hseg hπ hc in
/-- At an edge of label `Fin.last 2`, its target lies in `T rep σ (y n)`. -/
theorem step_T (n : ℕ) (hl : (π n).label = Fin.last 2) :
    (π n).target ∈ T rep σ (lnd (A.hist π n)) := by
  obtain ⟨hd, hp, hcs⟩ := segInv rep σ τ hseg hπ hc n
  obtain ⟨hsrc, hmv⟩ := edge_src_move τ hπ hc n
  exact step_mem_T (hseg _ hd) (suf_noTop _) hp hcs hl hsrc hmv

end Along

/-! ## Finitely many edges of label `Fin.last 2` -/

section Finite

variable {D Q : Type} {A : Arena D Q (Fin 3)}
  (rep : Strategy A .eve → Pos D Q → List A.Edge) (σ : Strategy A .eve)
  (τ : SegStrategy A) (hseg : ∀ y ∈ Dom σ, WinsSeg rep σ τ y)
  {π : ℕ → A.Edge} (hπ : A.IsPlay π) (hc : (sigmaStar τ).Consistent π)

theorem exists_suf_nil (π : ℕ → A.Edge) : ∀ N, (∀ n ≥ N, (π n).label ≠ Fin.last 2) →
    ∃ K, BCMPK10.suf (A.hist π K) = [] ∧ ∀ n ≥ K, (π n).label ≠ Fin.last 2
  | 0, h => ⟨0, rfl, h⟩
  | N + 1, h => by
    by_cases hl : (π N).label = Fin.last 2
    · exact ⟨N + 1, (hist_top π N hl).2, h⟩
    · refine exists_suf_nil π N fun n hn => ?_
      rcases Nat.eq_or_lt_of_le hn with rfl | hlt
      · exact hl
      · exact h n hlt

theorem tail_eq (K : ℕ) (hK : BCMPK10.suf (A.hist π K) = [])
    (hno : ∀ n ≥ K, (π n).label ≠ Fin.last 2) :
    ∀ m, lnd (A.hist π (K + m)) = lnd (A.hist π K) ∧
      BCMPK10.suf (A.hist π (K + m)) = A.hist (fun j => π (K + j)) m
  | 0 => ⟨rfl, hK⟩
  | m + 1 => by
    obtain ⟨e1, e2⟩ := tail_eq K hK hno m
    obtain ⟨f1, f2⟩ := hist_noTop π (K + m) (hno _ (Nat.le_add_right K m))
    rw [← Nat.add_assoc, f1, f2, e1, e2, BCMPK8.hist_succ]
    exact ⟨rfl, rfl⟩

include hseg hπ hc in
/-- **Finitely many edges of label `Fin.last 2`.** Then there are finitely many edges of label
`1` as well. -/
theorem finite_case (htop : ¬ InfOften (fun n => (π n).label) (Fin.last 2)) :
    {n | (π n).label = 1}.Finite ∧ {n | (π n).label = Fin.last 2}.Finite := by
  have hfin2 : {n | (π n).label = Fin.last 2}.Finite := Set.not_infinite.1 htop
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, (π n).label ≠ Fin.last 2 := by
    obtain ⟨N, hN⟩ := hfin2.bddAbove
    exact ⟨N + 1, fun n hn hl => by have := hN hl; omega⟩
  obtain ⟨K, hK, hno⟩ := exists_suf_nil π N hN
  set ξ : ℕ → A.Edge := fun j => π (K + j) with hξdef
  have ht := tail_eq (π := π) K hK hno
  have hpath : IsPathInf A (lnd (A.hist π K)) ξ := by
    refine ⟨?_, fun m => hπ.2 (K + m)⟩
    have := (edge_src_move τ hπ hc K).1
    rw [hK] at this
    exact this
  have hcons : τ.Consistent (lnd (A.hist π K)) ξ := by
    intro m ho
    have := (edge_src_move τ hπ hc (K + m)).2 ho
    rw [(ht m).1, (ht m).2] at this
    exact this
  rcases hseg _ (segInv rep σ τ hseg hπ hc K).1 ξ hpath hcons with ⟨t, -, hl, -⟩ | ⟨-, h1⟩
  · exact absurd hl (hno _ (Nat.le_add_right K t))
  · refine ⟨((Set.finite_lt_nat K).union (h1.image fun j => K + j)).subset ?_, hfin2⟩
    intro n hn
    rcases Nat.lt_or_ge n K with h | h
    · exact Or.inl h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      exact Or.inr ⟨j, hn, rfl⟩

end Finite

/-! ## Infinitely many edges of label `Fin.last 2` -/

section Infinite

variable {D Q : Type} {A : Arena D Q (Fin 3)}

theorem prof_le_append (h g : List A.Edge) :
    toLex (BCMPK10.prof (Fin.last 2) h) ≤ toLex (BCMPK10.prof (Fin.last 2) (h ++ g)) := by
  induction g using List.reverseRecOn with
  | nil => simp
  | append_singleton g x ih =>
    rw [← List.append_assoc]
    exact ih.trans (BCMPK10.prof_le_snoc _ _ x)

variable (rep : Strategy A .eve → Pos D Q → List A.Edge) (hrep : IsRepChoice rep)
  (σ : Strategy A .eve) (τ : SegStrategy A) (hseg : ∀ y ∈ Dom σ, WinsSeg rep σ τ y)
  {π : ℕ → A.Edge} (hπ : A.IsPlay π) (hc : (sigmaStar τ).Consistent π)

include hrep hseg hπ hc in
/-- The top profile of the chosen landing history increases strictly at an edge of label
`Fin.last 2`. -/
theorem prof_rep_lt_succ (n : ℕ) (hl : (π n).label = Fin.last 2) :
    toLex (BCMPK10.prof (Fin.last 2) (rep σ (lnd (A.hist π n)))) <
      toLex (BCMPK10.prof (Fin.last 2) (rep σ (lnd (A.hist π (n + 1))))) := by
  obtain ⟨g, e, -, he, hs, het⟩ := step_T rep σ τ hseg hπ hc n hl
  rw [(hist_top π n hl).1, ← het]
  have hmem : rep σ (lnd (A.hist π n)) ++ g ++ [e] ∈ Hland σ e.target :=
    ⟨hs, BCMPK10.endPos_snoc _ e, Or.inr ⟨e, by simp, he⟩⟩
  have hg := hrep σ e.target ⟨_, hmem⟩
  exact ((prof_le_append _ g).trans_lt (BCMPK10.prof_lt_snoc _ _ e he)).trans_le (hg.2 _ hmem)

include hrep hseg hπ hc in
theorem prof_rep_le_succ (n : ℕ) :
    toLex (BCMPK10.prof (Fin.last 2) (rep σ (lnd (A.hist π n)))) ≤
      toLex (BCMPK10.prof (Fin.last 2) (rep σ (lnd (A.hist π (n + 1))))) := by
  by_cases hl : (π n).label = Fin.last 2
  · exact (prof_rep_lt_succ rep hrep σ τ hseg hπ hc n hl).le
  · rw [(hist_noTop π n hl).1]

include hrep hseg hπ hc in
/-- **Infinitely many edges of label `Fin.last 2`.** Kőnig's lemma gives a play of `σ` on the
branch of `π` with infinitely many edges of that label. -/
theorem infinite_case [Finite D] [Finite Q]
    (htop : InfOften (fun n => (π n).label) (Fin.last 2)) :
    ∃ ρ : ℕ → A.Edge, A.IsPlay ρ ∧ σ.Consistent ρ ∧ (∀ n, (ρ n).dir = (π n).dir) ∧
      InfOften (fun n => (ρ n).label) (Fin.last 2) := by
  let f : ℕ → ℕ → Bool := fun n => BCMPK10.prof (Fin.last 2) (rep σ (lnd (A.hist π n)))
  have hmono : Monotone fun n => toLex (f n) :=
    monotone_nat_of_le_succ (prof_rep_le_succ rep hrep σ τ hseg hπ hc)
  obtain ⟨α, hconv, hdom⟩ := BCMPK10.lex_limit f hmono
  have hαinf : {j | α j = true}.Infinite :=
    BCMPK10.infinite_true_of_frequently_lt f α hconv hdom fun N => by
      obtain ⟨n, hn, hl⟩ := (BCMPK10.infOften_iff_forall_exists _ _).1 htop N
      exact ⟨n, hn, prof_rep_lt_succ rep hrep σ τ hseg hπ hc n hl⟩
  obtain ⟨ρ, hρ, hρc, hρl⟩ := BCMPK10.konig_play σ (fun i => (π i).dir)
    (fun i l => decide (l = Fin.last 2) = α i) fun L => by
      obtain ⟨N, hN⟩ := hconv L
      obtain ⟨t, ht, hl⟩ := (BCMPK10.infOften_iff_forall_exists _ _).1 htop (max L N)
      have hd := (segInv rep σ τ hseg hπ hc (t + 1)).1
      obtain ⟨hr, hre, -⟩ := (hrep σ _ hd).1
      set r := rep σ (lnd (A.hist π (t + 1))) with hrdef
      have hend : A.endPos r = A.endPos (A.hist π (t + 1)) := by
        rw [hre, (hist_top π t hl).1, BCMPK8.endPos_hist_succ]
      have hmap := BCMPK10.map_dir_eq_of_endPos A hr.1 (BCMPK10.hist_isHistory A hπ (t + 1)) hend
      have hlen : r.length = t + 1 := by
        simpa [BCMPK10.hist_length] using congrArg List.length hmap
      refine ⟨r.take L, BCMPK10.isSigmaHistory_take A σ hr L, by
        rw [List.length_take, hlen]; omega, fun i hi => ?_⟩
      have hiL : i < L := by simp at hi; omega
      have hir : i < r.length := by omega
      rw [List.getElem_take]
      refine ⟨?_, ?_⟩
      · have := List.getElem_of_eq hmap (i := i) (by simpa using hir)
        simpa [Arena.hist] using this
      · change decide ((r[i]'hir).label = Fin.last 2) = α i
        rw [← BCMPK10.prof_of_lt (Fin.last 2) r i hir]
        exact hN (t + 1) (by omega) i hiL
  refine ⟨ρ, hρ, hρc, fun n => (hρl n).1, ?_⟩
  unfold InfOften
  convert hαinf using 1
  ext n
  simp only [Set.mem_ofPred_eq, ← (hρl n).2, decide_eq_true_iff]

end Infinite

/-! ## The composed strategy wins -/

/-- **Composition.** In a game of the class, if `σ` is a winning strategy of Eve and `τ` wins the
segment game from every landing of `σ`, then `sigmaStar τ` is a winning strategy of Eve. -/
theorem sigmaStar_winning {D Q : Type} [Finite D] [Finite Q] (G : PrioritizedGame D Q 3)
    (hW0 : G.W 0 = Set.univ)
    (rep : Strategy G.toGame.arena .eve → Pos D Q → List G.toGame.arena.Edge)
    (hrep : IsRepChoice rep) (σ : Strategy G.toGame.arena .eve) (hσ : G.toGame.IsWinning σ)
    (τ : SegStrategy G.toGame.arena) (hseg : ∀ y ∈ Dom σ, WinsSeg rep σ τ y) :
    G.toGame.IsWinning (sigmaStar τ) := by
  intro π hπ hc
  by_cases htop : InfOften (fun n => (π n).label) (Fin.last 2)
  · obtain ⟨ρ, hρ, hρc, hρd, hρtop⟩ := infinite_case rep hrep σ τ hseg hπ hc htop
    obtain ⟨i, hi, hb⟩ := hσ ρ hρ hρc
    rw [BCMPK10.IsMaxInfOften.unique hi (BCMPK10.isMaxInfOften_top hρtop)] at hb
    refine ⟨Fin.last 2, BCMPK10.isMaxInfOften_top htop, ?_⟩
    change G.toGame.arena.branch π ∈ G.W (Fin.last 2)
    change G.toGame.arena.branch ρ ∈ G.W (Fin.last 2) at hb
    rwa [← BCMPK10.branch_congr hρd]
  · obtain ⟨h1, h2⟩ := finite_case rep σ τ hseg hπ hc htop
    refine ⟨0, ⟨?_, fun b hb => ?_⟩, by rw [hW0]; trivial⟩
    · intro h0
      refine Set.infinite_univ ((h0.union h1).union h2 |>.subset fun n _ => ?_)
      have : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = Fin.last 2 := by decide
      rcases this (π n).label with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · fin_cases b
      · exact le_rfl
      · exact absurd h1 hb
      · exact absurd h2 hb

end BCMPK12
