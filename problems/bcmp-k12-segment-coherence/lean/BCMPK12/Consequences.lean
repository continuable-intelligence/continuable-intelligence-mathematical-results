import BCMPK12.Sanity
import BCMPK12.Main

/-!
# Consequences of the theorem

* The form with least values (`PaperForm`, `paperForm`, `statement_iff_paperForm`): in every game
  of the class, for every choice `rep`, the least `c : ℕ` such that Eve wins with at most `c`
  memory states equals, in `ℕ∞`, the infimum over winning strategies `σ` and over segment
  strategies `τ` that win the segment game from every landing of `σ` of `⨆ u, coh τ u`; both
  sides are `⊤` when the sets are empty. The two forms are equivalent.
* `rep_exists`: on every arena with finitely many directions and states there is a choice `rep`
  of lexicographically greatest landing histories.
* `segStrategy_of_partial`: a family of moves given only after paths from `y` that end at a
  position of Eve, with the right source there, extends to a segment strategy that agrees with it
  there; so the field `SegStrategy.move_src` restricts no such family.
* `branch_mem_W3`: along a play of `sigmaStar τ` with infinitely many edges of label `Fin.last 2`
  (priority 3), the branch lies in `W_3`; this is the only place where `W_3` enters the proof of
  the direction from coherence to memory.
* The choice `rep` matters for `T`: in `tieGame` (a game of the class) the winning strategy
  `tieSigma` has two lexicographically greatest landing histories `tieH1`, `tieH2` at `tieY`, and
  the two choices `tieRep1`, `tieRep2` give different sets `T` (`T_depends_on_rep`).
* The class `G_alt(n)` (`InGalt`) and Question O1 (`QuestionO1`, stated and not asserted), as in
  the accompanying notes (same authors); `questionO1_iff_coh`: Question O1 has a positive answer
  iff there is a computable `c` such that every game of `G_alt(n)` that Eve wins has, for every
  choice `rep`, a winning strategy `σ` and a segment strategy that wins the segment game from
  every landing of `σ` with coherence at most `c n` at every position.
-/

set_option autoImplicit false

namespace BCMPK12

open BCMP BCMPK8

/-! ## The form with least values in `ℕ∞` -/

/-- `sInf X ≤ c` iff some element of `X` is at most `c`, for `c : ℕ`. -/
theorem sInf_le_nat_iff (X : Set ℕ∞) (c : ℕ) :
    sInf X ≤ (c : ℕ∞) ↔ ∃ x ∈ X, x ≤ (c : ℕ∞) := by
  constructor
  · intro h
    rcases X.eq_empty_or_nonempty with hX | hX
    · rw [hX, sInf_empty] at h
      exact absurd h (by simp)
    · exact ⟨sInf X, csInf_mem hX, h⟩
  · rintro ⟨x, hx, hxc⟩
    exact (sInf_le hx).trans hxc

/-- Two elements of `ℕ∞` with the same natural upper bounds are equal. -/
theorem eq_of_nat_le_iff (m n : ℕ∞) (h : ∀ c : ℕ, m ≤ (c : ℕ∞) ↔ n ≤ (c : ℕ∞)) : m = n := by
  induction m using ENat.recTopCoe with
  | top =>
    induction n using ENat.recTopCoe with
    | top => rfl
    | coe b => exact absurd ((h b).2 le_rfl) (by simp)
  | coe a =>
    induction n using ENat.recTopCoe with
    | top => exact absurd ((h a).1 le_rfl) (by simp)
    | coe b =>
      have h1 := (h a).1 le_rfl
      have h2 := (h b).2 le_rfl
      exact le_antisymm h2 h1

/-- `∀ c : ℕ, (m ≤ c ↔ ∃ x ∈ X, x ≤ c)` is `m = sInf X` in `ℕ∞`. -/
theorem eq_sInf_iff_nat_le (m : ℕ∞) (X : Set ℕ∞) :
    (∀ c : ℕ, m ≤ (c : ℕ∞) ↔ ∃ x ∈ X, x ≤ (c : ℕ∞)) ↔ m = sInf X := by
  constructor
  · intro h
    exact eq_of_nat_le_iff _ _ fun c => (h c).trans (sInf_le_nat_iff X c).symm
  · rintro rfl c
    exact sInf_le_nat_iff X c

/-- The theorem with least values: in every game of the class and for every choice `rep`, the
least number of memory states with which Eve wins equals the infimum, over winning strategies `σ`
and segment strategies `τ` that win the segment game from every landing of `σ`, of the coherence
`⨆ u, coh τ u`, in `ℕ∞` (both sides `⊤` when the sets are empty). -/
def PaperForm : Prop :=
  ∀ (D Q : Type) [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q]
    (G : PrioritizedGame D Q 3), G.W 0 = Set.univ → G.W 1 = ∅ →
    ∀ rep : Strategy G.toGame.arena .eve → Pos D Q → List G.toGame.arena.Edge,
      IsRepChoice rep →
      sInf {x : ℕ∞ | ∃ c : ℕ, x = c ∧ WinsWithMemoryBound G.toGame .eve c} =
        sInf {x : ℕ∞ | ∃ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ ∧
          ∃ τ : SegStrategy G.toGame.arena,
            (∀ y ∈ Dom σ, WinsSeg rep σ τ y) ∧ x = ⨆ u : Pos D Q, coh τ u}

/-- Winning with at most `c` memory states is winning with at most `c'` for `c ≤ c'`. -/
theorem winsWithMemoryBound_mono {D Q Λ : Type} (G : Game D Q Λ) (pl : Player) {c c' : ℕ}
    (hc : c ≤ c') (h : WinsWithMemoryBound G pl c) : WinsWithMemoryBound G pl c' := by
  obtain ⟨M, hM, hcard, hw⟩ := h
  exact ⟨M, hM, hcard.trans hc, hw⟩

/-- The least number of memory states is at most `c` iff the player wins with at most `c`. -/
theorem memory_sInf_le_iff {D Q Λ : Type} (G : Game D Q Λ) (pl : Player) (c : ℕ) :
    sInf {x : ℕ∞ | ∃ c : ℕ, x = c ∧ WinsWithMemoryBound G pl c} ≤ (c : ℕ∞) ↔
      WinsWithMemoryBound G pl c := by
  rw [sInf_le_nat_iff]
  constructor
  · rintro ⟨x, ⟨c', rfl, hw⟩, hle⟩
    exact winsWithMemoryBound_mono G pl (by exact_mod_cast hle) hw
  · intro hw
    exact ⟨c, ⟨c, rfl, hw⟩, le_rfl⟩

/-- `Statement` and the form with least values are equivalent. -/
theorem statement_iff_paperForm : Statement ↔ PaperForm := by
  constructor
  · intro hS D Q _ _ _ _ G h0 h1 rep hrep
    refine (eq_sInf_iff_nat_le _ _).1 fun c => ?_
    rw [memory_sInf_le_iff, hS D Q G h0 h1 rep hrep c]
    constructor
    · rintro ⟨σ, hσ, τ, hw, hc⟩
      exact ⟨_, ⟨σ, hσ, τ, hw, rfl⟩, iSup_le hc⟩
    · rintro ⟨x, ⟨σ, hσ, τ, hw, rfl⟩, hc⟩
      exact ⟨σ, hσ, τ, hw, fun u => (le_iSup (fun u => coh τ u) u).trans hc⟩
  · intro hP D Q _ _ _ _ G h0 h1 rep hrep c
    have := (eq_sInf_iff_nat_le _ _).2 (hP D Q G h0 h1 rep hrep) c
    rw [memory_sInf_le_iff] at this
    rw [this]
    constructor
    · rintro ⟨x, ⟨σ, hσ, τ, hw, rfl⟩, hc⟩
      exact ⟨σ, hσ, τ, hw, fun u => (le_iSup (fun u => coh τ u) u).trans hc⟩
    · rintro ⟨σ, hσ, τ, hw, hc⟩
      exact ⟨_, ⟨σ, hσ, τ, hw, rfl⟩, iSup_le hc⟩

/-- **The theorem with least values.** -/
theorem paperForm : PaperForm := statement_iff_paperForm.1 main

/-! ## Choices and segment strategies -/

/-- A choice of lexicographically greatest landing histories exists on every arena with finitely
many directions and states. -/
theorem rep_exists {D Q : Type} [Finite D] [Finite Q] (A : Arena D Q (Fin 3)) :
    ∃ rep : Strategy A .eve → Pos D Q → List A.Edge, IsRepChoice rep :=
  ⟨repEps, repEps_isRepChoice⟩

/-- A family of moves `f y g`, given with the right source after every path `g` from `y` that ends
at a position of Eve, extends to a segment strategy that agrees with it there. -/
theorem segStrategy_of_partial {D Q : Type} {A : Arena D Q (Fin 3)}
    (f : Pos D Q → List A.Edge → A.Edge)
    (hf : ∀ y g, IsPathFrom A y g → A.owner (endFrom A y g) = .eve →
      (f y g).src = endFrom A y g) :
    ∃ τ : SegStrategy A, ∀ y g, IsPathFrom A y g → A.owner (endFrom A y g) = .eve →
      τ.move y g = f y g := by
  classical
  refine ⟨⟨fun y g => if IsPathFrom A y g ∧ A.owner (endFrom A y g) = .eve then f y g
      else someEdge A (endFrom A y g), fun y g => ?_⟩, fun y g hp ho => ?_⟩
  · show (if IsPathFrom A y g ∧ A.owner (endFrom A y g) = .eve then f y g
      else someEdge A (endFrom A y g)).src = endFrom A y g
    split_ifs with h
    · exact hf y g h.1 h.2
    · rfl
  · simp only [if_pos (And.intro hp ho)]

/-! ## The branch of a play with infinitely many edges of priority 3 -/

/-- **The branch of a play with infinitely many edges of priority 3.** If `σ` is winning and `τ`
wins the segment game from every landing of `σ`, then every play of `sigmaStar τ` with infinitely
many edges of label `Fin.last 2` has its branch in `W_3`. -/
theorem branch_mem_W3 {D Q : Type} [Finite D] [Finite Q] (G : PrioritizedGame D Q 3)
    (rep : Strategy G.toGame.arena .eve → Pos D Q → List G.toGame.arena.Edge)
    (hrep : IsRepChoice rep) (σ : Strategy G.toGame.arena .eve) (hσ : G.toGame.IsWinning σ)
    (τ : SegStrategy G.toGame.arena) (hseg : ∀ y ∈ Dom σ, WinsSeg rep σ τ y)
    {π : ℕ → G.toGame.arena.Edge} (hπ : G.toGame.arena.IsPlay π)
    (hc : (sigmaStar τ).Consistent π)
    (htop : InfOften (fun n => (π n).label) (Fin.last 2)) :
    G.toGame.arena.branch π ∈ G.W (Fin.last 2) := by
  obtain ⟨ρ, hρ, hρc, hρd, hρtop⟩ := infinite_case rep hrep σ τ hseg hπ hc htop
  obtain ⟨i, hi, hb⟩ := hσ ρ hρ hρc
  rw [BCMPK10.IsMaxInfOften.unique hi (BCMPK10.isMaxInfOften_top hρtop)] at hb
  change G.toGame.arena.branch ρ ∈ G.W (Fin.last 2) at hb
  rwa [← BCMPK10.branch_congr hρd]

/-! ## The choice `rep` matters for `T` -/

section Tie

/-- One direction, two states. From the root node every edge has label `0`; from every other node
every edge has label `Fin.last 2` (priority 3). Eve owns the positions at depth `2`, Adam the
others; the initial position is `([], false)`. -/
def tieArena : Arena Unit Bool (Fin 3) where
  edge x l _ _ := (x.1 = [] ∧ l = 0) ∨ (x.1 ≠ [] ∧ l = Fin.last 2)
  owner x := if x.1.length = 2 then .eve else .adam
  init := ([], false)
  total x := by
    by_cases hx : x.1 = []
    · exact ⟨0, (), false, Or.inl ⟨hx, rfl⟩⟩
    · exact ⟨Fin.last 2, (), false, Or.inr ⟨hx, rfl⟩⟩

/-- The game on `tieArena` with `W_1 = 2^ω`, `W_2 = ∅`, `W_3 = 2^ω`. -/
def tieGame : PrioritizedGame Unit Bool 3 where
  arena := tieArena
  W i := if i = 1 then ∅ else Set.univ

theorem tieGame_W0 : tieGame.W 0 = Set.univ := by simp [tieGame]

theorem tieGame_W1 : tieGame.W 1 = ∅ := by simp [tieGame]

theorem tie_ne_nil {x : Pos Unit Bool} (ho : tieGame.toGame.arena.owner x = .eve) :
    x.1 ≠ [] := by
  intro h
  change (if x.1.length = 2 then Player.eve else Player.adam) = .eve at ho
  simp [h] at ho

/-- Eve's strategy in `tieGame`: at a position of depth `2` it takes the edge of label
`Fin.last 2` whose target state is the target state of the first edge of the history. -/
def tieSigma : Strategy tieGame.toGame.arena .eve where
  move h ho := ⟨tieGame.toGame.arena.endPos h, Fin.last 2, (),
    (h.head?.map (·.tgt)).getD false, Or.inr ⟨tie_ne_nil ho, rfl⟩⟩
  move_src _ _ := rfl

theorem tieSigma_winning : tieGame.toGame.IsWinning tieSigma := by
  intro π hπ _
  have hl : ∀ n, (π (n + 1)).label = Fin.last 2 := fun n => by
    rcases (π (n + 1)).legal with ⟨h0, -⟩ | ⟨-, h⟩
    · rw [hπ.2 n] at h0
      simp [Arena.Edge.target] at h0
    · exact h
  have hinf : InfOften (fun n => (π n).label) (Fin.last 2) :=
    Set.infinite_of_injective_forall_mem Nat.succ_injective fun n => hl n
  refine ⟨Fin.last 2, BCMPK10.isMaxInfOften_top hinf, ?_⟩
  simp [tieGame]

/-- The first edges of the two landing histories. -/
def tieE0 (b : Bool) : tieGame.toGame.arena.Edge := ⟨([], false), 0, (), b, Or.inl ⟨rfl, rfl⟩⟩

/-- The second edges of the two landing histories; both end at `tieY`. -/
def tieE1 (b : Bool) : tieGame.toGame.arena.Edge :=
  ⟨([()], b), Fin.last 2, (), false, Or.inr ⟨by simp, rfl⟩⟩

/-- The landing at depth `2`. -/
def tieY : Pos Unit Bool := ([(), ()], false)

/-- The landing history through the state `false` at depth `1`. -/
def tieH1 : List tieGame.toGame.arena.Edge := [tieE0 false, tieE1 false]

/-- The landing history through the state `true` at depth `1`. -/
def tieH2 : List tieGame.toGame.arena.Edge := [tieE0 true, tieE1 true]

theorem tieH_mem (b : Bool) : [tieE0 b, tieE1 b] ∈ Hland tieSigma tieY := by
  refine ⟨?_, rfl, Or.inr ⟨tieE1 b, rfl, rfl⟩⟩
  have h0 : BCMPK8.IsSigmaHistory tieGame.toGame.arena tieSigma [tieE0 b] := by
    have := isSigmaHistory_snoc tieSigma [] (tieE0 b) (isSigmaHistory_nil tieSigma) rfl
      (fun ho => absurd ho (by decide))
    simpa using this
  have := isSigmaHistory_snoc tieSigma [tieE0 b] (tieE1 b) h0 rfl
    (fun ho => by cases b <;> exact absurd ho (by decide))
  simpa using this

/-- Every landing history of every strategy at `tieY` has an edge of label `0` and then an edge of
label `Fin.last 2`. -/
theorem tie_prof {σ : Strategy tieGame.toGame.arena .eve} {h : List tieGame.toGame.arena.Edge}
    (hh : h ∈ Hland σ tieY) :
    BCMPK10.topProf (k := 2) h = BCMPK10.topProf (k := 2) tieH1 := by
  obtain ⟨hs, he, hl⟩ := hh
  have hn := BCMPK10.endPos_node tieGame.toGame.arena h.length h hs.1 rfl
  rw [he] at hn
  have hlen : h.length = 2 := by
    have := congrArg List.length hn
    rw [List.length_append, List.length_map] at this
    change 2 = 0 + h.length at this
    omega
  match h, hlen, hs, hl with
  | [a, c], _, hs, hl =>
    have ha : a.label = 0 := by
      have hsrc : a.src = ([], false) := hs.1 0 (by simp)
      rcases a.legal with ⟨-, h0⟩ | ⟨hne, -⟩
      · exact h0
      · exact absurd (by rw [hsrc]) hne
    have hc : c.label = Fin.last 2 := by
      rcases hl with h0 | ⟨e, he, hl⟩
      · simp at h0
      · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at he
        rw [he]
        exact hl
    funext i
    match i with
    | 0 => simp [BCMPK10.topProf, BCMPK10.prof, tieH1, tieE0, ha]
    | 1 => simp [BCMPK10.topProf, BCMPK10.prof, tieH1, tieE1, hc]
    | i + 2 => simp [BCMPK10.topProf, BCMPK10.prof, tieH1]

/-- The choice that takes `[tieE0 b, tieE1 b]` whenever it is a landing history, and `repEps`
otherwise. -/
noncomputable def tieRep (b : Bool) :
    Strategy tieGame.toGame.arena .eve → Pos Unit Bool → List tieGame.toGame.arena.Edge := by
  classical
  exact fun σ y => if [tieE0 b, tieE1 b] ∈ Hland σ y then [tieE0 b, tieE1 b] else repEps σ y

/-- The choice through the state `false`. -/
noncomputable def tieRep1 := tieRep false

/-- The choice through the state `true`. -/
noncomputable def tieRep2 := tieRep true

theorem tieRep_isRepChoice (b : Bool) : IsRepChoice (tieRep b) := by
  classical
  intro σ y hne
  by_cases hm : [tieE0 b, tieE1 b] ∈ Hland σ y
  · have hy : y = tieY := hm.2.1.symm
    subst hy
    simp only [tieRep, if_pos hm]
    refine ⟨hm, fun h' hh' => le_of_eq ?_⟩
    rw [tie_prof hh', tie_prof hm]
  · simp only [tieRep, if_neg hm]
    exact repEps_isRepChoice σ y hne

theorem tieRep_eq (b : Bool) : tieRep b tieSigma tieY = [tieE0 b, tieE1 b] := by
  classical
  simp only [tieRep, if_pos (tieH_mem b)]

/-- **The choice matters for `T`.** `tieGame` is a game of the class, `tieSigma` is winning,
`tieY` is a landing of `tieSigma`, `tieRep1` and `tieRep2` are choices of lexicographically
greatest landing histories, and `T tieRep1 tieSigma tieY ≠ T tieRep2 tieSigma tieY`. -/
theorem T_depends_on_rep :
    tieGame.W 0 = Set.univ ∧ tieGame.W 1 = ∅ ∧ tieGame.toGame.IsWinning tieSigma ∧
      IsRepChoice tieRep1 ∧ IsRepChoice tieRep2 ∧ tieY ∈ Dom tieSigma ∧
      T tieRep1 tieSigma tieY ≠ T tieRep2 tieSigma tieY := by
  refine ⟨tieGame_W0, tieGame_W1, tieSigma_winning, tieRep_isRepChoice false,
    tieRep_isRepChoice true, ⟨_, tieH_mem false⟩, fun hT => ?_⟩
  have ho : tieGame.toGame.arena.owner (tieGame.toGame.arena.endPos tieH1) = .eve := by decide
  have hmem : ((tieSigma.move tieH1 ho).target) ∈ T tieRep1 tieSigma tieY := by
    refine ⟨[], tieSigma.move tieH1 ho, by simp, rfl, ?_, rfl⟩
    rw [show tieRep1 tieSigma tieY = tieH1 from tieRep_eq false, List.append_nil]
    exact isSigmaHistory_snoc tieSigma tieH1 _ (tieH_mem false).1 rfl fun _ => rfl
  rw [hT] at hmem
  obtain ⟨g, e, hg, -, hs, he⟩ := hmem
  rw [show tieRep2 tieSigma tieY = tieH2 from tieRep_eq true] at hs
  have ho2 : ∀ l : List tieGame.toGame.arena.Edge,
      tieGame.toGame.arena.owner (tieGame.toGame.arena.endPos ((tieH2 ++ l).take 2)) = .eve := by
    intro l
    rw [show (tieH2 ++ l).take 2 = tieH2 from List.take_left' rfl]
    decide
  have hmv : ∀ (l : List tieGame.toGame.arena.Edge) (hl : 2 < (tieH2 ++ l).length),
      BCMPK8.IsSigmaHistory tieGame.toGame.arena tieSigma (tieH2 ++ l) →
      (tieH2 ++ l)[2]'hl = tieSigma.move ((tieH2 ++ l).take 2) (ho2 l) :=
    fun l hl hsl => hsl.2 2 hl (ho2 l)
  rw [List.append_assoc] at hs
  have hlen : 2 < (tieH2 ++ (g ++ [e])).length := by simp [tieH2]
  have key := hmv (g ++ [e]) hlen hs
  cases g with
  | nil =>
    simp only [List.nil_append] at key
    have h1 : e = tieSigma.move ((tieH2 ++ [e]).take 2) (ho2 [e]) := by
      simpa [tieH2] using key
    have h2 : e.target.2 = true := by
      rw [h1]
      rfl
    rw [he] at h2
    change (false : Bool) = true at h2
    exact Bool.false_ne_true h2
  | cons x g' =>
    have h1 : x = tieSigma.move ((tieH2 ++ (x :: g' ++ [e])).take 2) (ho2 _) := by
      simpa [tieH2] using key
    exact hg x List.mem_cons_self (by rw [h1]; rfl)

end Tie

/-! ## The class `G_alt(n)` and Question O1 -/

/-- The class `G_alt(n)`: prioritized games on the binary tree with three priorities, at most `n`
states, Borel sets `W_i`, `W_1 = 2^ω` and `W_2 = ∅`. -/
def InGalt {Q : Type} [Fintype Q] (n : ℕ) (G : PrioritizedGame Bool Q 3) : Prop :=
  Fintype.card Q ≤ n ∧ G.IsBorel ∧ G.W 0 = Set.univ ∧ G.W 1 = ∅

/-- Question O1, stated and not asserted: is there a computable `c : ℕ → ℕ` such that, for every
`n`, every game of `G_alt(n)` that Eve wins, she wins with at most `c n` memory states? -/
def QuestionO1 : Prop :=
  ∃ c : ℕ → ℕ, Computable c ∧
    ∀ (n : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame Bool Q 3), InGalt n G →
      G.toGame.Wins .eve → WinsWithMemoryBound G.toGame .eve (c n)

/-- **Question O1 in the form of coherence.** It has a positive answer iff there is a computable
`c` such that, for every `n`, every game of `G_alt(n)` that Eve wins and every choice `rep`, there
are a winning strategy `σ` and a segment strategy that wins the segment game from every landing of
`σ` and has coherence at most `c n` at every position. -/
theorem questionO1_iff_coh : QuestionO1 ↔
    ∃ c : ℕ → ℕ, Computable c ∧
      ∀ (n : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame Bool Q 3), InGalt n G →
        G.toGame.Wins .eve →
        ∀ rep : Strategy G.toGame.arena .eve → Pos Bool Q → List G.toGame.arena.Edge,
          IsRepChoice rep →
          ∃ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ ∧
            ∃ τ : SegStrategy G.toGame.arena,
              (∀ y ∈ Dom σ, WinsSeg rep σ τ y) ∧ ∀ u : Pos Bool Q, coh τ u ≤ c n := by
  constructor
  · rintro ⟨c, hc, hb⟩
    refine ⟨c, hc, fun n Q _ G hG hw rep hrep => ?_⟩
    classical
    exact (main Bool Q G hG.2.2.1 hG.2.2.2 rep hrep (c n)).1 (hb n Q G hG hw)
  · rintro ⟨c, hc, hb⟩
    refine ⟨c, hc, fun n Q _ G hG hw => ?_⟩
    classical
    exact (main Bool Q G hG.2.2.1 hG.2.2.2 repEps repEps_isRepChoice (c n)).2
      (hb n Q G hG hw repEps repEps_isRepChoice)

end BCMPK12
