import BCMPK1.Basic

/-!
# Lower bound: no memoryless winning strategy for Eve in `H_1`

With at most one memory state, Eve's choice at `(u c1, p)` depends on `u` alone; write `ans u` for
its label. Adam plays a plan: his memory is a goal node `g`; at `(w, q)` with `w` a strict prefix
of `g` he fills towards `g`, at `w = g` he requests, and after each answer of Eve at a node `a` his
new goal is `T a ⊒ a`.

* Case A: some `w1` has `ans u = 2` (priority 3) for all `u ⊒ w1`. With `T a = w1` for `a ⊑ w1`
  and `T a = a` otherwise, Adam fills to `w1` and then only requests. Priority 3 occurs infinitely
  often, `c2` only before step `|w1|`, so the branch is not in `W3`.
* Case B: every `w1` has some `u ⊒ w1` with `ans u ≠ 2`. With `T a` such a `u` above `a`, every
  answer of Eve is priority 2, and there are infinitely many. Priority 3 never occurs, so the
  maximal priority is 2 and `W2 = ∅`.

The plan argument is one lemma (`plan_invariant`, `plan_reach`) for a goal map `T`, a predicate `Q`
on the goals at which Adam requests and a relation `E` between Adam's node and his goal.
-/

set_option autoImplicit false

namespace BCMPK1

open BCMP

/-! ## Adam's plan strategy -/

/-- Adam's strategy with memory `List Bool` (the goal node) for the goal map `T`. -/
def adamPlan (T : List Bool → List Bool) : MemStrategy H1.arena .adam (List Bool) where
  init := T []
  update g e := if e.src.2 = .p then T e.target.1 else g
  choose g v hv :=
    if h : v.1.length < g.length then
      ⟨v, 0, g[v.1.length], .q, h1_edge_fill v ((h1_owner_adam_iff v).mp hv) _⟩
    else ⟨v, 0, false, .p, h1_edge_request v ((h1_owner_adam_iff v).mp hv)⟩
  choose_src g v hv := by
    split <;> rfl

theorem adamPlan_fill (T : List Bool → List Bool) (g : List Bool) (v : Pos Bool H1State)
    (hv : H1.arena.owner v = .adam) (h : v.1.length < g.length) :
    ((adamPlan T).choose g v hv).dir = g[v.1.length] ∧
      ((adamPlan T).choose g v hv).tgt = .q := by
  simp [adamPlan, h]

theorem adamPlan_request (T : List Bool → List Bool) (g : List Bool) (v : Pos Bool H1State)
    (hv : H1.arena.owner v = .adam) (h : ¬ v.1.length < g.length) :
    ((adamPlan T).choose g v hv).dir = false ∧ ((adamPlan T).choose g v hv).tgt = .p := by
  simp [adamPlan, h]

theorem adamPlan_update_p (T : List Bool → List Bool) (g : List Bool) (e : H1.arena.Edge)
    (hp : e.src.2 = .p) : (adamPlan T).update g e = T e.target.1 := by
  simp [adamPlan, hp]

theorem adamPlan_update_ne (T : List Bool → List Bool) (g : List Bool) (e : H1.arena.Edge)
    (hp : e.src.2 ≠ .p) : (adamPlan T).update g e = g := by
  simp [adamPlan, hp]

theorem prefix_append_getElem {w g : List Bool} (hp : w <+: g) (h : w.length < g.length) :
    w ++ [g[w.length]] <+: g := by
  obtain ⟨t, rfl⟩ := hp
  cases t with
  | nil => simp at h
  | cons c t =>
    refine ⟨t, ?_⟩
    simp

/-! ## The plan argument -/

section Plan

variable {M : Type} [Subsingleton M] (S : MemStrategy H1.arena .eve M)

/-- Eve's answer (a label) at the Eve position `(u c1, p)`, for the memory state `m0`. -/
def ans (u : List Bool) : Fin 3 :=
  (S.choose S.init (u ++ [false], .p) ((h1_owner_eve_iff _).mpr rfl)).label

variable (T : List Bool → List Bool) {π : ℕ → H1.arena.Edge} (hπ : H1.arena.IsPlay π)
  (hcA : (adamPlan T).toStrategy.Consistent π) (hcE : S.toStrategy.Consistent π)

/-- Adam's goal after the history of length `n`. -/
def goal (π : ℕ → H1.arena.Edge) (n : ℕ) : List Bool := (adamPlan T).memory (H1.arena.hist π n)

include hπ in
theorem src_succ (n : ℕ) : (π (n + 1)).src = ((π n).src.1 ++ [(π n).dir], (π n).tgt) :=
  hπ.2 n

theorem goal_succ_p (n : ℕ) (hp : (π n).src.2 = .p) : goal T π (n + 1) = T ((π n).target.1) := by
  rw [goal, MemStrategy.memory_hist_succ, adamPlan_update_p _ _ _ hp]

theorem goal_succ_ne (n : ℕ) (hp : (π n).src.2 ≠ .p) : goal T π (n + 1) = goal T π n := by
  rw [goal, MemStrategy.memory_hist_succ, adamPlan_update_ne _ _ _ hp]
  rfl

include hπ hcA in
theorem step_fill (n : ℕ) (hq : (π n).src.2 = .q) (h : (π n).src.1.length < (goal T π n).length) :
    (π n).dir = (goal T π n)[(π n).src.1.length] ∧ (π n).tgt = .q := by
  have ho : H1.arena.owner (π n).src = .adam := (h1_owner_adam_iff _).mpr hq
  have e : π n = (adamPlan T).choose (goal T π n) (π n).src ho :=
    MemStrategy.eq_choose_of_consistent H1.arena hπ hcA n ho
  obtain ⟨h1, h2⟩ := adamPlan_fill T (goal T π n) (π n).src ho h
  rw [← e] at h1 h2
  exact ⟨h1, h2⟩

include hπ hcA in
theorem step_request (n : ℕ) (hq : (π n).src.2 = .q)
    (h : ¬ (π n).src.1.length < (goal T π n).length) :
    (π n).dir = false ∧ (π n).tgt = .p := by
  have ho : H1.arena.owner (π n).src = .adam := (h1_owner_adam_iff _).mpr hq
  have e : π n = (adamPlan T).choose (goal T π n) (π n).src ho :=
    MemStrategy.eq_choose_of_consistent H1.arena hπ hcA n ho
  obtain ⟨h1, h2⟩ := adamPlan_request T (goal T π n) (π n).src ho h
  rw [← e] at h1 h2
  exact ⟨h1, h2⟩

include hπ hcE in
/-- With at most one memory state, Eve's label at `(u c1, p)` is `ans u`. -/
theorem step_eve (n : ℕ) (u : List Bool) (hx : (π n).src = (u ++ [false], .p)) :
    (π n).label = ans S u := by
  have ho : H1.arena.owner (π n).src = .eve := (h1_owner_eve_iff _).mpr (by rw [hx])
  have e := MemStrategy.eq_choose_of_consistent H1.arena hπ hcE n ho
  rw [e, Subsingleton.elim (S.memory (H1.arena.hist π n)) S.init]
  exact congrArg Arena.Edge.label (S.choose_congr H1.arena S.init hx ho _)

/-- The invariant of the plan at step `n`. -/
def PlanInv (Q : List Bool → Prop) (E : List Bool → List Bool → Prop) (π : ℕ → H1.arena.Edge)
    (n : ℕ) : Prop :=
  ((π n).src.2 = .q → (π n).src.1 <+: goal T π n ∧ Q (goal T π n) ∧ E (π n).src.1 (goal T π n)) ∧
  ((π n).src.2 = .p → ∃ u, (π n).src.1 = u ++ [false] ∧ Q u)

variable (Q : List Bool → Prop) (E : List Bool → List Bool → Prop)

include hπ hcA in
theorem plan_invariant (hT : ∀ a, a <+: T a) (h0 : Q (T []) ∧ E [] (T []))
    (hanchor : ∀ u d, Q u → Q (T (u ++ [false] ++ [d])) ∧
      E (u ++ [false] ++ [d]) (T (u ++ [false] ++ [d])))
    (hfill : ∀ w g c, E w g → w.length < g.length → E (w ++ [c]) g) :
    ∀ n, PlanInv T Q E π n := by
  intro n
  induction n with
  | zero =>
    have hx : (π 0).src = ([], .q) := hπ.1
    have hg : goal T π 0 = T [] := rfl
    refine ⟨fun _ => ?_, fun hp => ?_⟩
    · rw [hx, hg]
      exact ⟨List.nil_prefix, h0⟩
    · rw [hx] at hp
      cases hp
  | succ n ih =>
    have hs := src_succ hπ n
    rcases h1_state_cases (π n).src.2 with hp | hq
    · -- Eve answered at `(u c1, p)`
      obtain ⟨u, hu, hQ⟩ := ih.2 hp
      obtain ⟨ht, -⟩ := h1_edge_of_p hp (π n).legal
      have hg : goal T π (n + 1) = T (u ++ [false] ++ [(π n).dir]) := by
        rw [goal_succ_p T n hp, Arena.Edge.target, hu]
      rw [PlanInv, hs, ht, hu, hg]
      refine ⟨fun _ => ⟨hT _, hanchor u _ hQ⟩, fun h => ?_⟩
      cases h
    · obtain ⟨hpre, hQ, hE⟩ := ih.1 hq
      have hg : goal T π (n + 1) = goal T π n := goal_succ_ne T n (by rw [hq]; simp)
      by_cases hlt : (π n).src.1.length < (goal T π n).length
      · -- Adam fills towards his goal
        obtain ⟨hd, ht⟩ := step_fill T hπ hcA n hq hlt
        rw [PlanInv, hs, ht, hg, hd]
        refine ⟨fun _ => ⟨prefix_append_getElem hpre hlt, hQ, hfill _ _ _ hE hlt⟩, fun h => ?_⟩
        cases h
      · -- Adam requests at his goal
        obtain ⟨hd, ht⟩ := step_request T hπ hcA n hq hlt
        have heq : (π n).src.1 = goal T π n :=
          hpre.eq_of_length (le_antisymm hpre.length_le (Nat.le_of_not_lt hlt))
        rw [PlanInv, hs, ht, hd]
        refine ⟨fun h => ?_, fun _ => ⟨(π n).src.1, rfl, heq ▸ hQ⟩⟩
        cases h

include hπ hcA in
/-- Against the plan, Eve moves at arbitrarily late steps. -/
theorem plan_reach : ∀ N, ∃ n ≥ N, (π n).src.2 = .p := by
  suffices key : ∀ k n, (π n).src.2 = .q →
      (goal T π n).length - (π n).src.1.length ≤ k → ∃ m ≥ n, (π m).src.2 = .p by
    intro N
    rcases h1_state_cases (π N).src.2 with hp | hq
    · exact ⟨N, le_rfl, hp⟩
    · exact key _ N hq le_rfl
  intro k
  induction k with
  | zero =>
    intro n hq hk
    have hlt : ¬ (π n).src.1.length < (goal T π n).length := by omega
    obtain ⟨-, ht⟩ := step_request T hπ hcA n hq hlt
    refine ⟨n + 1, Nat.le_succ n, ?_⟩
    rw [src_succ hπ n, ht]
  | succ k ih =>
    intro n hq hk
    by_cases hlt : (π n).src.1.length < (goal T π n).length
    · obtain ⟨-, ht⟩ := step_fill T hπ hcA n hq hlt
      have hq' : (π (n + 1)).src.2 = .q := by rw [src_succ hπ n, ht]
      have hg : goal T π (n + 1) = goal T π n := goal_succ_ne T n (by rw [hq]; simp)
      have hlen : (π (n + 1)).src.1.length = (π n).src.1.length + 1 := by
        rw [src_succ hπ n, List.length_append, List.length_singleton]
      obtain ⟨m, hm, hpm⟩ := ih (n + 1) hq' (by rw [hg, hlen]; omega)
      exact ⟨m, by omega, hpm⟩
    · obtain ⟨-, ht⟩ := step_request T hπ hcA n hq hlt
      refine ⟨n + 1, Nat.le_succ n, ?_⟩
      rw [src_succ hπ n, ht]

end Plan

/-! ## The two cases -/

section Cases

variable {M : Type} (S : MemStrategy H1.arena .eve M)

/-- The play of Eve's strategy `S` against Adam's plan for the goal map `T`. -/
def planPlay (T : List Bool → List Bool) : ℕ → H1.arena.Edge :=
  (Strategy.profile S.toStrategy (adamPlan T).toStrategy).play

theorem planPlay_isPlay (T : List Bool → List Bool) : H1.arena.IsPlay (planPlay S T) :=
  Profile.isPlay _

theorem planPlay_consistent_adam (T : List Bool → List Bool) :
    (adamPlan T).toStrategy.Consistent (planPlay S T) :=
  Profile.consistent _ .adam

theorem planPlay_consistent_eve (T : List Bool → List Bool) :
    S.toStrategy.Consistent (planPlay S T) :=
  Profile.consistent _ .eve

theorem fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-- Case B: Eve answers priority 2 above every node, at some node. Adam's plan that requests at such
nodes makes every answer priority 2; the maximal priority is 2 and `W2 = ∅`. -/
theorem caseB [Subsingleton M] (hB : ∀ w1, ∃ u, w1 <+: u ∧ ans S u ≠ 2) :
    ¬ H1.eveWins (planPlay S fun a => (hB a).choose) := by
  set T : List Bool → List Bool := fun a => (hB a).choose with hTdef
  set π := planPlay S T with hπdef
  have hπ : H1.arena.IsPlay π := planPlay_isPlay S T
  have hcA := planPlay_consistent_adam S T
  have hcE := planPlay_consistent_eve S T
  have hinv := plan_invariant T hπ hcA (fun u => ans S u ≠ 2) (fun _ _ => True)
    (fun a => (hB a).choose_spec.1) ⟨(hB []).choose_spec.2, trivial⟩
    (fun u d _ => ⟨(hB _).choose_spec.2, trivial⟩) (fun _ _ _ _ _ => trivial)
  -- Eve's labels are `1`, Adam's labels are `0`
  have heve : ∀ n, (π n).src.2 = .p → (π n).label = 1 := by
    intro n hp
    obtain ⟨u, hu, hne⟩ := (hinv n).2 hp
    have hl := step_eve S hπ hcE n u (by rw [← hu]; exact Prod.ext rfl hp)
    rcases (h1_edge_of_p hp (π n).legal).2 with ⟨h1, -⟩ | ⟨h2, -⟩
    · exact h1
    · exact absurd (hl ▸ h2) hne
  have hne2 : ∀ n, (π n).label ≠ 2 := by
    intro n
    rcases h1_state_cases (π n).src.2 with hp | hq
    · rw [heve n hp]
      decide
    · rw [h1_label_of_q hq (π n).legal]
      decide
  have hinf1 : InfOften (fun n => (π n).label) 1 := by
    refine (infOften_iff_forall_exists _ _).mpr fun N => ?_
    obtain ⟨n, hn, hp⟩ := plan_reach T hπ hcA N
    exact ⟨n, hn, heve n hp⟩
  rintro ⟨i, hi, hb⟩
  rcases fin_three_cases i with rfl | rfl | rfl
  · exact absurd (hi.2 1 hinf1) (by decide)
  · rw [h1_W1] at hb
    exact hb
  · exact not_infOften_of_eventually_ne 0 (fun n _ => hne2 n) hi.1

/-- Adam's goal map in case A: `w1` below `w1`, the node itself elsewhere. -/
def goalA (w1 : List Bool) (a : List Bool) : List Bool := if a <+: w1 then w1 else a

/-- Case A: Eve answers priority 3 at every node above `w1`. Adam fills to `w1` and then only
requests; priority 3 occurs infinitely often and `c2` only before step `|w1|`. -/
theorem caseA [Subsingleton M] (w1 : List Bool) (hA : ∀ u, w1 <+: u → ans S u = 2) :
    ¬ H1.eveWins (planPlay S (goalA w1)) := by
  set π := planPlay S (goalA w1) with hπdef
  have hπ : H1.arena.IsPlay π := planPlay_isPlay S _
  have hcA := planPlay_consistent_adam S (goalA w1)
  have hcE := planPlay_consistent_eve S (goalA w1)
  have hT : ∀ a, a <+: goalA w1 a := by
    intro a
    unfold goalA
    split
    · assumption
    · exact List.prefix_refl a
  have hinv := plan_invariant (goalA w1) hπ hcA (fun u => w1 <+: u)
    (fun w g => g = w1 ∨ g = w) hT
    (by
      have h : goalA w1 [] = w1 := if_pos List.nil_prefix
      rw [h]
      exact ⟨List.prefix_refl w1, Or.inl rfl⟩)
    (by
      intro u d hu
      unfold goalA
      split
      · exact ⟨List.prefix_refl w1, Or.inl rfl⟩
      · exact ⟨hu.trans ((List.prefix_append _ _).trans (List.prefix_append _ _)), Or.inr rfl⟩)
    (by
      rintro w g c (h | h) hlt
      · exact Or.inl h
      · subst h
        exact absurd hlt (lt_irrefl _))
  -- Eve's moves carry label `2` and direction `c1`
  have heve : ∀ n, (π n).src.2 = .p → (π n).label = 2 ∧ (π n).dir = false := by
    intro n hp
    obtain ⟨u, hu, hw1⟩ := (hinv n).2 hp
    have hl := step_eve S hπ hcE n u (by rw [← hu]; exact Prod.ext rfl hp)
    rw [hA u hw1] at hl
    rcases (h1_edge_of_p hp (π n).legal).2 with ⟨h1, -⟩ | ⟨-, hd⟩
    · rw [hl] at h1
      exact absurd h1 (by decide)
    · exact ⟨hl, hd⟩
  -- the direction `c2` occurs only before step `|w1|`
  have hdir : ∀ n, w1.length ≤ n → (π n).dir ≠ true := by
    intro n hn hd
    rcases h1_state_cases (π n).src.2 with hp | hq
    · rw [(heve n hp).2] at hd
      exact Bool.false_ne_true hd
    · obtain ⟨-, -, hE⟩ := (hinv n).1 hq
      by_cases hlt : (π n).src.1.length < (goal (goalA w1) π n).length
      · rcases hE with h | h
        · rw [h, h1_src_length hπ n] at hlt
          omega
        · rw [h] at hlt
          exact lt_irrefl _ hlt
      · rw [(step_request (goalA w1) hπ hcA n hq hlt).1] at hd
        exact Bool.false_ne_true hd
  have hinf2 : InfOften (fun n => (π n).label) 2 := by
    refine (infOften_iff_forall_exists _ _).mpr fun N => ?_
    obtain ⟨n, hn, hp⟩ := plan_reach (goalA w1) hπ hcA N
    exact ⟨n, hn, (heve n hp).1⟩
  rintro ⟨i, hi, hb⟩
  have hi2 : i = 2 := hi.unique (isMaxInfOften_top (α := Fin 3) hinf2)
  subst hi2
  rw [h1_W2] at hb
  refine not_infOften_of_eventually_ne w1.length (fun n hn => ?_) hb
  rw [h1_branch]
  exact hdir n hn

end Cases

/-- With at most one memory state Eve does not win `H_1`. -/
theorem h1_lower (M : Type) [Fintype M] (hM : Fintype.card M ≤ 1) :
    ¬ WinsWithMemory H1.toGame .eve M := by
  have : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp hM
  rintro ⟨S, hS⟩
  by_cases hA : ∃ w1, ∀ u, w1 <+: u → ans S u = 2
  · obtain ⟨w1, hw1⟩ := hA
    exact caseA S w1 hw1 (Game.IsWinning.wonBy_play (pl := .eve)
      (σ := Strategy.profile S.toStrategy (adamPlan (goalA w1)).toStrategy) hS)
  · push Not at hA
    exact caseB S hA (Game.IsWinning.wonBy_play (pl := .eve)
      (σ := Strategy.profile S.toStrategy (adamPlan fun a => (hA a).choose).toStrategy) hS)

end BCMPK1
