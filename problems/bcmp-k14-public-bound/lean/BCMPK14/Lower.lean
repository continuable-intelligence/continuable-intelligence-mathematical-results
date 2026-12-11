import BCMPK14.Sanity
import BCMPK14.K2.Loop

/-!
# No memoryless strategy wins `H_s^pub`

At every position `(w, q)` of `H_s^pub` the directions `c_1, c_2` are fillers (the bound is at
least the level 1) and the request `c_1` of level 1 is an edge; Eve answers it by `c_2` with
priority 2 or by `c_1` with priority 3. Adam plays inside the words over `{c_1, c_2}`.
Let `S` be a strategy whose memory set has at most one element, so that its choice depends on the
position only.
* If below some node `v0` over `{c_1, c_2}` every request of level 1 at a node `v0 v` (`v` over
  `{c_1, c_2}`) is answered with priority 3, Adam requests level 1 forever from `v0`: priority 3
  occurs infinitely often and the only direction from some time on is `c_1`, which is odd.
* Otherwise, below every node over `{c_1, c_2}` Adam walks to a node where the answer has
  priority 2 and requests there, forever: priority 3 never occurs and priority 2 occurs infinitely
  often, and `W2` is empty.
-/

set_option autoImplicit false

namespace BCMPK14

open BCMP BCMPK2

variable {s : ℕ} {hs : 0 < s} {M : Type}

/-- The level 1. -/
def lvl1 (hs : 0 < s) : Fin s := ⟨0, hs⟩

/-- A filler `c_1` or `c_2` from `(w, q)`. -/
def smallFill (w : List (Fin (2 * s))) (d : Fin (2 * s)) (hd : d.val ≤ 1) :
    (HsPub s hs).arena.Edge :=
  ⟨(w, .q), 0, d, .q, ⟨rfl, Or.inl ⟨by omega, rfl⟩⟩⟩

/-- The request of level 1 from `(w, q)`. -/
def req1 (w : List (Fin (2 * s))) : (HsPub s hs).arena.Edge :=
  ⟨(w, .q), 0, reqDir (lvl1 hs), .p, ⟨rfl, Or.inr ⟨lvl1 hs, rfl, rfl⟩⟩⟩

/-- An edge from `(u c_{2j−1}, p)` is one of the two answers. -/
theorem answer_of_src (e : (HsPub s hs).arena.Edge) {u : List (Fin (2 * s))} {j : Fin s}
    (h : e.src = (u ++ [reqDir j], .p)) :
    e.tgt = .q ∧ ((e.label = 1 ∧ e.dir.val = 2 * j.val + 1) ∨ (e.label = 2 ∧ e.dir.val = 0)) := by
  have hl : PEdge s hs e.src e.label e.dir e.tgt := e.legal
  rw [h] at hl
  exact (pEdge_p_request u j _ _ _).mp hl

theorem step_adam (S : MemStrategy (HsPub s hs).arena .eve M) {w : List (Fin (2 * s))} {m : M}
    {e : (HsPub s hs).arena.Edge} (he : e.src = (w, .q)) : Step S ((w, .q), m) e :=
  ⟨he, fun ho => nomatch ho⟩

/-- Adam walks from `(u, q)` along a word `v` over `{c_1, c_2}` by fillers. -/
theorem smallWalk (S : MemStrategy (HsPub s hs).arena .eve M) :
    ∀ (v : List (Fin (2 * s))), (∀ d ∈ v, d.val ≤ 1) → ∀ (u : List (Fin (2 * s))) (m : M),
    ∃ (p : List (HsPub s hs).arena.Edge) (m' : M), SPath S ((u, .q), m) p ((u ++ v, .q), m') ∧
      ∀ e ∈ p, e.label = 0 ∧ e.dir.val ≤ 1
  | [], _, u, m => ⟨[], m, by simpa using SPath.nil _, by simp⟩
  | d :: v, hd, u, m => by
    have hd' := hd d List.mem_cons_self
    obtain ⟨p, m', hp, hpe⟩ := smallWalk S v (fun x hx => hd x (List.mem_cons_of_mem _ hx))
      (u ++ [d]) (S.update m (smallFill u d hd'))
    rw [List.append_assoc, List.singleton_append] at hp
    refine ⟨smallFill u d hd' :: p, m', SPath.cons (step_adam S rfl) hp, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨rfl, hd'⟩
    · exact hpe e he

/-- A request of level 1 followed by Eve's answer, from `(w, q)` with memory `m`. -/
theorem reqAnswer (S : MemStrategy (HsPub s hs).arena .eve M) (w : List (Fin (2 * s))) (m : M) :
    let a := S.choose (S.update m (req1 w)) (w ++ [reqDir (lvl1 hs)], .p) rfl
    SPath S ((w, .q), m) [req1 w, a]
        ((w ++ [reqDir (lvl1 hs)] ++ [a.dir], .q), S.update (S.update m (req1 w)) a) ∧
      ((a.label = 1 ∧ a.dir.val = 1) ∨ (a.label = 2 ∧ a.dir.val = 0)) := by
  intro a
  have hsrc : a.src = (w ++ [reqDir (lvl1 hs)], .p) := S.choose_src _ _ _
  obtain ⟨ht, hl⟩ := answer_of_src a hsrc
  have hstep : Step S (nextCfg S ((w, .q), m) (req1 w)) a := ⟨hsrc, fun _ => rfl⟩
  have hfin : nextCfg S (nextCfg S ((w, .q), m) (req1 w)) a =
      ((w ++ [reqDir (lvl1 hs)] ++ [a.dir], .q), S.update (S.update m (req1 w)) a) := by
    simp only [nextCfg, Arena.Edge.target, hsrc, ht]
  refine ⟨?_, ?_⟩
  · refine SPath.cons (step_adam S rfl) ?_
    rw [← hfin]
    exact SPath.single hstep
  · simpa [lvl1] using hl

/-- Eve cannot win `H_s^pub` with a memory set of at most one element. -/
theorem lower (s : ℕ) (hs : 0 < s) (M : Type) [Fintype M] (hM : Fintype.card M ≤ 1) :
    ¬ WinsWithMemory (HsPub s hs).toGame .eve M := by
  rintro ⟨S, hwin⟩
  have hsub : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp hM
  -- the answer at a node, read with the initial memory
  let ans : List (Fin (2 * s)) → (HsPub s hs).arena.Edge := fun w =>
    S.choose S.init (w ++ [reqDir (lvl1 hs)], .p) rfl
  have hans : ∀ (w : List (Fin (2 * s))) (m : M),
      S.choose m (w ++ [reqDir (lvl1 hs)], .p) rfl = ans w := fun w m => by
    rw [Subsingleton.elim m S.init]
  have hbranch : ∀ π : ℕ → (HsPub s hs).arena.Edge,
      (HsPub s hs).arena.branch π = fun n => (π n).dir := fun π =>
    funext fun n => Arena.branch_of_init_nil _ rfl n
  by_cases hc : ∃ v0 : List (Fin (2 * s)), (∀ d ∈ v0, d.val ≤ 1) ∧
      ∀ v : List (Fin (2 * s)), (∀ d ∈ v, d.val ≤ 1) → (ans (v0 ++ v)).label = 2
  · -- Adam requests level 1 forever below `v0`
    obtain ⟨v0, hv0, h3⟩ := hc
    obtain ⟨pre, m0, hpre, -⟩ := smallWalk S v0 hv0 [] S.init
    rw [List.nil_append] at hpre
    let Inv : Pos (Fin (2 * s)) PState × M → Prop := fun x =>
      x.1.2 = .q ∧ ∃ v : List (Fin (2 * s)), x.1.1 = v0 ++ v ∧ ∀ d ∈ v, d.val ≤ 1
    have seg : ∀ x, Inv x → ∃ (e : (HsPub s hs).arena.Edge) (p : List (HsPub s hs).arena.Edge)
        (x' : Pos (Fin (2 * s)) PState × M), SPath S x (e :: p) x' ∧ Inv x' ∧
          (∀ y ∈ e :: p, y.dir.val = 0) ∧ (∃ y ∈ e :: p, y.label = 2) ∧
          (∃ y ∈ e :: p, y.label = 2) := by
      rintro ⟨⟨w, st⟩, m⟩ ⟨hq, v, hw, hv⟩
      simp only at hq hw
      subst hq hw
      obtain ⟨hpath, hal⟩ := reqAnswer S (v0 ++ v) m
      have ha := hans (v0 ++ v) (S.update m (req1 (v0 ++ v)))
      generalize S.choose (S.update m (req1 (v0 ++ v))) (v0 ++ v ++ [reqDir (lvl1 hs)], .p) rfl
        = a at hpath hal ha
      have hl : a.label = 2 := by rw [ha]; exact h3 v hv
      have hd : a.dir.val = 0 := by
        rcases hal with ⟨h1, -⟩ | ⟨-, h0⟩
        · rw [hl] at h1; exact absurd h1 (by decide)
        · exact h0
      have hma : a ∈ [req1 (v0 ++ v), a] := List.mem_cons_of_mem _ List.mem_cons_self
      refine ⟨req1 (v0 ++ v), [a], _, hpath, ⟨rfl, v ++ [reqDir (lvl1 hs), a.dir], by simp,
        fun d hd' => ?_⟩, ?_, ⟨a, hma, hl⟩, ⟨a, hma, hl⟩⟩
      · rcases List.mem_append.mp hd' with hd' | hd'
        · exact hv d hd'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
          rcases hd' with hd' | hd' <;> rw [hd']
          · simp [reqDir, lvl1]
          · omega
      · intro y hy
        rcases List.mem_cons.mp hy with hy | hy
        · rw [hy]; simp [req1, reqDir, lvl1]
        · rw [List.mem_singleton.mp hy]; exact hd
    obtain ⟨π, hplay, hcons, ⟨N, hN⟩, hM1, -⟩ :=
      exists_loop_play (Inv := Inv) (fun y => y.dir.val = 0) (fun y => y.label = 2)
        (fun y => y.label = 2) pre _ hpre ⟨rfl, [], by simp, by simp⟩ seg
    obtain ⟨l, hl, hlW⟩ := hwin π hplay hcons
    have h2 : IsMaxInfOften (fun n => (π n).label) 2 :=
      isMaxInfOften_of_eventually_le 0 (fun n _ => Fin.le_last _)
        ((infOften_iff_forall_exists _ _).mpr hM1)
    rw [IsMaxInfOften.unique hl h2] at hlW
    change (HsPub s hs).arena.branch π ∈ GsW3 s at hlW
    rw [hbranch] at hlW
    obtain ⟨j, hj, heven⟩ := hlW
    obtain ⟨n, hn, hjn⟩ := (infOften_iff_forall_exists _ _).mp hj.1 N
    have h0 := hN n hn
    rw [hjn] at h0
    rw [h0] at heven
    exact Nat.not_even_one heven
  · -- Adam walks to an answer with priority 2 and requests there, forever
    push Not at hc
    let Inv : Pos (Fin (2 * s)) PState × M → Prop := fun x =>
      x.1.2 = .q ∧ ∀ d ∈ x.1.1, d.val ≤ 1
    have seg : ∀ x, Inv x → ∃ (e : (HsPub s hs).arena.Edge) (p : List (HsPub s hs).arena.Edge)
        (x' : Pos (Fin (2 * s)) PState × M), SPath S x (e :: p) x' ∧ Inv x' ∧
          (∀ y ∈ e :: p, y.label ≠ 2) ∧ (∃ y ∈ e :: p, y.label = 1) ∧
          (∃ y ∈ e :: p, y.label = 1) := by
      rintro ⟨⟨w, st⟩, m⟩ ⟨hq, hw⟩
      simp only at hq hw
      subst hq
      obtain ⟨v, hv, hnot⟩ := hc w hw
      obtain ⟨pw, m', hpw, hpwe⟩ := smallWalk S v hv w m
      obtain ⟨hpath, hal⟩ := reqAnswer S (w ++ v) m'
      have ha := hans (w ++ v) (S.update m' (req1 (w ++ v)))
      generalize S.choose (S.update m' (req1 (w ++ v))) (w ++ v ++ [reqDir (lvl1 hs)], .p) rfl
        = a at hpath hal ha
      have hl1 : a.label = 1 ∧ a.dir.val = 1 := hal.resolve_right fun h => hnot (ha ▸ h.1)
      have hseg := hpw.append hpath
      obtain ⟨e, p, hL⟩ := List.exists_cons_of_ne_nil
        (show pw ++ [req1 (w ++ v), a] ≠ [] by simp)
      rw [hL] at hseg
      have hma : a ∈ e :: p :=
        hL ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨e, p, _, hseg, ⟨rfl, fun d hd => ?_⟩, ?_, ⟨a, hma, hl1.1⟩, ⟨a, hma, hl1.1⟩⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with ((hd | hd) | hd) | hd
        · exact hw d hd
        · exact hv d hd
        · rw [hd]; simp [reqDir, lvl1]
        · rw [hd]; omega
      · intro y hy
        rw [← hL] at hy
        rcases List.mem_append.mp hy with hy | hy
        · rw [(hpwe y hy).1]; decide
        · rcases List.mem_cons.mp hy with hy | hy
          · rw [hy]; exact (by decide : (0 : Fin 3) ≠ 2)
          · rw [List.mem_singleton.mp hy, hl1.1]; decide
    obtain ⟨π, hplay, hcons, ⟨N, hN⟩, hM1, -⟩ :=
      exists_loop_play (Inv := Inv) (fun y => y.label ≠ 2) (fun y => y.label = 1)
        (fun y => y.label = 1) [] _ (SPath.nil _) ⟨rfl, by simp [HsPub]⟩ seg
    obtain ⟨l, hl, hlW⟩ := hwin π hplay hcons
    have h1 : IsMaxInfOften (fun n => (π n).label) 1 :=
      isMaxInfOften_of_eventually_le N (fun n hn => by
          have := hN n hn
          revert this
          generalize (π n).label = x
          revert x
          decide)
        ((infOften_iff_forall_exists _ _).mpr hM1)
    rw [IsMaxInfOften.unique hl h1] at hlW
    exact hlW

end BCMPK14
