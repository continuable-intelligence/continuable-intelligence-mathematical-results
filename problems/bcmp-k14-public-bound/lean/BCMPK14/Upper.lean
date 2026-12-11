import BCMPK14.Statement
import BCMPK14.K2.Plays

/-!
# Eve wins every game of the class with two memory states

Let `G` be a game of the class `IsPublicBound` with Eve state `pE` and bound `λ`.

* A node `u a` of Eve is *public* when the level `⌊a / 2⌋` of its last letter exceeds `λ(u)`
  (`IsPub`). The number `N_j(w)` of public indices of level `j` of a word `w` (indices `i` with
  `w_i = c_{2j−1}` and `λ(w_{<i}) < j`) is `pubCount`; it is a function of the node.
* The strategy `pubSigma` has memory `b ∈ Fin 2`, initially `0`. At an Eve node `u c_{2j−1}` it
  takes the priority-2 answer `c_{2j}` when the node is public and `N_j(u)` is even, or when the
  node is not public and `b = 0`; otherwise it takes the priority-3 answer `c_1`. The memory
  toggles at every Eve edge whose source is not public.

Along a play let `μ` be `λ(w)` at an Adam position with node `w`, and `λ(u)` at an Eve position
with node `u c_{2j−1}`. An Adam filler does not raise `μ`, a request keeps it, and an answer to a
request of level `j` sets it to `j`.

* If Eve moves finitely often, every late label is `0` and `W1` is full.
* *Case A*: public Eve steps recur. Let `J` be the largest level of public Eve steps that recur.
  After a public step of level `J` that follows all public steps of larger level, `μ ≤ J` forever,
  so every direction is at most `c_{2J}`. The count `N_J` of the node grows by one exactly at a
  request `c_{2J−1}` made at bound below `J`, which is answered at the next step; by the parity of
  `N_J` the answers `c_{2J}` and `c_1` (priority 3) both recur.
* *Case B*: public Eve steps stop. Then `μ` is nonincreasing, hence constant `L` from some step
  on, every later request has level `L` and is not public, the memory toggles at each of them, and
  the answers `c_{2L}` and `c_1` both recur.
In both cases priority 3 is the largest priority seen infinitely often, and the largest direction
seen infinitely often is `c_{2J}` (or `c_{2L}`), which is even.
-/

set_option autoImplicit false

namespace BCMPK14

open BCMP

section Words

variable {s : ℕ}

/-- The level `⌊a / 2⌋` of a letter; the level of the request letter `c_{2j−1}` is `j`. -/
def letterLevel (a : Fin (2 * s)) : Fin s := ⟨a.val / 2, by have := a.isLt; omega⟩

theorem letterLevel_reqDir (j : Fin s) : letterLevel (reqDir j) = j := by
  ext
  simp [letterLevel, reqDir]

theorem reqDir_inj {j k : Fin s} (h : reqDir j = reqDir k) : j = k := by
  have := congrArg Fin.val h
  simp only [reqDir] at this
  exact Fin.ext (by omega)

/-- Two nodes ending in request letters are equal only with equal prefixes and levels. -/
theorem append_req_inj {u v : Node (Fin (2 * s))} {j k : Fin s}
    (h : u ++ [reqDir j] = v ++ [reqDir k]) : u = v ∧ j = k := by
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
  exact ⟨h1, reqDir_inj (List.singleton_inj.mp h2)⟩

/-- The number of public indices of level `j` of a reversed word: indices `i` with
`w_i = c_{2j−1}` and `λ(w_{<i}) < j`. -/
def pubCountRev (lam : Node (Fin (2 * s)) → Fin s) (j : Fin s) : List (Fin (2 * s)) → ℕ
  | [] => 0
  | d :: r => pubCountRev lam j r + if d = reqDir j ∧ lam r.reverse < j then 1 else 0

/-- `N_j(w)`: the number of public indices of level `j` of the word `w`. -/
def pubCount (lam : Node (Fin (2 * s)) → Fin s) (j : Fin s) (w : Node (Fin (2 * s))) : ℕ :=
  pubCountRev lam j w.reverse

theorem pubCount_append (lam : Node (Fin (2 * s)) → Fin s) (j : Fin s) (w : Node (Fin (2 * s)))
    (d : Fin (2 * s)) :
    pubCount lam j (w ++ [d]) =
      pubCount lam j w + if d = reqDir j ∧ lam w < j then 1 else 0 := by
  simp [pubCount, pubCountRev]

/-- An Eve node `u a` is public when the level of its last letter `a` exceeds `λ(u)`. -/
def IsPub (lam : Node (Fin (2 * s)) → Fin s) (w : Node (Fin (2 * s))) : Prop :=
  ∃ a, w.getLast? = some a ∧ lam w.dropLast < letterLevel a

theorem isPub_req (lam : Node (Fin (2 * s)) → Fin s) (u : Node (Fin (2 * s))) (j : Fin s) :
    IsPub lam (u ++ [reqDir j]) ↔ lam u < j := by
  simp [IsPub, letterLevel_reqDir]

/-- Eve's choice of the priority-2 answer at the node `w` with memory `b`, for the level `j`:
`N_j` of the prefix is even at a public node, and `b = 0` at a node that is not public. -/
def WantTwo (lam : Node (Fin (2 * s)) → Fin s) (b : Fin 2) (w : Node (Fin (2 * s)))
    (j : Fin s) : Prop :=
  (lam w.dropLast < j ∧ Even (pubCount lam j w.dropLast)) ∨ (¬ lam w.dropLast < j ∧ b = 0)

theorem wantTwo_req (lam : Node (Fin (2 * s)) → Fin s) (b : Fin 2) (u : Node (Fin (2 * s)))
    (j : Fin s) :
    WantTwo lam b (u ++ [reqDir j]) j ↔
      (lam u < j ∧ Even (pubCount lam j u)) ∨ (¬ lam u < j ∧ b = 0) := by
  simp [WantTwo]

end Words

section Strategy

variable {s : ℕ} {Q : Type} (G : PrioritizedGame (Fin (2 * s)) Q 3) (pE : Q)
  (lam : Node (Fin (2 * s)) → Fin s)

open Classical in
/-- The label and the direction of Eve's wanted answer at the node `w` with memory `b`. -/
noncomputable def wanted (b : Fin 2) (w : Node (Fin (2 * s))) : Option (Fin 3 × Fin (2 * s)) :=
  w.getLast?.map fun a =>
    if WantTwo lam b w (letterLevel a) then (1, ansDir (letterLevel a))
    else (2, firstDir (letterLevel a))

open Classical in
/-- The choice of `pubSigma` at the position `v` with memory `b`: the wanted answer to an Adam
state when it is an edge, and an edge given by totality otherwise. -/
noncomputable def sigChoose (b : Fin 2) (v : Pos (Fin (2 * s)) Q) : G.arena.Edge :=
  if h : ∃ x : Fin 3 × Fin (2 * s), ∃ t : Q,
      wanted lam b v.1 = some x ∧ t ≠ pE ∧ G.arena.edge v x.1 x.2 t then
    ⟨v, h.choose.1, h.choose.2, h.choose_spec.choose, h.choose_spec.choose_spec.2.2⟩
  else
    ⟨v, (G.arena.total v).choose, (G.arena.total v).choose_spec.choose,
      (G.arena.total v).choose_spec.choose_spec.choose,
      (G.arena.total v).choose_spec.choose_spec.choose_spec⟩

open Classical in
/-- The memory update of `pubSigma`: toggle at an Eve edge whose source is not public. -/
noncomputable def sigUpdate (b : Fin 2) (e : G.arena.Edge) : Fin 2 :=
  if e.src.2 = pE ∧ ¬ IsPub lam e.src.1 then b + 1 else b

/-- The strategy `Σ` with memory `Fin 2` for the class. -/
noncomputable def pubSigma : MemStrategy G.arena .eve (Fin 2) where
  init := 0
  update := sigUpdate G pE lam
  choose b v _ := sigChoose G pE lam b v
  choose_src b v _ := by
    unfold sigChoose
    split <;> rfl

/-- At a node `u c_{2j−1}` where both answers lead to Adam states, `pubSigma` takes the wanted
answer. -/
theorem sigChoose_spec {b : Fin 2} {v : Pos (Fin (2 * s)) Q} {u : Node (Fin (2 * s))}
    {j : Fin s} (hv : v.1 = u ++ [reqDir j]) (h1 : ∃ t, t ≠ pE ∧ G.arena.edge v 1 (ansDir j) t)
    (h2 : ∃ t, t ≠ pE ∧ G.arena.edge v 2 (firstDir j) t) :
    (sigChoose G pE lam b v).tgt ≠ pE ∧
      (WantTwo lam b v.1 j →
        (sigChoose G pE lam b v).label = 1 ∧ (sigChoose G pE lam b v).dir = ansDir j) ∧
      (¬ WantTwo lam b v.1 j →
        (sigChoose G pE lam b v).label = 2 ∧ (sigChoose G pE lam b v).dir = firstDir j) := by
  classical
  have hlast : v.1.getLast? = some (reqDir j) := by simp [hv]
  have hw : ∀ x, (WantTwo lam b v.1 j → x = (1, ansDir j)) →
      (¬ WantTwo lam b v.1 j → x = (2, firstDir j)) → wanted lam b v.1 = some x := by
    intro x hx1 hx2
    simp only [wanted, hlast, Option.map_some, letterLevel_reqDir]
    by_cases hW : WantTwo lam b v.1 j
    · rw [if_pos hW, hx1 hW]
    · rw [if_neg hW, hx2 hW]
  have hex : ∃ x : Fin 3 × Fin (2 * s), ∃ t : Q,
      wanted lam b v.1 = some x ∧ t ≠ pE ∧ G.arena.edge v x.1 x.2 t := by
    by_cases hW : WantTwo lam b v.1 j
    · obtain ⟨t, ht, he⟩ := h1
      exact ⟨(1, ansDir j), t, hw _ (fun _ => rfl) (fun h => absurd hW h), ht, he⟩
    · obtain ⟨t, ht, he⟩ := h2
      exact ⟨(2, firstDir j), t, hw _ (fun h => absurd h hW) (fun _ => rfl), ht, he⟩
  have hchoose : ∀ x, wanted lam b v.1 = some x → hex.choose = x := fun x hx =>
    Option.some.inj (hex.choose_spec.choose_spec.1.symm.trans hx)
  unfold sigChoose
  rw [dif_pos hex]
  refine ⟨hex.choose_spec.choose_spec.2.1, fun hW => ?_, fun hW => ?_⟩
  · have hx := hchoose _ (hw (1, ansDir j) (fun _ => rfl) (fun h => absurd hW h))
    exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  · have hx := hchoose _ (hw (2, firstDir j) (fun h => absurd h hW) (fun _ => rfl))
    exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩

end Strategy

section Counting

/-- A counter that grows by one exactly at the steps of `Inc`, which recur, takes every value
from `c K` on at a step of `Inc` after `K`. -/
theorem counter_hits (c : ℕ → ℕ) (Inc : ℕ → Prop)
    (hstep : ∀ n, (Inc n ∧ c (n + 1) = c n + 1) ∨ (¬ Inc n ∧ c (n + 1) = c n))
    (hinf : ∀ K, ∃ m ≥ K, Inc m) (K v : ℕ) (hv : c K ≤ v) : ∃ m ≥ K, Inc m ∧ c m = v := by
  classical
  have hmono : ∀ a b, a ≤ b → c a ≤ c b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => rcases hstep b with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hunb : ∀ w, ∃ n ≥ K, c K + w ≤ c n := by
    intro w
    induction w with
    | zero => exact ⟨K, le_rfl, le_rfl⟩
    | succ w ih =>
      obtain ⟨n, hn, hw⟩ := ih
      obtain ⟨m, hm, hinc⟩ := hinf n
      have := hmono n m hm
      rcases hstep m with ⟨-, h⟩ | ⟨h, -⟩
      · exact ⟨m + 1, by omega, by omega⟩
      · exact absurd hinc h
  have hex : ∃ k, v < c (K + k) := by
    obtain ⟨n, hn, hw⟩ := hunb (v + 1 - c K)
    exact ⟨n - K, by rw [Nat.add_sub_cancel' hn]; omega⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0, Nat.add_zero] at this
    omega
  have hlt := Nat.find_spec hex
  rw [hk, ← Nat.add_assoc] at hlt
  have hle : ¬ v < c (K + k) := Nat.find_min hex (by omega)
  refine ⟨K + k, by omega, ?_⟩
  rcases hstep (K + k) with ⟨hi, h⟩ | ⟨-, h⟩
  · exact ⟨hi, by omega⟩
  · omega

/-- Such a counter is even at steps of `Inc` after every `K`, and odd at others. -/
theorem counter_parity (c : ℕ → ℕ) (Inc : ℕ → Prop)
    (hstep : ∀ n, (Inc n ∧ c (n + 1) = c n + 1) ∨ (¬ Inc n ∧ c (n + 1) = c n))
    (hinf : ∀ K, ∃ m ≥ K, Inc m) (K : ℕ) :
    (∃ m ≥ K, Inc m ∧ Even (c m)) ∧ ∃ m ≥ K, Inc m ∧ ¬ Even (c m) := by
  by_cases he : Even (c K)
  · obtain ⟨m, hm, hi, hc⟩ := counter_hits c Inc hstep hinf K (c K) le_rfl
    obtain ⟨m', hm', hi', hc'⟩ := counter_hits c Inc hstep hinf K (c K + 1) (by omega)
    refine ⟨⟨m, hm, hi, hc ▸ he⟩, ⟨m', hm', hi', ?_⟩⟩
    rw [hc', Nat.even_add_one]
    exact not_not.mpr he
  · obtain ⟨m, hm, hi, hc⟩ := counter_hits c Inc hstep hinf K (c K + 1) (by omega)
    obtain ⟨m', hm', hi', hc'⟩ := counter_hits c Inc hstep hinf K (c K) le_rfl
    exact ⟨⟨m, hm, hi, by rw [hc, Nat.even_add_one]; exact he⟩, ⟨m', hm', hi', hc' ▸ he⟩⟩

/-- A predicate that recurs at some level of a finite set of levels recurs at a largest level, and
from some step on no larger level occurs. -/
theorem exists_top_level {s : ℕ} (P : Fin s → ℕ → Prop) (h : ∀ K, ∃ n ≥ K, ∃ j, P j n) :
    ∃ J, (∀ K, ∃ n ≥ K, P J n) ∧ ∃ N, ∀ n ≥ N, ∀ j, P j n → j ≤ J := by
  classical
  let S := Finset.univ.filter fun j => ∀ K, ∃ n ≥ K, P j n
  have hS : ∀ j, j ∉ S → ∃ K, ∀ n ≥ K, ¬ P j n := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    push Not at hj
    exact hj
  have hne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    choose K hK using fun j => hS j (by simp [hne])
    obtain ⟨n, hn, j, hj⟩ := h (Finset.univ.sup K)
    exact hK j n (le_trans (Finset.le_sup (Finset.mem_univ j)) hn) hj
  refine ⟨S.max' hne, by simpa [S] using S.max'_mem hne, ?_⟩
  have hK : ∀ j, ∃ K, ∀ n ≥ K, P j n → j ≤ S.max' hne := by
    intro j
    by_cases hj : j ∈ S
    · exact ⟨0, fun _ _ _ => S.le_max' j hj⟩
    · obtain ⟨K, hK⟩ := hS j hj
      exact ⟨K, fun n hn hp => absurd hp (hK n hn)⟩
  choose K hK using hK
  exact ⟨Finset.univ.sup K, fun n hn j hp =>
    hK j n (le_trans (Finset.le_sup (Finset.mem_univ j)) hn) hp⟩

end Counting

section Histories

variable {D Q Λ : Type} {A : Arena D Q Λ}

/-- The first `n` edges of a play form a history. -/
theorem hist_isHistory {π : ℕ → A.Edge} (hπ : A.IsPlay π) (n : ℕ) :
    A.IsHistory (A.hist π n) := by
  intro i hi
  have hi' : i < n := by simpa [Arena.hist] using hi
  have e : (A.hist π n).take i = A.hist π i := by
    apply List.ext_getElem
    · simp only [Arena.hist, List.length_take, List.length_map, List.length_range]
      omega
    · intro j h1 h2
      simp [Arena.hist]
  have g : (A.hist π n)[i]'hi = π i := by simp [Arena.hist]
  rw [g, e]
  exact hπ.src_eq_endPos i

theorem node_succ {π : ℕ → A.Edge} (hπ : A.IsPlay π) (n : ℕ) :
    (π (n + 1)).src.1 = (π n).src.1 ++ [(π n).dir] := by
  rw [hπ.2 n]
  rfl

theorem state_succ {π : ℕ → A.Edge} (hπ : A.IsPlay π) (n : ℕ) :
    (π (n + 1)).src.2 = (π n).tgt := by
  rw [hπ.2 n]
  rfl

end Histories

section Play

variable {s : ℕ} {Q : Type} {G : PrioritizedGame (Fin (2 * s)) Q 3} {pE : Q}
  {lam : Node (Fin (2 * s)) → Fin s}

open Classical in
/-- The bound `μ` along a play: `λ(w)` at an Adam position with node `w`, and `λ(u)` at an Eve
position with node `u a`. -/
noncomputable def mu (pE : Q) (lam : Node (Fin (2 * s)) → Fin s) (π : ℕ → G.arena.Edge)
    (n : ℕ) : Fin s :=
  if (π n).src.2 = pE then lam (π n).src.1.dropLast else lam (π n).src.1

theorem mu_adam {π : ℕ → G.arena.Edge} {n : ℕ} (hn : (π n).src.2 ≠ pE) :
    mu pE lam π n = lam (π n).src.1 := by
  simp [mu, hn]

theorem mu_eve {π : ℕ → G.arena.Edge} {n : ℕ} (hn : (π n).src.2 = pE) :
    mu pE lam π n = lam (π n).src.1.dropLast := by
  simp [mu, hn]

/-- The Adam clause of the class at step `n` of a play. -/
theorem adam_at (hG : IsPublicBound G pE lam) {π : ℕ → G.arena.Edge} (hπ : G.arena.IsPlay π)
    (n : ℕ) (hn : (π n).src.2 ≠ pE) :
    (π n).label = 0 ∧ ((π n).tgt ≠ pE →
      (π n).dir.val < 2 * ((lam (π n).src.1).val + 1) ∧
        lam ((π n).src.1 ++ [(π n).dir]) ≤ lam (π n).src.1) := by
  have he := hπ.src_eq_endPos n
  have hl : G.arena.edge (G.arena.endPos (G.arena.hist π n)) (π n).label (π n).dir (π n).tgt := by
    rw [← he]
    exact (π n).legal
  have := hG.adam _ (hist_isHistory hπ n) (by rw [← he]; exact hn) _ _ _ hl
  rwa [← he] at this

/-- The Eve clause of the class at step `n` of a play. -/
theorem eve_at (hG : IsPublicBound G pE lam) {π : ℕ → G.arena.Edge} (hπ : G.arena.IsPlay π)
    (n : ℕ) (hn : (π n).src.2 = pE) :
    ∃ (u : Node (Fin (2 * s))) (j : Fin s), (π n).src.1 = u ++ [reqDir j] ∧
      (∃ t : Q, t ≠ pE ∧ G.arena.edge (π n).src 1 (ansDir j) t) ∧
      (∃ t : Q, t ≠ pE ∧ G.arena.edge (π n).src 2 (firstDir j) t) ∧
      lam (u ++ [reqDir j, ansDir j]) = j ∧ lam (u ++ [reqDir j, firstDir j]) = j := by
  have he := hπ.src_eq_endPos n
  have := hG.eve _ (hist_isHistory hπ n) (by rw [← he]; exact hn)
  rwa [← he] at this

/-- A step of Eve along a play of `pubSigma`: at the node `u c_{2j−1}` she answers the request of
level `j` to an Adam state, `μ` before the step is `λ(u)` and after it `j`, and the answer is the
wanted one. -/
theorem eve_step (hG : IsPublicBound G pE lam) {π : ℕ → G.arena.Edge} (hπ : G.arena.IsPlay π)
    (hc : (pubSigma G pE lam).toStrategy.Consistent π) (n : ℕ) (hn : (π n).src.2 = pE) :
    ∃ (u : Node (Fin (2 * s))) (j : Fin s), (π n).src.1 = u ++ [reqDir j] ∧
      (π n).tgt ≠ pE ∧ mu pE lam π n = lam u ∧ mu pE lam π (n + 1) = j ∧
      (π n).dir.val ≤ 2 * j.val + 1 ∧
      (WantTwo lam ((pubSigma G pE lam).memory (G.arena.hist π n)) (u ++ [reqDir j]) j →
        (π n).label = 1 ∧ (π n).dir = ansDir j) ∧
      (¬ WantTwo lam ((pubSigma G pE lam).memory (G.arena.hist π n)) (u ++ [reqDir j]) j →
        (π n).label = 2 ∧ (π n).dir = firstDir j) := by
  obtain ⟨u, j, hu, h1, h2, ha, hf⟩ := eve_at hG hπ n hn
  have ho : G.arena.owner (π n).src = .eve := (hG.owner _).mpr hn
  have hpn : π n = sigChoose G pE lam ((pubSigma G pE lam).memory (G.arena.hist π n))
      (π n).src := MemStrategy.eq_choose_of_consistent G.arena hπ hc n ho
  obtain ⟨ht, hw1, hw2⟩ :=
    sigChoose_spec G pE lam (b := (pubSigma G pE lam).memory (G.arena.hist π n)) hu h1 h2
  rw [← hpn] at ht hw1 hw2
  rw [hu] at hw1 hw2
  have hn1 : (π (n + 1)).src.2 ≠ pE := by rw [state_succ hπ]; exact ht
  refine ⟨u, j, hu, ht, by rw [mu_eve hn, hu, List.dropLast_concat], ?_, ?_, hw1, hw2⟩
  · rw [mu_adam hn1, node_succ hπ, hu]
    by_cases hW : WantTwo lam ((pubSigma G pE lam).memory (G.arena.hist π n)) (u ++ [reqDir j]) j
    · rw [(hw1 hW).2]
      simpa using ha
    · rw [(hw2 hW).2]
      simpa using hf
  · by_cases hW : WantTwo lam ((pubSigma G pE lam).memory (G.arena.hist π n)) (u ++ [reqDir j]) j
    · rw [(hw1 hW).2]
      simp [ansDir]
    · rw [(hw2 hW).2]
      simp [firstDir]

/-- A step of Adam to an Adam state: `μ` does not rise, and the direction is at most
`c_{2μ}`. -/
theorem adam_adam (hG : IsPublicBound G pE lam) {π : ℕ → G.arena.Edge} (hπ : G.arena.IsPlay π)
    (n : ℕ) (hn : (π n).src.2 ≠ pE) (hn1 : (π (n + 1)).src.2 ≠ pE) :
    mu pE lam π (n + 1) ≤ mu pE lam π n ∧
      (π n).dir.val < 2 * ((mu pE lam π n).val + 1) ∧ (π n).label = 0 := by
  obtain ⟨hl, h⟩ := adam_at hG hπ n hn
  obtain ⟨hd, hle⟩ := h (by rw [← state_succ hπ]; exact hn1)
  rw [mu_adam hn, mu_adam hn1, node_succ hπ]
  exact ⟨hle, hd, hl⟩

/-- A step of Adam to Eve's state: `μ` is kept, and the direction is the request letter of the
level of Eve's next node. -/
theorem adam_eve (hG : IsPublicBound G pE lam) {π : ℕ → G.arena.Edge} (hπ : G.arena.IsPlay π)
    (n : ℕ) (hn1 : (π (n + 1)).src.2 = pE) :
    mu pE lam π (n + 1) = lam (π n).src.1 ∧ ∃ j : Fin s, (π n).dir = reqDir j ∧
      (π (n + 1)).src.1 = (π n).src.1 ++ [reqDir j] := by
  obtain ⟨u, j, hu, -⟩ := eve_at hG hπ (n + 1) hn1
  have hu' := hu
  rw [node_succ hπ] at hu'
  obtain ⟨h1, h2⟩ := List.append_inj' hu' (by simp)
  have hd : (π n).dir = reqDir j := List.singleton_inj.mp h2
  refine ⟨?_, j, hd, by rw [node_succ hπ, hd]⟩
  rw [mu_eve hn1, hu, List.dropLast_concat, h1]

end Play

section Win

variable {s : ℕ} {Q : Type} {G : PrioritizedGame (Fin (2 * s)) Q 3} {pE : Q}
  {lam : Node (Fin (2 * s)) → Fin s}

/-- Eve wins a play whose directions are at most `c_{2J}` from some step on, in which `c_{2J}`
recurs and priority 3 recurs. -/
theorem wins_of_top (hG : IsPublicBound G pE lam) {π : ℕ → G.arena.Edge} (J : Fin s) (N : ℕ)
    (hdir : ∀ n ≥ N, (π n).dir.val ≤ 2 * J.val + 1)
    (h1 : ∀ K, ∃ n ≥ K, (π n).dir = ansDir J) (h2 : ∀ K, ∃ n ≥ K, (π n).label = 2) :
    G.eveWins π := by
  refine ⟨2, isMaxInfOften_of_eventually_le 0 (fun n _ => ?_)
    ((infOften_iff_forall_exists _ _).mpr h2), ?_⟩
  · rw [Fin.le_iff_val_le_val]
    have := (π n).label.isLt
    change (π n).label.val ≤ 2
    omega
  · rw [hG.winning]
    change G.arena.branch π ∈ GsW3 s
    refine ⟨ansDir J, isMaxInfOften_of_eventually_le (G.arena.init.1.length + N)
      (fun n hn => ?_) ((infOften_iff_forall_exists _ _).mpr fun M => ?_), ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = G.arena.init.1.length + k :=
        ⟨n - G.arena.init.1.length, by omega⟩
      rw [G.arena.branch_add π k, Fin.le_iff_val_le_val]
      have := hdir k (by omega)
      simpa [ansDir] using this
    · obtain ⟨n, hn, hd⟩ := h1 M
      exact ⟨G.arena.init.1.length + n, by omega, by rw [G.arena.branch_add π n]; exact hd⟩
    · exact ⟨J.val + 1, by simp [ansDir]; omega⟩

/-- If Eve moves finitely often, every late label is priority 1 and Eve wins. -/
theorem wins_finite_eve (hG : IsPublicBound G pE lam) {π : ℕ → G.arena.Edge}
    (hπ : G.arena.IsPlay π) (hE : ¬ ∀ K, ∃ n ≥ K, (π n).src.2 = pE) : G.eveWins π := by
  push Not at hE
  obtain ⟨K, hK⟩ := hE
  have hl : ∀ n ≥ K, (π n).label = 0 := fun n hn => (adam_at hG hπ n (hK n hn)).1
  refine ⟨0, isMaxInfOften_of_eventually_le K (fun n hn => (hl n hn).le) ?_, ?_⟩
  · exact (infOften_iff_forall_exists _ _).mpr fun N =>
      ⟨max N K, le_max_left _ _, hl _ (le_max_right _ _)⟩
  · rw [hG.winning]
    exact Set.mem_univ _

/-- Case A: public Eve steps recur. -/
theorem wins_caseA (hG : IsPublicBound G pE lam) {π : ℕ → G.arena.Edge} (hπ : G.arena.IsPlay π)
    (hc : (pubSigma G pE lam).toStrategy.Consistent π)
    (hP : ∀ K, ∃ n ≥ K, (π n).src.2 = pE ∧ IsPub lam (π n).src.1) : G.eveWins π := by
  classical
  let P : Fin s → ℕ → Prop := fun j n =>
    (π n).src.2 = pE ∧ ∃ u, (π n).src.1 = u ++ [reqDir j] ∧ lam u < j
  have hPj : ∀ K, ∃ n ≥ K, ∃ j, P j n := by
    intro K
    obtain ⟨n, hn, he, hpub⟩ := hP K
    obtain ⟨u, j, hu, -⟩ := eve_at hG hπ n he
    rw [hu, isPub_req] at hpub
    exact ⟨n, hn, j, he, u, hu, hpub⟩
  obtain ⟨J, hJ, N1, hN1⟩ := exists_top_level P hPj
  obtain ⟨n0, hn0, he0, u0, hu0, -⟩ := hJ N1
  have hmu0 : mu pE lam π (n0 + 1) = J := by
    obtain ⟨u, j, hu, -, -, hmu, -⟩ := eve_step hG hπ hc n0 he0
    obtain ⟨-, rfl⟩ := append_req_inj (hu.symm.trans hu0)
    exact hmu
  -- an Eve step after `N1` at bound at most `J` has level at most `J`
  have hlev : ∀ n ≥ N1, (π n).src.2 = pE → mu pE lam π n ≤ J →
      ∀ u j, (π n).src.1 = u ++ [reqDir j] → j ≤ J := by
    intro n hn he hm u j hu
    by_cases hlt : lam u < j
    · exact hN1 n hn j ⟨he, u, hu, hlt⟩
    · rw [mu_eve he, hu, List.dropLast_concat] at hm
      exact le_trans (not_lt.mp hlt) hm
  have hmuk : ∀ k, mu pE lam π (n0 + 1 + k) ≤ J := by
    intro k
    induction k with
    | zero => exact hmu0.le
    | succ k ih =>
      rw [show n0 + 1 + (k + 1) = n0 + 1 + k + 1 by omega]
      by_cases he : (π (n0 + 1 + k)).src.2 = pE
      · obtain ⟨u, j, hu, -, -, hmu1, -⟩ := eve_step hG hπ hc _ he
        rw [hmu1]
        exact hlev _ (by omega) he ih u j hu
      · by_cases he1 : (π (n0 + 1 + k + 1)).src.2 = pE
        · rw [(adam_eve hG hπ _ he1).1, ← mu_adam (lam := lam) he]
          exact ih
        · exact le_trans (adam_adam hG hπ _ he he1).1 ih
  have hmu : ∀ n ≥ n0 + 1, mu pE lam π n ≤ J := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = n0 + 1 + k := ⟨n - (n0 + 1), by omega⟩
    exact hmuk k
  have hdir : ∀ n ≥ n0 + 1, (π n).dir.val ≤ 2 * J.val + 1 := by
    intro n hn
    by_cases he : (π n).src.2 = pE
    · obtain ⟨u, j, hu, -, -, -, hd, -⟩ := eve_step hG hπ hc n he
      have := Fin.le_iff_val_le_val.mp (hlev n (by omega) he (hmu n hn) u j hu)
      omega
    · by_cases he1 : (π (n + 1)).src.2 = pE
      · obtain ⟨-, j, hd, hnode⟩ := (adam_eve hG hπ n he1)
        have := Fin.le_iff_val_le_val.mp
          (hlev (n + 1) (by omega) he1 (hmu (n + 1) (by omega)) _ j hnode)
        rw [hd]
        simp only [reqDir]
        omega
      · obtain ⟨-, hd, -⟩ := adam_adam hG hπ n he he1
        have := Fin.le_iff_val_le_val.mp (hmu n hn)
        omega
  -- the counter `N_J` of the node
  let c : ℕ → ℕ := fun n => pubCount lam J (π n).src.1
  let Inc : ℕ → Prop := fun n => (π n).dir = reqDir J ∧ lam (π n).src.1 < J
  have hstep : ∀ n, (Inc n ∧ c (n + 1) = c n + 1) ∨ (¬ Inc n ∧ c (n + 1) = c n) := by
    intro n
    have hc' : c (n + 1) = c n + if Inc n then 1 else 0 := by
      simp only [c, Inc]
      rw [node_succ hπ, pubCount_append]
    by_cases h : Inc n
    · exact Or.inl ⟨h, by rw [hc', if_pos h]⟩
    · exact Or.inr ⟨h, by rw [hc', if_neg h, Nat.add_zero]⟩
  have hinf : ∀ K, ∃ m ≥ K, Inc m := by
    intro K
    obtain ⟨n, hn, -, u, hu, hlt⟩ := hJ (K + 1)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [node_succ hπ] at hu
    obtain ⟨h1, h2⟩ := List.append_inj' hu (by simp)
    exact ⟨m, by omega, List.singleton_inj.mp h2, h1 ▸ hlt⟩
  have hans : ∀ m, Inc m →
      (Even (c m) → (π (m + 1)).dir = ansDir J) ∧ (¬ Even (c m) → (π (m + 1)).label = 2) := by
    intro m ⟨hd, hlt⟩
    have hJpos : 0 < J.val := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hlt)
    have he : (π m).src.2 ≠ pE := by
      intro he
      obtain ⟨u, j, -, -, -, -, -, hw1, hw2⟩ := eve_step hG hπ hc m he
      by_cases hW : WantTwo lam ((pubSigma G pE lam).memory (G.arena.hist π m))
          (u ++ [reqDir j]) j
      · have := congrArg Fin.val (hd.symm.trans (hw1 hW).2)
        simp only [reqDir, ansDir] at this
        omega
      · have := congrArg Fin.val (hd.symm.trans (hw2 hW).2)
        simp only [reqDir, firstDir] at this
        omega
    have he1 : (π (m + 1)).src.2 = pE := by
      by_contra he1
      obtain ⟨-, hd', -⟩ := adam_adam hG hπ m he he1
      rw [mu_adam he, hd] at hd'
      simp only [reqDir] at hd'
      have := Fin.lt_def.mp hlt
      omega
    obtain ⟨u, j, hu, -, -, -, -, hw1, hw2⟩ := eve_step hG hπ hc (m + 1) he1
    rw [node_succ hπ, hd] at hu
    obtain ⟨rfl, rfl⟩ := append_req_inj hu.symm
    rw [wantTwo_req] at hw1 hw2
    refine ⟨fun hev => (hw1 (Or.inl ⟨hlt, hev⟩)).2, fun hev => (hw2 ?_).1⟩
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact hev h
    · exact h hlt
  have hpar := counter_parity c Inc hstep hinf
  refine wins_of_top hG J (n0 + 1) hdir (fun K => ?_) (fun K => ?_)
  · obtain ⟨m, hm, hi, hev⟩ := (hpar K).1
    exact ⟨m + 1, by omega, (hans m hi).1 hev⟩
  · obtain ⟨m, hm, hi, hev⟩ := (hpar K).2
    exact ⟨m + 1, by omega, (hans m hi).2 hev⟩

/-- The parity bit of a proposition is `0` exactly when the proposition holds. -/
theorem parity_eq_zero (p : Prop) [Decidable p] : ((if p then 0 else 1 : Fin 2) = 0) ↔ p := by
  by_cases h : p
  · simp [h]
  · simp [h]

open Classical in
/-- The number of Eve steps with a source that is not public among the first `n` steps of a
play. -/
noncomputable def toggles (pE : Q) (lam : Node (Fin (2 * s)) → Fin s) (π : ℕ → G.arena.Edge) :
    ℕ → ℕ
  | 0 => 0
  | n + 1 => toggles pE lam π n + if (π n).src.2 = pE ∧ ¬ IsPub lam (π n).src.1 then 1 else 0

/-- The memory of `pubSigma` is the parity of the number of Eve steps that are not public. -/
theorem memory_toggles (π : ℕ → G.arena.Edge) (n : ℕ) :
    (pubSigma G pE lam).memory (G.arena.hist π n) =
      if Even (toggles pE lam π n) then 0 else 1 := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [MemStrategy.memory_hist_succ G.arena, ih]
    change sigUpdate G pE lam _ (π n) = _
    by_cases h : (π n).src.2 = pE ∧ ¬ IsPub lam (π n).src.1
    · simp only [sigUpdate, toggles, if_pos h]
      by_cases he : Even (toggles pE lam π n)
      · rw [if_pos he, if_neg (by rw [Nat.even_add_one]; exact not_not.mpr he)]
        rfl
      · rw [if_neg he, if_pos (by rw [Nat.even_add_one]; exact he)]
        rfl
    · simp only [sigUpdate, toggles, if_neg h, Nat.add_zero]

/-- Case B: public Eve steps stop, while Eve moves infinitely often. -/
theorem wins_caseB (hG : IsPublicBound G pE lam) {π : ℕ → G.arena.Edge} (hπ : G.arena.IsPlay π)
    (hc : (pubSigma G pE lam).toStrategy.Consistent π) (hE : ∀ K, ∃ n ≥ K, (π n).src.2 = pE)
    (hP : ¬ ∀ K, ∃ n ≥ K, (π n).src.2 = pE ∧ IsPub lam (π n).src.1) : G.eveWins π := by
  classical
  push Not at hP
  obtain ⟨N1, hN1⟩ := hP
  have hmono : ∀ n ≥ N1, mu pE lam π (n + 1) ≤ mu pE lam π n := by
    intro n hn
    by_cases he : (π n).src.2 = pE
    · obtain ⟨u, j, hu, -, hmu, hmu1, -⟩ := eve_step hG hπ hc n he
      have hnp := hN1 n hn he
      rw [hu, isPub_req] at hnp
      rw [hmu1, hmu]
      exact not_lt.mp hnp
    · by_cases he1 : (π (n + 1)).src.2 = pE
      · rw [(adam_eve hG hπ _ he1).1, ← mu_adam (lam := lam) he]
      · exact (adam_adam hG hπ _ he he1).1
  have hmono' : ∀ a b, N1 ≤ a → a ≤ b → mu pE lam π b ≤ mu pE lam π a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact le_trans (hmono b (by omega)) ih
  have hexL : ∃ v, ∃ n ≥ N1, (mu pE lam π n).val = v := ⟨_, N1, le_rfl, rfl⟩
  obtain ⟨n2, hn2, hv2⟩ := Nat.find_spec hexL
  obtain ⟨J, hJ⟩ : ∃ J, mu pE lam π n2 = J := ⟨_, rfl⟩
  have hconst : ∀ n ≥ n2, mu pE lam π n = J := by
    intro n hn
    rw [← hJ]
    refine le_antisymm (hmono' n2 n hn2 hn) ?_
    rw [Fin.le_iff_val_le_val, hv2]
    exact Nat.find_min' hexL ⟨n, by omega, rfl⟩
  have hlevel : ∀ n ≥ n2, (π n).src.2 = pE →
      ∀ u j, (π n).src.1 = u ++ [reqDir j] → j = J := by
    intro n hn he u j hu
    obtain ⟨u', j', hu', -, -, hmu1, -⟩ := eve_step hG hπ hc n he
    obtain ⟨-, hjj⟩ := append_req_inj (hu.symm.trans hu')
    rw [hjj, ← hmu1]
    exact hconst (n + 1) (by omega)
  have hdir : ∀ n ≥ n2, (π n).dir.val ≤ 2 * J.val + 1 := by
    intro n hn
    by_cases he : (π n).src.2 = pE
    · obtain ⟨u, j, hu, -, -, -, hd, -⟩ := eve_step hG hπ hc n he
      rw [hlevel n hn he u j hu] at hd
      exact hd
    · by_cases he1 : (π (n + 1)).src.2 = pE
      · obtain ⟨-, j, hd, hnode⟩ := adam_eve hG hπ n he1
        rw [hd, hlevel (n + 1) (by omega) he1 _ j hnode]
        simp only [reqDir]
        omega
      · obtain ⟨-, hd, -⟩ := adam_adam hG hπ n he he1
        rw [hconst n hn] at hd
        omega
  let c : ℕ → ℕ := toggles pE lam π
  let Inc : ℕ → Prop := fun n => (π n).src.2 = pE ∧ ¬ IsPub lam (π n).src.1
  have hstep : ∀ n, (Inc n ∧ c (n + 1) = c n + 1) ∨ (¬ Inc n ∧ c (n + 1) = c n) := by
    intro n
    by_cases h : Inc n
    · exact Or.inl ⟨h, by simp only [c, toggles]; rw [if_pos h]⟩
    · exact Or.inr ⟨h, by simp only [c, toggles]; rw [if_neg h, Nat.add_zero]⟩
  have hinf : ∀ K, ∃ m ≥ K, Inc m := by
    intro K
    obtain ⟨n, hn, he⟩ := hE (max K N1)
    exact ⟨n, by omega, he, hN1 n (by omega) he⟩
  have hans : ∀ m ≥ n2, Inc m →
      (Even (c m) → (π m).dir = ansDir J) ∧ (¬ Even (c m) → (π m).label = 2) := by
    intro m hm ⟨he, hnp⟩
    obtain ⟨u, j, hu, -, -, -, -, hw1, hw2⟩ := eve_step hG hπ hc m he
    have hj := hlevel m hm he u j hu
    subst hj
    rw [hu, isPub_req] at hnp
    rw [wantTwo_req, memory_toggles] at hw1 hw2
    refine ⟨fun hev => (hw1 (Or.inr ⟨hnp, (parity_eq_zero _).mpr hev⟩)).2,
      fun hev => (hw2 ?_).1⟩
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hnp h
    · exact hev ((parity_eq_zero _).mp h)
  have hpar := counter_parity c Inc hstep hinf
  refine wins_of_top hG J n2 hdir (fun K => ?_) (fun K => ?_)
  · obtain ⟨m, hm, hi, hev⟩ := (hpar (max K n2)).1
    exact ⟨m, by omega, (hans m (by omega) hi).1 hev⟩
  · obtain ⟨m, hm, hi, hev⟩ := (hpar (max K n2)).2
    exact ⟨m, by omega, (hans m (by omega) hi).2 hev⟩

/-- `pubSigma` wins every game of the class. -/
theorem pubSigma_wins (hG : IsPublicBound G pE lam) :
    G.toGame.IsWinning (pubSigma G pE lam).toStrategy := by
  intro π hπ hc
  change G.eveWins π
  by_cases hE : ∀ K, ∃ n ≥ K, (π n).src.2 = pE
  · by_cases hP : ∀ K, ∃ n ≥ K, (π n).src.2 = pE ∧ IsPub lam (π n).src.1
    · exact wins_caseA hG hπ hc hP
    · exact wins_caseB hG hπ hc hE hP
  · exact wins_finite_eve hG hπ hE

end Win

/-- **Theorem** (ours, `PublicBoundTwo`): Eve wins every game of the class with two memory
states. -/
theorem upper : PublicBoundTwo := fun _ _ G pE lam hG => ⟨pubSigma G pE lam, pubSigma_wins hG⟩


end BCMPK14
