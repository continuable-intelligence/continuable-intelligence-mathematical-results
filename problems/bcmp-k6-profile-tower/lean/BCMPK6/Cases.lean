import BCMPK6.Nodes

/-!
# The two cases of the tower lie in `W3` (Lemmas 15 and 16 of the note)

* `mem_W2_of_play`: a play consistent with a winning σ that has label `2` infinitely often has its
  branch in `W3` (label `2` is the largest label, so it is the maximal label seen infinitely
  often).
* Lemma 16 (`tower_mem_W2`): a branch of `Wσ` with, for some state `q`, finitely many decreases and
  infinitely many increases of the maximal profile `λ q`. Along the `q`-reachable prefixes (listed
  in increasing depth by `Nat.nth`) the maximal profiles are eventually lexicographically
  nondecreasing and increase strictly infinitely often, so they converge to a limit `α` with
  infinitely many `true`. A maximal profile that agrees with `α` below `L` is the profile of a
  σ-history ending at a prefix of the branch; its first `L` edges follow the branch and carry label
  `2` exactly where `α` is `true`. Kőnig's lemma gives a σ-play along the branch with label `2`
  exactly where `α` is `true`.
* Lemma 15 (`witness_mem_W2`): a branch of `Wσ` with infinitely many witness prefixes. Every later
  witness forces label `2` on the σ-play along the branch after the previous witness.
-/

set_option autoImplicit false

namespace BCMPK6

open BCMP

variable {D Q : Type}

/-- A play consistent with a winning σ with label `2` infinitely often has its branch in `W3`. -/
theorem mem_W2_of_play (G : PrioritizedGame D Q 3) (σ : Strategy G.toGame.arena .eve)
    (hσ : G.toGame.IsWinning σ) (ρ : ℕ → G.toGame.arena.Edge) (hρ : G.toGame.arena.IsPlay ρ)
    (hc : σ.Consistent ρ) (h2 : InfOften (fun n => (ρ n).label) 2) :
    G.toGame.arena.branch ρ ∈ G.W 2 := by
  have hw : G.eveWins ρ := hσ ρ hρ hc
  obtain ⟨i, hi, hb⟩ := hw
  rwa [IsMaxInfOften.unique' hi (isMaxInfOften_two h2)] at hb

/-- The branch of a play following the directions of a branch `x` of `Wσ` is `x`. -/
theorem branch_eq_of_dir {A : Arena D Q (Fin 3)} (σ : Strategy A .eve) {x : Branch D}
    (hx : x ∈ Wsigma σ) (ρ : ℕ → A.Edge) (hd : ∀ n, (ρ n).dir = x (A.init.1.length + n)) :
    A.branch ρ = x := by
  obtain ⟨π, -, -, hπx⟩ := hx
  funext n
  by_cases hn : n < A.init.1.length
  · rw [← hπx]
    simp only [Arena.branch, dif_pos hn]
  · simp only [Arena.branch, dif_neg hn]
    rw [hd]
    congr 1
    omega

/-- **Lemma 16, the tower case.** -/
theorem tower_mem_W2 [Finite D] [Finite Q] (G : PrioritizedGame D Q 3)
    (σ : Strategy G.toGame.arena .eve) (hσ : G.toGame.IsWinning σ) (x : Branch D)
    (hx : x ∈ Wsigma σ) (q : Q) (hdec : x ∈ FinNodes (decrSet σ q))
    (hinc : x ∈ InfNodes (incrSet σ q)) : x ∈ G.W 2 := by
  classical
  let A := G.toGame.arena
  let p : ℕ → Prop := fun n => Reach σ q (prefixNode x n)
  have hR : (Set.ofPred p).Infinite := Set.Infinite.mono (fun n hn => hn.1) hinc
  have hmono := Nat.nth_strictMono hR
  have hprev : ∀ i, IsPrevReach σ q (prefixNode x (Nat.nth p (i + 1))) (Nat.nth p i) := by
    intro i
    have hlt : Nat.nth p i < Nat.nth p (i + 1) := hmono (Nat.lt_succ_self i)
    refine ⟨?_, ?_, ?_⟩
    · rw [prefixNode_length]
      exact hlt
    · rw [prefixNode_take x hlt.le]
      exact Nat.nth_mem_of_infinite hR i
    · intro j hij hj hreach
      rw [prefixNode_length] at hj
      rw [prefixNode_take x hj.le] at hreach
      exact absurd (Nat.le_nth_of_lt_nth_succ hj hreach) (not_le.2 hij)
  let f : ℕ → ℕ → Bool := fun i => lam σ q (prefixNode x (Nat.nth p i))
  -- every increase is a step `nth p i → nth p (i + 1)` with a strict lexicographic increase
  have hincr : ∀ n, prefixNode x n ∈ incrSet σ q →
      ∃ i, Nat.nth p (i + 1) = n ∧ LexLt (f i) (f (i + 1)) := by
    rintro n ⟨hr, k, hk, hlt⟩
    have hkn : k < n := by simpa [prefixNode_length] using hk.1
    have hpk : p k := by
      have := hk.2.1
      rwa [prefixNode_take x hkn.le] at this
    have hc : Nat.count p k < Nat.count p n := Nat.count_strict_mono hpk hkn
    obtain ⟨i, hi⟩ : ∃ i, Nat.count p n = i + 1 := ⟨Nat.count p n - 1, by omega⟩
    have hn : Nat.nth p (i + 1) = n := by
      rw [← hi]
      exact Nat.nth_count hr
    refine ⟨i, hn, ?_⟩
    have hk' : k = Nat.nth p i := isPrevReach_unique hk (by rw [← hn]; exact hprev i)
    change LexLt (lam σ q (prefixNode x (Nat.nth p i))) (lam σ q (prefixNode x (Nat.nth p (i + 1))))
    rw [hn, ← hk', ← prefixNode_take x hkn.le]
    exact hlt
  -- from `B` on there is no decrease
  obtain ⟨B, hB⟩ := hdec.bddAbove
  have hle : ∀ i, B ≤ i → toLex (f i) ≤ toLex (f (i + 1)) := by
    intro i hi
    refine not_lt.1 fun hlt => ?_
    have hmem : prefixNode x (Nat.nth p (i + 1)) ∈ decrSet σ q := by
      refine ⟨Nat.nth_mem_of_infinite hR (i + 1), Nat.nth p i, hprev i, ?_⟩
      rw [prefixNode_take x (hmono (Nat.lt_succ_self i)).le]
      exact hlt
    have h1 := hB hmem
    have h2 : i + 1 ≤ Nat.nth p (i + 1) := hmono.id_le (i + 1)
    omega
  let g : ℕ → ℕ → Bool := fun j => f (B + j)
  have hgmono : Monotone fun j => toLex (g j) :=
    monotone_nat_of_le_succ fun j => hle (B + j) (Nat.le_add_right B j)
  have hgfreq : ∀ N, ∃ j ≥ N, toLex (g j) < toLex (g (j + 1)) := by
    intro N
    obtain ⟨n, hn, hgt⟩ := Set.Infinite.exists_gt hinc (Nat.nth p (B + N))
    obtain ⟨i, hi, hlt⟩ := hincr n hn
    rw [← hi] at hgt
    have hBi : B + N < i + 1 := (Nat.nth_lt_nth hR).1 hgt
    refine ⟨i - B, by omega, ?_⟩
    have e : B + (i - B) = i := by omega
    change toLex (f (B + (i - B))) < toLex (f (B + (i - B) + 1))
    rw [e]
    exact hlt
  obtain ⟨α, hconv, hdom⟩ := lex_limit g hgmono
  have hαinf := infinite_true_of_frequently_lt g α hconv hdom hgfreq
  -- σ-histories along `x` with label `2` exactly where `α` is `true`, of every length
  have hgood : ∀ L, ∃ h, KGood σ (fun i => x (A.init.1.length + i))
      (fun i l => (l = 2 ↔ α i = true)) L h := by
    intro L
    obtain ⟨N, hN⟩ := hconv L
    let j := max N (A.init.1.length + L)
    have hr : p (Nat.nth p (B + j)) := Nat.nth_mem_of_infinite hR _
    obtain ⟨h, ⟨hs, hv⟩, hlam⟩ := lam_attained σ q _ hr
    have hv1 : (A.endPos h).1 = prefixNode x (Nat.nth p (B + j)) := by rw [hv]
    have hlen : A.init.1.length + h.length = Nat.nth p (B + j) := by
      have := endPos_length A h.length h hs.1 rfl
      rw [hv1, prefixNode_length] at this
      exact this.symm
    have hge : B + j ≤ Nat.nth p (B + j) := hmono.id_le (B + j)
    have hj : A.init.1.length + L ≤ j := le_max_right _ _
    have hL : L ≤ h.length := by omega
    refine ⟨h.take L, isSigmaHistory_take σ hs L, by simp; omega, fun i hi => ?_⟩
    have hiL : i < L := by simp at hi; omega
    have hi' : i < h.length := by omega
    rw [List.getElem_take]
    refine ⟨dir_of_endPos x _ h hs.1 hv1 i hi', ?_⟩
    have hgj : g j i = α i := hN j (le_max_left _ _) i hiL
    have hp : prof 2 h i = α i := by
      rw [← hgj]
      change prof 2 h i = lam σ q (prefixNode x (Nat.nth p (B + j))) i
      rw [hlam]
    simp only [prof, dif_pos hi'] at hp
    change (h[i]'hi').label = 2 ↔ α i = true
    rw [← hp]
    simp
  obtain ⟨ρ, hρ, hc, hd⟩ := konig_play σ _ _ hgood
  have hbr : A.branch ρ = x := branch_eq_of_dir σ hx ρ fun n => (hd n).1
  have h2 : InfOften (fun n => (ρ n).label) 2 :=
    Set.Infinite.mono (fun n hn => ((hd n).2).2 hn) hαinf
  rw [← hbr]
  exact mem_W2_of_play G σ hσ ρ hρ hc h2

/-! ## Lemma 15: the witness case -/

section Wit

variable {A : Arena D Q (Fin 3)} (σ : Strategy A .eve)

open Classical in
theorem lastWit_succ (v : Node D) (k : ℕ) :
    lastWit σ v (k + 1) =
      if SeesTopFrom σ (v.take (A.init.1.length + (k + 1))) (lastWit σ v k)
      then A.init.1.length + (k + 1) else lastWit σ v k := rfl

theorem lastWit_le (v : Node D) : ∀ k, lastWit σ v k ≤ A.init.1.length + k
  | 0 => le_rfl
  | k + 1 => by
    rw [lastWit_succ]
    split_ifs
    · exact le_rfl
    · have := lastWit_le v k
      omega

theorem lastWit_monotone (v : Node D) : Monotone (lastWit σ v) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [lastWit_succ]
  split_ifs
  · have := lastWit_le σ v k
    omega
  · exact le_rfl

/-- `lastWit σ v k` reads only the prefix of `v` of depth `|w0| + k`. -/
theorem lastWit_congr : ∀ (k : ℕ) (v v' : Node D),
    v.take (A.init.1.length + k) = v'.take (A.init.1.length + k) →
    lastWit σ v k = lastWit σ v' k
  | 0, _, _, _ => rfl
  | k + 1, v, v', h => by
    have h' : v.take (A.init.1.length + k) = v'.take (A.init.1.length + k) := by
      have := congrArg (List.take (A.init.1.length + k)) h
      rwa [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at this
    rw [lastWit_succ, lastWit_succ, h, lastWit_congr k v v' h']

/-- Along a branch, `lastWit` at step `k` does not depend on the depth `n ≥ |w0| + k` of the
prefix it is read on. -/
theorem lastWit_prefix (x : Branch D) {k n : ℕ} (hn : A.init.1.length + k ≤ n) :
    lastWit σ (prefixNode x n) k = lastWit σ (prefixNode x (A.init.1.length + k)) k :=
  lastWit_congr σ k _ _ (by rw [prefixNode_take x hn, prefixNode_take x le_rfl])

/-- At a witness prefix of depth `|w0| + k + 1`, every σ-history reaching it has label `2` on an
edge leaving a node of depth at least `lastWit` at step `k`. -/
theorem seesTop_of_witness (x : Branch D) (k : ℕ)
    (hw : prefixNode x (A.init.1.length + (k + 1)) ∈ witSet σ) :
    SeesTopFrom σ (prefixNode x (A.init.1.length + (k + 1)))
      (lastWit σ (prefixNode x (A.init.1.length + (k + 1))) k) := by
  have h2 := hw.2
  rw [prefixNode_length, Nat.add_sub_cancel_left, lastWit_succ,
    prefixNode_take x le_rfl] at h2
  split_ifs at h2 with hS
  · exact hS
  · have := lastWit_le σ (prefixNode x (A.init.1.length + (k + 1))) k
    omega

/-- At a witness prefix of depth `|w0| + m`, `lastWit` at step `m` is `|w0| + m`. -/
theorem lastWit_of_witness (x : Branch D) (m : ℕ)
    (hw : prefixNode x (A.init.1.length + m) ∈ witSet σ) :
    lastWit σ (prefixNode x (A.init.1.length + m)) m = A.init.1.length + m := by
  have h2 := hw.2
  rwa [prefixNode_length, Nat.add_sub_cancel_left] at h2

/-- Along a play, the source of edge `i` has depth `|w0| + i`. -/
theorem src_depth {π : ℕ → A.Edge} (hπ : A.IsPlay π) (i : ℕ) :
    (π i).src.1.length = A.init.1.length + i := by
  rw [src_eq_endPos A hπ i, endPos_hist_node hπ i, prefixNode_length]

/-- **Lemma 15, the witness case.** Along a play consistent with σ whose branch has infinitely many
witness prefixes, label `2` occurs infinitely often. -/
theorem infOften_two_of_witness {π : ℕ → A.Edge} (hπ : A.IsPlay π) (hc : σ.Consistent π)
    (hw : A.branch π ∈ InfNodes (witSet σ)) : InfOften (fun n => (π n).label) 2 := by
  set x := A.branch π with hxdef
  have hdepth : ∀ n, prefixNode x n ∈ witSet σ → A.init.1.length ≤ n := fun n hn => by
    have := hn.1.length_le
    rwa [prefixNode_length] at this
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n1, hn1, hgt1⟩ := Set.Infinite.exists_gt hw (A.init.1.length + N)
  obtain ⟨n2, hn2, hgt2⟩ := Set.Infinite.exists_gt hw n1
  have hd1 := hdepth n1 hn1
  obtain ⟨m1, rfl⟩ : ∃ m1, n1 = A.init.1.length + m1 := ⟨n1 - A.init.1.length, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, n2 = A.init.1.length + (k + 1) :=
    ⟨n2 - A.init.1.length - 1, by omega⟩
  have hS := seesTop_of_witness σ x k hn2
  have hlw : A.init.1.length + m1 ≤ lastWit σ (prefixNode x (A.init.1.length + (k + 1))) k := by
    have hmk : m1 ≤ k := by omega
    calc A.init.1.length + m1
        = lastWit σ (prefixNode x (A.init.1.length + m1)) m1 :=
          (lastWit_of_witness σ x m1 hn1).symm
      _ = lastWit σ (prefixNode x (A.init.1.length + (k + 1))) m1 :=
          (lastWit_prefix σ x (by omega)).symm
      _ ≤ lastWit σ (prefixNode x (A.init.1.length + (k + 1))) k := lastWit_monotone σ _ hmk
  obtain ⟨i, hi, hdi, hli⟩ := hS (A.hist π (k + 1)) (isSigmaHistory_hist σ hπ hc (k + 1))
    (by rw [endPos_hist_node hπ, Nat.add_succ])
  rw [hist_getElem] at hdi hli
  rw [src_depth hπ] at hdi
  refine ⟨i, hli, by omega⟩

end Wit

/-- **Lemma 15** for the statement: a branch of `Wσ` with infinitely many witness prefixes lies in
`W3`. -/
theorem witness_mem_W2 (G : PrioritizedGame D Q 3) (σ : Strategy G.toGame.arena .eve)
    (hσ : G.toGame.IsWinning σ) (x : Branch D) (hx : x ∈ Wsigma σ)
    (hw : x ∈ InfNodes (witSet σ)) : x ∈ G.W 2 := by
  obtain ⟨π, hπ, hc, rfl⟩ := hx
  exact mem_W2_of_play G σ hσ π hπ hc (infOften_two_of_witness σ hπ hc hw)

end BCMPK6
