import BCMPK1.Basic

/-!
# Upper bound: Eve wins `H_1` with two memory states

Memory `ℓ ∈ Fin 2`, `ℓ0 = 0`. Each of Eve's edges toggles `ℓ`, Adam's edges leave it unchanged.
At `p` Eve answers priority 3 (direction `c1`) when `ℓ = 1` and priority 2 (direction `c2`)
when `ℓ = 0`. A play with finitely many Eve moves has eventually only priority 1 and lies in
`W1 = 2^ω`. A play with infinitely many Eve moves sees the answers alternate, so priority 3 and
the direction `c2` both occur infinitely often, and the branch lies in `W3`.
-/

set_option autoImplicit false

namespace BCMPK1

open BCMP

/-- Eve's strategy with two memory states. -/
def eveTwo : MemStrategy H1.arena .eve (Fin 2) where
  init := 0
  update m e := if e.src.2 = .p then 1 - m else m
  choose m v hv :=
    if m = 1 then ⟨v, 2, false, .q, h1_edge_three v ((h1_owner_eve_iff v).mp hv)⟩
    else ⟨v, 1, true, .q, h1_edge_two v ((h1_owner_eve_iff v).mp hv)⟩
  choose_src m v hv := by
    split <;> rfl

theorem eveTwo_update_p (m : Fin 2) (e : H1.arena.Edge) (hp : e.src.2 = .p) :
    eveTwo.update m e = 1 - m := by
  simp [eveTwo, hp]

theorem eveTwo_update_ne (m : Fin 2) (e : H1.arena.Edge) (hp : e.src.2 ≠ .p) :
    eveTwo.update m e = m := by
  simp [eveTwo, hp]

theorem eveTwo_choose_one (v : Pos Bool H1State) (hv : H1.arena.owner v = .eve) :
    (eveTwo.choose 1 v hv).label = 2 ∧ (eveTwo.choose 1 v hv).dir = false := by
  simp [eveTwo]

theorem eveTwo_choose_zero (v : Pos Bool H1State) (hv : H1.arena.owner v = .eve) :
    (eveTwo.choose 0 v hv).label = 1 ∧ (eveTwo.choose 0 v hv).dir = true := by
  simp [eveTwo]

theorem fin_two_cases (m : Fin 2) : m = 0 ∨ m = 1 := by
  fin_cases m <;> simp

/-- Every play consistent with `eveTwo` is won by Eve. -/
theorem eveTwo_wins_play (π : ℕ → H1.arena.Edge) (hπ : H1.arena.IsPlay π)
    (hc : eveTwo.toStrategy.Consistent π) : H1.eveWins π := by
  let mem : ℕ → Fin 2 := fun n => eveTwo.memory (H1.arena.hist π n)
  -- Eve's moves follow the memory.
  have heve : ∀ n, (π n).src.2 = .p →
      (mem n = 1 → (π n).label = 2 ∧ (π n).dir = false) ∧
      (mem n = 0 → (π n).label = 1 ∧ (π n).dir = true) := by
    intro n hp
    have ho : H1.arena.owner (π n).src = .eve := (h1_owner_eve_iff _).mpr hp
    have e := MemStrategy.eq_choose_of_consistent H1.arena hπ hc n ho
    refine ⟨fun h1 => ?_, fun h0 => ?_⟩
    · have := eveTwo_choose_one (π n).src ho
      rw [← h1] at this
      rwa [← e] at this
    · have := eveTwo_choose_zero (π n).src ho
      rw [← h0] at this
      rwa [← e] at this
  have hupd_p : ∀ n, (π n).src.2 = .p → mem (n + 1) = 1 - mem n := by
    intro n hp
    change eveTwo.memory (H1.arena.hist π (n + 1)) = 1 - eveTwo.memory (H1.arena.hist π n)
    rw [MemStrategy.memory_hist_succ, eveTwo_update_p _ _ hp]
  have hlabel_q : ∀ n, (π n).src.2 ≠ .p → (π n).label = 0 := by
    intro n hq
    have hq' : (π n).src.2 = .q := by
      rcases h1_state_cases (π n).src.2 with h | h
      · exact absurd h hq
      · exact h
    exact h1_label_of_q hq' (π n).legal
  by_cases hinf : ∀ N, ∃ n ≥ N, (π n).src.2 = .p
  · -- infinitely many Eve moves: both answers occur after every step
    have hboth : ∀ N, (∃ n ≥ N, (π n).label = 2) ∧ (∃ n ≥ N, (π n).dir = true) := by
      intro N
      obtain ⟨n, hn, hp⟩ := hinf N
      obtain ⟨k, hnk, hpk, hgap⟩ := exists_next hinf n
      have hmk : mem k = mem (n + 1) := by
        exact eveTwo.memory_hist_eq_of_fix H1.arena π (n + 1) k hnk fun j h1 h2 m =>
          eveTwo_update_ne m (π j) (hgap j h1 h2)
      rw [hupd_p n hp] at hmk
      rcases fin_two_cases (mem n) with h0 | h1
      · have hk1 : mem k = 1 := by rw [hmk, h0]; rfl
        exact ⟨⟨k, by omega, ((heve k hpk).1 hk1).1⟩, ⟨n, hn, ((heve n hp).2 h0).2⟩⟩
      · have hk0 : mem k = 0 := by rw [hmk, h1]; rfl
        exact ⟨⟨n, hn, ((heve n hp).1 h1).1⟩, ⟨k, by omega, ((heve k hpk).2 hk0).2⟩⟩
    refine ⟨2, isMaxInfOften_top ?_, ?_⟩
    · exact (infOften_iff_forall_exists _ _).mpr fun N => (hboth N).1
    · rw [h1_W2]
      change InfOften (H1.arena.branch π) true
      refine (infOften_iff_forall_exists _ _).mpr fun N => ?_
      obtain ⟨n, hn, hd⟩ := (hboth N).2
      exact ⟨n, hn, by rw [h1_branch]; exact hd⟩
  · -- finitely many Eve moves: eventually only priority 1
    push Not at hinf
    obtain ⟨N, hN⟩ := hinf
    have h0 : ∀ n ≥ N, (π n).label = 0 := fun n hn => hlabel_q n (hN n hn)
    refine ⟨0, isMaxInfOften_of_eventually_le N (fun n hn => (h0 n hn).le) ?_, ?_⟩
    · refine (infOften_iff_forall_exists _ _).mpr fun K => ⟨max K N, le_max_left _ _, ?_⟩
      exact h0 _ (le_max_right _ _)
    · rw [h1_W0]
      trivial

theorem eveTwo_isWinning : H1.toGame.IsWinning eveTwo.toStrategy :=
  fun π hπ hc => eveTwo_wins_play π hπ hc

/-- Eve wins `H_1` with memory `Fin 2`. -/
theorem h1_upper : WinsWithMemory H1.toGame .eve (Fin 2) :=
  ⟨eveTwo, eveTwo_isWinning⟩

end BCMPK1
