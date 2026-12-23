import ConwayThrackle.DrawEndOrder
import ConwayThrackle.DrawNoTriple

/-!
# Corner legs of a thrackled cycle as curves of the winding-index library

After cutting along the edge `r = a_r` of `Cₙ`, an edge adjacent to `r` has one leg (Filković,
arXiv:2612.01414v1, Definition 2.4): the whole edge, ending at the corner `y` (the head of `r`) for
`k = a_{r+1}`, and at the corner `x` (the tail of `r`) for `k` with `a_{k+1} = r`. As a curve this
leg is the walk of `k`, read from the corner (`subarc (cwalk k) c (1 - c)`, leaving the arc of `r`)
or towards it (`subarc (cwalk k) (1 - c) c`, arriving), `c = 0` at `y` and `c = 1` at `x`. It meets
the arc of `r` only at the corner, because two adjacent edges of a thrackle meet only at their
common end.

Main results:
* `walk_injOn`, `cedge_injective`, `walk_meet_adj` (adjacent walks meet only at the common vertex);
* corner `y`: `cornerY_start`, `cornerY_meet` (leaving), `cornerY_end`, `cornerY_meet'` (arriving),
  `cornerY_endPos`, `cornerY_endPos'` (`EndPos` with `s = 1`), `legEnd_cornerY`;
* corner `x`: the same with `s = 0`, `legEnd_cornerX`.
-/

namespace ConwayThrackle.Draw

open Set CurveIndex

variable {n : ℕ} (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n)

theorem cedge_injective {k l : Fin n} (h : cedge hn k = cedge hn l) : k = l := by
  have hk : k ∈ (cedge hn l : Sym2 (Fin n)) := by
    rw [← congrArg Subtype.val h]
    exact (mem_cedge hn).2 (Or.inl rfl)
  have hk' : RankParity.nxt k ∈ (cedge hn l : Sym2 (Fin n)) := by
    rw [← congrArg Subtype.val h]
    exact (mem_cedge hn).2 (Or.inr rfl)
  rcases (mem_cedge hn).1 hk with e | e
  · exact e
  · rcases (mem_cedge hn).1 hk' with e' | e'
    · rw [e] at e'
      exact absurd e' (nxt_nxt_ne hn l)
    · rw [e] at e'
      exact absurd e' (nxt_ne hn _)

/-- The walk of an edge is injective on `[0, 1]`. -/
theorem walk_injOn (k : Fin n) : InjOn (walk T hn k) (Icc 0 1) := by
  intro s hs t ht h
  unfold walk at h
  split_ifs at h
  · exact T.arc_injOn _ hs ht h
  · have := T.arc_injOn _ (⟨by linarith [hs.2], by linarith [hs.1]⟩ : 1 - s ∈ Icc (0 : ℝ) 1)
      (⟨by linarith [ht.2], by linarith [ht.1]⟩ : 1 - t ∈ Icc (0 : ℝ) 1) h
    linarith

/-- **Adjacent walks meet only at the common vertex.** -/
theorem walk_meet_adj {k r : Fin n} (hkr : k ≠ r) {v : Fin n}
    (hvk : v ∈ (cedge hn k : Sym2 (Fin n))) (hvr : v ∈ (cedge hn r : Sym2 (Fin n))) {t s : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (h : walk T hn k t = walk T hn r s) :
    walk T hn k t = T.pos v := by
  have hne : cedge hn k ≠ cedge hn r := fun e => hkr (cedge_injective hn e)
  have hm : walk T hn k t ∈ T.arc (cedge hn k) '' Icc 0 1 ∩ T.arc (cedge hn r) '' Icc 0 1 := by
    refine ⟨walk_mem T hn k ht, ?_⟩
    rw [h]
    exact walk_mem T hn r hs
  rw [adj_meet T hne hvk hvr] at hm
  exact hm

theorem cwalk_meet {k r : Fin n} {t s : ℝ} (h : cwalk T hn k t = cwalk T hn r s) :
    walk T hn k t = walk T hn r s :=
  toC.injective h

theorem subarc_fwd (α : ℝ → ℂ) (t : ℝ) : subarc α 0 1 t = α t := by
  unfold subarc
  congr 1
  ring

theorem subarc_bwd (α : ℝ → ℂ) (t : ℝ) : subarc α 1 0 t = α (1 - t) := by
  unfold subarc
  congr 1
  ring

theorem one_sub_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-! ### The corner `y`: `k = a_{r+1}` -/

theorem cornerY_start (r : Fin n) :
    subarc (cwalk T hn (RankParity.nxt r)) 0 1 0 = cwalk T hn r 1 := by
  rw [subarc_fwd]
  unfold cwalk
  rw [walk_zero, walk_one]

theorem cornerY_end (r : Fin n) :
    subarc (cwalk T hn (RankParity.nxt r)) 1 0 1 = cwalk T hn r 1 := by
  rw [subarc_bwd, sub_self]
  unfold cwalk
  rw [walk_zero, walk_one]

/-- **The corner leg at `y` meets the arc of `r` only at its start** (leaving form). -/
theorem cornerY_meet (r : Fin n) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      subarc (cwalk T hn (RankParity.nxt r)) 0 1 t = cwalk T hn r s → t = 0 := by
  intro t ht s hs h
  rw [subarc_fwd] at h
  have hv := walk_meet_adj T hn (nxt_ne hn r) ((mem_cedge hn).2 (Or.inl rfl))
    ((mem_cedge hn).2 (Or.inr rfl)) ht hs (cwalk_meet T hn h)
  rw [← walk_zero T hn (RankParity.nxt r)] at hv
  exact walk_injOn T hn _ ht (left_mem_Icc.2 zero_le_one) hv

/-- **The corner leg at `y` meets the arc of `r` only at its end** (arriving form). -/
theorem cornerY_meet' (r : Fin n) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      subarc (cwalk T hn (RankParity.nxt r)) 1 0 t = cwalk T hn r s → t = 1 := by
  intro t ht s hs h
  rw [subarc_bwd] at h
  have hv := walk_meet_adj T hn (nxt_ne hn r) ((mem_cedge hn).2 (Or.inl rfl))
    ((mem_cedge hn).2 (Or.inr rfl)) (one_sub_mem ht) hs (cwalk_meet T hn h)
  rw [← walk_zero T hn (RankParity.nxt r)] at hv
  have := walk_injOn T hn _ (one_sub_mem ht) (left_mem_Icc.2 zero_le_one) hv
  linarith

theorem cornerY_endPos (r : Fin n) {py : ℝ} (hpy : py ∈ Ioo (1 : ℝ) 2) :
    EndPos (cwalk T hn r) (subarc (cwalk T hn (RankParity.nxt r)) 0 1) 0 1 1 py :=
  Or.inr (Or.inl ⟨rfl, hpy⟩)

theorem cornerY_endPos' (r : Fin n) {py : ℝ} (hpy : py ∈ Ioo (1 : ℝ) 2) :
    EndPos (cwalk T hn r) (subarc (cwalk T hn (RankParity.nxt r)) 1 0) 1 (-1) 1 py :=
  Or.inr (Or.inl ⟨rfl, hpy⟩)

/-- In every pattern, the leg end of `a_{r+1}` is the corner `y`. -/
theorem legEnd_cornerY (P : RankParity.Pattern n) (r z : Fin n) :
    RankParity.legEnd P r (RankParity.nxt r) z = .cornerY (RankParity.nxt r) := by
  have hni : ¬ RankParity.Indep (RankParity.nxt r) r := fun h => h.2.2.1 rfl
  have hinc : RankParity.Incident (RankParity.nxt r) (RankParity.hd r) := Or.inl rfl
  simp [RankParity.legEnd, hni, hinc]

/-! ### The corner `x`: `a_{k+1} = r` -/

theorem cornerX_start {k r : Fin n} (hk : RankParity.nxt k = r) :
    subarc (cwalk T hn k) 1 0 0 = cwalk T hn r 0 := by
  rw [subarc_bwd, sub_zero]
  unfold cwalk
  rw [walk_one, walk_zero, hk]

theorem cornerX_end {k r : Fin n} (hk : RankParity.nxt k = r) :
    subarc (cwalk T hn k) 0 1 1 = cwalk T hn r 0 := by
  rw [subarc_fwd]
  unfold cwalk
  rw [walk_one, walk_zero, hk]

include hn in
theorem ne_of_nxt_eq {k r : Fin n} (hk : RankParity.nxt k = r) : k ≠ r := by
  rintro rfl
  exact nxt_ne hn k hk

/-- **The corner leg at `x` meets the arc of `r` only at its start** (leaving form). -/
theorem cornerX_meet {k r : Fin n} (hk : RankParity.nxt k = r) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      subarc (cwalk T hn k) 1 0 t = cwalk T hn r s → t = 0 := by
  intro t ht s hs h
  rw [subarc_bwd] at h
  have hv := walk_meet_adj T hn (ne_of_nxt_eq hn hk) ((mem_cedge hn).2 (Or.inr hk.symm))
    ((mem_cedge hn).2 (Or.inl rfl)) (one_sub_mem ht) hs (cwalk_meet T hn h)
  rw [← hk, ← walk_one T hn k] at hv
  have := walk_injOn T hn _ (one_sub_mem ht) (right_mem_Icc.2 zero_le_one) hv
  linarith

/-- **The corner leg at `x` meets the arc of `r` only at its end** (arriving form). -/
theorem cornerX_meet' {k r : Fin n} (hk : RankParity.nxt k = r) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      subarc (cwalk T hn k) 0 1 t = cwalk T hn r s → t = 1 := by
  intro t ht s hs h
  rw [subarc_fwd] at h
  have hv := walk_meet_adj T hn (ne_of_nxt_eq hn hk) ((mem_cedge hn).2 (Or.inr hk.symm))
    ((mem_cedge hn).2 (Or.inl rfl)) ht hs (cwalk_meet T hn h)
  rw [← hk, ← walk_one T hn k] at hv
  exact walk_injOn T hn _ ht (right_mem_Icc.2 zero_le_one) hv

theorem cornerX_endPos {k r : Fin n} {px : ℝ} (hpx : px ∈ Ioo (3 : ℝ) 4) :
    EndPos (cwalk T hn r) (subarc (cwalk T hn k) 1 0) 0 1 0 px :=
  Or.inr (Or.inr ⟨rfl, hpx⟩)

theorem cornerX_endPos' {k r : Fin n} {px : ℝ} (hpx : px ∈ Ioo (3 : ℝ) 4) :
    EndPos (cwalk T hn r) (subarc (cwalk T hn k) 0 1) 1 (-1) 0 px :=
  Or.inr (Or.inr ⟨rfl, hpx⟩)

include hn in
/-- In every pattern on `Cₙ`, `n ≥ 3`, the leg end of `k` with `a_{k+1} = r` is the corner `x`. -/
theorem legEnd_cornerX (P : RankParity.Pattern n) {k r : Fin n} (hk : RankParity.nxt k = r)
    (z : Fin n) : RankParity.legEnd P r k z = .cornerX k := by
  have hni : ¬ RankParity.Indep k r := fun h => h.2.2.2.1 hk
  have hinc : ¬ RankParity.Incident k (RankParity.hd r) := by
    rintro (h | h)
    · -- `a_{r+1} = k` and `a_{k+1} = r`
      have : RankParity.nxt (RankParity.nxt k) = k := by
        rw [hk]
        exact h
      exact nxt_nxt_ne hn k this
    · -- `a_{r+1} = a_{k+1} = r`
      have : RankParity.nxt r = r := by
        change RankParity.nxt r = RankParity.nxt k at h
        rw [h, hk]
      exact nxt_ne hn r this
  simp [RankParity.legEnd, hni, hinc]

end ConwayThrackle.Draw
