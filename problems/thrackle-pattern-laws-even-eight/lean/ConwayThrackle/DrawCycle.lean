import ConwayThrackle.DrawCross
import ConwayThrackle.RankParity

set_option autoImplicit false

/-!
# The pattern of a thrackled cycle and its ranks

For a thrackle `T` of the cycle graph `Cₙ` (mathlib's `SimpleGraph.cycleGraph n`, `n ≥ 3`), the edge
`aₖ` is `s(vₖ, v_{k+1})` (`cedge`), consistently oriented from `vₖ` to `v_{k+1}` as in
`ConwayThrackle.RankParity`.

* `walk T hn k`: the arc of `aₖ` traversed from `vₖ` to `v_{k+1}` (`walk_zero`, `walk_one`);
* `oparam T hn k l`: the parameter of the crossing of `aₖ` with `aₗ` on that traversal: the unique
  `t ∈ [0, 1]` with `walk k t` on the arc of `aₗ` (`oparam_spec`, `oparam_unique`);
* `cyclePattern T hn hT` (for `hT : NoTriple T`): the abstract pattern of Filković's Definition 2.1
  read off the drawing: `f <ₑ g` iff `e`, traversed from its tail to its head, meets `f` before `g`;
  `sgn(e, f)` the sign of the cross product of the two oriented velocities at the crossing;
* `rank_cyclePattern`: the rank of `aⱼ` along `aᵢ` in this pattern is the number of edges
  independent of `aᵢ` whose crossing with `aᵢ` comes before the crossing with `aⱼ` on the traversal
  of `aᵢ` from `vᵢ` to `v_{i+1}` (the source's "the crossing's ranks along `aᵢ`").
-/

namespace ConwayThrackle.Draw

open Set

variable {n : ℕ}

theorem nxt_ne (hn : 3 ≤ n) (k : Fin n) : RankParity.nxt k ≠ k := by
  intro h
  have h' := congrArg Fin.val h
  simp only [RankParity.nxt] at h'
  rcases Nat.lt_or_ge (k.val + 1) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h'
    omega
  · have : k.val + 1 = n := by omega
    rw [this, Nat.mod_self] at h'
    omega

theorem nxt_nxt_ne (hn : 3 ≤ n) (k : Fin n) : RankParity.nxt (RankParity.nxt k) ≠ k := by
  intro h
  have h' := congrArg Fin.val h
  simp only [RankParity.nxt] at h'
  rcases Nat.lt_or_ge (k.val + 1) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h'
    rcases Nat.lt_or_ge (k.val + 2) n with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h'
      omega
    · have : k.val + 1 + 1 = n := by omega
      rw [this, Nat.mod_self] at h'
      omega
  · have : k.val + 1 = n := by omega
    rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at h'
    omega

theorem adj_nxt (hn : 3 ≤ n) (k : Fin n) :
    (SimpleGraph.cycleGraph n).Adj k (RankParity.nxt k) := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  rw [Fin.val_sub]
  simp only [RankParity.nxt]
  rcases Nat.lt_or_ge (k.val + 1) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    have : n - k.val + (k.val + 1) = n + 1 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have : k.val + 1 = n := by omega
    rw [this, Nat.mod_self]
    have : n - k.val + 0 = 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]

/-- The edge `aₖ = vₖ v_{k+1}` of `Cₙ`. -/
def cedge (hn : 3 ≤ n) (k : Fin n) : (SimpleGraph.cycleGraph n).edgeSet :=
  ⟨s(k, RankParity.nxt k), adj_nxt hn k⟩

theorem mem_cedge (hn : 3 ≤ n) {x k : Fin n} :
    x ∈ (cedge hn k : Sym2 (Fin n)) ↔ x = k ∨ x = RankParity.nxt k :=
  Sym2.mem_iff

theorem cedge_indep (hn : 3 ≤ n) {k l : Fin n} (h : RankParity.Indep k l) :
    (dgraphOf (SimpleGraph.cycleGraph n)).Indep (cedge hn k) (cedge hn l) := by
  rw [indep_iff]
  obtain ⟨-, h1, h2, h3, h4⟩ := h
  refine ⟨fun he => ?_, fun x hx hy => ?_⟩
  · have hk : k ∈ (cedge hn l : Sym2 (Fin n)) := by
      rw [← congrArg Subtype.val he]
      exact (mem_cedge hn).2 (Or.inl rfl)
    rcases (mem_cedge hn).1 hk with h | h
    · exact h1 h
    · exact h2 h
  · rcases (mem_cedge hn).1 hx with rfl | rfl <;> rcases (mem_cedge hn).1 hy with h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h

variable (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n)

/-- The arc of `aₖ` starts at `vₖ`. -/
def Fwd (k : Fin n) : Prop := T.pos k = T.arc (cedge hn k) 0

theorem arc_zero_ne_one (k : Fin n) : T.arc (cedge hn k) 0 ≠ T.arc (cedge hn k) 1 := fun h =>
  zero_ne_one (T.arc_injOn _ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)

theorem pos_ends (k : Fin n) :
    (T.pos k = T.arc (cedge hn k) 0 ∧ T.pos (RankParity.nxt k) = T.arc (cedge hn k) 1) ∨
      (T.pos k = T.arc (cedge hn k) 1 ∧ T.pos (RankParity.nxt k) = T.arc (cedge hn k) 0) := by
  have hk := (T.arc_ends (cedge hn k) k).1 ((mem_cedge hn).2 (Or.inl rfl))
  have hl := (T.arc_ends (cedge hn k) (RankParity.nxt k)).1 ((mem_cedge hn).2 (Or.inr rfl))
  have hne : T.pos k ≠ T.pos (RankParity.nxt k) := fun h => nxt_ne hn k (T.pos_injective h).symm
  rcases hk with hk | hk <;> rcases hl with hl | hl
  · exact absurd (hk.trans hl.symm) hne
  · exact Or.inl ⟨hk, hl⟩
  · exact Or.inr ⟨hk, hl⟩
  · exact absurd (hk.trans hl.symm) hne

open scoped Classical in
/-- The arc of `aₖ` traversed from `vₖ` to `v_{k+1}`. -/
noncomputable def walk (k : Fin n) (t : ℝ) : Plane :=
  if Fwd T hn k then T.arc (cedge hn k) t else T.arc (cedge hn k) (1 - t)

theorem walk_zero (k : Fin n) : walk T hn k 0 = T.pos k := by
  unfold walk
  split_ifs with h
  · exact h.symm
  · rcases pos_ends T hn k with h' | h'
    · exact absurd h'.1 h
    · rw [sub_zero]; exact h'.1.symm

theorem walk_one (k : Fin n) : walk T hn k 1 = T.pos (RankParity.nxt k) := by
  unfold walk
  split_ifs with h
  · rcases pos_ends T hn k with h' | h'
    · exact h'.2.symm
    · exact absurd (h.symm.trans h'.1) (arc_zero_ne_one T hn k)
  · rcases pos_ends T hn k with h' | h'
    · exact absurd h'.1 h
    · rw [sub_self]; exact h'.2.symm

open scoped Classical in
/-- The parameter of the crossing of `aₖ` with `aₗ` on the traversal of `aₖ` from `vₖ` to `v_{k+1}`.
-/
noncomputable def oparam (k l : Fin n) : ℝ :=
  if Fwd T hn k then crossParam T (cedge hn k) (cedge hn l)
  else 1 - crossParam T (cedge hn k) (cedge hn l)

theorem oparam_spec {k l : Fin n} (h : RankParity.Indep k l) :
    oparam T hn k l ∈ Ioo (0 : ℝ) 1 ∧
      walk T hn k (oparam T hn k l) ∈ T.arc (cedge hn l) '' Icc 0 1 := by
  obtain ⟨h1, h2⟩ := crossParam_spec T (cedge_indep hn h)
  unfold oparam walk
  split_ifs with hf
  · exact ⟨h1, h2⟩
  · refine ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, ?_⟩
    rw [sub_sub_cancel]
    exact h2

theorem oparam_unique {k l : Fin n} (h : RankParity.Indep k l) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hm : walk T hn k t ∈ T.arc (cedge hn l) '' Icc 0 1) : t = oparam T hn k l := by
  unfold oparam
  unfold walk at hm
  split_ifs at hm ⊢ with hf
  · exact (crossAt_iff T (cedge_indep hn h) ht).1 hm
  · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have := (crossAt_iff T (cedge_indep hn h) ht').1 hm
    linarith

theorem oparam_ne (hT : NoTriple T) {k l m : Fin n} (hl : RankParity.Indep k l)
    (hm : RankParity.Indep k m) (hlm : l ≠ m) : oparam T hn k l ≠ oparam T hn k m := by
  have hne : cedge hn l ≠ cedge hn m := by
    intro he
    have hl' : l ∈ (cedge hn m : Sym2 (Fin n)) := by
      rw [← congrArg Subtype.val he]
      exact (mem_cedge hn).2 (Or.inl rfl)
    have hl'' : RankParity.nxt l ∈ (cedge hn m : Sym2 (Fin n)) := by
      rw [← congrArg Subtype.val he]
      exact (mem_cedge hn).2 (Or.inr rfl)
    rcases (mem_cedge hn).1 hl' with h | h
    · exact hlm h
    · rcases (mem_cedge hn).1 hl'' with h' | h'
      · rw [h] at h'
        exact nxt_nxt_ne hn m h'
      · rw [h] at h'
        exact nxt_ne hn (RankParity.nxt m) h'
  have := crossParam_ne T hT (cedge_indep hn hl) (cedge_indep hn hm) hne
  unfold oparam
  split_ifs
  · exact this
  · intro h; exact this (by linarith)

open scoped Classical in
/-- `+1` if the arc of `aₖ` runs from `vₖ` to `v_{k+1}`, `-1` otherwise. -/
noncomputable def eps (k : Fin n) : ℤ := if Fwd T hn k then 1 else -1

theorem eps_unit (k : Fin n) : eps T hn k = 1 ∨ eps T hn k = -1 := by
  unfold eps; split_ifs <;> simp

open scoped Classical in
/-- The abstract pattern of a thrackled `Cₙ` without triple points (Filković, Definition 2.1):
`f <ₑ g` iff the traversal of `e` from tail to head meets `f` before `g`; `sgn(e, f)` is the sign of
the
cross product of the oriented velocities of `e` and `f` at their crossing. -/
noncomputable def cyclePattern (hT : NoTriple T) : RankParity.Pattern n where
  sgn k l := eps T hn k * eps T hn l * sgnOf T (cedge hn k) (cedge hn l)
  lt k l m :=
    decide (RankParity.Indep k l ∧ RankParity.Indep k m ∧ oparam T hn k l < oparam T hn k m)
  sgn_unit k l _ := by
    rcases eps_unit T hn k with h1 | h1 <;> rcases eps_unit T hn l with h2 | h2 <;>
      rcases sgnOf_unit T (cedge hn k) (cedge hn l) with h3 | h3 <;> simp [h1, h2, h3]
  sgn_anti k l h := by
    rw [sgnOf_anti T (cedge_indep hn h)]
    ring
  lt_dom k l m h := by
    simp only [decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1⟩
  lt_irrefl k l := by simp
  lt_trans k l m p h1 h2 := by
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    exact ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩
  lt_total k l m hl hm hlm := by
    simp only [decide_eq_true_eq]
    rcases lt_or_gt_of_ne (oparam_ne T hn hT hl hm hlm) with h | h
    · exact Or.inl ⟨hl, hm, h⟩
    · exact Or.inr ⟨hm, hl, h⟩

/-- **The rank of the pattern is the rank on the drawing.** For independent `aᵢ, aⱼ`, the rank of
`aⱼ`
along `aᵢ` in `cyclePattern` is the number of edges `a_g` independent of `aᵢ` whose crossing with
`aᵢ` is
met before the crossing with `aⱼ` when `aᵢ` is traversed from `vᵢ` to `v_{i+1}`. -/
theorem rank_cyclePattern (hT : NoTriple T) {i j : Fin n} (hij : RankParity.Indep i j) :
    RankParity.rank (cyclePattern T hn hT) i j =
      (Finset.univ.filter (fun g : Fin n =>
        RankParity.Indep i g ∧ oparam T hn i g < oparam T hn i j)).card := by
  unfold RankParity.rank
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cyclePattern, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, -, -, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h1, hij, h2⟩

end ConwayThrackle.Draw
