import ConwayThrackle.EightHubSameCycle

set_option autoImplicit false

/-!
# The gap height of the cross block at the hub

**The tour of the path.** Cut the figure-eight along an A-edge `A_x`. The leg ends of the path
`A - A_x` form a closed tour: the corner end of `A_{x+1}`, then for every A-edge `A_k`
independent of `A_x` its tail end `E(A_k, a_k)` and its head end `E(A_k, a_{k+1})`, then the
corner end of `A_{x-1}`, closed by the arc from the corner `x` to the corner `y`. By the
integer arc law `[X ∈ (P₁, P₂)] = [P₁ ≺ X] - [P₂ ≺ X] + [P₂ ≺ P₁]` (`between_int`) the arc
indicators of a leg end `X` off the tour sum to the number of descents of the tour
(`tourTurn`), which does not read `X` (`gap_tour`):
`Σ_{y ≠ x, x+1} [X ∈ (E(A_{y-1}, a_y), E(A_y, a_y))] + J_x(X) + [X ∈ (x-corner, y-corner)] = W_x`,
with the self height `J_x(X) = Σ_{A_k ∥ A_x} [X ∈ (E(A_k, a_k), E(A_k, a_{k+1}))]` (`selfHeight`).
On a left leg end `J_x` is the signed height of its place among the self crossings of `A_x`
(`edgeArc_left`); it does not read the side, and along a cut whose B-crossings form one block it is
one number for all B-edges (`selfHeight_block`).

**The sum of the same-cycle mixed pairs at the hub.** Summing `hubSame_eq` over the vertices
`a_y`, `y ∉ {0, x, x+1}`, every A-edge independent of `A_x` enters once with the bit
`[Π(k, x) = false]` and once with `[Π(k, x) = true]`, so the place bits cancel (`hubSame_sum`):
`Σ_y Φ(A_j) = ε(B_t) L_t(x) + Σ_y [E(B_t, a₀) ∈ (E(A_{y-1}, a_y), E(A_y, a_y))]`, where
`L_t(x)` is the signed count of the A-edges met by the leg of `B_t` at `a₀` (`hubLegSum`), the
signed count before `A_x` along `B_0` and after `A_x` along `B_{n-1}` (`hubLegSum_first`,
`hubLegSum_last`).

**Gap height.** Together (`gapHeight`):
`Σ_y Φ(A_j) = ε(B_t) L_t(x) + W_x - [E(B_t, a₀) left] - φ₀ - J_x(E(B_t, a₀))`, `φ₀` the arc
indicator at the hub vertex. The left side reads the cycle `A` only; the two hub B-edges give
the hub walk law (`hubWalk`): `pre_0(x) + post_{n-1}(x) = [E(B_{n-1}, a₀) left] - [E(B_0, a₀) left]`
`+ φ₀(E(B_{n-1}, a₀)) - φ₀(E(B_0, a₀))`.

Every size `m, n ≥ 3`; no parity and no sign pattern is assumed. No decide sites.
-/

namespace ConwayThrackle.Gen

section Sides

variable {V E : Type} {G : DGraph V E}

/-- `1` on a leg end on the left side of the cut, `0` elsewhere. -/
def leftBit : LegEnd E → ℤ
  | .left _ => 1
  | _ => 0

/-- The arc from the corner `x` to the corner `y` holds the left side and nothing of the right
side. -/
theorem between_close (P : Pattern G) (r a b : E) (X : LegEnd E)
    (hX : (∃ c, X = .left c) ∨ (∃ c, X = .right c)) :
    (if between P r X (.cornerX a) (.cornerY b) then 1 else 0 : ℤ) = leftBit X := by
  rcases hX with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> simp [between, prec, block, leftBit]

/-- A point compares with the two ends of one crossing edge alike from both sides of the cut. -/
theorem between_sidePair (P : Pattern G) (r a c : E) :
    between P r (.left c) (.left a) (.right a) = between P r (.right c) (.left a) (.right a) ∧
      between P r (.left c) (.right a) (.left a) =
        between P r (.right c) (.right a) (.left a) := by
  simp [between, prec, block]

/-- The cut `r` itself never meets a leg of an edge independent of it. -/
theorem not_meetsLeg_cut (P : Pattern G) {r e : E} (z : V) (h : G.Indep e r) :
    ¬ MeetsLeg P r e z r := by
  rintro (h' | ⟨-, h'⟩ | ⟨-, h'⟩)
  · exact h' h
  · rw [P.lt_irrefl] at h'
    exact Bool.false_ne_true h'
  · rw [P.lt_irrefl] at h'
    exact Bool.false_ne_true h'

variable [DecidableEq V] [DecidableEq E]

/-- The two ends of an edge independent of the cut lie on opposite sides: the tail end on the
left iff `sgn(e, r) = 1`. -/
theorem legEnd_tail_head (P : Pattern G) {r e : E} (h : G.Indep e r) :
    (legEnd P r e (G.tl e) = .left e ∧ legEnd P r e (G.hd e) = .right e) ∨
      (legEnd P r e (G.tl e) = .right e ∧ legEnd P r e (G.hd e) = .left e) := by
  have hne : G.hd e ≠ G.tl e := (G.tl_ne_hd e).symm
  unfold legEnd
  rw [if_pos h, if_pos h]
  by_cases hs : P.sgn e r = 1 <;> simp [hs, hne]

end Sides

namespace EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self nxt_eq_iff nxt_inj)

variable {m n : ℕ}

/-- The arc indicator of a leg end `X` at the vertex `a_y` along the cut `A_x`:
`[X ∈ (E(A_{y-1}, a_y), E(A_y, a_y))]`. -/
def vtxArc {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x y : Fin m)
    (X : LegEnd (Fin m ⊕ Fin n)) : ℤ :=
  if between P (.inl x) X (legEnd P (.inl x) (.inl (prv y)) (.inl y))
      (legEnd P (.inl x) (.inl y) (.inl y)) then 1 else 0

/-- The arc indicator of `X` on the edge `A_k` along the cut `A_x`:
`[X ∈ (E(A_k, a_k), E(A_k, a_{k+1}))]`. -/
def edgeArc {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x k : Fin m)
    (X : LegEnd (Fin m ⊕ Fin n)) : ℤ :=
  if between P (.inl x) X (legEnd P (.inl x) (.inl k) (.inl k))
      (legEnd P (.inl x) (.inl k) (.inl (nxt k))) then 1 else 0

/-- **The self height** of a leg end `X` along `A_x`: the number of A-edges independent of
`A_x` whose arc between their two ends holds `X`. -/
def selfHeight {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m)
    (X : LegEnd (Fin m ⊕ Fin n)) : ℤ :=
  ∑ k : Fin m, if (eight hm hn).Indep (.inl k) (.inl x) then edgeArc P x k X else 0

/-- **The turning number of the tour** of the path `A - A_x` along the cut `A_x`: the number of
its arcs whose end precedes their start in the order of leg ends (the closing arc from the corner
`x` to the corner `y` is one). -/
def tourTurn {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m) : ℤ :=
  (∑ y : Fin m, if y = x ∨ y = nxt x then 0 else
      (if prec P (.inl x) (legEnd P (.inl x) (.inl y) (.inl y))
          (legEnd P (.inl x) (.inl (prv y)) (.inl y)) then 1 else 0)) +
    (∑ k : Fin m, if (eight hm hn).Indep (.inl k) (.inl x) then
      (if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl (nxt k)))
          (legEnd P (.inl x) (.inl k) (.inl k)) then 1 else 0) else 0) + 1

/-- **The tour law.** For a valid leg end `X` of an edge outside the cycle `A`, the vertex arcs,
the edge arcs and the closing arc of the tour along `A_x` hold `X` exactly `W_x` times. -/
theorem gap_tour (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x : Fin m)
    {X : LegEnd (Fin m ⊕ Fin n)} (hX : Valid (eight hm hn) (.inl x) X)
    (hXA : ∀ k : Fin m, lab X ≠ .inl k) :
    (∑ y : Fin m, if y = x ∨ y = nxt x then 0 else vtxArc P x y X) + selfHeight P x X +
        (if between P (.inl x) X (.cornerX (.inl (prv x))) (.cornerY (.inl (nxt x)))
          then 1 else 0) =
      tourTurn P x := by
  have hm2 : 2 ≤ m := by omega
  have neA : ∀ (k : Fin m) (w : Fin m ⊕ Fin n), X ≠ legEnd P (.inl x) (.inl k) w := by
    intro k w h
    apply hXA k
    rw [h, lab_legEnd]
  have pxx : prv x ≠ x := prv_ne_self hm2 x
  have nxn : nxt x ≠ x := nxt_ne_self hm2 x
  have px_ne : prv x ≠ nxt x := by
    intro h
    apply nxt_nxt_ne hm x
    rw [← h, nxt_prv]
  have nA1 : ¬ (eight hm hn).Indep (.inl (prv x)) (.inl x) := by
    rw [indep_ll]
    intro h
    exact h.2.2.2.1 (nxt_prv x)
  have nA2 : ¬ (eight hm hn).Indep (.inl (nxt x)) (.inl x) := by
    rw [indep_ll]
    intro h
    exact h.2.2.1 rfl
  have indA : ∀ k : Fin m, k ≠ prv x → k ≠ x → k ≠ nxt x →
      (eight hm hn).Indep (.inl k) (.inl x) := by
    intro k a b c
    rw [indep_ll]
    exact ⟨b, b, c, fun h => a ((nxt_eq_iff k x).mp h), fun h => b (nxt_inj h)⟩
  have cY : ∀ w, legEnd P (.inl x) (.inl (nxt x)) w = .cornerY (.inl (nxt x)) := by
    intro w
    have hinc : (eight hm hn).Incident (.inl (nxt x)) ((eight hm hn).hd (.inl x)) := Or.inl rfl
    unfold legEnd
    rw [if_neg nA2, if_pos hinc]
  have cX : ∀ w, legEnd P (.inl x) (.inl (prv x)) w = .cornerX (.inl (prv x)) := by
    intro w
    unfold legEnd
    rw [if_neg nA1, if_neg]
    change ¬ (eight hm hn).Incident (.inl (prv x)) (.inl (nxt x))
    rw [inc_ll]
    rintro (h | h)
    · exact px_ne h.symm
    · rw [nxt_prv] at h
      exact nxt_ne_self hm2 x h
  have offY : ∀ y : Fin m, y ≠ x → y ≠ nxt x → Off (eight hm hn) (.inl x) (.inl y) := by
    intro y a b
    constructor
    · change (Sum.inl y : Fin m ⊕ Fin n) ≠ Sum.inl x
      exact fun h => a (Sum.inl.inj h)
    · change (Sum.inl y : Fin m ⊕ Fin n) ≠ Sum.inl (nxt x)
      exact fun h => b (Sum.inl.inj h)
  -- the vertex arcs
  have hV : ∀ y : Fin m,
      (if y = x ∨ y = nxt x then 0 else vtxArc P x y X) +
          (if y = x ∨ y = nxt x then 0 else
            (if prec P (.inl x) (legEnd P (.inl x) (.inl y) (.inl y)) X then 1 else 0)) =
        (if y = x ∨ y = nxt x then 0 else
            (if prec P (.inl x) (legEnd P (.inl x) (.inl (prv y)) (.inl y)) X then 1 else 0)) +
          (if y = x ∨ y = nxt x then 0 else
            (if prec P (.inl x) (legEnd P (.inl x) (.inl y) (.inl y))
              (legEnd P (.inl x) (.inl (prv y)) (.inl y)) then 1 else 0)) := by
    intro y
    by_cases c : y = x ∨ y = nxt x
    · simp only [if_pos c, add_zero]
    · simp only [if_neg c]
      have hy := offY y (fun e => c (Or.inl e)) (fun e => c (Or.inr e))
      have i1 : (eight hm hn).Incident (.inl (prv y)) (.inl y) := by
        right
        change (Sum.inl y : Fin m ⊕ Fin n) = Sum.inl (nxt (prv y))
        rw [nxt_prv]
      have i2 : (eight hm hn).Incident (.inl y) (.inl y) := Or.inl rfl
      have e := between_int P (.inl x) hX (legEnd_valid P i1 hy) (legEnd_valid P i2 hy)
        (neA y _) (legEnd_ne_lab P (fun h => prv_ne_self hm2 y (Sum.inl.inj h)))
      unfold vtxArc
      rw [e]
      ring
  -- the edge arcs
  have hE : ∀ k : Fin m,
      (if (eight hm hn).Indep (.inl k) (.inl x) then edgeArc P x k X else 0) +
          (if (eight hm hn).Indep (.inl k) (.inl x) then
            (if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl (nxt k))) X then 1 else 0)
            else 0) =
        (if (eight hm hn).Indep (.inl k) (.inl x) then
            (if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl k)) X then 1 else 0)
            else 0) +
          (if (eight hm hn).Indep (.inl k) (.inl x) then
            (if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl (nxt k)))
              (legEnd P (.inl x) (.inl k) (.inl k)) then 1 else 0) else 0) := by
    intro k
    by_cases c : (eight hm hn).Indep (.inl k) (.inl x)
    · simp only [if_pos c]
      have o1 : Off (eight hm hn) (.inl x) (.inl k) := ⟨c.2.1, c.2.2.1⟩
      have o2 : Off (eight hm hn) (.inl x) (.inl (nxt k)) := ⟨c.2.2.2.1, c.2.2.2.2⟩
      have i1 : (eight hm hn).Incident (.inl k) (.inl k) := Or.inl rfl
      have i2 : (eight hm hn).Incident (.inl k) (.inl (nxt k)) := Or.inr rfl
      have hne : (Sum.inl k : Fin m ⊕ Fin n) ≠ Sum.inl (nxt k) := fun h =>
        nxt_ne_self hm2 k (Sum.inl.inj h).symm
      have e := between_int P (.inl x) hX (legEnd_valid P i1 o1) (legEnd_valid P i2 o2)
        (neA k _) (legEnd_ne_same P i1 i2 hne o1 o2)
      unfold edgeArc
      rw [e]
      ring
    · simp only [if_neg c, add_zero]
  -- the closing arc
  have hC : (if between P (.inl x) X (.cornerX (.inl (prv x))) (.cornerY (.inl (nxt x)))
        then 1 else 0 : ℤ) =
      (if prec P (.inl x) (.cornerX (.inl (prv x))) X then 1 else 0) -
        (if prec P (.inl x) (.cornerY (.inl (nxt x))) X then 1 else 0) + 1 := by
    have v1 : Valid (eight hm hn) (.inl x) (.cornerX (.inl (prv x))) := by
      refine ⟨?_, fun h => pxx (Sum.inl.inj h)⟩
      right
      change (Sum.inl x : Fin m ⊕ Fin n) = Sum.inl (nxt (prv x))
      rw [nxt_prv]
    have v2 : Valid (eight hm hn) (.inl x) (.cornerY (.inl (nxt x))) :=
      ⟨Or.inl rfl, fun h => nxn (Sum.inl.inj h)⟩
    have e := between_int P (.inl x) hX v1 v2
      (fun h => hXA (nxt x) (by rw [h]; rfl)) (by simp)
    have d : prec P (.inl x) (.cornerY (.inl (nxt x))) (.cornerX (.inl (prv x))) = true := rfl
    rw [e, d, if_pos rfl]
  -- the reindex of the head ends
  have hre : ∑ y : Fin m, (if y = x ∨ y = nxt x then 0 else
        (if prec P (.inl x) (legEnd P (.inl x) (.inl (prv y)) (.inl y)) X then 1 else 0 : ℤ)) =
      ∑ k : Fin m, (if nxt k = x ∨ nxt k = nxt x then 0 else
        (if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl (nxt k))) X then 1 else 0)) := by
    rw [← (nxt_bijective (p := m)).sum_comp]
    simp only [prv_nxt]
  have sX : (if prec P (.inl x) (.cornerX (.inl (prv x))) X then 1 else 0 : ℤ) =
      ∑ k : Fin m, if k = prv x then
        (if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl k)) X then 1 else 0) else 0 := by
    rw [Finset.sum_ite_eq' Finset.univ (prv x), if_pos (Finset.mem_univ _), cX]
  have sY : (if prec P (.inl x) (.cornerY (.inl (nxt x))) X then 1 else 0 : ℤ) =
      ∑ k : Fin m, if k = nxt x then
        (if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl (nxt k))) X then 1 else 0)
        else 0 := by
    rw [Finset.sum_ite_eq' Finset.univ (nxt x), if_pos (Finset.mem_univ _), cY]
  -- the telescoping, edge by edge
  have hT : ∀ k : Fin m,
      (if nxt k = x ∨ nxt k = nxt x then 0 else
          (if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl (nxt k))) X then 1 else 0 : ℤ)) +
        (if (eight hm hn).Indep (.inl k) (.inl x) then
          (if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl k)) X then 1 else 0) else 0) +
        (if k = prv x then
          (if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl k)) X then 1 else 0) else 0) =
      (if k = x ∨ k = nxt x then 0 else
          (if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl k)) X then 1 else 0)) +
        (if (eight hm hn).Indep (.inl k) (.inl x) then
          (if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl (nxt k))) X then 1 else 0)
          else 0) +
        (if k = nxt x then
          (if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl (nxt k))) X then 1 else 0)
          else 0) := by
    intro k
    by_cases e0 : k = x
    · subst e0
      have a1 : ¬ (eight hm hn).Indep (.inl k) (.inl k) := fun h => h.1 rfl
      simp [a1, Ne.symm pxx, Ne.symm nxn]
    by_cases e1 : k = prv x
    · subst e1
      simp [nxt_prv, nA1, pxx, px_ne]
    by_cases e2 : k = nxt x
    · subst e2
      have q1 : nxt (nxt x) ≠ x := nxt_nxt_ne hm x
      have q2 : nxt (nxt x) ≠ nxt x := fun h => nxn (nxt_inj h)
      simp [q1, q2, nA2, Ne.symm px_ne]
    have i := indA k e1 e0 e2
    have q1 : ¬ (nxt k = x ∨ nxt k = nxt x) := fun h =>
      h.elim (fun h' => e1 ((nxt_eq_iff k x).mp h')) (fun h' => e0 (nxt_inj h'))
    have q2 : ¬ (k = x ∨ k = nxt x) := fun h => h.elim e0 e2
    rw [if_neg q1, if_pos i, if_neg e1, if_neg q2, if_pos i, if_neg e2]
    ring
  have S1 := Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) => hV y)
  have S2 := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hE k)
  have S3 := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hT k)
  simp only [Finset.sum_add_distrib] at S1 S2 S3
  rw [hre] at S1
  rw [← sX, ← sY] at S3
  unfold selfHeight tourTurn
  rw [hC]
  linarith

/-- On a left leg end the edge arc of `A_k` reads the order along `A_x` and the sign:
`A_k` before the point when `sgn(A_k, A_x) = 1`, after it otherwise. -/
theorem edgeArc_left {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x k : Fin m)
    (i : (eight hm hn).Indep (.inl k) (.inl x)) (c : Fin m ⊕ Fin n) :
    edgeArc P x k (.left c) =
      if P.sgn (.inl k) (.inl x) = 1 then (if P.lt (.inl x) (.inl k) c then 1 else 0)
      else (if P.lt (.inl x) c (.inl k) then 1 else 0) := by
  have htl : (eight hm hn).tl (.inl k) = .inl k := rfl
  have hhd : (eight hm hn).hd (.inl k) = .inl (nxt k) := rfl
  have hne : nxt k ≠ k := nxt_ne_self (by omega) k
  by_cases hs : P.sgn (.inl k) (.inl x) = 1
  · have h1 : legEnd P (.inl x) (.inl k) (.inl k) = .left (.inl k) := by
      unfold legEnd
      rw [if_pos i]
      simp [htl, hs]
    have h2 : legEnd P (.inl x) (.inl k) (.inl (nxt k)) = .right (.inl k) := by
      unfold legEnd
      rw [if_pos i]
      simp [htl, hs, hne]
    unfold edgeArc
    rw [h1, h2, if_pos hs]
    simp [between, prec, block]
  · have h1 : legEnd P (.inl x) (.inl k) (.inl k) = .right (.inl k) := by
      unfold legEnd
      rw [if_pos i]
      simp [htl, hs]
    have h2 : legEnd P (.inl x) (.inl k) (.inl (nxt k)) = .left (.inl k) := by
      unfold legEnd
      rw [if_pos i]
      simp [htl, hs, hne]
    unfold edgeArc
    rw [h1, h2, if_neg hs]
    simp [between, prec, block]

/-- **The self height does not read the side, and is one number on a block.** Along a cut
`A_x` off the hub whose B-crossings form one block, the side leg ends of any two B-edges have
the same self height. -/
theorem selfHeight_block (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx : ¬ AtHub x) (s t : Fin n)
    {X Y : LegEnd (Fin m ⊕ Fin n)} (hX : X = .left (.inr s) ∨ X = .right (.inr s))
    (hY : Y = .left (.inr t) ∨ Y = .right (.inr t)) :
    selfHeight P x X = selfHeight P x Y := by
  have iS : (eight hm hn).Indep (.inl x) (.inr s) := (indep_lr _ _).mpr (fun h => hx h.1)
  have iT : (eight hm hn).Indep (.inl x) (.inr t) := (indep_lr _ _).mpr (fun h => hx h.1)
  have key : ∀ (k : Fin m) (w a : Fin m ⊕ Fin n),
      (legEnd P (.inl x) (.inl k) w = .left a ∨ legEnd P (.inl x) (.inl k) w = .right a) →
      P.lt (.inl x) (.inr s) a = P.lt (.inl x) (.inr t) a ∧
        P.lt (.inl x) a (.inr s) = P.lt (.inl x) a (.inr t) := by
    intro k w a ha
    obtain ⟨rfl, hi⟩ := legEnd_side_inv P _ _ _ a ha
    have hi' : (eight hm hn).Indep (.inl x) (.inl k) := indep_comm.mp hi
    exact ⟨block_side P hB ⟨x, rfl⟩ ⟨s, rfl⟩ ⟨t, rfl⟩ ⟨k, rfl⟩ iS iT hi' (by simp) (by simp),
      block_side' P hB ⟨x, rfl⟩ ⟨s, rfl⟩ ⟨t, rfl⟩ ⟨k, rfl⟩ iS iT hi' (by simp) (by simp)⟩
  unfold selfHeight
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases i : (eight hm hn).Indep (.inl k) (.inl x)
  · rw [if_pos i, if_pos i]
    have side : ∀ c, between P (.inl x) (.left c) (legEnd P (.inl x) (.inl k) (.inl k))
          (legEnd P (.inl x) (.inl k) (.inl (nxt k))) =
        between P (.inl x) (.right c) (legEnd P (.inl x) (.inl k) (.inl k))
          (legEnd P (.inl x) (.inl k) (.inl (nxt k))) := by
      intro c
      rcases legEnd_tail_head P i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : legEnd P (.inl x) (.inl k) (.inl k) = .left (.inl k) := h1
        have h2' : legEnd P (.inl x) (.inl k) (.inl (nxt k)) = .right (.inl k) := h2
        rw [h1', h2']
        exact (between_sidePair P _ _ c).1
      · have h1' : legEnd P (.inl x) (.inl k) (.inl k) = .right (.inl k) := h1
        have h2' : legEnd P (.inl x) (.inl k) (.inl (nxt k)) = .left (.inl k) := h2
        rw [h1', h2']
        exact (between_sidePair P _ _ c).2
    have sp := between_samePoint P (.inl x) (.inr s) (.inr t)
      (legEnd P (.inl x) (.inl k) (.inl k)) (legEnd P (.inl x) (.inl k) (.inl (nxt k)))
      (key k (.inl k)) (key k (.inl (nxt k)))
    have e1 : between P (.inl x) X (legEnd P (.inl x) (.inl k) (.inl k))
          (legEnd P (.inl x) (.inl k) (.inl (nxt k))) =
        between P (.inl x) (.left (.inr s)) (legEnd P (.inl x) (.inl k) (.inl k))
          (legEnd P (.inl x) (.inl k) (.inl (nxt k))) := by
      rcases hX with rfl | rfl
      · rfl
      · exact (side _).symm
    have e2 : between P (.inl x) Y (legEnd P (.inl x) (.inl k) (.inl k))
          (legEnd P (.inl x) (.inl k) (.inl (nxt k))) =
        between P (.inl x) (.left (.inr t)) (legEnd P (.inl x) (.inl k) (.inl k))
          (legEnd P (.inl x) (.inl k) (.inl (nxt k))) := by
      rcases hY with rfl | rfl
      · rfl
      · exact (side _).symm
    unfold edgeArc
    rw [e1, e2, sp.1]
  · rw [if_neg i, if_neg i]

/-- The signed count of the A-edges met by the leg of the B-edge `B_t` at `a₀` (cut
`A_x`). -/
def hubLegSum {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m) (t : Fin n) :
    ℤ :=
  ∑ k : Fin m, if (eight hm hn).Indep (.inr t) (.inl k) ∧
      MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k) then
    P.sgn (.inr t) (.inl k) else 0

/-- **The place bits cancel.** The sum of `hubSame_eq` over the vertices `a_y`,
`y ∉ {0, x, x+1}`: every A-edge independent of `A_x` enters with `[Π(k, x) = false]` and with
`[Π(k, x) = true]`, so the B-side is `ε(B_t) L_t(x)` plus the arc indicators of the leg end of
`B_t` at `a₀`. -/
theorem hubSame_sum (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (j : Fin m) (hj : AtHub j) (t : Fin n) (ht : AtHub t) :
    (∑ y : Fin m, if y.val = 0 ∨ y = x ∨ y = nxt x then 0 else
        vtxPot P (.inl x) (.inl ⟨0, by omega⟩) (.inl y) (.inl (prv y)) (.inl y) (.inl j)) =
      epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩) * hubLegSum P x t +
        ∑ y : Fin m, if y.val = 0 ∨ y = x ∨ y = nxt x then 0 else
          vtxArc P x y (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩)) := by
  have hm2 : 2 ≤ m := by omega
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have itx : (eight hm hn).Indep (.inr t) (.inl x) := (indep_rl _ _).mpr (fun h => hxh h.1)
  have pxx : prv x ≠ x := prv_ne_self hm2 x
  have nxn : nxt x ≠ x := nxt_ne_self hm2 x
  have px_ne : prv x ≠ nxt x := by
    intro h
    apply nxt_nxt_ne hm x
    rw [← h, nxt_prv]
  have nA1 : ¬ (eight hm hn).Indep (.inl (prv x)) (.inl x) := by
    rw [indep_ll]
    intro h
    exact h.2.2.2.1 (nxt_prv x)
  have nA2 : ¬ (eight hm hn).Indep (.inl (nxt x)) (.inl x) := by
    rw [indep_ll]
    intro h
    exact h.2.2.1 rfl
  have indA : ∀ k : Fin m, k ≠ prv x → k ≠ x → k ≠ nxt x →
      (eight hm hn).Indep (.inl k) (.inl x) := by
    intro k a b c
    rw [indep_ll]
    exact ⟨b, b, c, fun h => a ((nxt_eq_iff k x).mp h), fun h => b (nxt_inj h)⟩
  -- one vertex at a time
  have hy : ∀ y : Fin m,
      (if y.val = 0 ∨ y = x ∨ y = nxt x then 0 else
        vtxPot P (.inl x) (.inl ⟨0, by omega⟩) (.inl y) (.inl (prv y)) (.inl y) (.inl j)) =
      epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩) *
          ((if y.val = 0 ∨ y = x ∨ y = nxt x then 0 else
              (if (eight hm hn).Indep (.inr t) (.inl (prv y)) ∧
                  MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl (prv y)) ∧
                  (¬ (eight hm hn).Indep (.inl (prv y)) (.inl x) ∨ omg_Pi P (prv y) x = false)
                then P.sgn (.inr t) (.inl (prv y)) else 0)) +
            (if y.val = 0 ∨ y = x ∨ y = nxt x then 0 else
              (if (eight hm hn).Indep (.inr t) (.inl y) ∧
                  MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl y) ∧
                  (¬ (eight hm hn).Indep (.inl y) (.inl x) ∨ omg_Pi P y x = true)
                then P.sgn (.inr t) (.inl y) else 0))) +
        (if y.val = 0 ∨ y = x ∨ y = nxt x then 0 else
          vtxArc P x y (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩))) := by
    intro y
    by_cases c : y.val = 0 ∨ y = x ∨ y = nxt x
    · simp only [if_pos c]
      ring
    · simp only [if_neg c]
      rw [hubSame_eq hm hn P hK hB x hx0 hx1 y (fun h => c (Or.inl h))
        (fun h => c (Or.inr (Or.inl h))) (fun h => c (Or.inr (Or.inr h))) j hj t ht]
      rfl
  -- the reindex of the tail-side terms
  have hre : ∑ y : Fin m, (if y.val = 0 ∨ y = x ∨ y = nxt x then 0 else
        (if (eight hm hn).Indep (.inr t) (.inl (prv y)) ∧
            MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl (prv y)) ∧
            (¬ (eight hm hn).Indep (.inl (prv y)) (.inl x) ∨ omg_Pi P (prv y) x = false)
          then P.sgn (.inr t) (.inl (prv y)) else 0)) =
      ∑ k : Fin m, (if (nxt k).val = 0 ∨ nxt k = x ∨ nxt k = nxt x then 0 else
        (if (eight hm hn).Indep (.inr t) (.inl k) ∧
            MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k) ∧
            (¬ (eight hm hn).Indep (.inl k) (.inl x) ∨ omg_Pi P k x = false)
          then P.sgn (.inr t) (.inl k) else 0)) := by
    rw [← (nxt_bijective (p := m)).sum_comp]
    simp only [prv_nxt]
  -- edge by edge: the two bits add to one
  have hk : ∀ k : Fin m,
      (if (nxt k).val = 0 ∨ nxt k = x ∨ nxt k = nxt x then 0 else
        (if (eight hm hn).Indep (.inr t) (.inl k) ∧
            MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k) ∧
            (¬ (eight hm hn).Indep (.inl k) (.inl x) ∨ omg_Pi P k x = false)
          then P.sgn (.inr t) (.inl k) else 0)) +
      (if k.val = 0 ∨ k = x ∨ k = nxt x then 0 else
        (if (eight hm hn).Indep (.inr t) (.inl k) ∧
            MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k) ∧
            (¬ (eight hm hn).Indep (.inl k) (.inl x) ∨ omg_Pi P k x = true)
          then P.sgn (.inr t) (.inl k) else 0)) =
      (if (eight hm hn).Indep (.inr t) (.inl k) ∧
          MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k) then
        P.sgn (.inr t) (.inl k) else 0) := by
    intro k
    by_cases hb : (eight hm hn).Indep (.inr t) (.inl k) ∧
        MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k)
    · have hkh : ¬ AtHub k := fun h => ((indep_rl t k).mp hb.1) ⟨h, ht⟩
      have k0 : k.val ≠ 0 := fun h => hkh (Or.inl h)
      have k1 : (nxt k).val ≠ 0 := fun h => hkh (Or.inr h)
      have kx : k ≠ x := by
        rintro rfl
        exact not_meetsLeg_cut P _ itx hb.2
      rw [if_pos hb]
      by_cases e1 : k = prv x
      · subst e1
        have q1 : (nxt (prv x)).val = 0 ∨ nxt (prv x) = x ∨ nxt (prv x) = nxt x :=
          Or.inr (Or.inl (nxt_prv x))
        have q2 : ¬ ((prv x).val = 0 ∨ prv x = x ∨ prv x = nxt x) := fun h =>
          h.elim k0 (fun h' => h'.elim pxx px_ne)
        rw [if_pos q1, if_neg q2, if_pos ⟨hb.1, hb.2, Or.inl nA1⟩, zero_add]
      by_cases e2 : k = nxt x
      · subst e2
        have q1 : ¬ ((nxt (nxt x)).val = 0 ∨ nxt (nxt x) = x ∨ nxt (nxt x) = nxt x) := fun h =>
          h.elim k1 (fun h' => h'.elim (nxt_nxt_ne hm x) (fun h'' => nxn (nxt_inj h'')))
        have q2 : (nxt x).val = 0 ∨ nxt x = x ∨ nxt x = nxt x := Or.inr (Or.inr rfl)
        rw [if_neg q1, if_pos q2, if_pos ⟨hb.1, hb.2, Or.inl nA2⟩, add_zero]
      have i := indA k e1 kx e2
      have q1 : ¬ ((nxt k).val = 0 ∨ nxt k = x ∨ nxt k = nxt x) := fun h =>
        h.elim k1 (fun h' => h'.elim (fun h'' => e1 ((nxt_eq_iff k x).mp h''))
          (fun h'' => kx (nxt_inj h'')))
      have q2 : ¬ (k.val = 0 ∨ k = x ∨ k = nxt x) := fun h =>
        h.elim k0 (fun h' => h'.elim kx e2)
      rw [if_neg q1, if_neg q2]
      cases hP : omg_Pi P k x
      · rw [if_pos ⟨hb.1, hb.2, Or.inr rfl⟩,
          if_neg (fun h => by simpa [i] using h.2.2), add_zero]
      · rw [if_neg (fun h => by simpa [i] using h.2.2),
          if_pos ⟨hb.1, hb.2, Or.inr rfl⟩, zero_add]
    · have n1 : ¬ ((eight hm hn).Indep (.inr t) (.inl k) ∧
            MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k) ∧
            (¬ (eight hm hn).Indep (.inl k) (.inl x) ∨ omg_Pi P k x = false)) := fun h =>
          hb ⟨h.1, h.2.1⟩
      have n2 : ¬ ((eight hm hn).Indep (.inr t) (.inl k) ∧
            MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k) ∧
            (¬ (eight hm hn).Indep (.inl k) (.inl x) ∨ omg_Pi P k x = true)) := fun h =>
          hb ⟨h.1, h.2.1⟩
      rw [if_neg hb]
      simp only [if_neg n1, if_neg n2, ite_self, add_zero]
  have S1 := Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) => hy y)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at S1
  have S2 := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hk k)
  simp only [Finset.sum_add_distrib] at S2
  rw [hre] at S1
  unfold hubLegSum
  rw [S1, S2]

/-- Along the first hub B-edge the leg at `a₀` meets the A-edges before `A_x`. -/
theorem hubLegSum_first {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) (t : Fin n) (ht : t.val = 0) :
    hubLegSum P x t = omg_pre P t x := by
  have it : (eight hm hn).Indep (.inr t) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have tl0 : (eight hm hn).tl (.inr t) = .inl ⟨0, by omega⟩ := by
    change vB _ t = _
    simp [vB, ht]
  have hd0 : (eight hm hn).hd (.inr t) ≠ .inl ⟨0, by omega⟩ := by
    change vB _ (nxt t) ≠ _
    rw [vB_of_ne _ (nxt_ne_zero_of_zero (by omega) ht)]
    simp
  unfold hubLegSum omg_pre
  refine Finset.sum_congr rfl fun k _ => ?_
  have key : MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k) ↔
      P.lt (.inr t) (.inl k) (.inl x) = true := by
    unfold MeetsLeg
    constructor
    · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd it h
      · exact h
      · exact absurd h.symm hd0
    · intro h
      exact Or.inr (Or.inl ⟨tl0.symm, h⟩)
  by_cases hl : P.lt (.inr t) (.inl k) (.inl x) = true
  · rw [if_pos ⟨(P.lt_dom _ _ _ hl).1, key.mpr hl⟩, if_pos hl]
  · rw [if_neg (fun h => hl (key.mp h.2)), if_neg hl]

/-- Along the last hub B-edge the leg at `a₀` meets the A-edges after `A_x`. -/
theorem hubLegSum_last {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) (t : Fin n) (ht : (nxt t).val = 0) :
    hubLegSum P x t = omg_post P t x := by
  have it : (eight hm hn).Indep (.inr t) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have t0 : t.val ≠ 0 := by
    intro h
    exact nxt_ne_zero_of_zero (by omega) h ht
  have hd0 : (eight hm hn).hd (.inr t) = .inl ⟨0, by omega⟩ := by
    change vB _ (nxt t) = _
    simp [vB, ht]
  have tl0 : (eight hm hn).tl (.inr t) ≠ .inl ⟨0, by omega⟩ := by
    change vB _ t ≠ _
    rw [vB_of_ne _ t0]
    simp
  unfold hubLegSum omg_post
  refine Finset.sum_congr rfl fun k _ => ?_
  have key : MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k) ↔
      P.lt (.inr t) (.inl x) (.inl k) = true := by
    unfold MeetsLeg
    constructor
    · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd it h
      · exact absurd h.symm tl0
      · exact h
    · intro h
      exact Or.inr (Or.inr ⟨hd0.symm, h⟩)
  by_cases hl : P.lt (.inr t) (.inl x) (.inl k) = true
  · rw [if_pos ⟨(P.lt_dom _ _ _ hl).2, key.mpr hl⟩, if_pos hl]
  · rw [if_neg (fun h => hl (key.mp h.2)), if_neg hl]

/-- **Gap height.** Cut `A_x` off the hub, `A_j` and `B_t` hub edges: the sum over
`y ∉ {0, x, x+1}` of the potential of `A_j` against the pair `(A_{y-1}, A_y)` at `a_y` is
`ε(B_t) L_t(x) + W_x - [E(B_t, a₀) left] - φ₀ - J_x(E(B_t, a₀))`. -/
theorem gapHeight (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (j : Fin m) (hj : AtHub j) (t : Fin n) (ht : AtHub t) :
    (∑ y : Fin m, if y.val = 0 ∨ y = x ∨ y = nxt x then 0 else
        vtxPot P (.inl x) (.inl ⟨0, by omega⟩) (.inl y) (.inl (prv y)) (.inl y) (.inl j)) =
      epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩) * hubLegSum P x t + tourTurn P x -
        leftBit (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩)) -
        vtxArc P x ⟨0, by omega⟩ (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩)) -
        selfHeight P x (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩)) := by
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have itx : (eight hm hn).Indep (.inr t) (.inl x) := (indep_rl _ _).mpr (fun h => hxh h.1)
  have hz : Off (eight hm hn) (.inl x) (.inl ⟨0, by omega⟩) := by
    constructor
    · change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) ≠ Sum.inl x
      intro h
      exact hx0 (congrArg Fin.val (Sum.inl.inj h)).symm
    · change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) ≠ Sum.inl (nxt x)
      intro h
      exact hx1 (congrArg Fin.val (Sum.inl.inj h)).symm
  have inct : (eight hm hn).Incident (.inr t) (.inl ⟨0, by omega⟩) := by
    rcases ht with h | h
    · left
      change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = vB _ t
      simp [vB, h]
    · right
      change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = vB _ (nxt t)
      simp [vB, h]
  have hXv := legEnd_valid P inct hz
  have hXA : ∀ k : Fin m, lab (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩)) ≠ .inl k := by
    intro k
    rw [lab_legEnd]
    simp
  have tour := gap_tour hm hn P x hXv hXA
  have hside : (∃ c, legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) = .left c) ∨
      (∃ c, legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) = .right c) := by
    rcases omg_legEnd_side P (z := (.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n)) itx with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr ⟨_, h⟩
  rw [between_close P _ _ _ _ hside] at tour
  have split : ∀ y : Fin m,
      (if y = x ∨ y = nxt x then 0 else
        vtxArc P x y (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩))) =
      (if y.val = 0 ∨ y = x ∨ y = nxt x then 0 else
        vtxArc P x y (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩))) +
      (if y = ⟨0, by omega⟩ then
        vtxArc P x y (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩)) else 0) := by
    intro y
    by_cases h0 : y = ⟨0, by omega⟩
    · subst h0
      have q : ¬ ((⟨0, by omega⟩ : Fin m) = x ∨ (⟨0, by omega⟩ : Fin m) = nxt x) := by
        rintro (h | h)
        · exact hx0 (congrArg Fin.val h).symm
        · exact hx1 (congrArg Fin.val h).symm
      rw [if_neg q, if_pos (Or.inl rfl), if_pos rfl, zero_add]
    · have h0' : y.val ≠ 0 := fun h => h0 (Fin.ext h)
      by_cases c : y = x ∨ y = nxt x
      · rw [if_pos c, if_pos (Or.inr c), if_neg h0, add_zero]
      · rw [if_neg c, if_neg (fun h => h.elim h0' c), if_neg h0, add_zero]
  have S := Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) => split y)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨0, by omega⟩ : Fin m),
    if_pos (Finset.mem_univ _)] at S
  rw [hubSame_sum hm hn P hK hB x hx0 hx1 j hj t ht]
  linarith

/-- **Hub walk law.** The two hub B-edges against one cut `A_x` off the hub on a block pattern:
the signed count before `A_x` along `B_0` plus the signed count after `A_x` along `B_{n-1}`
is the difference of the sides and of the hub arc indicators of the two leg ends at `a₀`. -/
theorem hubWalk (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (t₀ t₁ : Fin n) (h₀ : t₀.val = 0) (h₁ : (nxt t₁).val = 0) :
    omg_pre P t₀ x + omg_post P t₁ x =
      leftBit (legEnd P (.inl x) (.inr t₁) (.inl ⟨0, by omega⟩)) -
        leftBit (legEnd P (.inl x) (.inr t₀) (.inl ⟨0, by omega⟩)) +
        vtxArc P x ⟨0, by omega⟩ (legEnd P (.inl x) (.inr t₁) (.inl ⟨0, by omega⟩)) -
        vtxArc P x ⟨0, by omega⟩ (legEnd P (.inl x) (.inr t₀) (.inl ⟨0, by omega⟩)) := by
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have hj : AtHub (⟨0, by omega⟩ : Fin m) := Or.inl rfl
  have g₀ := gapHeight hm hn P hK hB x hx0 hx1 ⟨0, by omega⟩ hj t₀ (Or.inl h₀)
  have g₁ := gapHeight hm hn P hK hB x hx0 hx1 ⟨0, by omega⟩ hj t₁ (Or.inr h₁)
  rw [hubLegSum_first P x hxh t₀ h₀] at g₀
  rw [hubLegSum_last P x hxh t₁ h₁] at g₁
  have e₀ : epsIn (eight hm hn) (.inr t₀) (.inl ⟨0, by omega⟩) = -1 := by
    have hd : (eight hm hn).hd (.inr t₀) ≠ .inl ⟨0, by omega⟩ := by
      change vB _ (nxt t₀) ≠ _
      rw [vB_of_ne _ (nxt_ne_zero_of_zero (by omega) h₀)]
      simp
    simp [epsIn, hd]
  have e₁ : epsIn (eight hm hn) (.inr t₁) (.inl ⟨0, by omega⟩) = 1 := by
    have hd : (eight hm hn).hd (.inr t₁) = .inl ⟨0, by omega⟩ := by
      change vB _ (nxt t₁) = _
      simp [vB, h₁]
    simp [epsIn, hd]
  rw [e₀] at g₀
  rw [e₁] at g₁
  have itx : ∀ t : Fin n, (eight hm hn).Indep (.inr t) (.inl x) := fun t =>
    (indep_rl _ _).mpr (fun h => hxh h.1)
  have sd : ∀ t : Fin n, legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) = .left (.inr t) ∨
      legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) = .right (.inr t) := fun t =>
    omg_legEnd_side P (itx t)
  have hJ := selfHeight_block hm hn P hB x hxh t₀ t₁ (sd t₀) (sd t₁)
  linarith

end EightHub

end ConwayThrackle.Gen
