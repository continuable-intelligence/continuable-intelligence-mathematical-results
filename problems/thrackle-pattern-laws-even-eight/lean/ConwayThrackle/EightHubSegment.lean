import ConwayThrackle.EightHubGapHeight

set_option autoImplicit false

/-!
# The hub potential along a segment of the path: one place bit per equation

Cut `A_x`, a segment of consecutive vertices `a_s, a_{s+1}, …, a_{s+L}` of the cycle `A` that
avoids the ends of `A_x`.

**Tour segment** (`tour_segment`). By the integer arc law the vertex arcs and the edge arcs of
the segment telescope: for a leg end `X` of an edge outside `A`
`Σ_{i ≤ L} [X ∈ vertex arc of a_{s+i}] + Σ_{i < L} [X ∈ edge arc of A_{s+i}]`
`= [E(A_{s-1}, a_s) ≺ X] - [E(A_{s+L}, a_{s+L}) ≺ X] + (descents of the segment)`.

**Place bits of a segment** (`place_segment`). The B-side terms of `hubSame_eq` summed over the
segment keep only the place bit of the edge entering the first vertex and that of the edge leaving
the last one; every inner edge enters whole.

**Segment law** (`hubSame_segment`). On a block pattern with (K2) and a segment that also avoids the
hub, the sum of the potentials of a hub A-edge over the segment equals
`ε(B_t) (placeIn(a_s) + Σ_{i<L} L_t(A_{s+i}) + placeOut(a_{s+L}))`
`+ [E(A_{s-1}, a_s) ≺ X] - [E(A_{s+L}, a_{s+L}) ≺ X] + (descents) - Σ_{i<L} [X ∈ edge arc]`,
`X = E(B_t, a₀)`. When the segment starts next to the cut or next to the hub, `placeIn` carries no
bit, and each equation reads the place of the B-block along `A_x` and the one bit `Π(s+L, x)`.

**Place chain** (`hubDiff`, `placeChain`). The difference of `hubSame_eq` between the two hub
B-edges at one vertex `a_y`: with `c_k = ε(B_{t₀}) ℓ_{t₀}(k) - ε(B_{t₁}) ℓ_{t₁}(k)`, `ℓ_t(k)` the
signed leg term of `A_k` (`legTerm`), `[A_{y-1} adjacent or Π(y-1, x) = false] c_{y-1} +
[A_y adjacent or Π(y, x) = true] c_y = [X₁ ∈ arc_y] - [X₀ ∈ arc_y]`. A hub A-edge has `c = 0`
(`legTerm_hub`), so along each path from the hub to the cut the bits `Π(·, x)` obey a first-order
recurrence, closed at the cut by the edge adjacent to `A_x`.

Every size `m, n ≥ 3`; no parity and no sign pattern is assumed. No decide sites.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self nxt_eq_iff nxt_inj)

variable {m n : ℕ}

/-- The descent of the vertex arc at `a_y` along `A_x`: `[E(A_y, a_y) ≺ E(A_{y-1}, a_y)]`. -/
def vtxDesc {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x y : Fin m) : ℤ :=
  if prec P (.inl x) (legEnd P (.inl x) (.inl y) (.inl y))
      (legEnd P (.inl x) (.inl (prv y)) (.inl y)) then 1 else 0

/-- The descent of the edge arc of `A_k` along `A_x`: `[E(A_k, a_{k+1}) ≺ E(A_k, a_k)]`. -/
def edgeDesc {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x k : Fin m) : ℤ :=
  if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl (nxt k)))
      (legEnd P (.inl x) (.inl k) (.inl k)) then 1 else 0

/-- The vertex arc in the integer arc law. -/
theorem vtxArc_int (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x y : Fin m)
    {X : LegEnd (Fin m ⊕ Fin n)} (hX : Valid (eight hm hn) (.inl x) X)
    (hXA : ∀ k : Fin m, lab X ≠ .inl k) (hyx : y ≠ x) (hyx1 : y ≠ nxt x) :
    vtxArc P x y X =
      (if prec P (.inl x) (legEnd P (.inl x) (.inl (prv y)) (.inl y)) X then 1 else 0) -
        (if prec P (.inl x) (legEnd P (.inl x) (.inl y) (.inl y)) X then 1 else 0) +
        vtxDesc P x y := by
  have hm2 : 2 ≤ m := by omega
  have hy : Off (eight hm hn) (.inl x) (.inl y) := by
    constructor
    · change (Sum.inl y : Fin m ⊕ Fin n) ≠ Sum.inl x
      exact fun h => hyx (Sum.inl.inj h)
    · change (Sum.inl y : Fin m ⊕ Fin n) ≠ Sum.inl (nxt x)
      exact fun h => hyx1 (Sum.inl.inj h)
  have i1 : (eight hm hn).Incident (.inl (prv y)) (.inl y) := by
    right
    change (Sum.inl y : Fin m ⊕ Fin n) = Sum.inl (nxt (prv y))
    rw [nxt_prv]
  have i2 : (eight hm hn).Incident (.inl y) (.inl y) := Or.inl rfl
  have ne : X ≠ legEnd P (.inl x) (.inl y) (.inl y) := by
    intro h
    apply hXA y
    rw [h, lab_legEnd]
  exact between_int P (.inl x) hX (legEnd_valid P i1 hy) (legEnd_valid P i2 hy) ne
    (legEnd_ne_lab P (fun h => prv_ne_self hm2 y (Sum.inl.inj h)))

/-- The edge arc in the integer arc law. -/
theorem edgeArc_int (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x k : Fin m)
    {X : LegEnd (Fin m ⊕ Fin n)} (hX : Valid (eight hm hn) (.inl x) X)
    (hXA : ∀ k : Fin m, lab X ≠ .inl k) (i : (eight hm hn).Indep (.inl k) (.inl x)) :
    edgeArc P x k X =
      (if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl k)) X then 1 else 0) -
        (if prec P (.inl x) (legEnd P (.inl x) (.inl k) (.inl (nxt k))) X then 1 else 0) +
        edgeDesc P x k := by
  have hm2 : 2 ≤ m := by omega
  have o1 : Off (eight hm hn) (.inl x) (.inl k) := ⟨i.2.1, i.2.2.1⟩
  have o2 : Off (eight hm hn) (.inl x) (.inl (nxt k)) := ⟨i.2.2.2.1, i.2.2.2.2⟩
  have i1 : (eight hm hn).Incident (.inl k) (.inl k) := Or.inl rfl
  have i2 : (eight hm hn).Incident (.inl k) (.inl (nxt k)) := Or.inr rfl
  have hne : (Sum.inl k : Fin m ⊕ Fin n) ≠ Sum.inl (nxt k) := fun h =>
    nxt_ne_self hm2 k (Sum.inl.inj h).symm
  have ne : X ≠ legEnd P (.inl x) (.inl k) (.inl (nxt k)) := by
    intro h
    apply hXA k
    rw [h, lab_legEnd]
  exact between_int P (.inl x) hX (legEnd_valid P i1 o1) (legEnd_valid P i2 o2) ne
    (legEnd_ne_same P i1 i2 hne o1 o2)

/-- An A-edge whose two ends avoid the ends of the cut is independent of it. -/
theorem indep_of_avoid {hm : 3 ≤ m} {hn : 3 ≤ n} {x k : Fin m} (a : k ≠ x) (b : k ≠ nxt x)
    (c : nxt k ≠ x) (d : nxt k ≠ nxt x) : (eight hm hn).Indep (.inl k) (.inl x) := by
  rw [indep_ll]
  exact ⟨a, a, b, c, d⟩

/-- **Tour segment.** Along the cut `A_x`, for a segment `a_s, …, a_{s+L}` avoiding the ends of
the cut and a leg end `X` of an edge outside `A`, the vertex arcs and the edge arcs of the
segment hold `X` as often as the two end comparisons and the descents say. -/
theorem tour_segment (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x s : Fin m)
    {X : LegEnd (Fin m ⊕ Fin n)} (hX : Valid (eight hm hn) (.inl x) X)
    (hXA : ∀ k : Fin m, lab X ≠ .inl k) (L : ℕ)
    (hseg : ∀ i ≤ L, nxt^[i] s ≠ x ∧ nxt^[i] s ≠ nxt x) :
    (∑ i ∈ Finset.range (L + 1), vtxArc P x (nxt^[i] s) X) +
        (∑ i ∈ Finset.range L, edgeArc P x (nxt^[i] s) X) =
      (if prec P (.inl x) (legEnd P (.inl x) (.inl (prv s)) (.inl s)) X then 1 else 0) -
        (if prec P (.inl x) (legEnd P (.inl x) (.inl (nxt^[L] s)) (.inl (nxt^[L] s))) X
          then 1 else 0) +
        (∑ i ∈ Finset.range (L + 1), vtxDesc P x (nxt^[i] s)) +
        (∑ i ∈ Finset.range L, edgeDesc P x (nxt^[i] s)) := by
  induction L with
  | zero =>
    obtain ⟨a, b⟩ := hseg 0 le_rfl
    simp only [zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty,
      Function.iterate_zero, id, add_zero]
    exact vtxArc_int hm hn P x s hX hXA a b
  | succ L ih =>
    have ih' := ih (fun i hi => hseg i (by omega))
    obtain ⟨a, b⟩ := hseg L (by omega)
    obtain ⟨c, d⟩ := hseg (L + 1) le_rfl
    rw [Function.iterate_succ_apply'] at c d
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => edgeArc P x (nxt^[i] s) X),
      Finset.sum_range_succ (fun i => vtxDesc P x (nxt^[i] s)),
      Finset.sum_range_succ (fun i => edgeDesc P x (nxt^[i] s)),
      Function.iterate_succ_apply']
    have eV := vtxArc_int hm hn P x (nxt (nxt^[L] s)) hX hXA c d
    rw [prv_nxt] at eV
    have eE := edgeArc_int hm hn P x (nxt^[L] s) hX hXA (indep_of_avoid a b c d)
    linarith

/-- The B-side term of the edge entering `a_y` in `hubSame_eq`. -/
def placeIn {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m) (t : Fin n)
    (y : Fin m) : ℤ :=
  if (eight hm hn).Indep (.inr t) (.inl (prv y)) ∧
      MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl (prv y)) ∧
      (¬ (eight hm hn).Indep (.inl (prv y)) (.inl x) ∨ omg_Pi P (prv y) x = false)
    then P.sgn (.inr t) (.inl (prv y)) else 0

/-- The B-side term of the edge leaving `a_y` in `hubSame_eq`. -/
def placeOut {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m) (t : Fin n)
    (y : Fin m) : ℤ :=
  if (eight hm hn).Indep (.inr t) (.inl y) ∧
      MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl y) ∧
      (¬ (eight hm hn).Indep (.inl y) (.inl x) ∨ omg_Pi P y x = true)
    then P.sgn (.inr t) (.inl y) else 0

/-- The whole term of `A_k` against the leg of `B_t` at `a₀` (the summand of `hubLegSum`). -/
def legTerm {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m) (t : Fin n)
    (k : Fin m) : ℤ :=
  if (eight hm hn).Indep (.inr t) (.inl k) ∧
      MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k) then
    P.sgn (.inr t) (.inl k) else 0

/-- An inner edge of a segment enters whole: the two place bits of an A-edge independent of the
cut add to one. -/
theorem placeOut_add_placeIn {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m)
    (t : Fin n) (k : Fin m) (i : (eight hm hn).Indep (.inl k) (.inl x)) :
    placeOut P x t k + placeIn P x t (nxt k) = legTerm P x t k := by
  unfold placeOut placeIn legTerm
  rw [prv_nxt]
  by_cases hb : (eight hm hn).Indep (.inr t) (.inl k) ∧
      MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k)
  · rw [if_pos hb]
    cases hP : omg_Pi P k x
    · rw [if_neg (fun h => by simpa [i] using h.2.2), if_pos ⟨hb.1, hb.2, Or.inr rfl⟩,
        zero_add]
    · rw [if_pos ⟨hb.1, hb.2, Or.inr rfl⟩, if_neg (fun h => by simpa [i] using h.2.2),
        add_zero]
  · rw [if_neg hb, if_neg (fun h => hb ⟨h.1, h.2.1⟩), if_neg (fun h => hb ⟨h.1, h.2.1⟩),
      add_zero]

/-- **Place bits of a segment.** Over a segment avoiding the ends of the cut, the B-side terms of
`hubSame_eq` keep the bit of the edge entering the first vertex and that of the edge leaving the
last one; every inner edge enters whole. -/
theorem place_segment {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m)
    (t : Fin n) (s : Fin m) (L : ℕ)
    (hseg : ∀ i ≤ L, nxt^[i] s ≠ x ∧ nxt^[i] s ≠ nxt x) :
    (∑ i ∈ Finset.range (L + 1), (placeIn P x t (nxt^[i] s) + placeOut P x t (nxt^[i] s))) =
      placeIn P x t s + (∑ i ∈ Finset.range L, legTerm P x t (nxt^[i] s)) +
        placeOut P x t (nxt^[L] s) := by
  induction L with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty,
      Function.iterate_zero, id, add_zero]
  | succ L ih =>
    have ih' := ih (fun i hi => hseg i (by omega))
    obtain ⟨a, b⟩ := hseg L (by omega)
    obtain ⟨c, d⟩ := hseg (L + 1) le_rfl
    rw [Function.iterate_succ_apply'] at c d
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => legTerm P x t (nxt^[i] s)),
      Function.iterate_succ_apply']
    have e := placeOut_add_placeIn P x t (nxt^[L] s) (indep_of_avoid a b c d)
    linarith

/-- **Segment law.** On a block pattern with (K2), cut `A_x` off the hub, hub edges `A_j`, `B_t`,
and a segment `a_s, …, a_{s+L}` avoiding the hub and the ends of the cut: the potentials of
`A_j` summed over the segment are fixed by the two end place terms, the whole inner terms, the two
end comparisons of `X = E(B_t, a₀)` and the edge arcs of the segment at `X`. -/
theorem hubSame_segment (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (j : Fin m) (hj : AtHub j) (t : Fin n) (ht : AtHub t) (s : Fin m) (L : ℕ)
    (hseg : ∀ i ≤ L, (nxt^[i] s).val ≠ 0 ∧ nxt^[i] s ≠ x ∧ nxt^[i] s ≠ nxt x) :
    (∑ i ∈ Finset.range (L + 1),
        vtxPot P (.inl x) (.inl ⟨0, by omega⟩) (.inl (nxt^[i] s)) (.inl (prv (nxt^[i] s)))
          (.inl (nxt^[i] s)) (.inl j)) =
      epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩) *
          (placeIn P x t s + (∑ i ∈ Finset.range L, legTerm P x t (nxt^[i] s)) +
            placeOut P x t (nxt^[L] s)) +
        ((if prec P (.inl x) (legEnd P (.inl x) (.inl (prv s)) (.inl s))
            (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩)) then 1 else 0) -
          (if prec P (.inl x) (legEnd P (.inl x) (.inl (nxt^[L] s)) (.inl (nxt^[L] s)))
            (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩)) then 1 else 0) +
          (∑ i ∈ Finset.range (L + 1), vtxDesc P x (nxt^[i] s)) +
          (∑ i ∈ Finset.range L, edgeDesc P x (nxt^[i] s)) -
          (∑ i ∈ Finset.range L,
            edgeArc P x (nxt^[i] s) (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩)))) := by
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
  have each : ∀ i ∈ Finset.range (L + 1),
      vtxPot P (.inl x) (.inl ⟨0, by omega⟩) (.inl (nxt^[i] s)) (.inl (prv (nxt^[i] s)))
          (.inl (nxt^[i] s)) (.inl j) =
        epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩) *
            (placeIn P x t (nxt^[i] s) + placeOut P x t (nxt^[i] s)) +
          vtxArc P x (nxt^[i] s) (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩)) := by
    intro i hi
    obtain ⟨a, b, c⟩ := hseg i (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hi)
    rw [hubSame_eq hm hn P hK hB x hx0 hx1 (nxt^[i] s) a b c j hj t ht]
    rfl
  rw [Finset.sum_congr rfl each, Finset.sum_add_distrib, ← Finset.mul_sum,
    place_segment P x t s L (fun i hi => ⟨(hseg i hi).2.1, (hseg i hi).2.2⟩)]
  have tour := tour_segment hm hn P x s hXv hXA L
    (fun i hi => ⟨(hseg i hi).2.1, (hseg i hi).2.2⟩)
  linarith

/-- The term of the edge entering `a_y`: its whole leg term when its place bit selects it. -/
theorem placeIn_eq {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m) (t : Fin n)
    (y : Fin m) :
    placeIn P x t y =
      if ¬ (eight hm hn).Indep (.inl (prv y)) (.inl x) ∨ omg_Pi P (prv y) x = false then
        legTerm P x t (prv y) else 0 := by
  unfold placeIn legTerm
  by_cases hC : ¬ (eight hm hn).Indep (.inl (prv y)) (.inl x) ∨ omg_Pi P (prv y) x = false
  · simp only [hC, and_true, ↓reduceIte]
  · simp only [hC, and_false, ↓reduceIte]

/-- The term of the edge leaving `a_y`: its whole leg term when its place bit selects it. -/
theorem placeOut_eq {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m)
    (t : Fin n) (y : Fin m) :
    placeOut P x t y =
      if ¬ (eight hm hn).Indep (.inl y) (.inl x) ∨ omg_Pi P y x = true then
        legTerm P x t y else 0 := by
  unfold placeOut legTerm
  by_cases hC : ¬ (eight hm hn).Indep (.inl y) (.inl x) ∨ omg_Pi P y x = true
  · simp only [hC, and_true, ↓reduceIte]
  · simp only [hC, and_false, ↓reduceIte]

/-- A hub A-edge has no leg term against a hub B-edge. -/
theorem legTerm_hub {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m)
    {t : Fin n} {k : Fin m} (hk : AtHub k) (ht : AtHub t) : legTerm P x t k = 0 := by
  unfold legTerm
  rw [if_neg]
  exact fun h => ((indep_rl t k).mp h.1) ⟨hk, ht⟩

/-- **Hub difference.** At a vertex `a_y` off the hub and off the cut, the two hub B-edges give the
same potential: their place terms and vertex arcs balance. -/
theorem hubDiff (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (y : Fin m) (hy0 : y.val ≠ 0) (hyx : y ≠ x) (hyx1 : y ≠ nxt x) (t₀ t₁ : Fin n)
    (h₀ : AtHub t₀) (h₁ : AtHub t₁) :
    epsIn (eight hm hn) (.inr t₀) (.inl ⟨0, by omega⟩) * (placeIn P x t₀ y + placeOut P x t₀ y) +
        vtxArc P x y (legEnd P (.inl x) (.inr t₀) (.inl ⟨0, by omega⟩)) =
      epsIn (eight hm hn) (.inr t₁) (.inl ⟨0, by omega⟩) *
          (placeIn P x t₁ y + placeOut P x t₁ y) +
        vtxArc P x y (legEnd P (.inl x) (.inr t₁) (.inl ⟨0, by omega⟩)) := by
  have e₀ := hubSame_eq hm hn P hK hB x hx0 hx1 y hy0 hyx hyx1 ⟨0, by omega⟩ (Or.inl rfl) t₀ h₀
  have e₁ := hubSame_eq hm hn P hK hB x hx0 hx1 y hy0 hyx hyx1 ⟨0, by omega⟩ (Or.inl rfl) t₁ h₁
  exact e₀.symm.trans e₁

/-- The chain coefficient of `A_k`: the difference of its signed leg terms against the two hub
B-edges. -/
def chainCoef {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m) (t₀ t₁ : Fin n)
    (k : Fin m) : ℤ :=
  epsIn (eight hm hn) (.inr t₀) (.inl ⟨0, by omega⟩) * legTerm P x t₀ k -
    epsIn (eight hm hn) (.inr t₁) (.inl ⟨0, by omega⟩) * legTerm P x t₁ k

/-- **Place chain.** At a vertex `a_y` off the hub and off the cut, the edge entering `a_y` (when
adjacent to the cut or placed after the B-block, `Π = false`) and the edge leaving it (when adjacent
or placed before, `Π = true`) carry their chain coefficients, and these add to the difference of
the vertex arcs at the two hub leg ends. -/
theorem placeChain (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (y : Fin m) (hy0 : y.val ≠ 0) (hyx : y ≠ x) (hyx1 : y ≠ nxt x) (t₀ t₁ : Fin n)
    (h₀ : AtHub t₀) (h₁ : AtHub t₁) :
    (if ¬ (eight hm hn).Indep (.inl (prv y)) (.inl x) ∨ omg_Pi P (prv y) x = false then
        chainCoef P x t₀ t₁ (prv y) else 0) +
        (if ¬ (eight hm hn).Indep (.inl y) (.inl x) ∨ omg_Pi P y x = true then
          chainCoef P x t₀ t₁ y else 0) =
      vtxArc P x y (legEnd P (.inl x) (.inr t₁) (.inl ⟨0, by omega⟩)) -
        vtxArc P x y (legEnd P (.inl x) (.inr t₀) (.inl ⟨0, by omega⟩)) := by
  have d := hubDiff hm hn P hK hB x hx0 hx1 y hy0 hyx hyx1 t₀ t₁ h₀ h₁
  rw [placeIn_eq P x t₀ y, placeOut_eq P x t₀ y, placeIn_eq P x t₁ y,
    placeOut_eq P x t₁ y] at d
  unfold chainCoef
  split_ifs at d ⊢ <;> linear_combination d

end ConwayThrackle.Gen.EightHub
