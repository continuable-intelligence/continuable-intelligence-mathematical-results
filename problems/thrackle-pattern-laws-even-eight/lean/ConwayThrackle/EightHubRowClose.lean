import ConwayThrackle.EightHubEdgeClose
import ConwayThrackle.GenEvenTouch

set_option autoImplicit false

/-!
# One hub row: the closing equations at a hub edge as constraints on the row of B₀

Cut the figure-eight along an A-edge `A_x` off the hub and take a hub B-edge `B_t` with its leg
end `X = E(B_t, a₀)` along `A_x`.

**Gap law** (`lt_gap_iff`). The A-edges before `B_t` along `A_x` form an initial segment of the
A-crossings of `A_x`: `A_k <_{A_x} B_t` exactly when the rank of `A_k` is less than the gap
`gapA P x t`, the number of A-edges before `B_t`.

**Transfer** (`vtxPot_transfer`, `vtxDesc_transfer`, `edgeDesc_transfer`). The potentials of an
A-edge against a pair of A-edges, and the descents of the path `A - A_x`, read only the A data of
the pattern (signs and orders among A-edges; off the hub there is no rotation triple), so two
patterns with the same A data have the same values.

**Closed forms** (`hubRow_right`, `hubRow_left`). On a block pattern with (K2) the two closing
equations at one hub B-edge (`hubClose_right`, `hubClose_left`) read
`ε(B_t, a₀) Σ_{k=x+1}^{m-2} L_t(k) = rowR Q x g s` and
`ε(B_t, a₀) Σ_{k=1}^{x-1} L_t(k) = rowL Q x g s`, where `Q` is any pattern with the same A data,
`g` the gap of `B_t` along `A_x` and `s = [X left]`. The right sides are closed forms in
`(g, s)`: a constant of the A data, the side term, one boundary comparison and the edge arcs, each
an indicator `[rank < g]` or its complement.

**The row of `B₀` on the doubled pentagram** (`rowClose_of_pattern`). With the doubled pentagram
`P10` as the A data, every block pattern with (K2) satisfies `RowClose` for the row of `B₀`:
`-Σ_{k=x+1}^{8} [A_k <_{B₀} A_x] sgn(B₀, A_k) = rowR x g_x s_x` for `x = 1..7` and
`-Σ_{k=1}^{x-1} [A_k <_{B₀} A_x] sgn(B₀, A_k) = rowL x g_x s_x` for `x = 2..8`, with
`s_x = [sgn(B₀, A_x) = 1]`.

**These constraints have a solution** (`rowClose_ascending`): the row with `A_1, …, A_8` in
increasing order along `B₀`, `sgn(B₀, A_k) = (-1)^k`, and the gaps `1, 0, 1, 2, 1, 0, 1, 0` on
`A_1, …, A_8` meets all fourteen. So the closing equations at one hub edge do not exclude the
doubled pentagram on `C₁₀ ∨ C₁₀`; with `B₉` antiparallel to `B₀` the equations at `B₉` are the
same ones (`chainCoef_antiparallel`).

Every size `m, n ≥ 3` for the gap law, the transfer and the closed forms. decide sites (fixed size
`10`, one fixed object each): `rowR_table` and `rowL_table` (the closed forms on `pentaGlue` at the
gaps `0, …, 7`) and `rowClose_ascending` (one fixed row).
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv)

variable {m n : ℕ}

section Gap

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The rank of `A_k` along `A_x`: the number of A-edges before it. -/
def rankA (P : Pattern (eight hm hn)) (x k : Fin m) : ℕ :=
  (Finset.univ.filter fun i : Fin m => P.lt (.inl x) (.inl i) (.inl k) = true).card

/-- The gap of `B_t` along `A_x`: the number of A-edges before it. -/
def gapA (P : Pattern (eight hm hn)) (x : Fin m) (t : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin m => P.lt (.inl x) (.inl i) (.inr t) = true).card

/-- **The gap law.** Along `A_x` an A-edge comes before `B_t` exactly when its rank is less than
the gap of `B_t`. -/
theorem lt_gap_iff (P : Pattern (eight hm hn)) (x k : Fin m) (t : Fin n)
    (hk : (eight hm hn).Indep (.inl x) (.inl k)) (ht : (eight hm hn).Indep (.inl x) (.inr t)) :
    P.lt (.inl x) (.inl k) (.inr t) = true ↔ rankA P x k < gapA P x t := by
  constructor
  · intro h
    have sub : (Finset.univ.filter fun i : Fin m => P.lt (.inl x) (.inl i) (.inl k) = true) ⊆
        (Finset.univ.filter fun i : Fin m => P.lt (.inl x) (.inl i) (.inr t) = true) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact P.lt_trans _ _ _ _ hi h
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset sub).mpr ⟨k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
    · simp [P.lt_irrefl]
  · intro h
    by_contra hc
    have h2 : P.lt (.inl x) (.inr t) (.inl k) = true := by
      rcases P.lt_total _ _ _ hk ht (by simp) with h3 | h3
      · exact absurd h3 hc
      · exact h3
    have : gapA P x t ≤ rankA P x k := by
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact P.lt_trans _ _ _ _ hi h2
    omega

/-- Off the hub no vertex carries three edges, so no rotation triple. -/
theorem rot_offHub (P : Pattern (eight hm hn)) {u : Fin m ⊕ Fin n}
    (hu : u ≠ .inl ⟨0, by omega⟩) (a b c : Fin m ⊕ Fin n) : P.rot u a b c = false := by
  cases h : P.rot u a b c
  · rfl
  · obtain ⟨ha, hb, hc, hab, hbc, hac⟩ := P.rot_dom u a b c h
    exact (at_most_two hu ha hb hc hab hbc hac).elim

end Gap

section Transfer

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

theorem legEnd_transfer (P Q : Pattern (eight hm hn))
    (hs : ∀ i j : Fin m, (eight hm hn).Indep (.inl i) (.inl j) →
      P.sgn (.inl i) (.inl j) = Q.sgn (.inl i) (.inl j))
    (x k : Fin m) (z : Fin m ⊕ Fin n) :
    legEnd P (.inl x) (.inl k) z = legEnd Q (.inl x) (.inl k) z := by
  unfold legEnd
  by_cases h : (eight hm hn).Indep (.inl k) (.inl x)
  · rw [if_pos h, if_pos h, hs k x h]
  · rw [if_neg h, if_neg h]

theorem meetsLeg_transfer (P Q : Pattern (eight hm hn))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x e f : Fin m) (z : Fin m ⊕ Fin n) :
    MeetsLeg P (.inl x) (.inl e) z (.inl f) ↔ MeetsLeg Q (.inl x) (.inl e) z (.inl f) := by
  unfold MeetsLeg
  rw [hl, hl]

theorem term_transfer (P Q : Pattern (eight hm hn))
    (hs : ∀ i j : Fin m, (eight hm hn).Indep (.inl i) (.inl j) →
      P.sgn (.inl i) (.inl j) = Q.sgn (.inl i) (.inl j))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x e f : Fin m) (z w : Fin m ⊕ Fin n) (a b : ℤ) :
    term P (.inl x) z w (.inl e) (.inl f) a b = term Q (.inl x) z w (.inl e) (.inl f) a b := by
  have m1 := meetsLeg_transfer P Q hl x e f z
  have m2 := meetsLeg_transfer P Q hl x f e w
  unfold term
  by_cases h : (eight hm hn).Indep (.inl e) (.inl f)
  · by_cases h1 : MeetsLeg Q (.inl x) (.inl e) z (.inl f) ∧ MeetsLeg Q (.inl x) (.inl f) w (.inl e)
    · rw [if_pos ⟨h, m1.mpr h1.1, m2.mpr h1.2⟩, if_pos ⟨h, h1⟩, hs e f h]
    · rw [if_neg (fun c => h1 ⟨m1.mp c.2.1, m2.mp c.2.2⟩), if_neg (fun c => h1 c.2)]
  · rw [if_neg (fun c => h c.1), if_neg (fun c => h c.1)]

theorem prec_transfer (P Q : Pattern (eight hm hn))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x : Fin m) (hx : ¬ AtHub x) (e f : Fin m) (z w : Fin m ⊕ Fin n) :
    prec P (.inl x) (legEnd Q (.inl x) (.inl e) z) (legEnd Q (.inl x) (.inl f) w) =
      prec Q (.inl x) (legEnd Q (.inl x) (.inl e) z) (legEnd Q (.inl x) (.inl f) w) := by
  have h0 : (eight hm hn).tl (.inl x) ≠ .inl ⟨0, by omega⟩ := by
    change (Sum.inl x : Fin m ⊕ Fin n) ≠ Sum.inl ⟨0, _⟩
    intro h
    exact hx (Or.inl (congrArg Fin.val (Sum.inl.inj h)))
  have h1 : (eight hm hn).hd (.inl x) ≠ .inl ⟨0, by omega⟩ := by
    change (Sum.inl (nxt x) : Fin m ⊕ Fin n) ≠ Sum.inl ⟨0, _⟩
    intro h
    exact hx (Or.inr (congrArg Fin.val (Sum.inl.inj h)))
  unfold legEnd
  split_ifs <;>
    simp only [prec, hl, rot_offHub P h0, rot_offHub Q h0, rot_offHub P h1, rot_offHub Q h1]

theorem between_transfer (P Q : Pattern (eight hm hn))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x : Fin m) (hx : ¬ AtHub x) (a b c : Fin m) (za zb zc : Fin m ⊕ Fin n) :
    between P (.inl x) (legEnd Q (.inl x) (.inl a) za) (legEnd Q (.inl x) (.inl b) zb)
        (legEnd Q (.inl x) (.inl c) zc) =
      between Q (.inl x) (legEnd Q (.inl x) (.inl a) za) (legEnd Q (.inl x) (.inl b) zb)
        (legEnd Q (.inl x) (.inl c) zc) := by
  unfold between
  simp only [prec_transfer P Q hl x hx]

/-- The potential of an A-edge against a pair of A-edges reads the A data only. -/
theorem vtxPot_transfer (P Q : Pattern (eight hm hn))
    (hs : ∀ i j : Fin m, (eight hm hn).Indep (.inl i) (.inl j) →
      P.sgn (.inl i) (.inl j) = Q.sgn (.inl i) (.inl j))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x : Fin m) (hx : ¬ AtHub x) (z w : Fin m ⊕ Fin n) (f₁ f₂ e : Fin m) :
    vtxPot P (.inl x) z w (.inl f₁) (.inl f₂) (.inl e) =
      vtxPot Q (.inl x) z w (.inl f₁) (.inl f₂) (.inl e) := by
  unfold vtxPot
  rw [term_transfer P Q hs hl x e f₁, term_transfer P Q hs hl x e f₂,
    legEnd_transfer P Q hs x e z, legEnd_transfer P Q hs x f₁ w, legEnd_transfer P Q hs x f₂ w,
    between_transfer P Q hl x hx]

theorem vtxDesc_transfer (P Q : Pattern (eight hm hn))
    (hs : ∀ i j : Fin m, (eight hm hn).Indep (.inl i) (.inl j) →
      P.sgn (.inl i) (.inl j) = Q.sgn (.inl i) (.inl j))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x : Fin m) (hx : ¬ AtHub x) (y : Fin m) : vtxDesc P x y = vtxDesc Q x y := by
  unfold vtxDesc
  rw [legEnd_transfer P Q hs x y, legEnd_transfer P Q hs x (prv y), prec_transfer P Q hl x hx]

theorem edgeDesc_transfer (P Q : Pattern (eight hm hn))
    (hs : ∀ i j : Fin m, (eight hm hn).Indep (.inl i) (.inl j) →
      P.sgn (.inl i) (.inl j) = Q.sgn (.inl i) (.inl j))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x : Fin m) (hx : ¬ AtHub x) (k : Fin m) : edgeDesc P x k = edgeDesc Q x k := by
  unfold edgeDesc
  rw [legEnd_transfer P Q hs x k, legEnd_transfer P Q hs x k, prec_transfer P Q hl x hx]

theorem rankA_transfer (P Q : Pattern (eight hm hn))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x k : Fin m) : rankA P x k = rankA Q x k := by
  unfold rankA
  simp only [hl]

end Transfer

section Closed

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- `[E ≺ X]` for the side end `E = E(A_k, z)` and the hub leg end `X` with gap `g` and side
`s = [X left]`. -/
def precGap (Q : Pattern (eight hm hn)) (x k : Fin m) (z : Fin m ⊕ Fin n) (g : ℕ) (s : ℤ) : ℤ :=
  if leftBit (legEnd Q (.inl x) (.inl k) z) = 1 then
    (if s = 1 then (if rankA Q x k < g then 1 else 0) else 1)
  else (if s = 1 then 0 else (if rankA Q x k < g then 0 else 1))

/-- The edge arc of `A_k` at a point of gap `g` along `A_x`. -/
def arcGap (Q : Pattern (eight hm hn)) (x k : Fin m) (g : ℕ) : ℤ :=
  if Q.sgn (.inl k) (.inl x) = 1 then (if rankA Q x k < g then 1 else 0)
  else (if rankA Q x k < g then 0 else 1)

theorem lt_gap_bool (P Q : Pattern (eight hm hn))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x : Fin m) (hx : ¬ AtHub x) (k : Fin m) (hk : (eight hm hn).Indep (.inl k) (.inl x))
    (t : Fin n) :
    P.lt (.inl x) (.inl k) (.inr t) = decide (rankA Q x k < gapA P x t) ∧
      P.lt (.inl x) (.inr t) (.inl k) = !decide (rankA Q x k < gapA P x t) := by
  have iX : (eight hm hn).Indep (.inl x) (.inr t) := (indep_lr _ _).mpr (fun h => hx h.1)
  have ik : (eight hm hn).Indep (.inl x) (.inl k) := indep_comm.mp hk
  have b : P.lt (.inl x) (.inl k) (.inr t) = decide (rankA Q x k < gapA P x t) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, lt_gap_iff P x k t ik iX,
      rankA_transfer P Q hl x k]
  refine ⟨b, ?_⟩
  rw [lt_flip P ik iX (by simp), b]

/-- The boundary comparison at the hub leg end, read through the gap. -/
theorem prec_hubEnd_gap (P Q : Pattern (eight hm hn))
    (hs : ∀ i j : Fin m, (eight hm hn).Indep (.inl i) (.inl j) →
      P.sgn (.inl i) (.inl j) = Q.sgn (.inl i) (.inl j))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x : Fin m) (hx : ¬ AtHub x) (k : Fin m) (hk : (eight hm hn).Indep (.inl k) (.inl x))
    (z : Fin m ⊕ Fin n) (t : Fin n) :
    (if prec P (.inl x) (legEnd P (.inl x) (.inl k) z) (hubEnd P x t) then (1 : ℤ) else 0) =
      precGap Q x k z (gapA P x t) (leftBit (hubEnd P x t)) := by
  obtain ⟨b1, b2⟩ := lt_gap_bool P Q hl x hx k hk t
  rw [legEnd_transfer P Q hs x k z]
  unfold precGap
  rcases legEnd_sideOf Q z hk with hE | hE <;> rcases hubEnd_side P x hx t with hX | hX <;>
    rw [hE, hX] <;> by_cases hr : rankA Q x k < gapA P x t <;>
    simp [prec, block, leftBit, b1, b2, hr]

/-- The edge arc at the hub leg end, read through the gap. -/
theorem edgeArc_gap (P Q : Pattern (eight hm hn))
    (hs : ∀ i j : Fin m, (eight hm hn).Indep (.inl i) (.inl j) →
      P.sgn (.inl i) (.inl j) = Q.sgn (.inl i) (.inl j))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x : Fin m) (hx : ¬ AtHub x) (k : Fin m) (hk : (eight hm hn).Indep (.inl k) (.inl x))
    (t : Fin n) :
    edgeArc P x k (hubEnd P x t) = arcGap Q x k (gapA P x t) := by
  obtain ⟨b1, b2⟩ := lt_gap_bool P Q hl x hx k hk t
  have e : edgeArc P x k (hubEnd P x t) = edgeArc P x k (.left (.inr t)) := by
    rcases hubEnd_side P x hx t with h | h
    · rw [h]
    · rw [h, edgeArc_side P x k hk]
  rw [e, edgeArc_left P x k hk, hs k x hk, b1, b2]
  unfold arcGap
  by_cases hr : rankA Q x k < gapA P x t <;> simp [hr]

end Closed


section Row

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- **Closed form of the right closing equation** at a hub B-edge: the value of
`ε(B_t, a₀) Σ_{k=x+1}^{m-2} L_t(k)` as a function of the gap `g` of `B_t` along `A_x` and of
`s = [E(B_t, a₀) left]`, read on the A data of `Q`. -/
def rowR (Q : Pattern (eight hm hn)) (x : Fin m) (g : ℕ) (s : ℤ) : ℤ :=
  (∑ i ∈ Finset.range (m - 2 - x.val),
      vtxPot Q (.inl x) (.inl ⟨0, by omega⟩) (.inl (nxt^[i] (nxt (nxt x))))
        (.inl (prv (nxt^[i] (nxt (nxt x))))) (.inl (nxt^[i] (nxt (nxt x))))
        (.inl ⟨m - 1, by omega⟩)) -
    (1 - s) + precGap Q x ⟨m - 1, by omega⟩ (.inl ⟨m - 1, by omega⟩) g s -
    (∑ i ∈ Finset.range (m - 2 - x.val), vtxDesc Q x (nxt^[i] (nxt (nxt x)))) -
    (∑ i ∈ Finset.range (m - 3 - x.val), edgeDesc Q x (nxt^[i] (nxt (nxt x)))) +
    (∑ i ∈ Finset.range (m - 3 - x.val), arcGap Q x (nxt^[i] (nxt (nxt x))) g)

/-- **Closed form of the left closing equation** at a hub B-edge: the value of
`ε(B_t, a₀) Σ_{k=1}^{x-1} L_t(k)` as a function of `g` and `s`, read on the A data of `Q`. -/
def rowL (Q : Pattern (eight hm hn)) (x : Fin m) (g : ℕ) (s : ℤ) : ℤ :=
  (∑ i ∈ Finset.range (x.val - 1),
      vtxPot Q (.inl x) (.inl ⟨0, by omega⟩) (.inl (nxt^[i] (⟨1, by omega⟩ : Fin m)))
        (.inl (prv (nxt^[i] (⟨1, by omega⟩ : Fin m)))) (.inl (nxt^[i] (⟨1, by omega⟩ : Fin m)))
        (.inl ⟨0, by omega⟩)) -
    precGap Q x ⟨0, by omega⟩ (.inl ⟨1, by omega⟩) g s -
    (∑ i ∈ Finset.range (x.val - 1), vtxDesc Q x (nxt^[i] (⟨1, by omega⟩ : Fin m))) -
    (∑ i ∈ Finset.range (x.val - 2), edgeDesc Q x (nxt^[i] (⟨1, by omega⟩ : Fin m))) +
    (∑ i ∈ Finset.range (x.val - 2), arcGap Q x (nxt^[i] (⟨1, by omega⟩ : Fin m)) g)

end Row

/-- **The right closing equation in closed form.** On a block pattern with (K2), for a cut `A_x`
off the hub with `x + 3 ≤ m` and a hub B-edge `B_t`, the signed leg terms of `A_{x+1}, …, A_{m-2}`
against `B_t` sum to `rowR` at the gap of `B_t` along `A_x` and the side of `E(B_t, a₀)`, for any
pattern `Q` with the same A data. -/
theorem hubRow_right (hm : 3 ≤ m) (hn : 3 ≤ n) (P Q : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S)
    (hs : ∀ i j : Fin m, (eight hm hn).Indep (.inl i) (.inl j) →
      P.sgn (.inl i) (.inl j) = Q.sgn (.inl i) (.inl j))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x : Fin m) (hx0 : x.val ≠ 0) (hx3 : x.val + 3 ≤ m) (t : Fin n) (ht : AtHub t) :
    epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩) *
        (∑ i ∈ Finset.range (m - 2 - x.val), legTerm P x t (nxt^[i] (nxt x))) =
      rowR Q x (gapA P x t) (leftBit (hubEnd P x t)) := by
  have nx : (nxt x).val = x.val + 1 := by
    change (x.val + 1) % m = _
    exact Nat.mod_eq_of_lt (by omega)
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have nl : (nxt (⟨m - 1, by omega⟩ : Fin m)).val = 0 := by
    change (m - 1 + 1) % m = 0
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hlast : AtHub (⟨m - 1, by omega⟩ : Fin m) := Or.inr nl
  have nnx : (nxt (nxt x)).val = x.val + 2 := by
    change ((nxt x).val + 1) % m = _
    rw [nx]
    exact Nat.mod_eq_of_lt (by omega)
  have v : ∀ i, i ≤ m - 3 - x.val →
      ((nxt : Fin m → Fin m)^[i] (nxt (nxt x))).val = x.val + 2 + i := by
    intro i hi
    rw [nxt_iterate_val, nnx]
    exact Nat.mod_eq_of_lt (by omega)
  have hind : ∀ i ∈ Finset.range (m - 3 - x.val),
      (eight hm hn).Indep (.inl ((nxt : Fin m → Fin m)^[i] (nxt (nxt x)))) (.inl x) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have vi := v i (by omega)
    have nk : (nxt ((nxt : Fin m → Fin m)^[i] (nxt (nxt x)))).val = x.val + 3 + i := by
      change (((nxt : Fin m → Fin m)^[i] (nxt (nxt x))).val + 1) % m = _
      rw [vi, Nat.mod_eq_of_lt (show x.val + 2 + i + 1 < m by omega)]
      omega
    apply indep_of_avoid <;> intro h <;> have := congrArg Fin.val h <;> omega
  have ilast : (eight hm hn).Indep (.inl (⟨m - 1, by omega⟩ : Fin m)) (.inl x) := by
    apply indep_of_avoid <;> intro h <;> have := congrArg Fin.val h <;>
      (try simp only at this) <;> omega
  have c := hubClose_right hm hn P hK hB x hx0 hx3 ⟨m - 1, by omega⟩ hlast t ht
  simp only [vtxPot_transfer P Q hs hl x hxh, vtxDesc_transfer P Q hs hl x hxh,
    edgeDesc_transfer P Q hs hl x hxh] at c
  have e4 : (∑ i ∈ Finset.range (m - 3 - x.val),
        edgeArc P x (nxt^[i] (nxt (nxt x))) (hubEnd P x t)) =
      ∑ i ∈ Finset.range (m - 3 - x.val), arcGap Q x (nxt^[i] (nxt (nxt x))) (gapA P x t) :=
    Finset.sum_congr rfl (fun i hi => edgeArc_gap P Q hs hl x hxh _ (hind i hi) t)
  rw [e4, prec_hubEnd_gap P Q hs hl x hxh _ ilast _ t] at c
  unfold rowR
  linarith

/-- **The left closing equation in closed form.** On a block pattern with (K2), for a cut `A_x`
with `2 ≤ x ≤ m - 2` and a hub B-edge `B_t`, the signed leg terms of `A_1, …, A_{x-1}` against
`B_t` sum to `rowL` at the gap of `B_t` along `A_x` and the side of `E(B_t, a₀)`. -/
theorem hubRow_left (hm : 3 ≤ m) (hn : 3 ≤ n) (P Q : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S)
    (hs : ∀ i j : Fin m, (eight hm hn).Indep (.inl i) (.inl j) →
      P.sgn (.inl i) (.inl j) = Q.sgn (.inl i) (.inl j))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x : Fin m) (hx2 : 2 ≤ x.val) (hx1 : (nxt x).val ≠ 0) (t : Fin n) (ht : AtHub t) :
    epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩) *
        (∑ i ∈ Finset.range (x.val - 1), legTerm P x t (nxt^[i] (⟨1, by omega⟩ : Fin m))) =
      rowL Q x (gapA P x t) (leftBit (hubEnd P x t)) := by
  have nx := nxt_val_succ hx1
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have v : ∀ i, i ≤ x.val - 2 →
      ((nxt : Fin m → Fin m)^[i] (⟨1, by omega⟩ : Fin m)).val = 1 + i := by
    intro i hi
    rw [nxt_iterate_val]
    exact Nat.mod_eq_of_lt (by simp only; omega)
  have hind : ∀ i ∈ Finset.range (x.val - 2),
      (eight hm hn).Indep (.inl ((nxt : Fin m → Fin m)^[i] (⟨1, by omega⟩ : Fin m))) (.inl x) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have vi := v i (by omega)
    have nk : (nxt ((nxt : Fin m → Fin m)^[i] (⟨1, by omega⟩ : Fin m))).val = 2 + i := by
      change (((nxt : Fin m → Fin m)^[i] (⟨1, by omega⟩ : Fin m)).val + 1) % m = _
      rw [vi, Nat.mod_eq_of_lt (show 1 + i + 1 < m by omega)]
      omega
    apply indep_of_avoid <;> intro h <;> have := congrArg Fin.val h <;> omega
  have n0 : (nxt (⟨0, by omega⟩ : Fin m)).val = 1 := by
    change (0 + 1) % m = 1
    exact Nat.mod_eq_of_lt (by omega)
  have i0 : (eight hm hn).Indep (.inl (⟨0, by omega⟩ : Fin m)) (.inl x) := by
    apply indep_of_avoid <;> intro h <;> have := congrArg Fin.val h <;>
      (try simp only at this) <;> omega
  have c := hubClose_left hm hn P hK hB x hx2 hx1 ⟨0, by omega⟩ (Or.inl rfl) t ht
  simp only [vtxPot_transfer P Q hs hl x hxh, vtxDesc_transfer P Q hs hl x hxh,
    edgeDesc_transfer P Q hs hl x hxh] at c
  have e4 : (∑ i ∈ Finset.range (x.val - 2),
        edgeArc P x (nxt^[i] (⟨1, by omega⟩ : Fin m)) (hubEnd P x t)) =
      ∑ i ∈ Finset.range (x.val - 2),
        arcGap Q x (nxt^[i] (⟨1, by omega⟩ : Fin m)) (gapA P x t) :=
    Finset.sum_congr rfl (fun i hi => edgeArc_gap P Q hs hl x hxh _ (hind i hi) t)
  rw [e4, prec_hubEnd_gap P Q hs hl x hxh _ i0 _ t] at c
  unfold rowL
  linarith


section Pentagram

/-- The glued pattern with the doubled pentagram on both cycles of `C₁₀ ∨ C₁₀`; the closed forms
read only its A data. -/
def pentaGlue : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)) :=
  glue (by norm_num) (by norm_num) EvenTouch.P10 EvenTouch.P10

/-- **The closing constraints of the row of `B₀`** on the doubled pentagram: `bef k x` says that
`A_k` comes before `A_x` along `B₀`, `σ k` is `sgn(B₀, A_k)` and `g x` the gap of the B-block
along `A_x`; the side of `E(B₀, a₀)` along `A_x` is `[σ x = 1]`. -/
def RowClose (bef : Fin 10 → Fin 10 → Bool) (σ : Fin 10 → ℤ) (g : Fin 10 → ℕ) : Prop :=
  (∀ x : Fin 10, x.val ≠ 0 → x.val + 3 ≤ 10 →
      -(∑ i ∈ Finset.range (10 - 2 - x.val),
          if bef (nxt^[i] (nxt x)) x then σ (nxt^[i] (nxt x)) else 0) =
        rowR pentaGlue x (g x) (if σ x = 1 then 1 else 0)) ∧
  (∀ x : Fin 10, 2 ≤ x.val → (nxt x).val ≠ 0 →
      -(∑ i ∈ Finset.range (x.val - 1),
          if bef (nxt^[i] (⟨1, by norm_num⟩ : Fin 10)) x then
            σ (nxt^[i] (⟨1, by norm_num⟩ : Fin 10)) else 0) =
        rowL pentaGlue x (g x) (if σ x = 1 then 1 else 0))

theorem epsIn_hubFirst (hm : 3 ≤ m) (hn : 3 ≤ n) :
    epsIn (eight hm hn) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = -1 := by
  unfold epsIn
  rw [if_neg (hd_hubFirst hm hn)]

/-- The leg term of an A-edge off the hub against `B₀` is its sign when it comes before the cut
along `B₀`. -/
theorem legTerm_hubFirst (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) (k : Fin m) (hk : ¬ AtHub k) :
    legTerm P x ⟨0, by omega⟩ k =
      if P.lt (.inr ⟨0, by omega⟩) (.inl k) (.inl x) then P.sgn (.inr ⟨0, by omega⟩) (.inl k)
      else 0 := by
  have i0 : (eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hx h.1)
  have ik : (eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inl k) :=
    (indep_rl _ _).mpr (fun h => hk h.1)
  have m0 : MeetsLeg P (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) (.inl k) ↔
      P.lt (.inr ⟨0, by omega⟩) (.inl k) (.inl x) = true := by
    unfold MeetsLeg
    constructor
    · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd i0 h
      · exact h
      · exact absurd h.symm (hd_hubFirst hm hn)
    · intro h
      exact Or.inr (Or.inl ⟨(tl_hubFirst hm hn).symm, h⟩)
  unfold legTerm
  by_cases hl : P.lt (.inr ⟨0, by omega⟩) (.inl k) (.inl x) = true
  · rw [if_pos ⟨ik, m0.mpr hl⟩, if_pos hl]
  · rw [if_neg (fun h => hl (m0.mp h.2)), if_neg hl]

/-- The leg end of `B₀` at the hub is on the left of a cut off the hub exactly when
`sgn(B₀, A_x) = 1`. -/
theorem leftBit_hubFirst (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) :
    leftBit (hubEnd P x ⟨0, by omega⟩) =
      if P.sgn (.inr ⟨0, by omega⟩) (.inl x) = 1 then 1 else 0 := by
  have i0 : (eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hx h.1)
  have d0 : decide ((Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) =
      (eight hm hn).tl (.inr ⟨0, by omega⟩)) = true :=
    decide_eq_true (tl_hubFirst hm hn).symm
  unfold hubEnd legEnd
  rw [if_pos i0, d0]
  by_cases hs : P.sgn (.inr ⟨0, by omega⟩) (.inl x) = 1 <;> simp [hs, leftBit]

/-- **Every block pattern with (K2) and the doubled pentagram on `A` meets the closing constraints
of its row of `B₀`.** -/
theorem rowClose_of_pattern (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hs : ∀ i j : Fin 10, (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep
      (.inl i) (.inl j) → P.sgn (.inl i) (.inl j) = EvenTouch.P10.sgn i j)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k) :
    RowClose (fun k x => P.lt (.inr ⟨0, by norm_num⟩) (.inl k) (.inl x))
      (fun k => P.sgn (.inr ⟨0, by norm_num⟩) (.inl k)) (fun x => gapA P x ⟨0, by norm_num⟩) := by
  have hs' : ∀ i j : Fin 10, (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep
      (.inl i) (.inl j) → P.sgn (.inl i) (.inl j) = pentaGlue.sgn (.inl i) (.inl j) :=
    fun i j h => hs i j h
  have hl' : ∀ i j k : Fin 10,
      P.lt (.inl i) (.inl j) (.inl k) = pentaGlue.lt (.inl i) (.inl j) (.inl k) :=
    fun i j k => hl i j k
  refine ⟨fun x hx0 hx3 => ?_, fun x hx2 hx1 => ?_⟩
  · have nx : (nxt x).val = x.val + 1 := by
      change (x.val + 1) % 10 = _
      exact Nat.mod_eq_of_lt (by omega)
    have hxh : ¬ AtHub x := by
      unfold AtHub
      omega
    have h := hubRow_right (by norm_num) (by norm_num) P pentaGlue hK hB hs' hl' x hx0 hx3
      ⟨0, by norm_num⟩ (Or.inl rfl)
    rw [epsIn_hubFirst, leftBit_hubFirst _ _ P x hxh] at h
    have e : (∑ i ∈ Finset.range (10 - 2 - x.val), legTerm P x ⟨0, by norm_num⟩
          (nxt^[i] (nxt x))) =
        ∑ i ∈ Finset.range (10 - 2 - x.val),
          if P.lt (.inr ⟨0, by norm_num⟩) (.inl (nxt^[i] (nxt x))) (.inl x) then
            P.sgn (.inr ⟨0, by norm_num⟩) (.inl (nxt^[i] (nxt x))) else 0 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      have vi : ((nxt : Fin 10 → Fin 10)^[i] (nxt x)).val = x.val + 1 + i := by
        rw [nxt_iterate_val, nx]
        exact Nat.mod_eq_of_lt (by omega)
      have vn : (nxt ((nxt : Fin 10 → Fin 10)^[i] (nxt x))).val = x.val + 2 + i := by
        change (((nxt : Fin 10 → Fin 10)^[i] (nxt x)).val + 1) % 10 = _
        rw [vi, Nat.mod_eq_of_lt (show x.val + 1 + i + 1 < 10 by omega)]
        omega
      have hk : ¬ AtHub ((nxt : Fin 10 → Fin 10)^[i] (nxt x)) := by
        unfold AtHub
        omega
      exact legTerm_hubFirst _ _ P x hxh _ hk
    rw [e] at h
    simp only at h ⊢
    linarith
  · have nx := nxt_val_succ hx1
    have hxh : ¬ AtHub x := by
      unfold AtHub
      omega
    have h := hubRow_left (by norm_num) (by norm_num) P pentaGlue hK hB hs' hl' x hx2 hx1
      ⟨0, by norm_num⟩ (Or.inl rfl)
    rw [epsIn_hubFirst, leftBit_hubFirst _ _ P x hxh] at h
    have e : (∑ i ∈ Finset.range (x.val - 1), legTerm P x ⟨0, by norm_num⟩
          (nxt^[i] (⟨1, by norm_num⟩ : Fin 10))) =
        ∑ i ∈ Finset.range (x.val - 1),
          if P.lt (.inr ⟨0, by norm_num⟩) (.inl (nxt^[i] (⟨1, by norm_num⟩ : Fin 10))) (.inl x)
          then P.sgn (.inr ⟨0, by norm_num⟩) (.inl (nxt^[i] (⟨1, by norm_num⟩ : Fin 10)))
          else 0 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      have vi : ((nxt : Fin 10 → Fin 10)^[i] (⟨1, by norm_num⟩ : Fin 10)).val = 1 + i := by
        rw [nxt_iterate_val]
        exact Nat.mod_eq_of_lt (by simp only; omega)
      have vn : (nxt ((nxt : Fin 10 → Fin 10)^[i] (⟨1, by norm_num⟩ : Fin 10))).val = 2 + i := by
        change (((nxt : Fin 10 → Fin 10)^[i] (⟨1, by norm_num⟩ : Fin 10)).val + 1) % 10 = _
        rw [vi, Nat.mod_eq_of_lt (show 1 + i + 1 < 10 by omega)]
        omega
      have hk : ¬ AtHub ((nxt : Fin 10 → Fin 10)^[i] (⟨1, by norm_num⟩ : Fin 10)) := by
        unfold AtHub
        omega
      exact legTerm_hubFirst _ _ P x hxh _ hk
    rw [e] at h
    simp only at h ⊢
    linarith

/-- **The closed form of the right closing equation on the doubled pentagram**, as the list of its
values over the gaps `g = 0, …, 7` of `A_x`, `x = 1, …, 7`, for `s = 1` (the hub leg end of `B_t`
on the left) and `s = 0` (on the right). -/
theorem rowR_table :
    (List.range 8).map (fun g => rowR pentaGlue 1 g 1) = [-1, 0, -1, 0, 1, 0, 0, 1] ∧
    (List.range 8).map (fun g => rowR pentaGlue 1 g 0) = [-1, 0, -1, 0, 1, 0, -1, 0] ∧
    (List.range 8).map (fun g => rowR pentaGlue 2 g 1) = [0, -1, 0, 1, 2, 2, 1, 0] ∧
    (List.range 8).map (fun g => rowR pentaGlue 2 g 0) = [0, -1, 0, 0, 1, 1, 0, -1] ∧
    (List.range 8).map (fun g => rowR pentaGlue 3 g 1) = [-1, 0, -1, 0, 0, -1, -1, 0] ∧
    (List.range 8).map (fun g => rowR pentaGlue 3 g 0) = [-1, 0, -1, 0, 0, -1, -1, -1] ∧
    (List.range 8).map (fun g => rowR pentaGlue 4 g 1) = [-1, -1, 0, 0, 1, 1, 0, 0] ∧
    (List.range 8).map (fun g => rowR pentaGlue 4 g 0) = [-1, -2, -1, -1, 0, 0, -1, -1] ∧
    (List.range 8).map (fun g => rowR pentaGlue 5 g 1) = [0, 0, 0, 1, 1, 0, 0, 0] ∧
    (List.range 8).map (fun g => rowR pentaGlue 5 g 0) = [0, 0, -1, 0, 0, -1, -1, -1] ∧
    (List.range 8).map (fun g => rowR pentaGlue 6 g 1) = [0, 0, 0, 0, 1, 1, 1, 1] ∧
    (List.range 8).map (fun g => rowR pentaGlue 6 g 0) = [0, 0, 0, 0, 1, 1, 0, 0] ∧
    (List.range 8).map (fun g => rowR pentaGlue 7 g 1) = [0, 0, 0, 1, 1, 1, 1, 1] ∧
    (List.range 8).map (fun g => rowR pentaGlue 7 g 0) = [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- **The closed form of the left closing equation on the doubled pentagram**, `x = 2, …, 8`. -/
theorem rowL_table :
    (List.range 8).map (fun g => rowL pentaGlue 2 g 1) = [1, 1, 1, 1, 1, 0, 0, 0] ∧
    (List.range 8).map (fun g => rowL pentaGlue 2 g 0) = [0, 0, 0, 0, 0, 0, 0, 0] ∧
    (List.range 8).map (fun g => rowL pentaGlue 3 g 1) = [1, 1, 1, 1, 1, 1, 0, 0] ∧
    (List.range 8).map (fun g => rowL pentaGlue 3 g 0) = [0, 0, 0, 0, 1, 1, 0, 0] ∧
    (List.range 8).map (fun g => rowL pentaGlue 4 g 1) = [1, 1, 1, 2, 2, 1, 1, 0] ∧
    (List.range 8).map (fun g => rowL pentaGlue 4 g 0) = [0, 0, 0, 1, 1, 0, 0, 0] ∧
    (List.range 8).map (fun g => rowL pentaGlue 5 g 1) = [0, 0, 0, 0, 1, 1, 0, 1] ∧
    (List.range 8).map (fun g => rowL pentaGlue 5 g 0) = [-1, 0, 0, 0, 1, 1, 0, 1] ∧
    (List.range 8).map (fun g => rowL pentaGlue 6 g 1) = [1, 0, 0, 1, 1, 0, 0, -1] ∧
    (List.range 8).map (fun g => rowL pentaGlue 6 g 0) = [0, -1, 0, 1, 1, 0, 0, -1] ∧
    (List.range 8).map (fun g => rowL pentaGlue 7 g 1) = [0, 1, 0, 0, 1, 0, -1, 0] ∧
    (List.range 8).map (fun g => rowL pentaGlue 7 g 0) = [-1, 0, -1, -1, 0, 0, -1, 0] ∧
    (List.range 8).map (fun g => rowL pentaGlue 8 g 1) = [1, 0, 1, 2, 2, 1, 0, -1] ∧
    (List.range 8).map (fun g => rowL pentaGlue 8 g 0) = [0, -1, 0, 1, 2, 1, 0, -1] := by
  decide +kernel

/-- The gaps of the ascending row along `A_1, …, A_8`. -/
def rowGap : Fin 10 → ℕ := ![0, 1, 0, 1, 2, 1, 0, 1, 0, 0]

/-- **The closing constraints of one hub row have a solution on the doubled pentagram**: the row
with `A_1, …, A_8` in increasing order along `B₀`, `sgn(B₀, A_k) = (-1)^k`, and the gaps
`rowGap` meets all fourteen (one fixed row, evaluated by `decide`). -/
theorem rowClose_ascending :
    RowClose (fun k x => decide (k.val < x.val)) (fun k => (-1) ^ k.val) rowGap := by
  unfold RowClose
  decide +kernel

end Pentagram

end ConwayThrackle.Gen.EightHub
