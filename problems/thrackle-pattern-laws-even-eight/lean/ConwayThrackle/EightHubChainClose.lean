import ConwayThrackle.EightHubSegment

set_option autoImplicit false

/-!
# The place chain derived from the hub: closed form and the two closing equations

Cut `A_x` off the hub, hub B-edges `B_{t₀}`, `B_{t₁}`, their leg ends `X_t = E(B_t, a₀)`
along `A_x` (`hubEnd`), the arc difference `ζ(E) = [E ≺ X_{t₁}] - [E ≺ X_{t₀}]` (`zeta`) and the
side difference `σ_x = [X_{t₀} left] - [X_{t₁} left]` (`hubSide`).

**Edge arcs at the block point** (`edgeArc_hub`). On a cut whose B-crossings form one block, the
two hub leg ends sit at the place of the block; the two ends of one crossing edge split the
circle of leg ends alike from both sides (`edgeArc_side`), so every edge arc holds `X_{t₀}`
exactly when it holds `X_{t₁}`.

**ζ in closed form.** For a side end of `A_k` independent of the cut,
`ζ = σ_x [B_{t₀} <_{A_x} A_k]` (`zeta_side`); `ζ(cornerY) = σ_x` (`zeta_cornerY`),
`ζ(cornerX) = 0` (`zeta_cornerX`).

**Chain over a segment** (`chain_segment`). Summing `placeChain` over a segment
`a_s, …, a_{s+L}` that avoids the hub and the ends of the cut, every inner edge enters whole and
the vertex arcs telescope:
`[bit in] c_{s-1} + Σ_{i<L} c_{s+i} + [bit out] c_{s+L}`
`= ζ(E(A_{s-1}, a_s)) - ζ(E(A_{s+L}, a_{s+L}))`.

**Starting at the hub** (`chain_fromHub`, `chain_toHub`). A hub A-edge has `c = 0`, so from the
hub the chain sum up to `A_k` with the place bit of `A_k` is `σ_x [B <_{A_x} A_0] - ζ(E(A_k, a_k))`:
where `c_k ≠ 0` the bit `Π(k, x)` is forced, with no recursion left.

**Closing equations** (`chainClose_left`, `chainClose_right`). The edges `A_{x-1}`, `A_{x+1}`
next to the cut enter whole:
`Σ_{j=1}^{x-1} c_j = σ_x [B <_{A_x} A_0]` and `Σ_{j=x+1}^{m-2} c_j = σ_x (1 - [B <_{A_x} A_{m-1}])`.

Every size `m, n ≥ 3`; no parity and no sign pattern is assumed. No decide sites.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self prv_val)

variable {m n : ℕ}

/-- The leg end of the hub B-edge `B_t` at `a₀` along the cut `A_x`. -/
def hubEnd {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m) (t : Fin n) :
    LegEnd (Fin m ⊕ Fin n) :=
  legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩)

/-- The arc difference of a leg end `E` at the two hub leg ends: `[E ≺ X_{t₁}] - [E ≺ X_{t₀}]`. -/
def zeta {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m) (t₀ t₁ : Fin n)
    (E : LegEnd (Fin m ⊕ Fin n)) : ℤ :=
  (if prec P (.inl x) E (hubEnd P x t₁) then 1 else 0) -
    (if prec P (.inl x) E (hubEnd P x t₀) then 1 else 0)

/-- The side difference of the two hub leg ends: `[X_{t₀} left] - [X_{t₁} left]`. -/
def hubSide {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m) (t₀ t₁ : Fin n) :
    ℤ :=
  leftBit (hubEnd P x t₀) - leftBit (hubEnd P x t₁)

theorem nxt_iterate_val (s : Fin m) (i : ℕ) :
    ((nxt : Fin m → Fin m)^[i] s).val = (s.val + i) % m := by
  induction i with
  | zero => simp [Nat.mod_eq_of_lt s.isLt]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change (((nxt : Fin m → Fin m)^[i] s).val + 1) % m = _
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

theorem nxt_val_succ {x : Fin m} (h : (nxt x).val ≠ 0) : (nxt x).val = x.val + 1 := by
  have e : (nxt x).val = (x.val + 1) % m := rfl
  have hx := x.isLt
  by_cases hlt : x.val + 1 < m
  · rw [e, Nat.mod_eq_of_lt hlt]
  · have h1 : x.val + 1 = m := by omega
    rw [e, h1, Nat.mod_self] at h
    exact absurd rfl h

/-- A leg end of an edge independent of the cut lies on a side. -/
theorem legEnd_sideOf {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}
    (P : Pattern G) {r e : E} (z : V) (h : G.Indep e r) :
    legEnd P r e z = .left e ∨ legEnd P r e z = .right e := by
  unfold legEnd
  rw [if_pos h]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A hub leg end lies on a side of a cut off the hub. -/
theorem hubEnd_side {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) (t : Fin n) :
    hubEnd P x t = .left (.inr t) ∨ hubEnd P x t = .right (.inr t) :=
  legEnd_sideOf P _ ((indep_rl _ _).mpr (fun h => hx h.1))

/-- The two ends of one crossing edge split the leg ends alike from both sides of the cut. -/
theorem edgeArc_side {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x k : Fin m)
    (i : (eight hm hn).Indep (.inl k) (.inl x)) (c : Fin m ⊕ Fin n) :
    edgeArc P x k (.left c) = edgeArc P x k (.right c) := by
  have h := legEnd_tail_head P i
  change (legEnd P (.inl x) (.inl k) (.inl k) = .left (.inl k) ∧
      legEnd P (.inl x) (.inl k) (.inl (nxt k)) = .right (.inl k)) ∨
    (legEnd P (.inl x) (.inl k) (.inl k) = .right (.inl k) ∧
      legEnd P (.inl x) (.inl k) (.inl (nxt k)) = .left (.inl k)) at h
  unfold edgeArc
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, (between_sidePair P (.inl x) (.inl k) c).1]
  · rw [h1, h2, (between_sidePair P (.inl x) (.inl k) c).2]

/-- Along a block cut any two B-edges sit at one point against the edge arc of `A_k`. -/
theorem edgeArc_blockPt {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx : ¬ AtHub x) (k : Fin m) (s t : Fin n) :
    edgeArc P x k (.left (.inr s)) = edgeArc P x k (.left (.inr t)) := by
  have iS : (eight hm hn).Indep (.inl x) (.inr s) := (indep_lr _ _).mpr (fun h => hx h.1)
  have iT : (eight hm hn).Indep (.inl x) (.inr t) := (indep_lr _ _).mpr (fun h => hx h.1)
  have key : ∀ (w a : Fin m ⊕ Fin n),
      (legEnd P (.inl x) (.inl k) w = .left a ∨ legEnd P (.inl x) (.inl k) w = .right a) →
      P.lt (.inl x) (.inr s) a = P.lt (.inl x) (.inr t) a ∧
        P.lt (.inl x) a (.inr s) = P.lt (.inl x) a (.inr t) := by
    intro w a ha
    obtain ⟨rfl, hi⟩ := legEnd_side_inv P _ _ _ a ha
    have hi' : (eight hm hn).Indep (.inl x) (.inl k) := indep_comm.mp hi
    exact ⟨block_side P hB ⟨x, rfl⟩ ⟨s, rfl⟩ ⟨t, rfl⟩ ⟨k, rfl⟩ iS iT hi' (by simp) (by simp),
      block_side' P hB ⟨x, rfl⟩ ⟨s, rfl⟩ ⟨t, rfl⟩ ⟨k, rfl⟩ iS iT hi' (by simp) (by simp)⟩
  have b := between_samePoint P (.inl x) (.inr s) (.inr t) _ _ (key (.inl k)) (key (.inl (nxt k)))
  unfold edgeArc
  rw [b.1]

/-- **Edge arcs at the block point.** On a block cut every edge arc of an A-edge independent of
the cut holds the two hub leg ends together or not at all. -/
theorem edgeArc_hub {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx : ¬ AtHub x) (k : Fin m)
    (i : (eight hm hn).Indep (.inl k) (.inl x)) (t₀ t₁ : Fin n) :
    edgeArc P x k (hubEnd P x t₀) = edgeArc P x k (hubEnd P x t₁) := by
  have e : ∀ t : Fin n, edgeArc P x k (hubEnd P x t) = edgeArc P x k (.left (.inr t)) := by
    intro t
    rcases hubEnd_side P x hx t with h | h
    · rw [h]
    · rw [h, edgeArc_side P x k i]
  rw [e t₀, e t₁, edgeArc_blockPt P hB x hx k t₀ t₁]

/-- **ζ of a side end.** For a side end of `A_k` independent of the cut,
`ζ = σ_x [B_{t₀} <_{A_x} A_k]`. -/
theorem zeta_side {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx : ¬ AtHub x) (k : Fin m)
    (i : (eight hm hn).Indep (.inl k) (.inl x)) (t₀ t₁ : Fin n) (E : LegEnd (Fin m ⊕ Fin n))
    (hE : E = .left (.inl k) ∨ E = .right (.inl k)) :
    zeta P x t₀ t₁ E =
      hubSide P x t₀ t₁ * (if P.lt (.inl x) (.inr t₀) (.inl k) then 1 else 0) := by
  have i' : (eight hm hn).Indep (.inl x) (.inl k) := indep_comm.mp i
  have iS : (eight hm hn).Indep (.inl x) (.inr t₀) := (indep_lr _ _).mpr (fun h => hx h.1)
  have iT : (eight hm hn).Indep (.inl x) (.inr t₁) := (indep_lr _ _).mpr (fun h => hx h.1)
  have g1 : P.lt (.inl x) (.inr t₁) (.inl k) = P.lt (.inl x) (.inr t₀) (.inl k) :=
    block_side P hB ⟨x, rfl⟩ ⟨t₁, rfl⟩ ⟨t₀, rfl⟩ ⟨k, rfl⟩ iT iS i' (by simp) (by simp)
  have f0 : P.lt (.inl x) (.inl k) (.inr t₀) = !P.lt (.inl x) (.inr t₀) (.inl k) :=
    lt_flip P iS i' (by simp)
  have f1 : P.lt (.inl x) (.inl k) (.inr t₁) = !P.lt (.inl x) (.inr t₀) (.inl k) := by
    rw [lt_flip P iT i' (by simp), g1]
  unfold zeta hubSide
  rcases hubEnd_side P x hx t₀ with h0 | h0 <;> rcases hubEnd_side P x hx t₁ with h1 | h1 <;>
    rcases hE with rfl | rfl <;> rw [h0, h1] <;>
    cases hu : P.lt (.inl x) (.inr t₀) (.inl k) <;> simp [prec, block, leftBit, f0, f1, g1, hu]

/-- **ζ of the corner `y`**: `σ_x`. -/
theorem zeta_cornerY {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) (t₀ t₁ : Fin n) (e : Fin m ⊕ Fin n) :
    zeta P x t₀ t₁ (.cornerY e) = hubSide P x t₀ t₁ := by
  unfold zeta hubSide
  rcases hubEnd_side P x hx t₀ with h0 | h0 <;> rcases hubEnd_side P x hx t₁ with h1 | h1 <;>
    rw [h0, h1] <;> simp [prec, block, leftBit]

/-- **ζ of the corner `x`**: `0`. -/
theorem zeta_cornerX {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) (t₀ t₁ : Fin n) (e : Fin m ⊕ Fin n) :
    zeta P x t₀ t₁ (.cornerX e) = 0 := by
  unfold zeta
  rcases hubEnd_side P x hx t₀ with h0 | h0 <;> rcases hubEnd_side P x hx t₁ with h1 | h1 <;>
    rw [h0, h1] <;> simp [prec, block]

/-- **The chain over a segment.** On a block pattern with (K2), cut `A_x` off the hub, hub
B-edges `B_{t₀}`, `B_{t₁}` and a segment `a_s, …, a_{s+L}` avoiding the hub and the ends of the
cut: the chain coefficients of the edge entering `a_s` (with its bit), of the inner edges (whole)
and of the edge leaving `a_{s+L}` (with its bit) add to the difference of the ζ of the two end
leg ends. -/
theorem chain_segment (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (t₀ t₁ : Fin n) (h₀ : AtHub t₀) (h₁ : AtHub t₁) (s : Fin m) (L : ℕ)
    (hseg : ∀ i ≤ L, (nxt^[i] s).val ≠ 0 ∧ nxt^[i] s ≠ x ∧ nxt^[i] s ≠ nxt x) :
    (if ¬ (eight hm hn).Indep (.inl (prv s)) (.inl x) ∨ omg_Pi P (prv s) x = false then
        chainCoef P x t₀ t₁ (prv s) else 0) +
      (∑ i ∈ Finset.range L, chainCoef P x t₀ t₁ (nxt^[i] s)) +
      (if ¬ (eight hm hn).Indep (.inl (nxt^[L] s)) (.inl x) ∨ omg_Pi P (nxt^[L] s) x = true
        then chainCoef P x t₀ t₁ (nxt^[L] s) else 0) =
    zeta P x t₀ t₁ (legEnd P (.inl x) (.inl (prv s)) (.inl s)) -
      zeta P x t₀ t₁ (legEnd P (.inl x) (.inl (nxt^[L] s)) (.inl (nxt^[L] s))) := by
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have e₀ := hubSame_segment hm hn P hK hB x hx0 hx1 ⟨0, by omega⟩ (Or.inl rfl) t₀ h₀ s L hseg
  have e₁ := hubSame_segment hm hn P hK hB x hx0 hx1 ⟨0, by omega⟩ (Or.inl rfl) t₁ h₁ s L hseg
  have hA : (∑ i ∈ Finset.range L, edgeArc P x (nxt^[i] s) (hubEnd P x t₀)) =
      ∑ i ∈ Finset.range L, edgeArc P x (nxt^[i] s) (hubEnd P x t₁) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i < L := Finset.mem_range.mp hi
    obtain ⟨-, a, b⟩ := hseg i hi'.le
    obtain ⟨-, c, d⟩ := hseg (i + 1) (by omega)
    rw [Function.iterate_succ_apply'] at c d
    exact edgeArc_hub P hB x hxh _ (indep_of_avoid a b c d) t₀ t₁
  have hc : (∑ i ∈ Finset.range L, chainCoef P x t₀ t₁ (nxt^[i] s)) =
      epsIn (eight hm hn) (.inr t₀) (.inl ⟨0, by omega⟩) *
          (∑ i ∈ Finset.range L, legTerm P x t₀ (nxt^[i] s)) -
        epsIn (eight hm hn) (.inr t₁) (.inl ⟨0, by omega⟩) *
          (∑ i ∈ Finset.range L, legTerm P x t₁ (nxt^[i] s)) := by
    unfold chainCoef
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  unfold hubEnd at hA
  unfold zeta hubEnd
  rw [hc]
  rw [placeIn_eq P x t₀ s, placeOut_eq P x t₀ (nxt^[L] s)] at e₀
  rw [placeIn_eq P x t₁ s, placeOut_eq P x t₁ (nxt^[L] s)] at e₁
  unfold chainCoef
  split_ifs at e₀ e₁ ⊢ <;> linear_combination e₁ - e₀ + hA

/-- A hub A-edge has chain coefficient `0`. -/
theorem chainCoef_hub {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m)
    {t₀ t₁ : Fin n} {k : Fin m} (hk : AtHub k) (h₀ : AtHub t₀) (h₁ : AtHub t₁) :
    chainCoef P x t₀ t₁ k = 0 := by
  unfold chainCoef
  rw [legTerm_hub P x hk h₀, legTerm_hub P x hk h₁]
  ring

/-- **Starting at the hub.** A segment that starts next to the hub (`A_{s-1}` a hub edge): the
chain sum up to the last edge, with its place bit, is `σ_x [B <_{A_x} A_{s-1}] - ζ` of the last
leg end; where the last coefficient is not `0` its place bit is forced. -/
theorem chain_fromHub (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (t₀ t₁ : Fin n) (h₀ : AtHub t₀) (h₁ : AtHub t₁) (s : Fin m) (L : ℕ)
    (hseg : ∀ i ≤ L, (nxt^[i] s).val ≠ 0 ∧ nxt^[i] s ≠ x ∧ nxt^[i] s ≠ nxt x)
    (hs : (prv s).val = 0) :
    (∑ i ∈ Finset.range L, chainCoef P x t₀ t₁ (nxt^[i] s)) +
      (if ¬ (eight hm hn).Indep (.inl (nxt^[L] s)) (.inl x) ∨ omg_Pi P (nxt^[L] s) x = true
        then chainCoef P x t₀ t₁ (nxt^[L] s) else 0) =
    hubSide P x t₀ t₁ * (if P.lt (.inl x) (.inr t₀) (.inl (prv s)) then 1 else 0) -
      zeta P x t₀ t₁ (legEnd P (.inl x) (.inl (nxt^[L] s)) (.inl (nxt^[L] s))) := by
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have c := chain_segment hm hn P hK hB x hx0 hx1 t₀ t₁ h₀ h₁ s L hseg
  rw [chainCoef_hub P x (Or.inl hs) h₀ h₁, ite_self, zero_add] at c
  obtain ⟨a0, a1, a2⟩ := hseg 0 (Nat.zero_le _)
  simp only [Function.iterate_zero, id] at a0 a1 a2
  have ip : (eight hm hn).Indep (.inl (prv s)) (.inl x) := by
    refine indep_of_avoid ?_ ?_ ?_ ?_
    · intro h
      exact hx0 (h ▸ hs)
    · intro h
      exact hx1 (h ▸ hs)
    · rw [nxt_prv]
      exact a1
    · rw [nxt_prv]
      exact a2
  rw [c, zeta_side P hB x hxh (prv s) ip t₀ t₁ _ (legEnd_sideOf P _ ip)]

/-- **Ending at the hub.** A segment that ends next to the hub (`A_{s+L}` a hub edge): the
chain sum from the first edge, with its place bit, is `ζ` of the first leg end minus
`σ_x [B <_{A_x} A_{s+L}]`. -/
theorem chain_toHub (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (t₀ t₁ : Fin n) (h₀ : AtHub t₀) (h₁ : AtHub t₁) (s : Fin m) (L : ℕ)
    (hseg : ∀ i ≤ L, (nxt^[i] s).val ≠ 0 ∧ nxt^[i] s ≠ x ∧ nxt^[i] s ≠ nxt x)
    (hL : (nxt (nxt^[L] s)).val = 0) :
    (if ¬ (eight hm hn).Indep (.inl (prv s)) (.inl x) ∨ omg_Pi P (prv s) x = false then
        chainCoef P x t₀ t₁ (prv s) else 0) +
      (∑ i ∈ Finset.range L, chainCoef P x t₀ t₁ (nxt^[i] s)) =
    zeta P x t₀ t₁ (legEnd P (.inl x) (.inl (prv s)) (.inl s)) -
      hubSide P x t₀ t₁ * (if P.lt (.inl x) (.inr t₀) (.inl (nxt^[L] s)) then 1 else 0) := by
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have c := chain_segment hm hn P hK hB x hx0 hx1 t₀ t₁ h₀ h₁ s L hseg
  rw [chainCoef_hub P x (Or.inr hL) h₀ h₁, ite_self, add_zero] at c
  obtain ⟨-, a1, a2⟩ := hseg L le_rfl
  have ie : (eight hm hn).Indep (.inl (nxt^[L] s)) (.inl x) := by
    refine indep_of_avoid a1 a2 ?_ ?_
    · intro h
      exact hx0 (h ▸ hL)
    · intro h
      exact hx1 (h ▸ hL)
  rw [c, zeta_side P hB x hxh (nxt^[L] s) ie t₀ t₁ _ (legEnd_sideOf P _ ie)]

/-- **Left closing equation.** For a cut `A_x` with `2 ≤ x` off the hub, the chain coefficients
of `A_1, …, A_{x-1}` add to `σ_x [B_{t₀} <_{A_x} A_0]`. -/
theorem chainClose_left (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx2 : 2 ≤ x.val) (hx1 : (nxt x).val ≠ 0)
    (t₀ t₁ : Fin n) (h₀ : AtHub t₀) (h₁ : AtHub t₁) :
    (∑ i ∈ Finset.range (x.val - 1), chainCoef P x t₀ t₁ (nxt^[i] (⟨1, by omega⟩ : Fin m))) =
      hubSide P x t₀ t₁ *
        (if P.lt (.inl x) (.inr t₀) (.inl ⟨0, by omega⟩) then 1 else 0) := by
  have hx0 : x.val ≠ 0 := by omega
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have nx := nxt_val_succ hx1
  have v : ∀ i, i ≤ x.val - 2 →
      ((nxt : Fin m → Fin m)^[i] (⟨1, by omega⟩ : Fin m)).val = 1 + i := by
    intro i hi
    rw [nxt_iterate_val]
    exact Nat.mod_eq_of_lt (by simp only; omega)
  have hseg : ∀ i ≤ x.val - 2, ((nxt : Fin m → Fin m)^[i] (⟨1, by omega⟩ : Fin m)).val ≠ 0 ∧
      (nxt : Fin m → Fin m)^[i] ⟨1, by omega⟩ ≠ x ∧
      (nxt : Fin m → Fin m)^[i] ⟨1, by omega⟩ ≠ nxt x := by
    intro i hi
    have vi := v i hi
    refine ⟨by omega, fun h => ?_, fun h => ?_⟩
    · have := congrArg Fin.val h
      omega
    · have := congrArg Fin.val h
      omega
  have hp : (prv (⟨1, by omega⟩ : Fin m)).val = 0 := by
    rw [prv_val]
    simp
  have hend : (nxt : Fin m → Fin m)^[x.val - 2] (⟨1, by omega⟩ : Fin m) = prv x := by
    apply Fin.ext
    rw [v _ le_rfl, prv_val, if_neg hx0]
    omega
  have c := chain_fromHub hm hn P hK hB x hx0 hx1 t₀ t₁ h₀ h₁ ⟨1, by omega⟩ (x.val - 2) hseg hp
  have ni : ¬ (eight hm hn).Indep (.inl (prv x)) (.inl x) := by
    intro h
    exact h.2.2.2.1 (by
      change (Sum.inl (nxt (prv x)) : Fin m ⊕ Fin n) = Sum.inl x
      rw [nxt_prv])
  have cx : legEnd P (.inl x) (.inl (prv x)) (.inl (prv x)) = .cornerX (.inl (prv x)) := by
    unfold legEnd
    rw [if_neg ni, if_neg]
    rintro (h | h)
    · change (Sum.inl (nxt x) : Fin m ⊕ Fin n) = Sum.inl (prv x) at h
      have h' := congrArg nxt (Sum.inl.inj h)
      rw [nxt_prv] at h'
      exact nxt_nxt_ne hm x h'
    · change (Sum.inl (nxt x) : Fin m ⊕ Fin n) = Sum.inl (nxt (prv x)) at h
      rw [nxt_prv] at h
      exact nxt_ne_self (by omega) x (Sum.inl.inj h)
  have p0 : prv (⟨1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hp
  rw [hend, if_pos (Or.inl ni), cx, zeta_cornerX P x hxh, sub_zero, p0] at c
  have hL1 : x.val - 1 = (x.val - 2) + 1 := by omega
  rw [hL1, Finset.sum_range_succ, hend]
  exact c

/-- **Right closing equation.** For a cut `A_x` off the hub with `x + 3 ≤ m`, the chain
coefficients of `A_{x+1}, …, A_{m-2}` add to `σ_x (1 - [B_{t₀} <_{A_x} A_{m-1}])`. -/
theorem chainClose_right (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx3 : x.val + 3 ≤ m)
    (t₀ t₁ : Fin n) (h₀ : AtHub t₀) (h₁ : AtHub t₁) :
    (∑ i ∈ Finset.range (m - 2 - x.val), chainCoef P x t₀ t₁ (nxt^[i] (nxt x))) =
      hubSide P x t₀ t₁ *
        (1 - if P.lt (.inl x) (.inr t₀) (.inl ⟨m - 1, by omega⟩) then 1 else 0) := by
  have nx : (nxt x).val = x.val + 1 := by
    change (x.val + 1) % m = _
    exact Nat.mod_eq_of_lt (by omega)
  have hx1 : (nxt x).val ≠ 0 := by omega
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have v : ∀ i, i ≤ m - 3 - x.val →
      ((nxt : Fin m → Fin m)^[i] (nxt (nxt x))).val = x.val + 2 + i := by
    intro i hi
    rw [nxt_iterate_val]
    have nnx : (nxt (nxt x)).val = x.val + 2 := by
      change ((nxt x).val + 1) % m = _
      rw [nx]
      exact Nat.mod_eq_of_lt (by omega)
    rw [nnx]
    exact Nat.mod_eq_of_lt (by omega)
  have hseg : ∀ i ≤ m - 3 - x.val, ((nxt : Fin m → Fin m)^[i] (nxt (nxt x))).val ≠ 0 ∧
      (nxt : Fin m → Fin m)^[i] (nxt (nxt x)) ≠ x ∧
      (nxt : Fin m → Fin m)^[i] (nxt (nxt x)) ≠ nxt x := by
    intro i hi
    have vi := v i hi
    refine ⟨by omega, fun h => ?_, fun h => ?_⟩
    · have := congrArg Fin.val h
      omega
    · have := congrArg Fin.val h
      omega
  have hend : (nxt : Fin m → Fin m)^[m - 3 - x.val] (nxt (nxt x)) = ⟨m - 1, by omega⟩ := by
    apply Fin.ext
    rw [v _ le_rfl]
    simp only
    omega
  have hL : (nxt ((nxt : Fin m → Fin m)^[m - 3 - x.val] (nxt (nxt x)))).val = 0 := by
    rw [hend]
    change (m - 1 + 1) % m = 0
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have c := chain_toHub hm hn P hK hB x hx0 hx1 t₀ t₁ h₀ h₁ (nxt (nxt x)) (m - 3 - x.val) hseg hL
  have ni : ¬ (eight hm hn).Indep (.inl (nxt x)) (.inl x) := by
    intro h
    exact h.2.2.1 rfl
  have cy : legEnd P (.inl x) (.inl (nxt x)) (.inl (nxt (nxt x))) = .cornerY (.inl (nxt x)) := by
    unfold legEnd
    rw [if_neg ni, if_pos (show (eight hm hn).Incident (.inl (nxt x)) ((eight hm hn).hd (.inl x))
      from Or.inl rfl)]
  rw [prv_nxt, if_pos (Or.inl ni), cy, zeta_cornerY P x hxh, hend] at c
  have hL1 : m - 2 - x.val = (m - 3 - x.val) + 1 := by omega
  rw [hL1, Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
  linear_combination c

end ConwayThrackle.Gen.EightHub
