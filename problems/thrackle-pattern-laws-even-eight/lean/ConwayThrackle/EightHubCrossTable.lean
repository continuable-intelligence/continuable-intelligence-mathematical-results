import ConwayThrackle.EightEdgeSumTable

set_option autoImplicit false

/-!
# The hub cross law on the table of both cycles

The hub cross law `hubCross_eq` (module `EightHubCross`) is an integer law of (K2) on the block
class: at a cut `A_x` off the hub and a vertex `b_v` the potentials of a hub A-edge and of a hub
B-edge against the cup `(B_{v-1}, B_v)` agree. The two hub A-edges against each other give
`CutLaws` modulo `2`. At a vertex where the cut changes sign the law reads `crossRowB` (module
`EightCrossLink`): the row terms of a hub A-edge equal the leg terms of a hub B-edge plus the arc
of its leg end inside the cup.

* `HubCrossTab`: that law on a table. Beside the bits of the table it reads, for a hub B-edge
  `B_t` and a B-edge `B_u`, the place `g u t` of `B_t` after the A-block along `B_u` and the
  sign `ρ t u` of `B_t` against `B_u`; the places meet the side bits of the B-cuts,
  `πB u = g u (n - 1) + g u 0`.
* `hubCrossTab_pattern`: every pattern with (K2) and a block table meets it on its own bits;
  `hubCrossCutLaws_pattern`: together with `EdgeCutLaws` on the same hub and side bits.
* `hubCrossTab_check_of`, `not_hubCrossCutLaws_check`, `hubCheck_no_pattern`: the check table
  of `edgeCutLaws_check` (hub bits `0`, side bits `[2 ≤ j ≤ 7]`) violates the law at the cut
  `A_2`: the laws against `B_0` at `b_2, …, b_8` give `Σ_{u=2}^{7} ρ 0 u = 1`, an odd value of a
  sum of six signs.
* `hubCrossCutLaws_hubCheck`, `hubCrossTab_hubCheck_swap`: the check table with the side bits
  of all cuts `1`, side bits `[2 ≤ j ≤ 8]` along `B_0` and `[1 ≤ j ≤ 7]` along `B_{n-1}` meets
  `EdgeCutLaws` and the hub cross law of both cycles; the places alternate with `u + t` (with
  `B_9` after the block along `B_1`), the signs with `u`.

decide sites: residues of `ZMod 2` and of signs (`neg_bitSgn_one`, `neg_bitSgn_ne`, `bitSgn_ne`,
`sign_cast_two`, `rowPairTab_zero`, `cutLaws_one`); the one fixed row `A_2` of size `10` in
`hubCrossTab_check_of`; the one fixed table of size `10` in `hubSideBits_hubCheck`,
`hubCupLaw_hubCheck`, `hubCrossTab_hubCheck`, `hubCrossTab_hubCheck_swap`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv prv_val bz)

variable {m n : ℕ}

/-- The row terms of the hub A-edge `A_j` at `b_v` on a table: `A_j` crosses `B_{v-1}` after the
cut `A_x` and `B_v` before it, with the place bit `h` of `A_x` in the hub row `A_j`. -/
def rowPairTab (n : ℕ) (S : ℕ → ℕ → ZMod 2) (oB : ℕ → ℕ → ℕ → Bool) (j : ℕ) (h : ZMod 2)
    (x v : ℕ) : ℤ :=
  (if 1 ≤ v - 1 ∧ v - 1 + 2 ≤ n ∧ h = 1 ∧ oB (v - 1) x j = true then bitSgn (S j (v - 1))
    else 0) +
    if 1 ≤ v ∧ v + 2 ≤ n ∧ h = 1 ∧ oB v j x = true then bitSgn (S j v) else 0

/-- The leg terms of the hub B-edge `B_t` at `b_v` on a table: `β u` is the side bit of `B_u`
along `B_t`, `g u t` the place of `B_t` after the A-block along `B_u`, `ρ t u` the sign of `B_t`
against `B_u`. -/
def legPairTab (β : ℕ → Bool) (g : ℕ → ℕ → Bool) (ρ : ℕ → ℕ → ℤ) (t v : ℕ) : ℤ :=
  (if β (v - 1) = true ∧ g (v - 1) t = true then ρ t (v - 1) else 0) +
    if β v = true ∧ g v t = false then ρ t v else 0

/-- The arc term at `b_v` along `A_x` on a table: when the leg end of `B_t` at the hub lies on
the side `p` of the two leg ends of the cup, `σ_v` times the signed place of `B_t` strictly
inside the cup. -/
def cupArcTab (S : ℕ → ℕ → ZMod 2) (oA : ℕ → ℕ → ℕ → Bool) (x v t : ℕ) (p : Bool) : ℤ :=
  if p = decide (S x v = 1) then
    (-bitSgn (S x v)) * ((if oA x (v - 1) t = true ∧ oA x t v = true then 1 else 0) -
      if oA x v t = true ∧ oA x t (v - 1) = true then 1 else 0)
  else 0

/-- **The hub cross law on a table.** The signs `ρ` are units; the places `g` of the two hub
B-edges meet the side bits `πB` of the B-cuts; at every cut `A_x` with `2 ≤ x ≤ m - 3` and every
vertex `b_v` where the cut changes sign, the row terms of `A_0` and of `A_{m-1}` equal the leg
terms and the arc of `B_0` (for `v ≥ 2`) and of `B_{n-1}` (for `v ≤ n - 2`). -/
def HubCrossTab (m n : ℕ) (S : ℕ → ℕ → ZMod 2) (hA₀ hA₁ πB : ℕ → ZMod 2)
    (oA oB : ℕ → ℕ → ℕ → Bool) (β₀ β₁ : ℕ → Bool) (g : ℕ → ℕ → Bool) (ρ : ℕ → ℕ → ℤ) :
    Prop :=
  (∀ t u, ρ t u = 1 ∨ ρ t u = -1) ∧
    (∀ u, 2 ≤ u → u + 3 ≤ n → πB u = bz (g u (n - 1)) + bz (g u 0)) ∧
    ∀ x, 2 ≤ x → x + 3 ≤ m → ∀ v, 1 ≤ v → v + 1 ≤ n → S x (v - 1) ≠ S x v →
      (2 ≤ v →
        -rowPairTab n S oB 0 (hA₀ x) x v =
            -legPairTab β₀ g ρ 0 v + cupArcTab S oA x v 0 (decide (S x 0 = 1)) ∧
          rowPairTab n S oB (m - 1) (hA₁ x) x v =
            -legPairTab β₀ g ρ 0 v + cupArcTab S oA x v 0 (decide (S x 0 = 1))) ∧
      (v + 2 ≤ n →
        -rowPairTab n S oB 0 (hA₀ x) x v =
            legPairTab β₁ g ρ (n - 1) v +
              cupArcTab S oA x v (n - 1) (decide (S x (n - 1) = 0)) ∧
          rowPairTab n S oB (m - 1) (hA₁ x) x v =
            legPairTab β₁ g ρ (n - 1) v +
              cupArcTab S oA x v (n - 1) (decide (S x (n - 1) = 0)))

/-- The sign of a bit read back through the sign of the opposite edge. -/
theorem neg_bitSgn_one (b : ZMod 2) : decide (-bitSgn b = 1) = decide (b = 1) := by
  revert b
  decide

/-- The side of the hub leg end of `B_{n-1}` read through the bit of the table. -/
theorem neg_bitSgn_ne (b : ZMod 2) : decide (-bitSgn b ≠ 1) = decide (b = 0) := by
  revert b
  decide

/-- Two different bits have opposite signs. -/
theorem bitSgn_ne (a b : ZMod 2) (h : a ≠ b) : -bitSgn a = -(-bitSgn b) := by
  revert a b
  decide

/-- A sign is `1` modulo `2`. -/
theorem sign_cast_two {s : ℤ} (h : s = 1 ∨ s = -1) : ((s : ℤ) : ZMod 2) = 1 := by
  rcases h with rfl | rfl <;> decide

/-- Two conjunctions with one proposition and two bits equal under it have one truth value. -/
theorem decide_and_of_imp (p : Prop) [Decidable p] (b c : Bool) (h : p → b = c) :
    decide (p ∧ b = true) = decide (p ∧ c = true) := by
  by_cases hp : p
  · rw [h hp]
  · simp [hp]

/-- With the place bit `0` of the cut in the hub row the row terms vanish. -/
theorem rowPairTab_zero (n : ℕ) (S : ℕ → ℕ → ZMod 2) (oB : ℕ → ℕ → ℕ → Bool) (j x v : ℕ) :
    rowPairTab n S oB j 0 x v = 0 := by
  have h : ¬ ((0 : ZMod 2) = 1) := by decide
  unfold rowPairTab
  rw [if_neg (fun c => h c.2.2.1), if_neg (fun c => h c.2.2.1), add_zero]

/-- **The table law reads the signs only on independent pairs**: two sign tables that agree
wherever one of the two edges lies off the hub carry the same law. -/
theorem hubCrossTab_congr {S S' : ℕ → ℕ → ZMod 2} {hA₀ hA₁ πB : ℕ → ZMod 2}
    {oA oB : ℕ → ℕ → ℕ → Bool} {β₀ β₁ : ℕ → Bool} {g : ℕ → ℕ → Bool} {ρ : ℕ → ℕ → ℤ}
    (hS : ∀ a < m, ∀ b < n, (1 ≤ a ∧ a + 2 ≤ m) ∨ (1 ≤ b ∧ b + 2 ≤ n) → S a b = S' a b)
    (h : HubCrossTab m n S hA₀ hA₁ πB oA oB β₀ β₁ g ρ) :
    HubCrossTab m n S' hA₀ hA₁ πB oA oB β₀ β₁ g ρ := by
  refine ⟨h.1, h.2.1, fun x hx2 hx3 v hv1 hv2 hne => ?_⟩
  have ex : ∀ b < n, S x b = S' x b := fun b hb =>
    hS x (by omega) b hb (Or.inl ⟨by omega, by omega⟩)
  have r : ∀ j < m, ∀ c : ZMod 2, rowPairTab n S' oB j c x v = rowPairTab n S oB j c x v := by
    intro j hj c
    unfold rowPairTab
    congr 1
    · split_ifs with hc
      · rw [hS j hj (v - 1) (by omega) (Or.inr ⟨hc.1, hc.2.1⟩)]
      · rfl
    · split_ifs with hc
      · rw [hS j hj v (by omega) (Or.inr ⟨hc.1, hc.2.1⟩)]
      · rfl
  have c : ∀ t p, cupArcTab S' oA x v t p = cupArcTab S oA x v t p := by
    intro t p
    unfold cupArcTab
    rw [ex v (by omega)]
  rw [r 0 (by omega), r (m - 1) (by omega), c, c, ← ex 0 (by omega), ← ex (n - 1) (by omega)]
  rw [← ex (v - 1) (by omega), ← ex v (by omega)] at hne
  exact h.2.2 x hx2 hx3 v hv1 hv2 hne

section Pattern

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The place bit of `A_x` in the hub row `A_0` of a pattern. -/
def tabPlaceA0 (P : Pattern (eight hm hn)) (x : ℕ) : ZMod 2 :=
  if h : x < m then hubPlace P ⟨0, by omega⟩ ⟨x, h⟩ else 0

/-- The place bit of `A_x` in the hub row `A_{m-1}` of a pattern. -/
def tabPlaceA1 (P : Pattern (eight hm hn)) (x : ℕ) : ZMod 2 :=
  if h : x < m then hubPlace P ⟨m - 1, by omega⟩ ⟨x, h⟩ else 0

/-- The side bit of the B-cut `B_s` of a pattern: `B_{n-1}` and `B_0` against its A-block. -/
def tabPiB (P : Pattern (eight hm hn)) (s : ℕ) : ZMod 2 :=
  if h : s < n then
    bz (P.lt (.inr ⟨s, h⟩) (.inl ⟨0, by omega⟩) (.inr ⟨n - 1, by omega⟩)) +
      bz (P.lt (.inr ⟨s, h⟩) (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩))
  else 0

/-- The side bit of `B_j` along `B_0` of a pattern: before the A-block, read at `A_1`. -/
def tabBeta0 (P : Pattern (eight hm hn)) (j : ℕ) : Bool :=
  if h : j < n then
    decide ((eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inr ⟨j, h⟩) ∧
      P.lt (.inr ⟨0, by omega⟩) (.inr ⟨j, h⟩) (.inl ⟨1, by omega⟩) = true)
  else false

/-- The side bit of `B_j` along `B_{n-1}` of a pattern: after the A-block, read at `A_1`. -/
def tabBeta1 (P : Pattern (eight hm hn)) (j : ℕ) : Bool :=
  if h : j < n then
    decide ((eight hm hn).Indep (.inr ⟨n - 1, by omega⟩) (.inr ⟨j, h⟩) ∧
      P.lt (.inr ⟨n - 1, by omega⟩) (.inl ⟨1, by omega⟩) (.inr ⟨j, h⟩) = true)
  else false

/-- The place of `B_t` after the A-block along `B_u` of a pattern, read at `A_0`. -/
def tabAfterB (P : Pattern (eight hm hn)) (u t : ℕ) : Bool :=
  if h : u < n ∧ t < n then P.lt (.inr ⟨u, h.1⟩) (.inl ⟨0, by omega⟩) (.inr ⟨t, h.2⟩)
  else false

/-- The sign of `B_t` against `B_u` of a pattern (`1` off the independent pairs). -/
def tabSgnB (P : Pattern (eight hm hn)) (t u : ℕ) : ℤ :=
  if h : t < n ∧ u < n then
    (if (eight hm hn).Indep (.inr ⟨t, h.1⟩) (.inr ⟨u, h.2⟩) then
      P.sgn (.inr ⟨t, h.1⟩) (.inr ⟨u, h.2⟩) else 1)
  else 1

/-- A hub B-edge meets the hub. -/
theorem incident_hubB (t : Fin n) (ht : AtHub t) :
    (eight hm hn).Incident (.inr t) (.inl ⟨0, by omega⟩) := by
  rcases ht with h | h
  · left
    change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = vB _ t
    simp [vB, h]
  · right
    change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = vB _ (nxt t)
    simp [vB, h]

/-- A B-edge independent of a hub B-edge lies off the hub. -/
theorem offHub_of_indepB (t u : Fin n) (ht : AtHub t)
    (h : (eight hm hn).Indep (.inr t) (.inr u)) : ¬ AtHub u := fun hu =>
  Gen.not_indep_of_common (incident_hubB (hm := hm) t ht) (incident_hubB (hm := hm) u hu) h

/-- The sign of a B-edge against an A-edge off the hub through the sign bit of the table. -/
theorem sgnB_tab (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (v : Fin n) :
    P.sgn (.inr v) (.inl x) = -bitSgn (tabSgn P x.val v.val) := by
  have i : (eight hm hn).Indep (.inl x) (.inr v) := (indep_lr _ _).mpr (fun h => hx h.1)
  have e := bitSgn_sgnBit (P.sgn_unit _ _ i)
  unfold tabSgn
  rw [dif_pos ⟨x.isLt, v.isLt⟩, P.sgn_anti _ _ i]
  exact congrArg Neg.neg e.symm

/-- **A row term of a hub A-edge on the table.** Under the block law along the A-edges, the term
of `A_j` in the row `B_s` reads the place bit of the cut in the hub row, an order bit and a sign
bit of the table. -/
theorem hubRow_tab (P : Pattern (eight hm hn)) (hB : Block P xfc_T xfc_S) (x j : Fin m)
    (hj : AtHub j) (s : Fin n) (b c : Bool) (hbc : b = c) :
    (if (eight hm hn).Indep (.inl j) (.inr s) ∧ hubHit P j x s ∧ b = true
      then P.sgn (.inl j) (.inr s) else 0) =
      if 1 ≤ s.val ∧ s.val + 2 ≤ n ∧ hubPlace P j x = 1 ∧ c = true
        then bitSgn (tabSgn P j.val s.val) else 0 := by
  subst hbc
  by_cases hI : (eight hm hn).Indep (.inl j) (.inr s)
  · have hs : 1 ≤ s.val ∧ s.val + 2 ≤ n := by
      have h1 : ¬ AtHub s := fun h => (indep_lr j s).mp hI ⟨hj, h⟩
      rw [atHub_iff] at h1
      omega
    have i1 : (eight hm hn).Indep (.inl j) (.inr ⟨1, by omega⟩) :=
      (indep_lr _ _).mpr (fun h => one_off_hub hn h.2)
    have hh : hubHit P j x s ↔ hubPlace P j x = 1 := by
      rw [hubHit_congr P hB j x s ⟨1, by omega⟩ hI i1]
      unfold hubPlace
      by_cases h : hubHit P j x ⟨1, by omega⟩
      · rw [if_pos h]
        exact ⟨fun _ => rfl, fun _ => h⟩
      · rw [if_neg h]
        exact ⟨fun h' => absurd h' h, fun h' => absurd h' (by decide)⟩
    have hsg : P.sgn (.inl j) (.inr s) = bitSgn (tabSgn P j.val s.val) := by
      have e := bitSgn_sgnBit (P.sgn_unit _ _ hI)
      unfold tabSgn
      rw [dif_pos ⟨j.isLt, s.isLt⟩]
      exact e.symm
    rw [hsg]
    exact if_congr ⟨fun h => ⟨hs.1, hs.2, hh.mp h.2.1, h.2.2⟩,
      fun h => ⟨hI, hh.mpr h.2.2.1, h.2.2.2⟩⟩ rfl rfl
  · have hs : ¬ (1 ≤ s.val ∧ s.val + 2 ≤ n) := by
      intro h
      apply hI
      apply (indep_lr j s).mpr
      rintro ⟨-, h'⟩
      rw [atHub_iff] at h'
      omega
    rw [if_neg (fun h => hI h.1), if_neg (fun h => hs ⟨h.1, h.2.1⟩)]

/-- The place of a hub B-edge along an independent B-edge is the same at every station: the
order of `A_x` and `B_t` along `B_u` is the bit `tabAfterB` read at `A_0`. -/
theorem lt_afterB (P : Pattern (eight hm hn)) (hB : Block P xfc_S xfc_T) (x : Fin m)
    (hx : ¬ AtHub x) (t : Fin n) (ht : AtHub t) (u : Fin n)
    (h : (eight hm hn).Indep (.inr t) (.inr u)) :
    P.lt (.inr u) (.inl x) (.inr t) = tabAfterB P u.val t.val ∧
      P.lt (.inr u) (.inr t) (.inl x) = !tabAfterB P u.val t.val := by
  have hu := offHub_of_indepB t u ht h
  have ix : (eight hm hn).Indep (.inr u) (.inl x) := (indep_rl _ _).mpr (fun h' => hx h'.1)
  have i0 : (eight hm hn).Indep (.inr u) (.inl ⟨0, by omega⟩) :=
    (indep_rl _ _).mpr (fun h' => hu h'.2)
  have iut : (eight hm hn).Indep (.inr u) (.inr t) := indep_comm.mp h
  have e : P.lt (.inr u) (.inl x) (.inr t) = P.lt (.inr u) (.inl ⟨0, by omega⟩) (.inr t) :=
    block_side P hB ⟨u, rfl⟩ ⟨x, rfl⟩ ⟨⟨0, by omega⟩, rfl⟩ ⟨t, rfl⟩ ix i0 iut Sum.inl_ne_inr
      Sum.inl_ne_inr
  have ta : tabAfterB P u.val t.val = P.lt (.inr u) (.inl ⟨0, by omega⟩) (.inr t) := by
    unfold tabAfterB
    rw [dif_pos ⟨u.isLt, t.isLt⟩]
  refine ⟨e.trans ta.symm, ?_⟩
  rw [lt_flip P ix iut Sum.inl_ne_inr, e, ta]

/-- **A leg term of a hub B-edge on the table**: the side bit, the place and the sign. -/
theorem hubLeg_tab (P : Pattern (eight hm hn)) (x : Fin m) (t u : Fin n) (β : ℕ → Bool)
    (hβ : β u.val =
      decide ((eight hm hn).Indep (.inr t) (.inr u) ∧ hubLegB P x t u = true))
    (c a : Bool)
    (hc : (eight hm hn).Indep (.inr t) (.inr u) → c = (tabAfterB P u.val t.val == a)) :
    (if (eight hm hn).Indep (.inr t) (.inr u) ∧ hubLegB P x t u = true ∧ c = true
      then P.sgn (.inr t) (.inr u) else 0) =
      if β u.val = true ∧ tabAfterB P u.val t.val = a then tabSgnB P t.val u.val else 0 := by
  by_cases hI : (eight hm hn).Indep (.inr t) (.inr u)
  · have hs : tabSgnB P t.val u.val = P.sgn (.inr t) (.inr u) := by
      unfold tabSgnB
      rw [dif_pos ⟨t.isLt, u.isLt⟩]
      exact if_pos hI
    rw [hβ, hc hI, hs]
    simp only [hI, true_and, decide_eq_true_eq, beq_iff_eq]
  · have hb : β u.val = false := by
      rw [hβ]
      simp [hI]
    rw [if_neg (fun h => hI h.1), hb]
    simp

/-- **The arc term on the table.** -/
theorem cupArc_tab (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (v : Fin n)
    (hv : v.val ≠ 0) (t : Fin n) (p : Bool) :
    (if p = decide (P.sgn (.inr v) (.inl x) = 1) then
        P.sgn (.inr v) (.inl x) * beta P (.inl x) (.inr (prv v)) (.inr t) (.inr v) else 0) =
      cupArcTab (tabSgn P) (tabOrdA P) x.val v.val t.val p := by
  have pv : prv v = ⟨v.val - 1, by omega⟩ := Fin.ext (by rw [prv_val]; exact if_neg hv)
  have o : ∀ b b' : Fin n, P.lt (.inl x) (.inr b) (.inr b') = tabOrdA P x.val b.val b'.val := by
    intro b b'
    unfold tabOrdA
    rw [dif_pos ⟨x.isLt, b.isLt, b'.isLt⟩]
  rw [sgnB_tab P x hx v, neg_bitSgn_one]
  unfold cupArcTab beta
  rw [pv, o, o, o, o]

/-- **The hub cross law of one pattern on its table**, for one hub A-edge `A_j` and one hub
B-edge `B_t` at a vertex where the cut changes sign. -/
theorem hubCross_tab (P : Pattern (eight hm hn)) (hK : CondK2 P) (hB : BlockTable P xfc_S xfc_T)
    (x : Fin m) (hx2 : 2 ≤ x.val) (hx3 : x.val + 3 ≤ m) (v : Fin n) (hv : v.val ≠ 0)
    (hS : tabSgn P x.val (v.val - 1) ≠ tabSgn P x.val v.val) (j : Fin m) (hj : AtHub j)
    (t : Fin n) (ht : AtHub t) (htp : t.val + 1 ≠ v.val) (htv : t ≠ v) (p : Bool)
    (hp : hubEnd P x t = sideEnd p (.inr t)) (β : ℕ → Bool)
    (hβ : ∀ u : Fin n, β u.val =
      decide ((eight hm hn).Indep (.inr t) (.inr u) ∧ hubLegB P x t u = true)) :
    epsIn (eight hm hn) (.inl j) (.inl ⟨0, by omega⟩) *
        rowPairTab n (tabSgn P) (tabOrdB P) j.val (hubPlace P j x) x.val v.val =
      epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩) *
          legPairTab β (tabAfterB P) (tabSgnB P) t.val v.val +
        cupArcTab (tabSgn P) (tabOrdA P) x.val v.val t.val p := by
  have hx0 : x.val ≠ 0 := by omega
  have hx1 : (nxt x).val ≠ 0 := by
    change (x.val + 1) % m ≠ 0
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hX : ¬ AtHub x := by
    unfold AtHub
    omega
  have pv : prv v = ⟨v.val - 1, by omega⟩ := Fin.ext (by rw [prv_val]; exact if_neg hv)
  have htp' : t ≠ prv v := by
    rw [pv]
    intro h
    apply htp
    have h' := congrArg Fin.val h
    change t.val = v.val - 1 at h'
    omega
  have hσ : P.sgn (.inr (prv v)) (.inl x) = -P.sgn (.inr v) (.inl x) := by
    rw [sgnB_tab P x hX (prv v), sgnB_tab P x hX v, pv]
    exact bitSgn_ne _ _ hS
  have e := crossRowB hm hn P hK hB.2 x hx0 hx1 v hv j hj t ht htp' htv hσ p hp
  rw [cupArc_tab P x hX v hv t p] at e
  have r : hubAfter P x j (prv v) + hubBefore P x j v =
      rowPairTab n (tabSgn P) (tabOrdB P) j.val (hubPlace P j x) x.val v.val := by
    unfold hubAfter hubBefore rowPairTab
    rw [pv]
    congr 1
    · exact hubRow_tab P hB.2 x j hj ⟨v.val - 1, by omega⟩ _ _
        (by unfold tabOrdB; rw [dif_pos ⟨by omega, x.isLt, j.isLt⟩])
    · exact hubRow_tab P hB.2 x j hj v _ _
        (by unfold tabOrdB; rw [dif_pos ⟨v.isLt, j.isLt, x.isLt⟩])
  have l : hubLegPair P x v t = legPairTab β (tabAfterB P) (tabSgnB P) t.val v.val := by
    unfold hubLegPair legPairTab
    rw [pv]
    congr 1
    · exact hubLeg_tab P x t ⟨v.val - 1, by omega⟩ β (hβ _) _ true
        (fun hI => by rw [(lt_afterB P hB.1 x hX t ht _ hI).1]; simp)
    · exact hubLeg_tab P x t v β (hβ _) _ false
        (fun hI => by rw [(lt_afterB P hB.1 x hX t ht _ hI).2]; simp)
  rw [r, l] at e
  exact e

/-- The sign bit of a pair with the B-edge off the hub seen from the other cycle. -/
theorem tabSgn_swapPat_off (P : Pattern (eight hm hn)) (a b : ℕ) (ha1 : 1 ≤ a) (ha2 : a + 2 ≤ n)
    (hb : b < m) : tabSgn (swapPat P) a b = 1 + tabSgn P b a := by
  have ha : a < n := by omega
  have haB : ¬ AtHub (⟨a, ha⟩ : Fin n) := by
    rw [atHub_iff]
    change ¬ (a = 0 ∨ a + 1 = n)
    omega
  have i : (eight hm hn).Indep (.inl ⟨b, hb⟩) (.inr ⟨a, ha⟩) :=
    (indep_lr _ _).mpr (fun h => haB h.2)
  unfold tabSgn
  rw [dif_pos ⟨ha, hb⟩, dif_pos ⟨hb, ha⟩]
  change sgnBit (P.sgn (.inr ⟨a, ha⟩) (.inl ⟨b, hb⟩)) =
    1 + sgnBit (P.sgn (.inl ⟨b, hb⟩) (.inr ⟨a, ha⟩))
  rw [P.sgn_anti _ _ i, sgnBit_neg _ (P.sgn_unit _ _ i), add_comm]

/-- **The hub cross law on the table of one pattern.** Every pattern with (K2) and a block table
meets `HubCrossTab` on its sign and order bits, its place bits in the hub rows, the side bits of
its B-cuts and of the hub B-edges, with the places and signs of the hub B-edges as own data. -/
theorem hubCrossTab_pattern (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : BlockTable P xfc_S xfc_T) :
    HubCrossTab m n (tabSgn P) (tabPlaceA0 P) (tabPlaceA1 P) (tabPiB P) (tabOrdA P) (tabOrdB P)
      (tabBeta0 P) (tabBeta1 P) (tabAfterB P) (tabSgnB P) := by
  refine ⟨fun t u => ?_, fun u _ hu3 => ?_, fun x hx2 hx3 v hv1 hv2 hS => ?_⟩
  · unfold tabSgnB
    by_cases h : t < n ∧ u < n
    · rw [dif_pos h]
      by_cases hI : (eight hm hn).Indep (.inr ⟨t, h.1⟩) (.inr ⟨u, h.2⟩)
      · rw [if_pos hI]
        exact P.sgn_unit _ _ hI
      · rw [if_neg hI]
        exact Or.inl rfl
    · rw [dif_neg h]
      exact Or.inl rfl
  · unfold tabPiB tabAfterB
    rw [dif_pos (show u < n by omega), dif_pos (show u < n ∧ n - 1 < n by omega),
      dif_pos (show u < n ∧ 0 < n by omega)]
  · have hxm : x < m := by omega
    have hvn : v < n := by omega
    have hX : ¬ AtHub (⟨x, hxm⟩ : Fin m) := by
      rw [atHub_iff]
      change ¬ (x = 0 ∨ x + 1 = m)
      omega
    have h1 := one_off_hub hm
    have j0 : AtHub (⟨0, by omega⟩ : Fin m) := Or.inl rfl
    have j1 : AtHub (⟨m - 1, by omega⟩ : Fin m) := by
      rw [atHub_iff]
      change m - 1 = 0 ∨ m - 1 + 1 = m
      omega
    have t0 : AtHub (⟨0, by omega⟩ : Fin n) := Or.inl rfl
    have tl : (nxt (⟨n - 1, by omega⟩ : Fin n)).val = 0 := by
      change (n - 1 + 1) % n = 0
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have t1 : AtHub (⟨n - 1, by omega⟩ : Fin n) := Or.inr tl
    have p0 : tabPlaceA0 P x = hubPlace P ⟨0, by omega⟩ ⟨x, hxm⟩ := by
      unfold tabPlaceA0
      rw [dif_pos hxm]
    have p1 : tabPlaceA1 P x = hubPlace P ⟨m - 1, by omega⟩ ⟨x, hxm⟩ := by
      unfold tabPlaceA1
      rw [dif_pos hxm]
    have hp0 : hubEnd P ⟨x, hxm⟩ ⟨0, by omega⟩ =
        sideEnd (decide (tabSgn P x 0 = 1)) (.inr ⟨0, by omega⟩) := by
      rw [hubEnd_first P ⟨x, hxm⟩ hX ⟨0, by omega⟩ rfl, sgnB_tab P ⟨x, hxm⟩ hX, neg_bitSgn_one]
    have hp1 : hubEnd P ⟨x, hxm⟩ ⟨n - 1, by omega⟩ =
        sideEnd (decide (tabSgn P x (n - 1) = 0)) (.inr ⟨n - 1, by omega⟩) := by
      rw [hubEnd_last hm hn P ⟨x, hxm⟩ hX ⟨n - 1, by omega⟩ tl, sgnB_tab P ⟨x, hxm⟩ hX,
        neg_bitSgn_ne]
    have hβ0 : ∀ u : Fin n, tabBeta0 P u.val = decide ((eight hm hn).Indep (.inr ⟨0, by omega⟩)
        (.inr u) ∧ hubLegB P ⟨x, hxm⟩ ⟨0, by omega⟩ u = true) := by
      intro u
      unfold tabBeta0 hubLegB
      rw [dif_pos u.isLt, if_pos rfl]
      exact decide_and_of_imp _ _ _ (fun hI =>
        (lt_station_free P hB.1 ⟨x, hxm⟩ ⟨1, by omega⟩ hX h1 ⟨0, by omega⟩ u hI).2.symm)
    have hβ1 : ∀ u : Fin n, tabBeta1 P u.val = decide ((eight hm hn).Indep
        (.inr ⟨n - 1, by omega⟩) (.inr u) ∧ hubLegB P ⟨x, hxm⟩ ⟨n - 1, by omega⟩ u = true) := by
      intro u
      have hn1 : (⟨n - 1, by omega⟩ : Fin n).val ≠ 0 := by
        change n - 1 ≠ 0
        omega
      unfold tabBeta1 hubLegB
      rw [dif_pos u.isLt, if_neg hn1]
      exact decide_and_of_imp _ _ _ (fun hI =>
        (lt_station_free P hB.1 ⟨x, hxm⟩ ⟨1, by omega⟩ hX h1 ⟨n - 1, by omega⟩ u hI).1.symm)
    have hv0 : (⟨v, hvn⟩ : Fin n).val ≠ 0 := by
      change v ≠ 0
      omega
    refine ⟨fun hv => ⟨?_, ?_⟩, fun hv => ⟨?_, ?_⟩⟩
    · have e := hubCross_tab P hK hB ⟨x, hxm⟩ hx2 hx3 ⟨v, hvn⟩ hv0 hS ⟨0, by omega⟩ j0
        ⟨0, by omega⟩ t0 (by change 0 + 1 ≠ v; omega) (Fin.ne_of_val_ne (by change 0 ≠ v; omega))
        _ hp0 (tabBeta0 P) hβ0
      rw [epsIn_hubA0, epsIn_hubFirst hm hn, ← p0] at e
      simp only at e
      linarith
    · have e := hubCross_tab P hK hB ⟨x, hxm⟩ hx2 hx3 ⟨v, hvn⟩ hv0 hS ⟨m - 1, by omega⟩ j1
        ⟨0, by omega⟩ t0 (by change 0 + 1 ≠ v; omega) (Fin.ne_of_val_ne (by change 0 ≠ v; omega))
        _ hp0 (tabBeta0 P) hβ0
      rw [epsIn_hubALast, epsIn_hubFirst hm hn, ← p1] at e
      simp only at e
      linarith
    · have e := hubCross_tab P hK hB ⟨x, hxm⟩ hx2 hx3 ⟨v, hvn⟩ hv0 hS ⟨0, by omega⟩ j0
        ⟨n - 1, by omega⟩ t1 (by change n - 1 + 1 ≠ v; omega)
        (Fin.ne_of_val_ne (by change n - 1 ≠ v; omega)) _ hp1 (tabBeta1 P) hβ1
      rw [epsIn_hubA0, epsIn_last hm hn _ tl, ← p0] at e
      simp only at e
      linarith
    · have e := hubCross_tab P hK hB ⟨x, hxm⟩ hx2 hx3 ⟨v, hvn⟩ hv0 hS ⟨m - 1, by omega⟩ j1
        ⟨n - 1, by omega⟩ t1 (by change n - 1 + 1 ≠ v; omega)
        (Fin.ne_of_val_ne (by change n - 1 ≠ v; omega)) _ hp1 (tabBeta1 P) hβ1
      rw [epsIn_hubALast, epsIn_last hm hn _ tl, ← p1] at e
      simp only at e
      linarith

/-- **The hub cross law of the second cycle on the table of one pattern**: the law of the swapped
pattern, read on the transposed flipped sign bits. -/
theorem hubCrossTab_pattern_swap (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : BlockTable P xfc_S xfc_T) :
    HubCrossTab n m (fun a b => 1 + tabSgn P b a) (tabPlaceA0 (swapPat P))
      (tabPlaceA1 (swapPat P)) (tabPiB (swapPat P)) (tabOrdB P) (tabOrdA P)
      (tabBeta0 (swapPat P)) (tabBeta1 (swapPat P)) (tabAfterB (swapPat P))
      (tabSgnB (swapPat P)) :=
  hubCrossTab_congr
    (fun a ha b hb hab => by
      rcases hab with hab | hab
      · exact tabSgn_swapPat_off P a b hab.1 hab.2 hb
      · exact tabSgn_swapPat P a b ha hab.1 hab.2)
    (hubCrossTab_pattern (swapPat P) (condK2_swapPat P hK)
      ⟨block_swapPat_rev P hB.2, block_swapPat P hB.1⟩)

end Pattern


/-- **The hub cross laws of both cycles with the edge cut laws** on one table: `EdgeCutLaws`, the
law of the hub B-edges with own places and signs, and the law of the hub A-edges with own side
bits, places and signs. -/
def HubCrossCutLaws (m n : ℕ) (S : ℕ → ℕ → ZMod 2) (πA hA₀ hA₁ πB hB₀ hB₁ : ℕ → ZMod 2)
    (oA oB : ℕ → ℕ → ℕ → Bool) (β₀ β₁ : ℕ → Bool) : Prop :=
  EdgeCutLaws m n S πA hA₀ hA₁ πB hB₀ hB₁ oA oB β₀ β₁ ∧
    (∃ (g : ℕ → ℕ → Bool) (ρ : ℕ → ℕ → ℤ), HubCrossTab m n S hA₀ hA₁ πB oA oB β₀ β₁ g ρ) ∧
    ∃ (α₀ α₁ : ℕ → Bool) (g : ℕ → ℕ → Bool) (ρ : ℕ → ℕ → ℤ),
      HubCrossTab n m (fun a b => 1 + S b a) hB₀ hB₁ πA oB oA α₀ α₁ g ρ

/-- **The table of one pattern meets `HubCrossCutLaws`** with the hub bits and side bits of
`edgeCutLaws_pattern`. -/
theorem hubCrossCutLaws_pattern {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (hK : CondK2 P) (hB : BlockTable P xfc_S xfc_T) :
    ∃ (πA hA₀ hA₁ πB hB₀ hB₁ : ℕ → ZMod 2) (β₀ β₁ : ℕ → Bool),
      HubCrossCutLaws m n (tabSgn P) πA hA₀ hA₁ πB hB₀ hB₁ (tabOrdA P) (tabOrdB P) β₀ β₁ :=
  ⟨_, _, _, _, _, _, _, _, ⟨hubCupCutLaws_pattern P hK hB, edgeSums_pattern P hK hB⟩,
    ⟨_, _, hubCrossTab_pattern P hK hB⟩, ⟨_, _, _, _, hubCrossTab_pattern_swap P hK hB⟩⟩

/-- A chain of seven two-term equations with vanishing ends sums to the sum of the six middle
pairs. -/
theorem sum_of_chain (F G r : ℕ → ℤ)
    (k : ∀ v, 2 ≤ v → v ≤ 8 → F (v - 1) + G v = if v = 2 then 1 else 0)
    (p : ∀ u, 2 ≤ u → u ≤ 7 → F u + G u = r u) (hF : F 1 = 0) (hG : G 8 = 0) :
    r 2 + r 3 + r 4 + r 5 + r 6 + r 7 = 1 := by
  have k2 := k 2 (by norm_num) (by norm_num)
  have k3 := k 3 (by norm_num) (by norm_num)
  have k4 := k 4 (by norm_num) (by norm_num)
  have k5 := k 5 (by norm_num) (by norm_num)
  have k6 := k 6 (by norm_num) (by norm_num)
  have k7 := k 7 (by norm_num) (by norm_num)
  have k8 := k 8 (by norm_num) (by norm_num)
  have p2 := p 2 (by norm_num) (by norm_num)
  have p3 := p 3 (by norm_num) (by norm_num)
  have p4 := p 4 (by norm_num) (by norm_num)
  have p5 := p 5 (by norm_num) (by norm_num)
  have p6 := p 6 (by norm_num) (by norm_num)
  have p7 := p 7 (by norm_num) (by norm_num)
  norm_num at k2 k3 k4 k5 k6 k7 k8
  linarith

/-- **The check table violates the hub cross law at the cut `A_2`.** On every table whose row
`A_2` carries the signs and orders of the check table, with place bit `0` of `A_2` in the hub
row `A_0` and side bits `[2 ≤ j ≤ 7]` along `B_0`, the laws against `B_0` at `b_2, …, b_8`
give `Σ_{u=2}^{7} ρ 0 u = 1`, an odd sum of six signs. The orders are read on distinct B-edges
along `A_2`, all independent of `A_2` (decide on the one fixed row of size `10`). -/
theorem hubCrossTab_check_of {S : ℕ → ℕ → ZMod 2} {hA₀ hA₁ πB : ℕ → ZMod 2}
    {oA oB : ℕ → ℕ → ℕ → Bool} {β₀ β₁ : ℕ → Bool} (g : ℕ → ℕ → Bool) (ρ : ℕ → ℕ → ℤ)
    (hS : ∀ b < 10, S 2 b = checkS 2 b)
    (hO : ∀ b < 10, ∀ b' < 10, b ≠ b' → oA 2 b b' = checkO 2 b b')
    (h0 : hA₀ 2 = 0) (hβ : ∀ j < 10, β₀ j = checkBeta j) :
    ¬ HubCrossTab 10 10 S hA₀ hA₁ πB oA oB β₀ β₁ g ρ := by
  intro h
  have key : ∀ v, 2 ≤ v → v ≤ 8 →
      (if checkBeta (v - 1) = true ∧ g (v - 1) 0 = true then ρ 0 (v - 1) else 0) +
        (if checkBeta v = true ∧ g v 0 = false then ρ 0 v else 0) = if v = 2 then 1 else 0 := by
    intro v hv1 hv2
    have hne : S 2 (v - 1) ≠ S 2 v := by
      rw [hS _ (by omega), hS _ (by omega)]
      unfold checkS
      interval_cases v <;> decide
    have e := ((h.2.2 2 (by norm_num) (by norm_num) v (by omega) (by omega) hne).1 hv1).1
    have ha : cupArcTab S oA 2 v 0 (decide (S 2 0 = 1)) = if v = 2 then 1 else 0 := by
      unfold cupArcTab
      rw [hS 0 (by norm_num), hS v (by omega), hO (v - 1) (by omega) 0 (by norm_num) (by omega),
        hO 0 (by norm_num) v (by omega) (by omega), hO v (by omega) 0 (by norm_num) (by omega),
        hO 0 (by norm_num) (v - 1) (by omega) (by omega)]
      unfold checkS checkO checkPos bitSgn tablePos
      interval_cases v <;> decide
    rw [h0, rowPairTab_zero] at e
    unfold legPairTab at e
    rw [hβ (v - 1) (by omega), hβ v (by omega)] at e
    linarith
  have pair : ∀ u, 2 ≤ u → u ≤ 7 →
      (if checkBeta u = true ∧ g u 0 = true then ρ 0 u else 0) +
        (if checkBeta u = true ∧ g u 0 = false then ρ 0 u else 0) = ρ 0 u := by
    intro u h1 h2
    have hb : checkBeta u = true := decide_eq_true ⟨h1, h2⟩
    rw [hb]
    cases g u 0 <;> simp
  have hF : (if checkBeta 1 = true ∧ g 1 0 = true then ρ 0 1 else 0) = 0 :=
    if_neg (fun c => absurd c.1 (by decide))
  have hG : (if checkBeta 8 = true ∧ g 8 0 = false then ρ 0 8 else 0) = 0 :=
    if_neg (fun c => absurd c.1 (by decide))
  have hsum : ρ 0 2 + ρ 0 3 + ρ 0 4 + ρ 0 5 + ρ 0 6 + ρ 0 7 = 1 :=
    sum_of_chain (fun u => if checkBeta u = true ∧ g u 0 = true then ρ 0 u else 0)
      (fun u => if checkBeta u = true ∧ g u 0 = false then ρ 0 u else 0) (fun u => ρ 0 u)
      key pair hF hG
  have c := congrArg (fun z : ℤ => (z : ZMod 2)) hsum
  push_cast at c
  rw [sign_cast_two (h.1 0 2), sign_cast_two (h.1 0 3), sign_cast_two (h.1 0 4),
    sign_cast_two (h.1 0 5), sign_cast_two (h.1 0 6), sign_cast_two (h.1 0 7)] at c
  exact absurd c (by decide)

/-- **The check table of `edgeCutLaws_check` meets no hub cross law**: it meets `EdgeCutLaws` and
violates `HubCrossCutLaws`. -/
theorem not_hubCrossCutLaws_check :
    ¬ HubCrossCutLaws 10 10 checkS (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) checkO checkO checkBeta checkBeta := by
  rintro ⟨-, ⟨g, ρ, h⟩, -⟩
  exact hubCrossTab_check_of g ρ (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) rfl (fun _ _ => rfl) h

/-- **No pattern carries the row `A_2` of the check table.** A pattern on `C_10 ∨ C_10` with
(K2) and a block table whose signs and orders along `A_2`, place bit of `A_2` in the hub row
`A_0` and side bits along `B_0` are those of the check table does not exist. Every bit read lies
on an independent pair: `A_2` is off the hub, the orders are read on distinct B-edges, and the
side bits carry the independence of `B_j` from `B_0`. -/
theorem hubCheck_no_pattern (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hB : BlockTable P xfc_S xfc_T) (hS : ∀ b < 10, tabSgn P 2 b = checkS 2 b)
    (hO : ∀ b < 10, ∀ b' < 10, b ≠ b' → tabOrdA P 2 b b' = checkO 2 b b')
    (h0 : tabPlaceA0 P 2 = 0) (hβ : ∀ j < 10, tabBeta0 P j = checkBeta j) : False :=
  hubCrossTab_check_of (S := tabSgn P) (oA := tabOrdA P) (hA₀ := tabPlaceA0 P)
    (β₀ := tabBeta0 P) _ _ hS hO h0 hβ (hubCrossTab_pattern P hK hB)

/-- The side bits along `B_0` of the corrected check table. -/
def hubCheckBeta0 (j : ℕ) : Bool := decide (2 ≤ j ∧ j ≤ 8)

/-- The side bits along `B_{n-1}` of the corrected check table. -/
def hubCheckBeta1 (j : ℕ) : Bool := decide (1 ≤ j ∧ j ≤ 7)

/-- The places of the hub B-edges after the A-block of the corrected check table. -/
def hubCheckAfter (u t : ℕ) : Bool := decide ((u + t) % 2 = 1 ∨ (u = 1 ∧ t = 9))

/-- The signs of the hub B-edges of the corrected check table: `s` against the even B-edges. -/
def hubCheckSgn (s : ℤ) (_t u : ℕ) : ℤ := if u % 2 = 0 then s else -s

/-- The sign bits of the check table are the sums of the indices modulo `2`. -/
theorem checkS_cast (a b : ℕ) : checkS a b = (a : ZMod 2) + (b : ZMod 2) := by
  rw [← Nat.cast_add, ← ZMod.natCast_mod (a + b) 2]
  unfold checkS
  rcases Nat.mod_two_eq_zero_or_one (a + b) with h | h <;> rw [h] <;> simp

/-- The cut laws with side bit `1` and place bits `0` hold on `C_10 ∨ C_10` for every
alternating sign row. -/
theorem cutLaws_one (σ c₀ c₁ : ℕ → ZMod 2) (hσ : ∀ d, σ d = σ 0 + (d : ZMod 2)) :
    CutLaws 10 10 1 0 0 σ c₀ c₁ := by
  unfold CutLaws
  refine ⟨fun d _ _ _ => ?_, ?_, ?_⟩
  · rw [hσ d]
    generalize (d : ZMod 2) = e
    generalize σ 0 = a
    generalize c₀ d = c
    generalize c₁ d = c'
    revert e a c c'
    decide
  · rw [hσ (10 - 1)]
    generalize σ 0 = a
    revert a
    decide
  · rw [hσ (10 - 1)]
    generalize σ 0 = a
    revert a
    decide

/-- **The corrected check table meets `TwoCutLaws`** with side bit `1` at every cut. -/
theorem twoCutLaws_hubCheck :
    TwoCutLaws 10 10 checkS (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) checkO checkO := by
  unfold TwoCutLaws
  refine ⟨⟨fun d _ _ _ => checkO_order d, fun s _ _ _ => checkO_order s⟩,
    fun x _ _ _ => cutLaws_one _ _ _ (fun d => ?_), fun s _ _ _ => cutLaws_one _ _ _ (fun d => ?_),
    twoCutLaws_check.2.2.2.1, twoCutLaws_check.2.2.2.2⟩
  · rw [checkS_cast, checkS_cast]
    push_cast
    ring
  · rw [checkS_cast, checkS_cast]
    push_cast
    ring

/-- **The side bits of the corrected check table** (decide on this one object). -/
theorem hubSideBits_hubCheck :
    HubSideBits 10 (fun _ => 0) (fun _ => 0) hubCheckBeta0 hubCheckBeta1 := by
  unfold HubSideBits
  refine ⟨fun j h => ?_, fun j h => ?_, ?_⟩
  · unfold hubCheckBeta0 at h
    rw [decide_eq_true_eq] at h
    omega
  · unfold hubCheckBeta1 at h
    rw [decide_eq_true_eq] at h
    omega
  · unfold hubCheckBeta0 hubCheckBeta1
    decide

/-- **The hub cup law on the corrected check table** (decide on this one object). -/
theorem hubCupLaw_hubCheck : HubCupLaw 10 10 checkS checkO hubCheckBeta0 hubCheckBeta1 := by
  unfold HubCupLaw hubPot checkS checkO checkPos hubCheckBeta0 hubCheckBeta1 tablePos
  decide

/-- **The corrected check table meets `EdgeCutLaws`.** -/
theorem edgeCutLaws_hubCheck :
    EdgeCutLaws 10 10 checkS (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) checkO checkO hubCheckBeta0 hubCheckBeta1 :=
  ⟨⟨twoCutLaws_hubCheck, hubSideBits_hubCheck, hubCupLaw_hubCheck⟩, edgeSumTab_check,
    edgeSumTab_check_swap⟩

/-- **The hub cross law of the B-cycle on the corrected check table** (decide on this one
object). -/
theorem hubCrossTab_hubCheck :
    HubCrossTab 10 10 checkS (fun _ => 0) (fun _ => 0) (fun _ => 1) checkO checkO hubCheckBeta0
      hubCheckBeta1 hubCheckAfter (hubCheckSgn 1) := by
  refine ⟨fun t u => ?_, fun u h1 h2 => ?_, fun x hx2 hx3 v hv1 hv2 _ => ?_⟩
  · unfold hubCheckSgn
    split_ifs <;> simp
  · have hu : u ≤ 7 := by omega
    unfold hubCheckAfter
    interval_cases u <;> decide
  · have hx : x ≤ 7 := by omega
    have hv : v ≤ 9 := by omega
    unfold rowPairTab legPairTab cupArcTab hubCheckBeta0 hubCheckBeta1 hubCheckAfter hubCheckSgn
      checkS checkO checkPos bitSgn tablePos
    interval_cases x <;> interval_cases v <;> decide

/-- **The hub cross law of the A-cycle on the corrected check table** (decide on this one
object). -/
theorem hubCrossTab_hubCheck_swap :
    HubCrossTab 10 10 (fun a b => 1 + checkS b a) (fun _ => 0) (fun _ => 0) (fun _ => 1) checkO
      checkO hubCheckBeta0 hubCheckBeta1 hubCheckAfter (hubCheckSgn (-1)) := by
  refine ⟨fun t u => ?_, fun u h1 h2 => ?_, fun x hx2 hx3 v hv1 hv2 _ => ?_⟩
  · unfold hubCheckSgn
    split_ifs <;> simp
  · have hu : u ≤ 7 := by omega
    unfold hubCheckAfter
    interval_cases u <;> decide
  · have hx : x ≤ 7 := by omega
    have hv : v ≤ 9 := by omega
    unfold rowPairTab legPairTab cupArcTab hubCheckBeta0 hubCheckBeta1 hubCheckAfter hubCheckSgn
      checkS checkO checkPos bitSgn tablePos
    interval_cases x <;> interval_cases v <;> decide

/-- **The corrected check table meets `HubCrossCutLaws`**: side bit `1` at every cut, place bits
`0`, side bits `[2 ≤ j ≤ 8]` along `B_0` and `[1 ≤ j ≤ 7]` along `B_{n-1}`, the same side bits
along the hub A-edges, places alternating with `u + t`, signs alternating with `u`. -/
theorem hubCrossCutLaws_hubCheck :
    HubCrossCutLaws 10 10 checkS (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) checkO checkO hubCheckBeta0 hubCheckBeta1 :=
  ⟨edgeCutLaws_hubCheck, ⟨_, _, hubCrossTab_hubCheck⟩, ⟨_, _, _, _, hubCrossTab_hubCheck_swap⟩⟩

end ConwayThrackle.Gen.EightHub
