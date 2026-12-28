import ConwayThrackle.EightLegFree
import ConwayThrackle.EightOmegaEdgeSum

set_option autoImplicit false

/-!
# The potential of a cut along the other cycle

Cut the figure-eight `C_m ∨ C_n` along a B-edge `B_s` off the hub and read the A-edges in its
order: `ρ_s(A_a)` is the number of A-edges before `A_a` (`cutRank (swapPat P) s a`). The
**potential** of `A_a` along `B_s` is `τ_s(A_a) = ρ_s(A_a) + [sgn(A_a, B_s) ≠ 1]` in `ZMod 2`
(`sgnBit`, `cutPot`). Every size `m, n ≥ 3`.

* **The cup of a vertex** (`cutPot_pair_eq_legs`, `cutRes_eq_legs`). Under (K2) the potentials
  of the two edges of the cup at `a_v` add up to the signed meetings of its legs with the other
  cups, modulo `2`: `cup_rank_parity` with the sign change written as a sum of two bits.
* **One residue for all cuts** (`block_swapPat_rev`, `cupLegs_swap_cut_free`, `row_parity`,
  `cutRes_cut_free`). When along every A-edge the B-crossings form one block, the cup legs
  along a B-cut do not depend on the cut (`cupLegs_cut_free` through the swap of the cycles),
  so `ρ_s(A_{v-1}) + ρ_s(A_v) + [the cut B_s changes sign at a_v]` is one residue `c_v` for
  every cut `B_s` off the hub.
* **The potentials of two cuts differ by a constant** (`cycle_const_of_prv`, `cutPot_const`).
* **Adjacent cuts** (`atHub_card`, `crossI_card`, `zmodTwo_sign_ite`, `edgeSum_mod_two`,
  `one_off_hub`, `cutPot_shift`, `rank_shift`). The edge sum (`omg_edgeSum`) read modulo `2` gives
  `ρ_{l-1}(A_x) + ρ_l(A_x) ≡ m + [the cut A_x changes sign at b_l]` at every A-edge `A_x` off
  the hub; with the constant difference of the potentials, for two adjacent cuts `B_{l-1}`,
  `B_l` off the hub `τ_l(A_a) = τ_{l-1}(A_a) + m` at every A-edge, the hub edges `A_0`,
  `A_{m-1}` included. The residues `c_v` of two cuts agree by the block law and (K2):
  comparing cuts gives no contradiction.
* **All cuts** (`atHub_iff`, `cutPot_closed`): `τ_{d+1}(A_a) = τ_1(A_a) + d m` along every cut
  `B_{d+1}` off the hub.

decide sites: closed residues modulo `2` at the four pairs of signs `±1` (`sgnChange_bits`,
`sgnBit_neg`), `(2 : ZMod 2) = 0` and `((-1 : ℤ) : ZMod 2) = 1`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self prv_val nxt_eq_iff)

variable {m n : ℕ}

section Swap

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The block law along the A-edges is the block law along the second cycle of the swap. -/
theorem block_swapPat_rev (P : Pattern (eight hm hn)) (hB : Block P xfc_T xfc_S) :
    Block (swapPat P) xfc_S xfc_T := by
  rintro e f g k ⟨j, rfl⟩ ⟨i, rfl⟩ ⟨i', rfl⟩ ⟨j', rfl⟩ h1 h2
  exact hB (.inl j) (.inr i) (.inr i') (.inl j') ⟨j, rfl⟩ ⟨i, rfl⟩ ⟨i', rfl⟩ ⟨j', rfl⟩ h1 h2

/-- **The cup legs along a B-cut do not depend on the cut.** On `Block P xfc_T xfc_S`, for two
cuts `B_s`, `B_t` off the hub, the signed meetings of the legs of the cups at `a_v` and `a_w`
agree. -/
theorem cupLegs_swap_cut_free (P : Pattern (eight hm hn)) (hB : Block P xfc_T xfc_S)
    (s t : Fin n) (hs : ¬ AtHub s) (ht : ¬ AtHub t) (v w : Fin m) :
    cupLegs (swapPat P) s v w = cupLegs (swapPat P) t v w :=
  cupLegs_cut_free (swapPat P) (block_swapPat_rev P hB) s t hs ht v w

end Swap

/-- The bit of a sign: `0` for `1`, `1` otherwise. -/
def sgnBit (s : ℤ) : ZMod 2 := if s = 1 then 0 else 1

/-- The bit of a change of sign is the sum of the bits of the two signs. -/
theorem sgnChange_bits (s₁ s₂ : ℤ) (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1) :
    (if s₁ = s₂ then 0 else 1 : ZMod 2) = sgnBit s₁ + sgnBit s₂ := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide

/-- The bit of the opposite sign. -/
theorem sgnBit_neg (s : ℤ) (h : s = 1 ∨ s = -1) : sgnBit (-s) = sgnBit s + 1 := by
  rcases h with rfl | rfl <;> decide

/-- A sign read modulo `2` is `1`. -/
theorem zmodTwo_sign_ite (c : Prop) [Decidable c] (s : ℤ) (hs : c → s = 1 ∨ s = -1) :
    ((if c then s else 0 : ℤ) : ZMod 2) = if c then 1 else 0 := by
  by_cases h : c
  · rw [if_pos h, if_pos h]
    rcases hs h with rfl | rfl
    · rw [Int.cast_one]
    · rw [Int.cast_neg, Int.cast_one]
      decide
  · rw [if_neg h, if_neg h, Int.cast_zero]

/-- A function on the cycle `C_k` with equal values at the two ends of every edge is
constant. -/
theorem cycle_const_of_prv {k : ℕ} (hk : 0 < k) {α : Type} (f : Fin k → α)
    (h : ∀ v : Fin k, f (prv v) = f v) (a : Fin k) : f a = f ⟨0, hk⟩ := by
  suffices key : ∀ (j : ℕ) (hj : j < k), f ⟨j, hj⟩ = f ⟨0, hk⟩ from key a.val a.isLt
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have e : prv (⟨j + 1, hj⟩ : Fin k) = ⟨j, by omega⟩ := by
      ext
      rw [prv_val]
      simp
    rw [← h ⟨j + 1, hj⟩, e]
    exact ih (by omega)

/-- The hub edges of `C_k` are `0` and its predecessor `k - 1`. -/
theorem atHub_card {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter fun y : Fin k => AtHub y).card = 2 := by
  have h0 : 0 < k := by omega
  have e : (Finset.univ.filter fun y : Fin k => AtHub y) = {⟨0, h0⟩, prv ⟨0, h0⟩} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr ((nxt_eq_iff y ⟨0, h0⟩).mp (Fin.ext h))
    · rintro (h | h)
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h, nxt_prv])
  rw [e, Finset.card_pair (prv_ne_self hk ⟨0, h0⟩).symm]

/-- An index of `C_k` is at the hub exactly when it is `0` or `k - 1`. -/
theorem atHub_iff {k : ℕ} (s : Fin k) : AtHub s ↔ s.val = 0 ∨ s.val + 1 = k := by
  unfold AtHub
  rw [RankParity.nxt_val]
  have := s.isLt
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      by_contra hc
      rw [if_neg hc] at h
      omega
  · rintro (h | h)
    · exact Or.inl h
    · right
      rw [if_pos h]

/-- An A-edge off the hub of `C_m`, `m ≥ 3`: the edge `A_1`. -/
theorem one_off_hub (hm : 3 ≤ m) : ¬ AtHub (⟨1, by omega⟩ : Fin m) := by
  rintro (h | h)
  · simp at h
  · have e := (nxt_eq_iff (⟨1, by omega⟩ : Fin m) ⟨0, by omega⟩).mp (Fin.ext h)
    have e2 := congrArg Fin.val e
    rw [prv_val] at e2
    simp at e2
    omega

section Pot

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The potential of `B_a` along the cut `A_x`: its rank and the bit of its sign. -/
def cutPot (P : Pattern (eight hm hn)) (x : Fin m) (a : Fin n) : ZMod 2 :=
  (cutRank P x a : ZMod 2) + sgnBit (P.sgn (.inr a) (.inl x))

/-- **The cup of a vertex in potentials.** Under (K2), along a cut `A_x` off the hub, the
potentials of the two edges of the cup at `b_v` add up to the signed meetings of its legs,
modulo `2`. -/
theorem cutPot_pair_eq_legs (P : Pattern (eight hm hn)) (hK : CondK2 P) (x : Fin m)
    (hx : ¬ AtHub x) (v : Fin n) :
    cutPot P x (prv v) + cutPot P x v = ((∑ w : Fin n, cupLegs P x v w : ℤ) : ZMod 2) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have iB : ∀ c : Fin n, (eight hm hn).Indep (.inr c) (.inl x) :=
    fun c => (indep_rl _ _).mpr (fun h => hx h.1)
  have e := cup_rank_parity P hK x hx v
  rw [Nat.cast_add, sgnChange_bits _ _ (P.sgn_unit _ _ (iB (prv v))) (P.sgn_unit _ _ (iB v))] at e
  unfold cutPot
  linear_combination e + (sgnBit (P.sgn (.inr (prv v)) (.inl x)) +
    sgnBit (P.sgn (.inr v) (.inl x))) * h2

/-- **The residue of a cup**: the ranks of its two edges and the bit of the sign change. -/
theorem cutRes_eq_legs (P : Pattern (eight hm hn)) (hK : CondK2 P) (x : Fin m)
    (hx : ¬ AtHub x) (v : Fin n) :
    ((cutRank P x (prv v) + cutRank P x v : ℕ) : ZMod 2) +
        (if P.sgn (.inr (prv v)) (.inl x) = P.sgn (.inr v) (.inl x) then 0 else 1) =
      ((∑ w : Fin n, cupLegs P x v w : ℤ) : ZMod 2) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [cup_rank_parity P hK x hx v]
  linear_combination
    (if P.sgn (.inr (prv v)) (.inl x) = P.sgn (.inr v) (.inl x) then 0 else 1 : ZMod 2) * h2

/-- **The row parity in potentials.** Under (K2) and the block law along the A-edges, the potentials
of the two edges of the cup at `a_v` have one sum along every cut `B_s` off the hub. -/
theorem row_parity (P : Pattern (eight hm hn)) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (s t : Fin n) (hs : ¬ AtHub s) (ht : ¬ AtHub t) (v : Fin m) :
    cutPot (swapPat P) s (prv v) + cutPot (swapPat P) s v =
      cutPot (swapPat P) t (prv v) + cutPot (swapPat P) t v := by
  rw [cutPot_pair_eq_legs (swapPat P) (condK2_swapPat P hK) s hs v,
    cutPot_pair_eq_legs (swapPat P) (condK2_swapPat P hK) t ht v,
    Finset.sum_congr rfl (fun w _ => cupLegs_swap_cut_free P hB s t hs ht v w)]

/-- **The row parity.** Under (K2) and the block law along the A-edges, the residue
`ρ_s(A_{v-1}) + ρ_s(A_v) + [sgn(A_{v-1}, B_s) ≠ sgn(A_v, B_s)]` modulo `2` is one constant `c_v`
for all cuts `B_s` off the hub. -/
theorem cutRes_cut_free (P : Pattern (eight hm hn)) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (s t : Fin n) (hs : ¬ AtHub s) (ht : ¬ AtHub t) (v : Fin m) :
    ((cutRank (swapPat P) s (prv v) + cutRank (swapPat P) s v : ℕ) : ZMod 2) +
        (if P.sgn (.inl (prv v)) (.inr s) = P.sgn (.inl v) (.inr s) then 0 else 1) =
      ((cutRank (swapPat P) t (prv v) + cutRank (swapPat P) t v : ℕ) : ZMod 2) +
        (if P.sgn (.inl (prv v)) (.inr t) = P.sgn (.inl v) (.inr t) then 0 else 1) := by
  have e₁ : ((cutRank (swapPat P) s (prv v) + cutRank (swapPat P) s v : ℕ) : ZMod 2) +
        (if P.sgn (.inl (prv v)) (.inr s) = P.sgn (.inl v) (.inr s) then 0 else 1) =
      ((∑ w : Fin m, cupLegs (swapPat P) s v w : ℤ) : ZMod 2) :=
    cutRes_eq_legs (swapPat P) (condK2_swapPat P hK) s hs v
  have e₂ : ((cutRank (swapPat P) t (prv v) + cutRank (swapPat P) t v : ℕ) : ZMod 2) +
        (if P.sgn (.inl (prv v)) (.inr t) = P.sgn (.inl v) (.inr t) then 0 else 1) =
      ((∑ w : Fin m, cupLegs (swapPat P) t v w : ℤ) : ZMod 2) :=
    cutRes_eq_legs (swapPat P) (condK2_swapPat P hK) t ht v
  rw [e₁, e₂, Finset.sum_congr rfl (fun w _ => cupLegs_swap_cut_free P hB s t hs ht v w)]

/-- **The potentials of two cuts differ by a constant** along the A-cycle. -/
theorem cutPot_const (P : Pattern (eight hm hn)) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (s t : Fin n) (hs : ¬ AtHub s) (ht : ¬ AtHub t) (a : Fin m) :
    cutPot (swapPat P) s a + cutPot (swapPat P) t a =
      cutPot (swapPat P) s ⟨0, by omega⟩ + cutPot (swapPat P) t ⟨0, by omega⟩ := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  refine cycle_const_of_prv (by omega)
    (fun b => cutPot (swapPat P) s b + cutPot (swapPat P) t b) (fun v => ?_) a
  have e := row_parity P hK hB s t hs ht v
  linear_combination e + (cutPot (swapPat P) t (prv v) - cutPot (swapPat P) s v) * h2

/-- The A-edges independent of `B_b` are all of them or all but the two hub edges: their number
is `m` modulo `2`. -/
theorem crossI_card (b : Fin n) :
    (((Finset.univ.filter fun y : Fin m => (eight hm hn).Indep (.inr b) (.inl y)).card : ℕ) :
      ZMod 2) = m := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  by_cases hb : AtHub b
  · have e : (Finset.univ.filter fun y : Fin m => (eight hm hn).Indep (.inr b) (.inl y)) =
        Finset.univ.filter fun y : Fin m => ¬ AtHub y := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, indep_rl, CrossI]
      tauto
    rw [e]
    have c := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun y : Fin m => AtHub y)
    rw [Finset.card_univ, Fintype.card_fin, atHub_card (by omega)] at c
    have c3 := congrArg (fun z : ℕ => (z : ZMod 2)) c
    simp only [Nat.cast_add, Nat.cast_ofNat] at c3
    linear_combination c3 - h2
  · have e : (Finset.univ.filter fun y : Fin m => (eight hm hn).Indep (.inr b) (.inl y)) =
        Finset.univ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, indep_rl, CrossI]
      tauto
    rw [e, Finset.card_univ, Fintype.card_fin]

/-- **The edge sum modulo `2`.** Under (K2) and the block law along the A-edges, for an A-edge `A_x`
off the hub and a vertex `b_l` off the hub, the ranks of `A_x` along `B_{l-1}` and along `B_l`
add up to `m` plus the bit of the sign change of the cut `A_x` at `b_l`. -/
theorem edgeSum_mod_two (P : Pattern (eight hm hn)) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (x : Fin m) (hx : ¬ AtHub x) (l : Fin n) (hl : l.val ≠ 0) :
    ((cutRank (swapPat P) (prv l) x + cutRank (swapPat P) l x : ℕ) : ZMod 2) =
      m + if P.sgn (.inr (prv l)) (.inl x) = P.sgn (.inr l) (.inl x) then 0 else 1 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hx0 : x.val ≠ 0 := fun h => hx (Or.inl h)
  have hx1 : (nxt x).val ≠ 0 := fun h => hx (Or.inr h)
  have ix : (eight hm hn).Indep (.inr (prv l)) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have ix' : (eight hm hn).Indep (.inr l) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have E := omg_edgeSum hm hn P hK hB x hx0 hx1 l hl
  have E2 : ((omg_esL P x l : ℤ) : ZMod 2) = ((omg_esR P x l : ℤ) : ZMod 2) := by rw [E]
  have L2 : ((omg_esL P x l : ℤ) : ZMod 2) =
      ∑ y : Fin m, ((if P.lt (.inr (prv l)) (.inl x) (.inl y) = true then 1 else 0 : ZMod 2) +
        (if P.lt (.inr l) (.inl y) (.inl x) = true then 1 else 0)) := by
    unfold omg_esL
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Int.cast_add, zmodTwo_sign_ite _ _ (fun h => P.sgn_unit _ _ (P.lt_dom _ _ _ h).2),
      zmodTwo_sign_ite _ _ (fun h => P.sgn_unit _ _ (P.lt_dom _ _ _ h).1)]
  have R2' : ((omg_esR P x l : ℤ) : ZMod 2) =
      if P.sgn (.inr (prv l)) (.inl x) = P.sgn (.inr l) (.inl x) then 1 else 0 := by
    unfold omg_esR
    refine zmodTwo_sign_ite _ _ (fun _ => ?_)
    rcases P.sgn_unit _ _ ix' with h | h <;> rw [h] <;> norm_num
  rw [L2, R2', Finset.sum_add_distrib] at E2
  have pw : ∀ y : Fin m,
      (if P.lt (.inr (prv l)) (.inl x) (.inl y) = true then 1 else 0 : ZMod 2) +
          (if P.lt (.inr (prv l)) (.inl y) (.inl x) = true then 1 else 0) +
          (if y = x then 1 else 0) =
        if (eight hm hn).Indep (.inr (prv l)) (.inl y) then 1 else 0 := by
    intro y
    by_cases hy : y = x
    · subst hy
      rw [P.lt_irrefl, if_pos rfl, if_pos ix]
      simp
    · rw [if_neg hy]
      by_cases hI : (eight hm hn).Indep (.inr (prv l)) (.inl y)
      · rw [if_pos hI]
        have ne : (Sum.inl x : Fin m ⊕ Fin n) ≠ .inl y := fun h => hy (Sum.inl.inj h).symm
        rcases P.lt_total _ _ _ ix hI ne with h | h
        · rw [h, lt_asymm P h]
          simp
        · rw [h, lt_asymm P h]
          simp
      · rw [if_neg hI]
        have n1 : P.lt (.inr (prv l)) (.inl x) (.inl y) = false := by
          cases hh : P.lt (.inr (prv l)) (.inl x) (.inl y)
          · rfl
          · exact absurd (P.lt_dom _ _ _ hh).2 hI
        have n2 : P.lt (.inr (prv l)) (.inl y) (.inl x) = false := by
          cases hh : P.lt (.inr (prv l)) (.inl y) (.inl x)
          · rfl
          · exact absurd (P.lt_dom _ _ _ hh).1 hI
        rw [n1, n2]
        simp
  have S := Finset.sum_congr rfl (fun y (_ : y ∈ (Finset.univ : Finset (Fin m))) => pw y)
  have one : (∑ y : Fin m, (if y = x then (1 : ZMod 2) else 0)) = 1 := by simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, one] at S
  have N := crossI_card (hm := hm) (hn := hn) (prv l)
  rw [Finset.natCast_card_filter] at N
  have R1 : ((cutRank (swapPat P) (prv l) x : ℕ) : ZMod 2) =
      ∑ y : Fin m, if P.lt (.inr (prv l)) (.inl y) (.inl x) = true then 1 else 0 := by
    unfold cutRank
    rw [Finset.natCast_card_filter]
    rfl
  have R2 : ((cutRank (swapPat P) l x : ℕ) : ZMod 2) =
      ∑ y : Fin m, if P.lt (.inr l) (.inl y) (.inl x) = true then 1 else 0 := by
    unfold cutRank
    rw [Finset.natCast_card_filter]
    rfl
  rw [Nat.cast_add, R1, R2]
  split_ifs at E2 ⊢ with hk
  · linear_combination S + N + E2 -
      (∑ y : Fin m, (if P.lt (.inr (prv l)) (.inl x) (.inl y) = true then (1 : ZMod 2) else 0)) *
        h2
  · linear_combination S + N + E2 -
      ((∑ y : Fin m, (if P.lt (.inr (prv l)) (.inl x) (.inl y) = true then (1 : ZMod 2) else 0)) +
        1) * h2

/-- **The potential of every A-edge shifts by `m` between adjacent cuts.** Under (K2) and the
block law along the A-edges, for adjacent cuts `B_{l-1}`, `B_l` off the hub and every A-edge
`A_a`, the hub edges included: `τ_{l-1}(A_a) + τ_l(A_a) = m`. -/
theorem cutPot_shift (P : Pattern (eight hm hn)) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (l : Fin n) (hp : ¬ AtHub (prv l)) (hl : ¬ AtHub l) (a : Fin m) :
    cutPot (swapPat P) (prv l) a + cutPot (swapPat P) l a = m := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hl0 : l.val ≠ 0 := fun h => hl (Or.inl h)
  have x1 := one_off_hub hm
  rw [cutPot_const P hK hB (prv l) l hp hl a,
    ← cutPot_const P hK hB (prv l) l hp hl ⟨1, by omega⟩]
  have E := edgeSum_mod_two P hK hB ⟨1, by omega⟩ x1 l hl0
  have i1 : (eight hm hn).Indep (.inr (prv l)) (.inl ⟨1, by omega⟩) :=
    (indep_rl _ _).mpr (fun h => x1 h.1)
  have i2 : (eight hm hn).Indep (.inr l) (.inl ⟨1, by omega⟩) :=
    (indep_rl _ _).mpr (fun h => x1 h.1)
  rw [Nat.cast_add, sgnChange_bits _ _ (P.sgn_unit _ _ i1) (P.sgn_unit _ _ i2)] at E
  change (cutRank (swapPat P) (prv l) ⟨1, by omega⟩ : ZMod 2) +
      sgnBit (P.sgn (.inl ⟨1, by omega⟩) (.inr (prv l))) +
      ((cutRank (swapPat P) l ⟨1, by omega⟩ : ZMod 2) +
      sgnBit (P.sgn (.inl ⟨1, by omega⟩) (.inr l))) = m
  rw [P.sgn_anti _ _ i1, P.sgn_anti _ _ i2, sgnBit_neg _ (P.sgn_unit _ _ i1),
    sgnBit_neg _ (P.sgn_unit _ _ i2)]
  linear_combination E + (sgnBit (P.sgn (.inr (prv l)) (.inl ⟨1, by omega⟩)) +
    sgnBit (P.sgn (.inr l) (.inl ⟨1, by omega⟩)) + 1) * h2

/-- **The ranks of every A-edge along adjacent cuts**, the hub edges included: under (K2) and the
block law along the A-edges, `ρ_{l-1}(A_a) + ρ_l(A_a) ≡ m + [sgn(A_a, B_{l-1}) ≠ sgn(A_a, B_l)]`
for adjacent cuts `B_{l-1}`, `B_l` off the hub. -/
theorem rank_shift (P : Pattern (eight hm hn)) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (l : Fin n) (hp : ¬ AtHub (prv l)) (hl : ¬ AtHub l) (a : Fin m) :
    ((cutRank (swapPat P) (prv l) a + cutRank (swapPat P) l a : ℕ) : ZMod 2) =
      m + if P.sgn (.inl a) (.inr (prv l)) = P.sgn (.inl a) (.inr l) then 0 else 1 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have i1 : (eight hm hn).Indep (.inl a) (.inr (prv l)) := (indep_lr _ _).mpr (fun h => hp h.2)
  have i2 : (eight hm hn).Indep (.inl a) (.inr l) := (indep_lr _ _).mpr (fun h => hl h.2)
  have e := cutPot_shift P hK hB l hp hl a
  have e' : (cutRank (swapPat P) (prv l) a : ZMod 2) + sgnBit (P.sgn (.inl a) (.inr (prv l))) +
      ((cutRank (swapPat P) l a : ZMod 2) + sgnBit (P.sgn (.inl a) (.inr l))) = m := e
  rw [Nat.cast_add, sgnChange_bits _ _ (P.sgn_unit _ _ i1) (P.sgn_unit _ _ i2)]
  linear_combination e' - (sgnBit (P.sgn (.inl a) (.inr (prv l))) +
    sgnBit (P.sgn (.inl a) (.inr l))) * h2

/-- **The potentials along all cuts in closed form.** Under (K2) and the block law along the
A-edges, along the cut `B_{d+1}` off the hub every A-edge has the potential it has along `B_1`
plus `d m`: `τ_{d+1}(A_a) = τ_1(A_a) + d m`. -/
theorem cutPot_closed (P : Pattern (eight hm hn)) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (a : Fin m) (d : ℕ) (hd : d + 2 < n) :
    cutPot (swapPat P) ⟨d + 1, by omega⟩ a =
      cutPot (swapPat P) ⟨1, by omega⟩ a + (d : ZMod 2) * m := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  induction d with
  | zero => simp
  | succ d ih =>
    have hq : prv (⟨d + 1 + 1, by omega⟩ : Fin n) = ⟨d + 1, by omega⟩ := by
      ext
      rw [prv_val]
      simp
    have nh1 : ¬ AtHub (⟨d + 1, by omega⟩ : Fin n) := by
      rw [atHub_iff]
      change ¬ (d + 1 = 0 ∨ d + 1 + 1 = n)
      omega
    have nh2 : ¬ AtHub (⟨d + 1 + 1, by omega⟩ : Fin n) := by
      rw [atHub_iff]
      change ¬ (d + 1 + 1 = 0 ∨ d + 1 + 1 + 1 = n)
      omega
    have e := cutPot_shift P hK hB ⟨d + 1 + 1, by omega⟩ (by rw [hq]; exact nh1) nh2 a
    rw [hq, ih (by omega)] at e
    push_cast
    linear_combination e - (cutPot (swapPat P) ⟨1, by omega⟩ a + (d : ZMod 2) * m) * h2

end Pot

end ConwayThrackle.Gen.EightHub
