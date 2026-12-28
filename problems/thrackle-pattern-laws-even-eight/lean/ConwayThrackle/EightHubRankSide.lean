import ConwayThrackle.EightCutPotential
import ConwayThrackle.EightHubGapHeight

set_option autoImplicit false

/-!
# The side of the hub edges along a cut

Cut the figure-eight `C_m ∨ C_n` along an A-edge `A_x` with `2 ≤ x ≤ m - 3`, so that both hub
A-edges `A_0`, `A_{m-1}` cross it, and let the B-crossings form one block along every A-edge.

* **Two block ends against an arc of two outer ends** (`prec_sidePair`, `arc_sidePair`). Along a
  cut whose crossings with a family `T` form one block, the arc between side ends of two edges
  outside `T` holds the side ends of two edges of `T` an odd number of times exactly when the two
  ends of `T` lie on different sides and the two outer edges on different sides of the block.
* **The hub arc** (`hubArc_pair`): at the hub the arc `(E(A_{m-1}, a₀), E(A_0, a₀))` holds the
  hub leg ends of two B-edges an odd number of times exactly when they lie on different sides of
  `A_x` and `A_0`, `A_{m-1}` cross `A_x` on different sides of its B-block.
* **The hub ranks** (`hubRank_pair`). The hub walk law (`hubWalk`) read modulo `2`: with `ρ_t(x)`
  the rank of `A_x` along `B_t`, `ρ_0(x) + ρ_{n-1}(x) ≡ m + chg_x + kept_x π_x`, where `chg_x` is
  the bit of the sign change of `A_x` between `B_0` and `B_{n-1}`, `kept_x = 1 + chg_x` and `π_x`
  the bit of `A_0` and `A_{m-1}` crossing `A_x` on different sides of its B-block.
* **The chain along the other cycle** (`hubPot_chain`, `hubRank_parity`). The edge sum modulo `2` at
  every vertex `b_l`, `l ≠ 0`, shifts `ρ_l(x) + [sgn(B_l, A_x) ≠ 1]` by `m`; along the path
  `B_0, …, B_{n-1}` this gives `m n ≡ kept_x π_x`.
* **Along a B-cut** (`hubRank_pair_swap`, `hubRank_parity_swap`, `hubRank_even_swap`). The same
  laws through the swap of the cycles, for a cut `B_s` with `2 ≤ s ≤ n - 3` when the A-crossings
  form one block along every B-edge: `ρ'_{m-1}(s) + ρ'_0(s) ≡ n + chg_s + kept_s π_s` and
  `m n ≡ kept_s π_s`, `ρ'_a(s)` the rank of `B_s` along `A_a`. On an eight with `m` or `n` even: if
  `B_s` crosses `A_{m-1}` and `A_0` with one sign, then `B_0` and `B_{n-1}` cross `B_s` on one side
  of its A-block.

Every size `m, n ≥ 3`. decide sites: closed residues modulo `2` in the side cases of leg ends
(`prec_sidePair`) and of two bits (`bz_add_bz`), `(2 : ZMod 2) = 0`, `(1 : ZMod 2) + 1 = 0` and
`(1 : ZMod 2) ≠ 0`.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (bz bz_true bz_false zmod2_add_self)

section SidePair

variable {V E : Type} {G : DGraph V E}

/-- **One outer end against two block ends.** Along a cut `r` whose `T`-crossings form one block,
for a side end `X` of `k ∈ S` and side ends `Y₀`, `Y₁` of `b₀, b₁ ∈ T`:
`[X ≺ Y₁] + [X ≺ Y₀] = ([Y₀ left] + [Y₁ left]) [b₀ <_r k]` in `ZMod 2`. -/
theorem prec_sidePair (Q : Pattern G) {S T : E → Prop} (hB : Block Q S T) {r k b₀ b₁ : E}
    (hr : S r) (hk : S k) (h₀ : T b₀) (h₁ : T b₁) (ik : G.Indep r k) (i₀ : G.Indep r b₀)
    (i₁ : G.Indep r b₁) (k₀ : k ≠ b₀) (k₁ : k ≠ b₁) {X Y₀ Y₁ : LegEnd E}
    (hX : X = .left k ∨ X = .right k) (hY₀ : Y₀ = .left b₀ ∨ Y₀ = .right b₀)
    (hY₁ : Y₁ = .left b₁ ∨ Y₁ = .right b₁) :
    bz (prec Q r X Y₁) + bz (prec Q r X Y₀) =
      ((leftBit Y₀ + leftBit Y₁ : ℤ) : ZMod 2) * bz (Q.lt r b₀ k) := by
  have bs : Q.lt r b₁ k = Q.lt r b₀ k :=
    (block_side Q hB hr h₀ h₁ hk i₀ i₁ ik (Ne.symm k₀) (Ne.symm k₁)).symm
  have f₀ : Q.lt r k b₀ = !Q.lt r b₀ k := lt_flip Q i₀ ik (Ne.symm k₀)
  have f₁ : Q.lt r k b₁ = !Q.lt r b₀ k := by rw [lt_flip Q i₁ ik (Ne.symm k₁), bs]
  rcases hX with rfl | rfl <;> rcases hY₀ with rfl | rfl <;> rcases hY₁ with rfl | rfl <;>
    simp only [EightHub.prec_left_left, EightHub.prec_left_right, EightHub.prec_right_left,
      EightHub.prec_right_right, leftBit, f₀, f₁, bs, Int.cast_add, Int.cast_one, Int.cast_zero] <;>
    cases Q.lt r b₀ k <;> decide

/-- **The arc of two outer ends holds two block ends.** Along a cut `r` whose `T`-crossings form
one block, for side ends `P₁`, `P₂` of `k₁, k₂ ∈ S` and side ends `Y₀`, `Y₁` of `b₀, b₁ ∈ T`:
`[Y₁ ∈ (P₁, P₂)] + [Y₀ ∈ (P₁, P₂)] = ([Y₀ left] + [Y₁ left]) ([b₀ <_r k₁] + [b₀ <_r k₂])`. -/
theorem arc_sidePair (Q : Pattern G) {S T : E → Prop} (hB : Block Q S T) {r k₁ k₂ b₀ b₁ : E}
    (hr : S r) (hk₁ : S k₁) (hk₂ : S k₂) (h₀ : T b₀) (h₁ : T b₁) (ik₁ : G.Indep r k₁)
    (ik₂ : G.Indep r k₂) (i₀ : G.Indep r b₀) (i₁ : G.Indep r b₁) (n₁₀ : k₁ ≠ b₀)
    (n₁₁ : k₁ ≠ b₁) (n₂₀ : k₂ ≠ b₀) (n₂₁ : k₂ ≠ b₁) (n₁₂ : k₁ ≠ k₂) {P₁ P₂ Y₀ Y₁ : LegEnd E}
    (hP₁ : P₁ = .left k₁ ∨ P₁ = .right k₁) (hP₂ : P₂ = .left k₂ ∨ P₂ = .right k₂)
    (hY₀ : Y₀ = .left b₀ ∨ Y₀ = .right b₀) (hY₁ : Y₁ = .left b₁ ∨ Y₁ = .right b₁) :
    bz (between Q r Y₁ P₁ P₂) + bz (between Q r Y₀ P₁ P₂) =
      ((leftBit Y₀ + leftBit Y₁ : ℤ) : ZMod 2) * (bz (Q.lt r b₀ k₁) + bz (Q.lt r b₀ k₂)) := by
  have v : ∀ {e : E} {Y : LegEnd E}, G.Indep r e → (Y = .left e ∨ Y = .right e) →
      Valid G r Y := by
    intro e Y he hY
    rcases hY with rfl | rfl <;> exact he
  have ne : ∀ {e f : E} {Y Z : LegEnd E}, e ≠ f → (Y = .left e ∨ Y = .right e) →
      (Z = .left f ∨ Z = .right f) → Y ≠ Z := by
    intro e f Y Z hef hY hZ
    rcases hY with rfl | rfl <;> rcases hZ with rfl | rfl <;> simp [hef]
  rw [between_bz Q r (v i₁ hY₁) (v ik₁ hP₁) (v ik₂ hP₂) (ne (Ne.symm n₁₁) hY₁ hP₁)
      (ne (Ne.symm n₂₁) hY₁ hP₂) (ne n₁₂ hP₁ hP₂),
    between_bz Q r (v i₀ hY₀) (v ik₁ hP₁) (v ik₂ hP₂) (ne (Ne.symm n₁₀) hY₀ hP₁)
      (ne (Ne.symm n₂₀) hY₀ hP₂) (ne n₁₂ hP₁ hP₂)]
  have e₁ := prec_sidePair Q hB hr hk₁ h₀ h₁ ik₁ i₀ i₁ n₁₀ n₁₁ hP₁ hY₀ hY₁
  have e₂ := prec_sidePair Q hB hr hk₂ h₀ h₁ ik₂ i₀ i₁ n₂₀ n₂₁ hP₂ hY₀ hY₁
  linear_combination e₁ + e₂ + zmod2_add_self (bz (prec Q r P₂ P₁))

end SidePair

/-- Two bits differ: the sum of their indicators. -/
theorem bz_add_bz (a b : Bool) : bz a + bz b = if a = b then 0 else 1 := by
  cases a <;> cases b <;> decide

namespace EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self prv_val nxt_eq_iff nxt_inj)

variable {m n : ℕ}

section Hub

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The last edge of `C_k` precedes the first one. -/
theorem prv_zero {k : ℕ} (hk : 0 < k) :
    prv (⟨0, hk⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
  ext
  rw [prv_val]
  simp

/-- An A-edge with `2 ≤ x ≤ m - 3` is independent of both hub A-edges. -/
theorem indep_hubA (x : Fin m) (hx2 : 2 ≤ x.val) (hx3 : x.val + 3 ≤ m) :
    (eight hm hn).Indep (.inl x) (.inl ⟨0, by omega⟩) ∧
      (eight hm hn).Indep (.inl x) (.inl ⟨m - 1, by omega⟩) := by
  have hv : ∀ a b : Fin m, a.val ≠ b.val → a ≠ b := fun a b h e => h (congrArg Fin.val e)
  have nx : (nxt x).val = x.val + 1 := by rw [RankParity.nxt_val]; split_ifs <;> omega
  have n0 : (nxt (⟨0, by omega⟩ : Fin m)).val = 1 := by
    rw [RankParity.nxt_val]; split_ifs <;> simp_all; omega
  have nl : (nxt (⟨m - 1, by omega⟩ : Fin m)).val = 0 := by
    rw [RankParity.nxt_val]; split_ifs <;> simp_all; omega
  have key : ∀ y : Fin m, y ≠ x → nxt y ≠ x → nxt x ≠ y → nxt x ≠ nxt y →
      (eight hm hn).Indep (.inl x) (.inl y) := by
    intro y a b c d
    rw [indep_ll]
    exact ⟨Ne.symm a, Ne.symm a, Ne.symm b, c, d⟩
  constructor
  · refine key _ (hv _ _ (by simp; omega)) (hv _ _ (by rw [n0]; omega))
      (hv _ _ (by rw [nx]; simp)) (hv _ _ (by rw [nx, n0]; omega))
  · refine key _ (hv _ _ (by simp; omega)) (hv _ _ (by rw [nl]; omega))
      (hv _ _ (by rw [nx]; simp; omega)) (hv _ _ (by rw [nx, nl]; omega))

/-- **The hub arc.** Along a cut `A_x` with `2 ≤ x ≤ m - 3` whose B-crossings form one block, the
arc `(E(A_{m-1}, a₀), E(A_0, a₀))` at the hub holds the hub leg ends of `B_{t₁}` and `B_{t₀}`
together `([X₀ left] + [X₁ left]) ([B_{t₀} <_{A_x} A_{m-1}] + [B_{t₀} <_{A_x} A_0])` times
modulo `2`. -/
theorem hubArc_pair (Q : Pattern (eight hm hn)) (hB : Block Q xfc_T xfc_S) (x : Fin m)
    (hx2 : 2 ≤ x.val) (hx3 : x.val + 3 ≤ m) (t₀ t₁ : Fin n) :
    ((vtxArc Q x ⟨0, by omega⟩ (legEnd Q (.inl x) (.inr t₁) (.inl ⟨0, by omega⟩)) +
        vtxArc Q x ⟨0, by omega⟩ (legEnd Q (.inl x) (.inr t₀) (.inl ⟨0, by omega⟩)) : ℤ) :
        ZMod 2) =
      ((leftBit (legEnd Q (.inl x) (.inr t₀) (.inl ⟨0, by omega⟩)) +
          leftBit (legEnd Q (.inl x) (.inr t₁) (.inl ⟨0, by omega⟩)) : ℤ) : ZMod 2) *
        (bz (Q.lt (.inl x) (.inr t₀) (.inl ⟨m - 1, by omega⟩)) +
          bz (Q.lt (.inl x) (.inr t₀) (.inl ⟨0, by omega⟩))) := by
  have cz : ∀ b : Bool, (((if b = true then 1 else 0 : ℤ)) : ZMod 2) = bz b := by
    intro b
    cases b <;> simp [bz]
  have hx : ¬ AtHub x := by
    rw [atHub_iff]
    omega
  obtain ⟨j0, j1⟩ := indep_hubA (hm := hm) (hn := hn) x hx2 hx3
  have iB : ∀ t : Fin n, (eight hm hn).Indep (.inl x) (.inr t) :=
    fun t => (indep_lr _ _).mpr (fun h => hx h.1)
  have sB : ∀ t : Fin n, (eight hm hn).Indep (.inr t) (.inl x) :=
    fun t => (indep_rl _ _).mpr (fun h => hx h.1)
  have hp := prv_zero (show 0 < m by omega)
  have nA : (Sum.inl ⟨m - 1, by omega⟩ : Fin m ⊕ Fin n) ≠ .inl ⟨0, by omega⟩ := by
    intro h
    have := congrArg Fin.val (Sum.inl.inj h)
    simp at this
    omega
  unfold vtxArc
  rw [Int.cast_add, cz, cz, hp]
  exact arc_sidePair Q hB ⟨x, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨t₀, rfl⟩ ⟨t₁, rfl⟩ j1 j0 (iB t₀) (iB t₁)
    (by simp) (by simp) (by simp) (by simp) nA
    (omg_legEnd_side Q (indep_comm.mp j1)) (omg_legEnd_side Q (indep_comm.mp j0))
    (omg_legEnd_side Q (sB t₀)) (omg_legEnd_side Q (sB t₁))

/-- The signed count before `A_x` along `B_t` is the rank of `A_x` modulo `2`. -/
theorem omgPre_mod_two (Q : Pattern (eight hm hn)) (t : Fin n) (x : Fin m) :
    ((omg_pre Q t x : ℤ) : ZMod 2) = (cutRank (swapPat Q) t x : ZMod 2) := by
  unfold omg_pre cutRank
  rw [Int.cast_sum, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [zmodTwo_sign_ite _ _ (fun h => Q.sgn_unit _ _ (Q.lt_dom _ _ _ h).1)]
  rfl

/-- The signed count after `A_x` along `B_t` modulo `2`: `m + 1` plus the rank of `A_x`. -/
theorem omgPost_mod_two (Q : Pattern (eight hm hn)) (t : Fin n) (x : Fin m)
    (hi : (eight hm hn).Indep (.inr t) (.inl x)) :
    ((omg_post Q t x : ℤ) : ZMod 2) = m + 1 + (cutRank (swapPat Q) t x : ZMod 2) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have post : ((omg_post Q t x : ℤ) : ZMod 2) =
      ∑ y : Fin m, if Q.lt (.inr t) (.inl x) (.inl y) = true then 1 else 0 := by
    unfold omg_post
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    exact zmodTwo_sign_ite _ _ (fun h => Q.sgn_unit _ _ (Q.lt_dom _ _ _ h).2)
  have pre : (cutRank (swapPat Q) t x : ZMod 2) =
      ∑ y : Fin m, if Q.lt (.inr t) (.inl y) (.inl x) = true then 1 else 0 := by
    unfold cutRank
    rw [Finset.natCast_card_filter]
    rfl
  have pw : ∀ y : Fin m,
      (if Q.lt (.inr t) (.inl x) (.inl y) = true then 1 else 0 : ZMod 2) +
          (if Q.lt (.inr t) (.inl y) (.inl x) = true then 1 else 0) +
          (if y = x then 1 else 0) =
        if (eight hm hn).Indep (.inr t) (.inl y) then 1 else 0 := by
    intro y
    by_cases hy : y = x
    · subst hy
      rw [Q.lt_irrefl, if_pos rfl, if_pos hi]
      simp
    · rw [if_neg hy]
      by_cases hI : (eight hm hn).Indep (.inr t) (.inl y)
      · rw [if_pos hI]
        have ne : (Sum.inl x : Fin m ⊕ Fin n) ≠ .inl y := fun h => hy (Sum.inl.inj h).symm
        rcases Q.lt_total _ _ _ hi hI ne with h | h
        · rw [h, lt_asymm Q h]
          simp
        · rw [h, lt_asymm Q h]
          simp
      · rw [if_neg hI]
        have n1 : Q.lt (.inr t) (.inl x) (.inl y) = false := by
          cases hh : Q.lt (.inr t) (.inl x) (.inl y)
          · rfl
          · exact absurd (Q.lt_dom _ _ _ hh).2 hI
        have n2 : Q.lt (.inr t) (.inl y) (.inl x) = false := by
          cases hh : Q.lt (.inr t) (.inl y) (.inl x)
          · rfl
          · exact absurd (Q.lt_dom _ _ _ hh).1 hI
        rw [n1, n2]
        simp
  have S := Finset.sum_congr rfl (fun y (_ : y ∈ (Finset.univ : Finset (Fin m))) => pw y)
  have one : (∑ y : Fin m, (if y = x then (1 : ZMod 2) else 0)) = 1 := by simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, one] at S
  have N := crossI_card (hm := hm) (hn := hn) t
  rw [Finset.natCast_card_filter] at N
  rw [post, pre]
  linear_combination S + N -
    ((∑ y : Fin m, if Q.lt (.inr t) (.inl y) (.inl x) = true then (1 : ZMod 2) else 0) + 1) * h2

/-- **The hub ranks along a cut.** Under (K2) and the block law along the A-edges, for a cut
`A_x` with `2 ≤ x ≤ m - 3` and the hub B-edges `B_{t₀}` (leaving the hub) and `B_{t₁}` (entering
it): `ρ_{t₁}(x) + ρ_{t₀}(x) ≡ m + chg_x + kept_x π_x` modulo `2`, with `chg_x` the bit of
`sgn(A_x, B_{t₁}) ≠ sgn(A_x, B_{t₀})`, `kept_x = [sgn(A_x, B_{t₁}) = sgn(A_x, B_{t₀})]` and
`π_x = [B_{t₀} <_{A_x} A_{m-1}] + [B_{t₀} <_{A_x} A_0]`, the bit of `A_{m-1}` and `A_0` crossing
`A_x` on different sides of its B-block. -/
theorem hubRank_pair (Q : Pattern (eight hm hn)) (hK : CondK2 Q) (hB : Block Q xfc_T xfc_S)
    (x : Fin m) (hx2 : 2 ≤ x.val) (hx3 : x.val + 3 ≤ m) (t₀ t₁ : Fin n) (h₀ : t₀.val = 0)
    (h₁ : (nxt t₁).val = 0) :
    ((cutRank (swapPat Q) t₁ x + cutRank (swapPat Q) t₀ x : ℕ) : ZMod 2) =
      m + (if Q.sgn (.inl x) (.inr t₁) = Q.sgn (.inl x) (.inr t₀) then 0 else 1) +
        (if Q.sgn (.inl x) (.inr t₁) = Q.sgn (.inl x) (.inr t₀) then 1 else 0) *
          (if Q.lt (.inl x) (.inr t₀) (.inl ⟨m - 1, by omega⟩) =
              Q.lt (.inl x) (.inr t₀) (.inl ⟨0, by omega⟩) then 0 else 1) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hx0 : x.val ≠ 0 := by omega
  have hx : ¬ AtHub x := by
    rw [atHub_iff]
    omega
  have hx1 : (nxt x).val ≠ 0 := fun h => hx (Or.inr h)
  have i₀ : (eight hm hn).Indep (.inr t₀) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have i₁ : (eight hm hn).Indep (.inr t₁) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have tl₀ : (eight hm hn).tl (.inr t₀) = .inl ⟨0, by omega⟩ := by
    change vB _ t₀ = _
    simp [vB, h₀]
  have hd₁ : (eight hm hn).hd (.inr t₁) = .inl ⟨0, by omega⟩ := by
    change vB _ (nxt t₁) = _
    simp [vB, h₁]
  have W := hubWalk hm hn Q hK hB x hx0 hx1 t₀ t₁ h₀ h₁
  have W2 := congrArg (fun z : ℤ => (z : ZMod 2)) W
  simp only [Int.cast_add, Int.cast_sub] at W2
  rw [omgPre_mod_two, omgPost_mod_two Q t₁ x i₁] at W2
  have A := hubArc_pair Q hB x hx2 hx3 t₀ t₁
  rw [Int.cast_add] at A
  have L₀ : ((leftBit (legEnd Q (.inl x) (.inr t₀) (.inl ⟨0, by omega⟩)) : ℤ) : ZMod 2) =
      1 + sgnBit (Q.sgn (.inr t₀) (.inl x)) := by
    rw [legEnd_tail Q tl₀ i₀]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases Q.sgn_unit _ _ i₀ with h | h <;> rw [h] <;> simp [leftBit, sgnBit, h11]
  have L₁ : ((leftBit (legEnd Q (.inl x) (.inr t₁) (.inl ⟨0, by omega⟩)) : ℤ) : ZMod 2) =
      sgnBit (Q.sgn (.inr t₁) (.inl x)) := by
    rw [legEnd_head Q hd₁ i₁]
    rcases Q.sgn_unit _ _ i₁ with h | h <;> rw [h] <;> simp [leftBit, sgnBit]
  have C := sgnChange_bits _ _ (Q.sgn_unit _ _ i₀) (Q.sgn_unit _ _ i₁)
  have K : (if Q.sgn (.inr t₀) (.inl x) = Q.sgn (.inr t₁) (.inl x) then 1 else 0 : ZMod 2) =
      1 + (if Q.sgn (.inr t₀) (.inl x) = Q.sgn (.inr t₁) (.inl x) then 0 else 1) := by
    split_ifs <;> decide
  rw [Int.cast_add, L₀, L₁] at A
  rw [L₀, L₁] at W2
  have main : ((cutRank (swapPat Q) t₀ x + cutRank (swapPat Q) t₁ x : ℕ) : ZMod 2) =
      m + (if Q.sgn (.inr t₀) (.inl x) = Q.sgn (.inr t₁) (.inl x) then 0 else 1) +
        (if Q.sgn (.inr t₀) (.inl x) = Q.sgn (.inr t₁) (.inl x) then 1 else 0) *
          (if Q.lt (.inl x) (.inr t₀) (.inl ⟨m - 1, by omega⟩) =
              Q.lt (.inl x) (.inr t₀) (.inl ⟨0, by omega⟩) then 0 else 1) := by
    rw [Nat.cast_add, K, C, ← bz_add_bz]
    linear_combination W2 + A -
      ((m : ZMod 2) + sgnBit (Q.sgn (.inr t₀) (.inl x)) + 1 +
        ((vtxArc Q x ⟨0, by omega⟩ (legEnd Q (.inl x) (.inr t₀) (.inl ⟨0, by omega⟩)) : ℤ) :
          ZMod 2)) * h2
  have e : Q.sgn (.inl x) (.inr t₁) = Q.sgn (.inl x) (.inr t₀) ↔
      Q.sgn (.inr t₀) (.inl x) = Q.sgn (.inr t₁) (.inl x) := by
    rw [Q.sgn_anti _ _ i₁, Q.sgn_anti _ _ i₀, neg_inj, eq_comm]
  rw [Nat.add_comm]
  by_cases hc : Q.sgn (.inr t₀) (.inl x) = Q.sgn (.inr t₁) (.inl x)
  · rw [if_pos hc, if_pos hc] at main
    rw [if_pos (e.mpr hc), if_pos (e.mpr hc)]
    exact main
  · rw [if_neg hc, if_neg hc] at main
    rw [if_neg (fun h => hc (e.mp h)), if_neg (fun h => hc (e.mp h))]
    exact main

/-- **The potential along the other cycle.** Under (K2) and the block law along the A-edges, for
`A_x` off the hub the potential `τ_l(x) = ρ_l(x) + [sgn(B_l, A_x) ≠ 1]` grows by `m` at every
vertex `b_l`, `l ≠ 0`, the hub edges included: `τ_d(x) = τ_0(x) + d m` for every `d < n`. -/
theorem hubPot_chain (Q : Pattern (eight hm hn)) (hK : CondK2 Q) (hB : Block Q xfc_T xfc_S)
    (x : Fin m) (hx : ¬ AtHub x) (d : ℕ) (hd : d < n) :
    (cutRank (swapPat Q) ⟨d, hd⟩ x : ZMod 2) + sgnBit (Q.sgn (.inr ⟨d, hd⟩) (.inl x)) =
      (cutRank (swapPat Q) ⟨0, by omega⟩ x : ZMod 2) +
        sgnBit (Q.sgn (.inr ⟨0, by omega⟩) (.inl x)) + (d : ZMod 2) * m := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  induction d with
  | zero => simp
  | succ d ih =>
    have hq : prv (⟨d + 1, hd⟩ : Fin n) = ⟨d, by omega⟩ := by
      ext
      rw [prv_val]
      simp
    have i1 : (eight hm hn).Indep (.inr ⟨d, by omega⟩) (.inl x) :=
      (indep_rl _ _).mpr (fun h => hx h.1)
    have i2 : (eight hm hn).Indep (.inr ⟨d + 1, hd⟩) (.inl x) :=
      (indep_rl _ _).mpr (fun h => hx h.1)
    have E := edgeSum_mod_two Q hK hB x hx ⟨d + 1, hd⟩ (by simp)
    rw [hq, Nat.cast_add, sgnChange_bits _ _ (Q.sgn_unit _ _ i1) (Q.sgn_unit _ _ i2)] at E
    have I := ih (by omega)
    push_cast
    linear_combination E - I +
      (sgnBit (Q.sgn (.inr ⟨d + 1, hd⟩) (.inl x)) + sgnBit (Q.sgn (.inr ⟨d, by omega⟩) (.inl x)) -
        (cutRank (swapPat Q) ⟨0, by omega⟩ x : ZMod 2) -
        sgnBit (Q.sgn (.inr ⟨0, by omega⟩) (.inl x)) - (d : ZMod 2) * m) * h2

/-- **The hub bit is the parity of the size.** Under (K2) and the block law along the A-edges,
for a cut `A_x` with `2 ≤ x ≤ m - 3`: `m n ≡ kept_x π_x` modulo `2`, where
`kept_x = [sgn(A_x, B_{n-1}) = sgn(A_x, B_0)]` and `π_x` is the bit of `A_{m-1}` and `A_0`
crossing `A_x` on different sides of its B-block. -/
theorem hubRank_parity (Q : Pattern (eight hm hn)) (hK : CondK2 Q) (hB : Block Q xfc_T xfc_S)
    (x : Fin m) (hx2 : 2 ≤ x.val) (hx3 : x.val + 3 ≤ m) :
    ((m * n : ℕ) : ZMod 2) =
      (if Q.sgn (.inl x) (.inr ⟨n - 1, by omega⟩) = Q.sgn (.inl x) (.inr ⟨0, by omega⟩)
        then 1 else 0) *
        (if Q.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩) =
            Q.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) then 0 else 1) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hx : ¬ AtHub x := by
    rw [atHub_iff]
    omega
  have hl : (nxt (⟨n - 1, by omega⟩ : Fin n)).val = 0 := by
    rw [RankParity.nxt_val]; split_ifs <;> simp_all; omega
  have R := hubRank_pair Q hK hB x hx2 hx3 ⟨0, by omega⟩ ⟨n - 1, by omega⟩ rfl hl
  have Ch := hubPot_chain Q hK hB x hx (n - 1) (by omega)
  have i₀ : (eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hx h.1)
  have i₁ : (eight hm hn).Indep (.inr ⟨n - 1, by omega⟩) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hx h.1)
  have j₀ : (eight hm hn).Indep (.inl x) (.inr ⟨0, by omega⟩) := indep_comm.mp i₀
  have j₁ : (eight hm hn).Indep (.inl x) (.inr ⟨n - 1, by omega⟩) := indep_comm.mp i₁
  have b₀ : sgnBit (Q.sgn (.inl x) (.inr ⟨0, by omega⟩)) =
      sgnBit (Q.sgn (.inr ⟨0, by omega⟩) (.inl x)) + 1 := by
    rw [Q.sgn_anti _ _ i₀, sgnBit_neg _ (Q.sgn_unit _ _ i₀)]
  have b₁ : sgnBit (Q.sgn (.inl x) (.inr ⟨n - 1, by omega⟩)) =
      sgnBit (Q.sgn (.inr ⟨n - 1, by omega⟩) (.inl x)) + 1 := by
    rw [Q.sgn_anti _ _ i₁, sgnBit_neg _ (Q.sgn_unit _ _ i₁)]
  rw [Nat.cast_add, sgnChange_bits _ _ (Q.sgn_unit _ _ j₁) (Q.sgn_unit _ _ j₀), b₀, b₁] at R
  have cn : ((n - 1 : ℕ) : ZMod 2) = (n : ZMod 2) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  rw [cn] at Ch
  push_cast
  linear_combination R - Ch -
    ((cutRank (swapPat Q) ⟨0, by omega⟩ x : ZMod 2) -
      sgnBit (Q.sgn (.inr ⟨n - 1, by omega⟩) (.inl x)) - m - 1) * h2

/-- **The hub side law along a B-cut.** Under (K2) and the block law along the B-edges (along
every B-edge the A-crossings form one block), for a cut `B_s` with `2 ≤ s ≤ n - 3`:
`ρ'_{m-1}(s) + ρ'_0(s) ≡ n + chg_s + kept_s π_s` modulo `2`, with `ρ'_a(s)` the rank of `B_s`
along `A_a` (`cutRank`), `chg_s = [sgn(B_s, A_{m-1}) ≠ sgn(B_s, A_0)]`, `kept_s = 1 + chg_s` and
`π_s = [A_0 <_{B_s} B_{n-1}] + [A_0 <_{B_s} B_0]`, the bit of `B_0` and `B_{n-1}` crossing `B_s`
on different sides of its A-block. -/
theorem hubRank_pair_swap (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_S xfc_T) (s : Fin n) (hs2 : 2 ≤ s.val) (hs3 : s.val + 3 ≤ n) :
    ((cutRank P ⟨m - 1, by omega⟩ s + cutRank P ⟨0, by omega⟩ s : ℕ) : ZMod 2) =
      n + (if P.sgn (.inr s) (.inl ⟨m - 1, by omega⟩) = P.sgn (.inr s) (.inl ⟨0, by omega⟩)
          then 0 else 1) +
        (if P.sgn (.inr s) (.inl ⟨m - 1, by omega⟩) = P.sgn (.inr s) (.inl ⟨0, by omega⟩)
          then 1 else 0) *
          (if P.lt (.inr s) (.inl ⟨0, by omega⟩) (.inr ⟨n - 1, by omega⟩) =
              P.lt (.inr s) (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) then 0 else 1) := by
  have hl : (nxt (⟨m - 1, by omega⟩ : Fin m)).val = 0 := by
    rw [RankParity.nxt_val]; split_ifs <;> simp_all; omega
  exact hubRank_pair (swapPat P) (condK2_swapPat P hK) (block_swapPat P hB) s hs2 hs3
    ⟨0, by omega⟩ ⟨m - 1, by omega⟩ rfl hl

/-- **The hub bit along a B-cut is the parity of the size.** Under (K2) and the block law along
the B-edges, for a cut `B_s` with `2 ≤ s ≤ n - 3`: `m n ≡ kept_s π_s` modulo `2`. -/
theorem hubRank_parity_swap (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_S xfc_T) (s : Fin n) (hs2 : 2 ≤ s.val) (hs3 : s.val + 3 ≤ n) :
    ((m * n : ℕ) : ZMod 2) =
      (if P.sgn (.inr s) (.inl ⟨m - 1, by omega⟩) = P.sgn (.inr s) (.inl ⟨0, by omega⟩)
          then 1 else 0) *
        (if P.lt (.inr s) (.inl ⟨0, by omega⟩) (.inr ⟨n - 1, by omega⟩) =
            P.lt (.inr s) (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) then 0 else 1) := by
  rw [Nat.mul_comm]
  exact hubRank_parity (swapPat P) (condK2_swapPat P hK) (block_swapPat P hB) s hs2 hs3

/-- **One side of the block on even eights.** Under (K2) and the block law along the B-edges, on
`C_m ∨ C_n` with `m` or `n` even, for a cut `B_s` with `2 ≤ s ≤ n - 3`: if `B_s` crosses `A_{m-1}`
and `A_0` with one sign, then `B_0` and `B_{n-1}` cross `B_s` on one side of its A-block. -/
theorem hubRank_even_swap (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_S xfc_T) (hev : Even m ∨ Even n) (s : Fin n) (hs2 : 2 ≤ s.val)
    (hs3 : s.val + 3 ≤ n)
    (hc : P.sgn (.inr s) (.inl ⟨m - 1, by omega⟩) = P.sgn (.inr s) (.inl ⟨0, by omega⟩)) :
    P.lt (.inr s) (.inl ⟨0, by omega⟩) (.inr ⟨n - 1, by omega⟩) =
      P.lt (.inr s) (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have R := hubRank_parity_swap P hK hB s hs2 hs3
  have z : ((m * n : ℕ) : ZMod 2) = 0 := by
    rcases hev with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]
      push_cast
      linear_combination ((k : ZMod 2) * n) * h2
    · rw [hk]
      push_cast
      linear_combination ((m : ZMod 2) * k) * h2
  rw [z, if_pos hc, one_mul] at R
  by_contra h
  rw [if_neg h] at R
  exact absurd R (by decide)

end Hub

end EightHub

end ConwayThrackle.Gen
