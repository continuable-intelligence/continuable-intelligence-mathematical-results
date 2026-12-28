import ConwayThrackle.EightCupTable
import ConwayThrackle.GenRegime
import ConwayThrackle.GenSignSys

set_option autoImplicit false

/-!
# The turn law of (K2): a constant sign word against a cycle

Cut along an edge `r` and take a directed path `e₀ → e₁ → e₂` with `e₀, e₂` independent
and all three edges independent of `r`. In (K2) at `(r; hd e₀, hd e₁)` with the edges `e₀, e₁` at
`hd e₀` and `e₁, e₂` at `hd e₁`, three of the four terms vanish (two adjacent pairs and one
equal pair), so the condition reads the one crossing of `e₀` and `e₂`:

* `turn_lhs`: the left side is `[r <_{e₀} e₂] [e₀ <_{e₂} r] sgn(e₀, e₂)`;
* `turn_law_pos`, `turn_law_neg`: when the three edges have the sign `+1` (resp. `-1`)
  against `r`, the right side is `[e₁ <_r e₀] - [e₂ <_r e₁]`
  (resp. `[e₀ <_r e₁] - [e₁ <_r e₂]`), the turn of the order along `r` at `e₁`.

On a cycle whose edges are all independent of `r` and have one sign against `r`, the
first and the last edge along `r` (`exists_first_lt`, `exists_last_lt`) are turns of
opposite values, so the signs of the crossings at distance two along the cycle take both
values (`eight_constWord_turn_signs`, the cycle `B` of `C_m ∨ C_n`, `n ≥ 4`). In the
column regime of `C₁₀ ∨ C₁₀` (`columnS`: the sign bit of `A_a` against `B_b` is
`a mod 2`) every cut `A_x` off the hub sees `B` with one sign (`column_turn_signs`).
The Conway double of the pentagram has one sign at distance two (`p10_dist_two`), so no
pattern with (K2) has the column signs on one row off the hub and the distance-two signs
of `P10` on `B` (`column_p10_no_carrier`).

With the column signs the cups of `A` along a B-edge off the hub lie on the left at even
vertices and on the right at odd ones; in the index order of the A-edges (`columnOB`) no
two cups of one side interleave, against the odd cup parity of `C₁₀`
(`cupTab_pattern_swap`), so no pattern with (K2) has the column signs and the index order
on one B-edge off the hub (`columnB_no_carrier`).

decide sites: the ten values of `SignSys.P10.sgn` at distance two (`p10_dist_two`); the one
fixed row of the column table (`columnRow_cup_zero`).
-/

namespace ConwayThrackle.Gen

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

section Turn

variable (P : Pattern G) {r e₀ e₁ e₂ : E}

/-- **The left side of (K2) on a directed path.** At `(r; hd e₀, hd e₁)` with `e₀, e₁` at
`hd e₀` and `e₁, e₂` at `hd e₁`, only the pair `(e₀, e₂)` contributes. -/
theorem turn_lhs (h01 : G.hd e₀ = G.tl e₁) (h12 : G.hd e₁ = G.tl e₂) (i₀ : G.Indep e₀ r)
    (i₂ : G.Indep e₂ r) :
    term P r (G.hd e₀) (G.hd e₁) e₀ e₁ (epsIn G e₀ (G.hd e₀)) (epsIn G e₁ (G.hd e₁))
        + term P r (G.hd e₀) (G.hd e₁) e₀ e₂ (epsIn G e₀ (G.hd e₀)) (epsOut G e₂ (G.hd e₁))
        + term P r (G.hd e₀) (G.hd e₁) e₁ e₁ (epsOut G e₁ (G.hd e₀)) (epsIn G e₁ (G.hd e₁))
        + term P r (G.hd e₀) (G.hd e₁) e₁ e₂ (epsOut G e₁ (G.hd e₀)) (epsOut G e₂ (G.hd e₁))
      = if G.Indep e₀ e₂ ∧ P.lt e₀ r e₂ = true ∧ P.lt e₂ e₀ r = true then P.sgn e₀ e₂
        else 0 := by
  have t1 : term P r (G.hd e₀) (G.hd e₁) e₀ e₁ (epsIn G e₀ (G.hd e₀))
      (epsIn G e₁ (G.hd e₁)) = 0 := by
    unfold term
    rw [if_neg (fun h => not_indep_of_head_tail h01 h.1)]
  have t3 : term P r (G.hd e₀) (G.hd e₁) e₁ e₁ (epsOut G e₁ (G.hd e₀))
      (epsIn G e₁ (G.hd e₁)) = 0 := by
    unfold term
    rw [if_neg (fun h => h.1.1 rfl)]
  have t4 : term P r (G.hd e₀) (G.hd e₁) e₁ e₂ (epsOut G e₁ (G.hd e₀))
      (epsOut G e₂ (G.hd e₁)) = 0 := by
    unfold term
    rw [if_neg (fun h => not_indep_of_head_tail h12 h.1)]
  have o1 : epsIn G e₀ (G.hd e₀) = 1 := by
    unfold epsIn
    rw [if_pos rfl]
  have o2 : epsOut G e₂ (G.hd e₁) = 1 := by
    unfold epsOut
    rw [if_pos h12.symm]
  have m1 : MeetsLeg P r e₀ (G.hd e₀) e₂ ↔ P.lt e₀ r e₂ = true := by
    unfold MeetsLeg
    constructor
    · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd i₀ h
      · exact absurd h.symm (G.tl_ne_hd e₀)
      · exact h
    · exact fun h => Or.inr (Or.inr ⟨rfl, h⟩)
  have m2 : MeetsLeg P r e₂ (G.hd e₁) e₀ ↔ P.lt e₂ e₀ r = true := by
    unfold MeetsLeg
    constructor
    · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd i₂ h
      · exact h
      · exact absurd (h12.symm.trans h) (G.tl_ne_hd e₂)
    · exact fun h => Or.inr (Or.inl ⟨h12, h⟩)
  have t2 : term P r (G.hd e₀) (G.hd e₁) e₀ e₂ (epsIn G e₀ (G.hd e₀))
      (epsOut G e₂ (G.hd e₁)) =
      if G.Indep e₀ e₂ ∧ P.lt e₀ r e₂ = true ∧ P.lt e₂ e₀ r = true then P.sgn e₀ e₂
      else 0 := by
    unfold term
    rw [o1, o2, one_mul, one_mul]
    by_cases h : G.Indep e₀ e₂ ∧ P.lt e₀ r e₂ = true ∧ P.lt e₂ e₀ r = true
    · rw [if_pos ⟨h.1, m1.mpr h.2.1, m2.mpr h.2.2⟩, if_pos h]
    · rw [if_neg (fun k => h ⟨k.1, m1.mp k.2.1, m2.mp k.2.2⟩), if_neg h]
  rw [t1, t2, t3, t4, zero_add, add_zero, add_zero]

/-- **The turn law, sign `+1`.** If `e₀ → e₁ → e₂` is a directed path with `e₀, e₂`
independent, all three independent of `r` and with the sign `+1` against `r`, then (K2) reads
`[r <_{e₀} e₂] [e₀ <_{e₂} r] sgn(e₀, e₂) = [e₁ <_r e₀] - [e₂ <_r e₁]`. -/
theorem turn_law_pos (hK : CondK2 P) (h01 : G.hd e₀ = G.tl e₁) (h12 : G.hd e₁ = G.tl e₂)
    (i₀ : G.Indep e₀ r) (i₁ : G.Indep e₁ r) (i₂ : G.Indep e₂ r) (s₀ : P.sgn e₀ r = 1)
    (s₁ : P.sgn e₁ r = 1) (s₂ : P.sgn e₂ r = 1) :
    (if G.Indep e₀ e₂ ∧ P.lt e₀ r e₂ = true ∧ P.lt e₂ e₀ r = true then P.sgn e₀ e₂ else 0) =
      (if P.lt r e₁ e₀ = true then 1 else 0) - (if P.lt r e₂ e₁ = true then 1 else 0) := by
  have k := hK r (G.hd e₀) (G.hd e₁) (fun h => G.tl_ne_hd e₁ (h01.symm.trans h))
    i₀.2.2.2.1 i₀.2.2.2.2 i₁.2.2.2.1 i₁.2.2.2.2 e₀ e₁ e₁ e₂ (ne_of_head_tail rfl h01.symm)
    (Or.inr rfl) (Or.inl h01) (ne_of_head_tail rfl h12.symm) (Or.inr rfl) (Or.inl h12)
  rw [turn_lhs P h01 h12 i₀ i₂, legEnd_head P rfl i₀, legEnd_tail P h01.symm i₁,
    legEnd_head P rfl i₁, legEnd_tail P h12.symm i₂, s₀, s₁, s₂] at k
  rw [k]
  simp [between, prec, block]

/-- **The turn law, sign `-1`.** Under the hypotheses of `turn_law_pos` with the sign `-1`,
(K2) reads `[r <_{e₀} e₂] [e₀ <_{e₂} r] sgn(e₀, e₂) = [e₀ <_r e₁] - [e₁ <_r e₂]`. -/
theorem turn_law_neg (hK : CondK2 P) (h01 : G.hd e₀ = G.tl e₁) (h12 : G.hd e₁ = G.tl e₂)
    (i₀ : G.Indep e₀ r) (i₁ : G.Indep e₁ r) (i₂ : G.Indep e₂ r) (s₀ : P.sgn e₀ r = -1)
    (s₁ : P.sgn e₁ r = -1) (s₂ : P.sgn e₂ r = -1) :
    (if G.Indep e₀ e₂ ∧ P.lt e₀ r e₂ = true ∧ P.lt e₂ e₀ r = true then P.sgn e₀ e₂ else 0) =
      (if P.lt r e₀ e₁ = true then 1 else 0) - (if P.lt r e₁ e₂ = true then 1 else 0) := by
  have k := hK r (G.hd e₀) (G.hd e₁) (fun h => G.tl_ne_hd e₁ (h01.symm.trans h))
    i₀.2.2.2.1 i₀.2.2.2.2 i₁.2.2.2.1 i₁.2.2.2.2 e₀ e₁ e₁ e₂ (ne_of_head_tail rfl h01.symm)
    (Or.inr rfl) (Or.inl h01) (ne_of_head_tail rfl h12.symm) (Or.inr rfl) (Or.inl h12)
  rw [turn_lhs P h01 h12 i₀ i₂, legEnd_head P rfl i₀, legEnd_tail P h01.symm i₁,
    legEnd_head P rfl i₁, legEnd_tail P h12.symm i₂, s₀, s₁, s₂] at k
  rw [k]
  simp [between, prec, block]

omit [DecidableEq V] [DecidableEq E] in
/-- **The first edge along `r`.** In a finite injective family of edges independent of `r` one
member is crossed before all the others along `r`. -/
theorem exists_first_lt {n : ℕ} (hn : 0 < n) (a : Fin n → E) (ha : Function.Injective a)
    (hr : ∀ k, G.Indep r (a k)) : ∃ k, ∀ j, j ≠ k → P.lt r (a k) (a j) = true := by
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ
    (fun j => (Finset.univ.filter (fun i => P.lt r (a i) (a j) = true)).card)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨k, fun j hj => ?_⟩
  rcases P.lt_total r (a k) (a j) (hr k) (hr j) (fun h => hj (ha h).symm) with h | h
  · exact h
  · exfalso
    have hsub : Finset.univ.filter (fun i => P.lt r (a i) (a j) = true) ⊂
        Finset.univ.filter (fun i => P.lt r (a i) (a k) = true) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨j, by simp [h], by simp [P.lt_irrefl]⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact P.lt_trans r _ _ _ hi h
    have h1 := Finset.card_lt_card hsub
    have h2 := hk j (Finset.mem_univ _)
    omega

omit [DecidableEq V] [DecidableEq E] in
/-- **The last edge along `r`.** In a finite injective family of edges independent of `r` one
member is crossed after all the others along `r`. -/
theorem exists_last_lt {n : ℕ} (hn : 0 < n) (a : Fin n → E) (ha : Function.Injective a)
    (hr : ∀ k, G.Indep r (a k)) : ∃ k, ∀ j, j ≠ k → P.lt r (a j) (a k) = true := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun j => (Finset.univ.filter (fun i => P.lt r (a i) (a j) = true)).card)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨k, fun j hj => ?_⟩
  rcases P.lt_total r (a j) (a k) (hr j) (hr k) (fun h => hj (ha h)) with h | h
  · exact h
  · exfalso
    have hsub : Finset.univ.filter (fun i => P.lt r (a i) (a k) = true) ⊂
        Finset.univ.filter (fun i => P.lt r (a i) (a j) = true) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨k, by simp [h], by simp [P.lt_irrefl]⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact P.lt_trans r _ _ _ hi h
    have h1 := Finset.card_lt_card hsub
    have h2 := hk j (Finset.mem_univ _)
    omega

end Turn

/-- A guarded value that equals a nonzero integer is that integer. -/
theorem eq_of_ite_ne_zero {p : Prop} [Decidable p] {s t : ℤ} (h : (if p then s else 0) = t)
    (ht : t ≠ 0) : s = t := by
  by_cases hp : p
  · rwa [if_pos hp] at h
  · rw [if_neg hp] at h
    exact absurd h.symm ht

end ConwayThrackle.Gen

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (prv nxt)

variable {m n : ℕ}

/-- **A constant sign word against `B` turns both ways.** On `C_m ∨ C_n` with `n ≥ 4`, if a cut
`A_x` off the hub has one sign against every B-edge, then (K2) forces a crossing of `B_{k-1}`
and `B_{k+1}` with the sign `+1` and one with the sign `-1`: at the first and at the last
B-edge along `A_x` the turn of the order is `±1` with opposite values. -/
theorem eight_constWord_turn_signs {hm : 3 ≤ m} {hn : 3 ≤ n} (hn4 : 4 ≤ n)
    (P : Pattern (eight hm hn)) (hK : CondK2 P) (x : Fin m) (hx : ¬ AtHub x) (c : ℤ)
    (hc : ∀ j : Fin n, P.sgn (.inr j) (.inl x) = c) :
    (∃ k : Fin n, P.sgn (.inr (prv k)) (.inr (nxt k)) = 1) ∧
      ∃ k : Fin n, P.sgn (.inr (prv k)) (.inr (nxt k)) = -1 := by
  have hr : ∀ j : Fin n, (eight hm hn).Indep (.inl x) (.inr j) :=
    fun j => (indep_lr _ _).mpr (fun h => hx h.1)
  have ir : ∀ j : Fin n, (eight hm hn).Indep (.inr j) (.inl x) :=
    fun j => (indep_rl _ _).mpr (fun h => hx h.1)
  have inj : Function.Injective (fun j : Fin n => (Sum.inr j : Fin m ⊕ Fin n)) :=
    fun _ _ h => Sum.inr.inj h
  obtain ⟨k₁, hk₁⟩ := exists_first_lt P (r := .inl x) (by omega) _ inj hr
  obtain ⟨k₂, hk₂⟩ := exists_last_lt P (r := .inl x) (by omega) _ inj hr
  have f1 : ∀ j : Fin n, j ≠ k₁ → P.lt (.inl x) (.inr k₁) (.inr j) = true := hk₁
  have f2 : ∀ j : Fin n, j ≠ k₂ → P.lt (.inl x) (.inr j) (.inr k₂) = true := hk₂
  have h01 : ∀ k : Fin n, (eight hm hn).hd (.inr (prv k)) = (eight hm hn).tl (.inr k) := by
    intro k
    simp [eight, hdE, tlE, RankParity.nxt_prv]
  have h12 : ∀ k : Fin n, (eight hm hn).hd (.inr k) = (eight hm hn).tl (.inr (nxt k)) :=
    fun _ => rfl
  have hpk : ∀ k : Fin n, prv k ≠ k := fun k => RankParity.prv_ne_self (by omega) k
  have hnk : ∀ k : Fin n, nxt k ≠ k := fun k => nxt_ne_self (by omega) k
  rcases P.sgn_unit _ _ (ir ⟨0, by omega⟩) with hs | hs <;> rw [hc] at hs <;> subst hs
  · have T := fun k => turn_law_pos P hK (h01 k) (h12 k) (ir (prv k)) (ir k) (ir (nxt k))
      (hc _) (hc _) (hc _)
    have r1 : ((if P.lt (.inl x) (.inr k₁) (.inr (prv k₁)) = true then 1 else 0) -
        (if P.lt (.inl x) (.inr (nxt k₁)) (.inr k₁) = true then 1 else 0) : ℤ) = 1 := by
      simp [f1 _ (hpk k₁), Gen.lt_asymm P (f1 _ (hnk k₁))]
    have r2 : ((if P.lt (.inl x) (.inr k₂) (.inr (prv k₂)) = true then 1 else 0) -
        (if P.lt (.inl x) (.inr (nxt k₂)) (.inr k₂) = true then 1 else 0) : ℤ) = -1 := by
      simp [f2 _ (hnk k₂), Gen.lt_asymm P (f2 _ (hpk k₂))]
    exact ⟨⟨k₁, eq_of_ite_ne_zero ((T k₁).trans r1) one_ne_zero⟩,
      ⟨k₂, eq_of_ite_ne_zero ((T k₂).trans r2) (by norm_num)⟩⟩
  · have T := fun k => turn_law_neg P hK (h01 k) (h12 k) (ir (prv k)) (ir k) (ir (nxt k))
      (hc _) (hc _) (hc _)
    have r1 : ((if P.lt (.inl x) (.inr (prv k₂)) (.inr k₂) = true then 1 else 0) -
        (if P.lt (.inl x) (.inr k₂) (.inr (nxt k₂)) = true then 1 else 0) : ℤ) = 1 := by
      simp [f2 _ (hpk k₂), Gen.lt_asymm P (f2 _ (hnk k₂))]
    have r2 : ((if P.lt (.inl x) (.inr (prv k₁)) (.inr k₁) = true then 1 else 0) -
        (if P.lt (.inl x) (.inr k₁) (.inr (nxt k₁)) = true then 1 else 0) : ℤ) = -1 := by
      simp [f1 _ (hnk k₁), Gen.lt_asymm P (f1 _ (hpk k₁))]
    exact ⟨⟨k₂, eq_of_ite_ne_zero ((T k₂).trans r1) one_ne_zero⟩,
      ⟨k₁, eq_of_ite_ne_zero ((T k₁).trans r2) (by norm_num)⟩⟩

/-- The column sign bits of `C₁₀ ∨ C₁₀`: `A_a` against every `B_b` has the bit `a mod 2`. -/
def columnS (a _b : ℕ) : ZMod 2 := if a % 2 = 1 then 1 else 0

/-- The index order of the A-edges along every B-edge. -/
def columnOB (_s a a' : ℕ) : Bool := decide (a < a')

/-- In the column regime a row off the hub has one sign against every B-edge. -/
theorem column_row_sign (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) (hx : ¬ AtHub x)
    (hS : ∀ b : Fin 10, tabSgn P x.val b.val = columnS x.val b.val) (j : Fin 10) :
    P.sgn (.inr j) (.inl x) = -bitSgn (columnS x.val 0) := by
  have i := (indep_lr (hm := by norm_num) (hn := by norm_num) x j).mpr (fun h => hx h.1)
  have e := hS j
  unfold tabSgn at e
  rw [dif_pos ⟨x.isLt, j.isLt⟩] at e
  have h1 : P.sgn (.inl x) (.inr j) = bitSgn (columnS x.val 0) := by
    rw [← bitSgn_sgnBit (P.sgn_unit _ _ i)]
    exact congrArg bitSgn e
  rw [P.sgn_anti _ _ i, h1]

/-- **The column regime turns both ways on `B`.** A pattern with (K2) on `C₁₀ ∨ C₁₀` with the
column signs on one row off the hub has crossings of `B_{k-1}` and `B_{k+1}` of both signs. -/
theorem column_turn_signs (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (x : Fin 10) (hx : ¬ AtHub x)
    (hS : ∀ b : Fin 10, tabSgn P x.val b.val = columnS x.val b.val) :
    (∃ k : Fin 10, P.sgn (.inr (prv k)) (.inr (nxt k)) = 1) ∧
      ∃ k : Fin 10, P.sgn (.inr (prv k)) (.inr (nxt k)) = -1 :=
  eight_constWord_turn_signs (by norm_num) P hK x hx _ (column_row_sign P x hx hS)

/-- The Conway double of the pentagram has the sign `-1` at distance two (decide on the ten
values of the one fixed pattern `SignSys.P10`). -/
theorem p10_dist_two : ∀ k : Fin 10, SignSys.P10.sgn (prv k) (nxt k) = -1 := by
  decide

/-- **The column regime has no carrier with the distance-two signs of `P10` on `B`.** -/
theorem column_p10_no_carrier (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (x : Fin 10) (hx : ¬ AtHub x)
    (hS : ∀ b : Fin 10, tabSgn P x.val b.val = columnS x.val b.val)
    (hP : ∀ k : Fin 10, P.sgn (.inr (prv k)) (.inr (nxt k)) = SignSys.P10.sgn (prv k) (nxt k)) :
    False := by
  obtain ⟨⟨k, hk⟩, -⟩ := column_turn_signs P hK x hx hS
  rw [hP, p10_dist_two] at hk
  norm_num at hk

/-- The row of the column table along a B-edge: no two cups of `A` interleave (decide on this
one fixed row). -/
theorem columnRow_cup_zero :
    ((∑ v ∈ Finset.range 10, ∑ w ∈ Finset.range 10,
        if v < w then |cupTabRhs 10 (fun a b => 1 + columnS b a) columnOB 1 v w| else 0 : ℤ) :
      ZMod 2) = 0 := by
  unfold cupTabRhs tabHeadEnd tabTailEnd prvN columnOB columnS
  decide

/-- **The column signs with the index order on one B-edge have no carrier.** Along a B-edge
`B_s` off the hub, the column signs and the index order of the A-edges contradict the cup parity
of the A-cycle. -/
theorem columnB_no_carrier (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (s : ℕ) (hs1 : 1 ≤ s) (hs8 : s ≤ 8)
    (hS : ∀ a < 10, tabSgn P a s = columnS a s)
    (hO : ∀ a < 10, ∀ a' < 10, tabOrdB P s a a' = columnOB s a a') : False := by
  have e := cupTab_pattern_swap P hK s hs1 (by omega)
  have hrow : ∀ v ∈ Finset.range 10, ∀ w ∈ Finset.range 10,
      (if v < w then |cupTabRhs 10 (fun a b => 1 + tabSgn P b a) (tabOrdB P) s v w| else 0 : ℤ) =
        if v < w then |cupTabRhs 10 (fun a b => 1 + columnS b a) columnOB 1 v w| else 0 := by
    intro v hv w hw
    rw [Finset.mem_range] at hv hw
    rw [cupTabRhs_congr (S := fun a b => 1 + tabSgn P b a) (S' := fun a b => 1 + columnS b a)
      (o := tabOrdB P) (o' := columnOB) s
      (fun b hb => by show 1 + tabSgn P b s = 1 + columnS b s; rw [hS b hb]) hO hv hw]
    rfl
  have hsum : (∑ v ∈ Finset.range 10, ∑ w ∈ Finset.range 10,
      if v < w then |cupTabRhs 10 (fun a b => 1 + tabSgn P b a) (tabOrdB P) s v w| else 0 : ℤ) =
      ∑ v ∈ Finset.range 10, ∑ w ∈ Finset.range 10,
        if v < w then |cupTabRhs 10 (fun a b => 1 + columnS b a) columnOB 1 v w| else 0 :=
    Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w hw => hrow v hv w hw
  rw [hsum, columnRow_cup_zero, indepPairs_ten] at e
  revert e
  decide

end ConwayThrackle.Gen.EightHub
