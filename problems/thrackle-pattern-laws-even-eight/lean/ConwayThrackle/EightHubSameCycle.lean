import ConwayThrackle.EightHubMixed
import ConwayThrackle.GenAltRhs

set_option autoImplicit false

/-!
# The vertex potential of (K2); mixed pairs at the hub, second vertex on the same cycle

**Vertex potential.** For a cut `r`, vertices `z ≠ w` off `r` and the pair `(f₁, f₂)` at `w`,
put for an edge `e` at `z`
`Φ(e) = t(e, f₁; ε_z(e), ε_w(f₁)) + t(e, f₂; ε_z(e), ε'_w(f₂)) + [E(e, z) ∈ (Q₁, Q₂)]`,
`Qᵢ = E(fᵢ, w)` (`vtxPot`; `t` is a term of the left side of (K2), `ε'` the outgoing sign).
Condition (K2) at all pairs `(e₁, e₂)` at `z` says that `Φ` is one number on the edges at `z`
(`vtxPot_eq`): the left side splits as `Λ(e₁) - Λ(e₂)` because `ε_out = -ε_in` at `z`, the right
side as `[P₂ ∈ (Q₁, Q₂)] - [P₁ ∈ (Q₁, Q₂)]` by the exchange law of four points of a cyclic
order (`arc_exchange_core`, `between_exchange`).

**Mixed pair at the hub, second vertex on the same cycle.** On the figure-eight, cut `A_x` off
the hub, `z = a₀`, `w = a_y` (`y ≠ 0`, `a_y` not an end of `A_x`), `(f₁, f₂) = (A_{y-1}, A_y)`.
The potential of a hub A-edge `A_j` reads only the cycle `A`; it equals the potential of a hub
B-edge `B_t`, which on a pattern whose B-crossings form one block along every A-edge is a closed
form in the place bits `Π(k, x)` (`hubSame_eq`):
`Φ(A_j) = ε(B_t) Σ_{k ∈ {y-1, y}} [B_t ∥ A_k] [M(B_t, a₀, A_k)] [A_k ∦ A_x ∨ Π(k, x) = b_k]`
`sgn(B_t, A_k) + [E(B_t, a₀) ∈ (Q₁, Q₂)]` with `b_{y-1} = false`, `b_y = true`. The last
bracket is the same for every B-edge whose leg end lies on the same side of `A_x`
(`hubSame_block`): it reads the side and the place of the B-block along `A_x` only.

Every size `m, n ≥ 3`; no parity and no sign pattern is assumed. No decide sites.
-/

namespace ConwayThrackle.Gen

section Exchange

variable {V E : Type} {G : DGraph V E}

/-- **Exchange law of four points, Boolean core.** With `u = [P₁ ≺ P₂]`, `vᵢ = [P₁ ≺ Qᵢ]`,
`wᵢ = [P₂ ≺ Qᵢ]`, `k = [Q₁ ≺ Q₂]` and no cyclic triangle:
`[Q₁ ∈ (P₁, P₂)] - [Q₂ ∈ (P₁, P₂)] = [P₂ ∈ (Q₁, Q₂)] - [P₁ ∈ (Q₁, Q₂)]`. -/
theorem arc_exchange_core (u v₁ v₂ w₁ w₂ k : Bool)
    (c₁ : ¬ (u = true ∧ w₁ = true ∧ v₁ = false))
    (c₁' : ¬ (u = false ∧ w₁ = false ∧ v₁ = true))
    (c₂ : ¬ (u = true ∧ w₂ = true ∧ v₂ = false))
    (c₂' : ¬ (u = false ∧ w₂ = false ∧ v₂ = true))
    (c₃ : ¬ (v₁ = true ∧ k = true ∧ v₂ = false))
    (c₃' : ¬ (v₁ = false ∧ k = false ∧ v₂ = true))
    (c₄ : ¬ (w₁ = true ∧ k = true ∧ w₂ = false))
    (c₄' : ¬ (w₁ = false ∧ k = false ∧ w₂ = true)) :
    ((if (if u then v₁ && !w₁ else v₁ || !w₁) then 1 else 0 : ℤ) -
        (if (if u then v₂ && !w₂ else v₂ || !w₂) then 1 else 0)) =
      (if (if k then !w₁ && w₂ else !w₁ || w₂) then 1 else 0) -
        (if (if k then !v₁ && v₂ else !v₁ || v₂) then 1 else 0) := by
  cases u <;> cases v₁ <;> cases v₂ <;> cases w₁ <;> cases w₂ <;> cases k <;> simp_all

/-- **Exchange law of four leg ends.** For four pairwise different valid leg ends:
`[Q₁ ∈ (P₁, P₂)] - [Q₂ ∈ (P₁, P₂)] = [P₂ ∈ (Q₁, Q₂)] - [P₁ ∈ (Q₁, Q₂)]`. -/
theorem between_exchange (P : Pattern G) (r : E) {P₁ P₂ Q₁ Q₂ : LegEnd E}
    (hP₁ : Valid G r P₁) (hP₂ : Valid G r P₂) (hQ₁ : Valid G r Q₁) (hQ₂ : Valid G r Q₂)
    (h12 : P₁ ≠ P₂) (k12 : Q₁ ≠ Q₂) (a11 : P₁ ≠ Q₁) (a12 : P₁ ≠ Q₂) (a21 : P₂ ≠ Q₁)
    (a22 : P₂ ≠ Q₂) :
    ((if between P r Q₁ P₁ P₂ then 1 else 0 : ℤ) - (if between P r Q₂ P₁ P₂ then 1 else 0)) =
      (if between P r P₂ Q₁ Q₂ then 1 else 0) - (if between P r P₁ Q₁ Q₂ then 1 else 0) := by
  have tr : ∀ {X Y Z : LegEnd E}, prec P r X Y = true → prec P r Y Z = true →
      prec P r X Z = true := fun h1 h2 => prec_trans P r h1 h2
  have f21 : prec P r P₂ P₁ = !prec P r P₁ P₂ := prec_flip P r hP₂ hP₁ (Ne.symm h12)
  have g1 : prec P r Q₁ P₁ = !prec P r P₁ Q₁ := prec_flip P r hQ₁ hP₁ (Ne.symm a11)
  have g2 : prec P r Q₂ P₁ = !prec P r P₁ Q₂ := prec_flip P r hQ₂ hP₁ (Ne.symm a12)
  have g3 : prec P r Q₁ P₂ = !prec P r P₂ Q₁ := prec_flip P r hQ₁ hP₂ (Ne.symm a21)
  have g4 : prec P r Q₂ P₂ = !prec P r P₂ Q₂ := prec_flip P r hQ₂ hP₂ (Ne.symm a22)
  have g5 : prec P r Q₂ Q₁ = !prec P r Q₁ Q₂ := prec_flip P r hQ₂ hQ₁ (Ne.symm k12)
  have core := arc_exchange_core (prec P r P₁ P₂) (prec P r P₁ Q₁) (prec P r P₁ Q₂)
    (prec P r P₂ Q₁) (prec P r P₂ Q₂) (prec P r Q₁ Q₂)
    (fun ⟨a, b, c⟩ => by rw [tr a b] at c; simp at c)
    (fun ⟨a, b, c⟩ => by
      have x := tr (show prec P r Q₁ P₂ = true by rw [g3, b]; rfl)
        (show prec P r P₂ P₁ = true by rw [f21, a]; rfl)
      rw [g1, c] at x
      simp at x)
    (fun ⟨a, b, c⟩ => by rw [tr a b] at c; simp at c)
    (fun ⟨a, b, c⟩ => by
      have x := tr (show prec P r Q₂ P₂ = true by rw [g4, b]; rfl)
        (show prec P r P₂ P₁ = true by rw [f21, a]; rfl)
      rw [g2, c] at x
      simp at x)
    (fun ⟨a, b, c⟩ => by rw [tr a b] at c; simp at c)
    (fun ⟨a, b, c⟩ => by
      have x := tr (show prec P r Q₂ Q₁ = true by rw [g5, b]; rfl)
        (show prec P r Q₁ P₁ = true by rw [g1, a]; rfl)
      rw [g2, c] at x
      simp at x)
    (fun ⟨a, b, c⟩ => by rw [tr a b] at c; simp at c)
    (fun ⟨a, b, c⟩ => by
      have x := tr (show prec P r Q₂ Q₁ = true by rw [g5, b]; rfl)
        (show prec P r Q₁ P₂ = true by rw [g3, a]; rfl)
      rw [g4, c] at x
      simp at x)
  unfold between
  rw [g3, g4, g1]
  exact core

/-- Two points `c₁, c₂` in the same position against the side leg ends of `Q` compare with
`Q` alike, on both sides of the cut. -/
theorem prec_samePoint (P : Pattern G) (r c₁ c₂ : E) (Q : LegEnd E)
    (h : ∀ a, (Q = .left a ∨ Q = .right a) →
      P.lt r c₁ a = P.lt r c₂ a ∧ P.lt r a c₁ = P.lt r a c₂) :
    prec P r Q (.left c₁) = prec P r Q (.left c₂) ∧
      prec P r (.left c₁) Q = prec P r (.left c₂) Q ∧
      prec P r Q (.right c₁) = prec P r Q (.right c₂) ∧
      prec P r (.right c₁) Q = prec P r (.right c₂) Q := by
  cases Q with
  | left a =>
    obtain ⟨u, v⟩ := h a (Or.inl rfl)
    simp [prec, block, u, v]
  | right a =>
    obtain ⟨u, v⟩ := h a (Or.inr rfl)
    simp [prec, block, u, v]
  | cornerY a => simp [prec, block]
  | cornerX a => simp [prec, block]

/-- **Same point, same arcs.** Two points `c₁, c₂` in the same position against the side leg
ends of `Q₁, Q₂` lie in the arc `(Q₁, Q₂)` together or not at all, on each side of the cut. -/
theorem between_samePoint (P : Pattern G) (r c₁ c₂ : E) (Q₁ Q₂ : LegEnd E)
    (h₁ : ∀ a, (Q₁ = .left a ∨ Q₁ = .right a) →
      P.lt r c₁ a = P.lt r c₂ a ∧ P.lt r a c₁ = P.lt r a c₂)
    (h₂ : ∀ a, (Q₂ = .left a ∨ Q₂ = .right a) →
      P.lt r c₁ a = P.lt r c₂ a ∧ P.lt r a c₁ = P.lt r a c₂) :
    between P r (.left c₁) Q₁ Q₂ = between P r (.left c₂) Q₁ Q₂ ∧
      between P r (.right c₁) Q₁ Q₂ = between P r (.right c₂) Q₁ Q₂ := by
  obtain ⟨a1, -, a3, -⟩ := prec_samePoint P r c₁ c₂ Q₁ h₁
  obtain ⟨-, b2, -, b4⟩ := prec_samePoint P r c₁ c₂ Q₂ h₂
  unfold between
  rw [a1, b2, a3, b4]
  exact ⟨rfl, rfl⟩

end Exchange

section Potential

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

omit [DecidableEq E] in
/-- At an end `z` of `e` the outgoing sign is minus the incoming one. -/
theorem epsOut_neg_of_incident {e : E} {z : V} (h : G.Incident e z) :
    epsOut G e z = -epsIn G e z := by
  have hth : G.tl e ≠ G.hd e := G.tl_ne_hd e
  unfold epsIn epsOut
  rcases h with rfl | rfl
  · simp [hth.symm]
  · simp [hth]

/-- **The vertex potential** of an edge `e` at `z` against the pair `(f₁, f₂)` at `w`, cut
along `r`: the two terms of `e` in (K2) plus the arc indicator `[E(e, z) ∈ (E(f₁, w), E(f₂, w))]`.
-/
def vtxPot (P : Pattern G) (r : E) (z w : V) (f₁ f₂ e : E) : ℤ :=
  term P r z w e f₁ (epsIn G e z) (epsIn G f₁ w) +
      term P r z w e f₂ (epsIn G e z) (epsOut G f₂ w) +
    (if between P r (legEnd P r e z) (legEnd P r f₁ w) (legEnd P r f₂ w) then 1 else 0)

/-- **(K2) is the constancy of the vertex potential.** Under (K2) any two edges at `z` have
the same potential against a pair at `w`. -/
theorem vtxPot_eq (P : Pattern G) (hK : CondK2 P) {r : E} {z w : V} (hzw : z ≠ w)
    (hz : Off G r z) (hw : Off G r w) {e₁ e₂ f₁ f₂ : E} (h12 : e₁ ≠ e₂)
    (he₁ : G.Incident e₁ z) (he₂ : G.Incident e₂ z) (k12 : f₁ ≠ f₂) (hf₁ : G.Incident f₁ w)
    (hf₂ : G.Incident f₂ w) :
    vtxPot P r z w f₁ f₂ e₁ = vtxPot P r z w f₁ f₂ e₂ := by
  have k := hK r z w hzw hz.1 hz.2 hw.1 hw.2 e₁ e₂ f₁ f₂ h12 he₁ he₂ k12 hf₁ hf₂
  rw [epsOut_neg_of_incident he₂, term_neg_left, term_neg_left] at k
  have x := between_exchange P r (legEnd_valid P he₁ hz) (legEnd_valid P he₂ hz)
    (legEnd_valid P hf₁ hw) (legEnd_valid P hf₂ hw) (legEnd_ne_lab P h12)
    (legEnd_ne_lab P k12) (legEnd_ne P he₁ hf₁ hzw hz hw) (legEnd_ne P he₁ hf₂ hzw hz hw)
    (legEnd_ne P he₂ hf₁ hzw hz hw) (legEnd_ne P he₂ hf₂ hzw hz hw)
  unfold vtxPot
  linarith

end Potential

namespace EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self)

variable {m n : ℕ}

/-- The leg of `A_k` at its head against a B-edge, read with the place bit: it meets `B_t` iff
`A_k` is adjacent to the cut `A_x` or no B-edge comes before `A_x` along `A_k`. -/
theorem meetsLeg_head_place (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hB : Block P xfc_T xfc_S) (x k : Fin m) (t : Fin n)
    (hkt : (eight hm hn).Indep (.inl k) (.inr t)) :
    MeetsLeg P (.inl x) (.inl k) (.inl (nxt k)) (.inr t) ↔
      (¬ (eight hm hn).Indep (.inl k) (.inl x) ∨ omg_Pi P k x = false) := by
  have hhd : (Sum.inl (nxt k) : Fin m ⊕ Fin n) = (eight hm hn).hd (.inl k) := rfl
  have htl : (Sum.inl (nxt k) : Fin m ⊕ Fin n) ≠ (eight hm hn).tl (.inl k) := by
    change (Sum.inl (nxt k) : Fin m ⊕ Fin n) ≠ Sum.inl k
    intro h
    exact nxt_ne_self (by omega) k (Sum.inl.inj h)
  unfold MeetsLeg
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
    · exact Or.inl h
    · exact absurd h htl
    · by_cases hi : (eight hm hn).Indep (.inl k) (.inl x)
      · right
        rw [lt_flip P hkt hi (by simp), omg_Pi_lt P hB t hi hkt] at h
        simpa using h
      · exact Or.inl hi
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hi : (eight hm hn).Indep (.inl k) (.inl x)
      · refine Or.inr (Or.inr ⟨hhd, ?_⟩)
        rw [lt_flip P hkt hi (by simp), omg_Pi_lt P hB t hi hkt, h]
        rfl
      · exact Or.inl hi

/-- The leg of `A_k` at its tail against a B-edge, read with the place bit: it meets `B_t` iff
`A_k` is adjacent to the cut `A_x` or some B-edge comes before `A_x` along `A_k`. -/
theorem meetsLeg_tail_place (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hB : Block P xfc_T xfc_S) (x k : Fin m) (t : Fin n)
    (hkt : (eight hm hn).Indep (.inl k) (.inr t)) :
    MeetsLeg P (.inl x) (.inl k) (.inl k) (.inr t) ↔
      (¬ (eight hm hn).Indep (.inl k) (.inl x) ∨ omg_Pi P k x = true) := by
  have htl : (Sum.inl k : Fin m ⊕ Fin n) = (eight hm hn).tl (.inl k) := rfl
  have hhd : (Sum.inl k : Fin m ⊕ Fin n) ≠ (eight hm hn).hd (.inl k) := by
    change (Sum.inl k : Fin m ⊕ Fin n) ≠ Sum.inl (nxt k)
    intro h
    exact nxt_ne_self (by omega) k (Sum.inl.inj h).symm
  unfold MeetsLeg
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · by_cases hi : (eight hm hn).Indep (.inl k) (.inl x)
      · right
        rw [omg_Pi_lt P hB t hi hkt] at h
        exact h
      · exact Or.inl hi
    · exact absurd h hhd
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hi : (eight hm hn).Indep (.inl k) (.inl x)
      · exact Or.inr (Or.inl ⟨htl, by rw [omg_Pi_lt P hB t hi hkt, h]⟩)
      · exact Or.inl hi

/-- The term of a B-edge `B_t` at `z` against `A_k` read at the head of `A_k`. -/
theorem term_head_place (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hB : Block P xfc_T xfc_S) (x k : Fin m) (t : Fin n) (z : Fin m ⊕ Fin n) (a b : ℤ) :
    term P (.inl x) z (.inl (nxt k)) (.inr t) (.inl k) a b =
      if (eight hm hn).Indep (.inr t) (.inl k) ∧ MeetsLeg P (.inl x) (.inr t) z (.inl k) ∧
          (¬ (eight hm hn).Indep (.inl k) (.inl x) ∨ omg_Pi P k x = false)
        then a * b * P.sgn (.inr t) (.inl k) else 0 := by
  unfold term
  by_cases hi : (eight hm hn).Indep (.inr t) (.inl k)
  · have hM := meetsLeg_head_place hm hn P hB x k t (indep_comm.mp hi)
    by_cases c : MeetsLeg P (.inl x) (.inr t) z (.inl k) ∧
        (¬ (eight hm hn).Indep (.inl k) (.inl x) ∨ omg_Pi P k x = false)
    · rw [if_pos ⟨hi, c.1, hM.mpr c.2⟩, if_pos ⟨hi, c⟩]
    · rw [if_neg (fun d => c ⟨d.2.1, hM.mp d.2.2⟩), if_neg (fun d => c d.2)]
  · rw [if_neg (fun c => hi c.1), if_neg (fun c => hi c.1)]

/-- The term of a B-edge `B_t` at `z` against `A_k` read at the tail of `A_k`. -/
theorem term_tail_place (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hB : Block P xfc_T xfc_S) (x k : Fin m) (t : Fin n) (z : Fin m ⊕ Fin n) (a b : ℤ) :
    term P (.inl x) z (.inl k) (.inr t) (.inl k) a b =
      if (eight hm hn).Indep (.inr t) (.inl k) ∧ MeetsLeg P (.inl x) (.inr t) z (.inl k) ∧
          (¬ (eight hm hn).Indep (.inl k) (.inl x) ∨ omg_Pi P k x = true)
        then a * b * P.sgn (.inr t) (.inl k) else 0 := by
  unfold term
  by_cases hi : (eight hm hn).Indep (.inr t) (.inl k)
  · have hM := meetsLeg_tail_place hm hn P hB x k t (indep_comm.mp hi)
    by_cases c : MeetsLeg P (.inl x) (.inr t) z (.inl k) ∧
        (¬ (eight hm hn).Indep (.inl k) (.inl x) ∨ omg_Pi P k x = true)
    · rw [if_pos ⟨hi, c.1, hM.mpr c.2⟩, if_pos ⟨hi, c⟩]
    · rw [if_neg (fun d => c ⟨d.2.1, hM.mp d.2.2⟩), if_neg (fun d => c d.2)]
  · rw [if_neg (fun c => hi c.1), if_neg (fun c => hi c.1)]

/-- **Mixed pair at the hub, second vertex on the same cycle.** Cut `A_x` off the hub,
`z = a₀`, `w = a_y` off the hub and off `A_x`, pair `(A_{y-1}, A_y)` at `a_y`: the potential of
a hub A-edge `A_j` equals the potential of a hub B-edge `B_t`, written with the place bits
`Π(y-1, x)`, `Π(y, x)` and the arc indicator of the leg end of `B_t` at `a₀`. -/
theorem hubSame_eq (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (y : Fin m) (hy0 : y.val ≠ 0) (hyx : y ≠ x) (hyx1 : y ≠ nxt x)
    (j : Fin m) (hj : AtHub j) (t : Fin n) (ht : AtHub t) :
    vtxPot P (.inl x) (.inl ⟨0, by omega⟩) (.inl y) (.inl (prv y)) (.inl y) (.inl j) =
      epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩) *
          ((if (eight hm hn).Indep (.inr t) (.inl (prv y)) ∧
                MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl (prv y)) ∧
                (¬ (eight hm hn).Indep (.inl (prv y)) (.inl x) ∨ omg_Pi P (prv y) x = false)
              then P.sgn (.inr t) (.inl (prv y)) else 0) +
            (if (eight hm hn).Indep (.inr t) (.inl y) ∧
                MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl y) ∧
                (¬ (eight hm hn).Indep (.inl y) (.inl x) ∨ omg_Pi P y x = true)
              then P.sgn (.inr t) (.inl y) else 0)) +
        (if between P (.inl x) (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩))
            (legEnd P (.inl x) (.inl (prv y)) (.inl y)) (legEnd P (.inl x) (.inl y) (.inl y))
          then 1 else 0) := by
  have hz : Off (eight hm hn) (.inl x) (.inl ⟨0, by omega⟩) := by
    constructor
    · change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) ≠ Sum.inl x
      intro h
      exact hx0 (congrArg Fin.val (Sum.inl.inj h)).symm
    · change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) ≠ Sum.inl (nxt x)
      intro h
      exact hx1 (congrArg Fin.val (Sum.inl.inj h)).symm
  have hw : Off (eight hm hn) (.inl x) (.inl y) := by
    constructor
    · change (Sum.inl y : Fin m ⊕ Fin n) ≠ Sum.inl x
      intro h
      exact hyx (Sum.inl.inj h)
    · change (Sum.inl y : Fin m ⊕ Fin n) ≠ Sum.inl (nxt x)
      intro h
      exact hyx1 (Sum.inl.inj h)
  have hzw : (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) ≠ Sum.inl y := by
    intro h
    exact hy0 (congrArg Fin.val (Sum.inl.inj h)).symm
  have incj : (eight hm hn).Incident (.inl j) (.inl ⟨0, by omega⟩) := by
    rcases hj with h | h
    · left
      change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = Sum.inl j
      exact congrArg Sum.inl (Fin.ext h.symm)
    · right
      change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = Sum.inl (nxt j)
      exact congrArg Sum.inl (Fin.ext h.symm)
  have inct : (eight hm hn).Incident (.inr t) (.inl ⟨0, by omega⟩) := by
    rcases ht with h | h
    · left
      change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = vB _ t
      simp [vB, h]
    · right
      change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = vB _ (nxt t)
      simp [vB, h]
  have hdp : (eight hm hn).hd (.inl (prv y)) = .inl y := by
    change (Sum.inl (nxt (prv y)) : Fin m ⊕ Fin n) = Sum.inl y
    rw [nxt_prv]
  have tly : (eight hm hn).tl (.inl y) = .inl y := rfl
  have incp : (eight hm hn).Incident (.inl (prv y)) (.inl y) := Or.inr hdp.symm
  have incy : (eight hm hn).Incident (.inl y) (.inl y) := Or.inl tly.symm
  have e := vtxPot_eq P hK hzw hz hw (e₁ := .inl j) (e₂ := .inr t) (by simp) incj inct
    (fun h => prv_ne_self (by omega) y (Sum.inl.inj h)) incp incy
  rw [e]
  have ep : epsIn (eight hm hn) (.inl (prv y)) (.inl y) = 1 := by simp [epsIn, hdp]
  have eo : epsOut (eight hm hn) (.inl y) (.inl y) = 1 := by simp [epsOut, tly]
  have t1 := term_head_place hm hn P hB x (prv y) t (.inl ⟨0, by omega⟩)
    (epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩)) 1
  rw [nxt_prv] at t1
  have t2 := term_tail_place hm hn P hB x y t (.inl ⟨0, by omega⟩)
    (epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩)) 1
  unfold vtxPot
  rw [ep, eo, t1, t2]
  split_ifs <;> ring

/-- **The block point.** Along a cut `A_x` off the hub whose B-crossings form one block, any two
B-edges lie in the arc `(E(A_{y-1}, a_y), E(A_y, a_y))` together or not at all, on each side. -/
theorem hubSame_block (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx : ¬ AtHub x) (y : Fin m) (s t : Fin n) :
    between P (.inl x) (.left (.inr s)) (legEnd P (.inl x) (.inl (prv y)) (.inl y))
        (legEnd P (.inl x) (.inl y) (.inl y)) =
      between P (.inl x) (.left (.inr t)) (legEnd P (.inl x) (.inl (prv y)) (.inl y))
        (legEnd P (.inl x) (.inl y) (.inl y)) ∧
    between P (.inl x) (.right (.inr s)) (legEnd P (.inl x) (.inl (prv y)) (.inl y))
        (legEnd P (.inl x) (.inl y) (.inl y)) =
      between P (.inl x) (.right (.inr t)) (legEnd P (.inl x) (.inl (prv y)) (.inl y))
        (legEnd P (.inl x) (.inl y) (.inl y)) := by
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
  exact between_samePoint P (.inl x) (.inr s) (.inr t) _ _ (key (prv y) (.inl y))
    (key y (.inl y))

end EightHub

end ConwayThrackle.Gen
