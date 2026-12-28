import ConwayThrackle.EightCupConst

set_option autoImplicit false

/-!
# TRANSFER: the switch row at a vertex of the cut cycle, in closed form

Cut along an edge `r` of the family `S`, a vertex `z` off `r` between two edges `e₁ → z → e₂` of
`S`, a vertex `w` off `r` between two edges `f₁ → w → f₂` of the cross family `T`, every cross
pair independent, and the cross crossings one block along every edge of `S` (`Block P S T`).

* `swRow_inv`: the left side of (K2) at `(r; z, w; e₁, e₂; f₁, f₂)` is
  `h (sgn(e₁, f₁) [r <_{f₁} e₁] + sgn(e₁, f₂) [e₁ <_{f₂} r])
    + g (sgn(e₂, f₁) [r <_{f₁} e₂] + sgn(e₂, f₂) [e₂ <_{f₂} r])`,
  `h = [e₁ ∦ r or r <_{e₁} f₁]`, `g = [e₂ ∦ r or f₁ <_{e₂} r]`; by the block `h`, `g` do not
  depend on the cross edge.
* `k2Rhs_same`: when the leg ends of `f₁`, `f₂` at `w` lie on one side of `r`, no self leg end
  lies between them, and the right side of (K2) is `0`.
* `arc_diff`, `k2Rhs_turn`: when they lie on the two sides, the right side is
  `± (α(P₂) - α(P₁))`, `α = afterBlock` the place of a leg end on the arc after the cross block
  (a side end of an edge crossed after `f₁` along `r`, or the corner at the head of `r`), `+`
  when the leg end of `f₁` is on the left.

On the figure-eight (`swRow_frame`): cut `B_s`, `z = b_t` (`t ∉ {s, s + 1}`, the hub included),
`w = a_{x+1}`, `(f₁, f₂) = (A_x, A_{x+1})` off the hub. On the zigzag class, with
`a_y = [B_s <_{A_y} B_{t-1}]` and `b_y = [B_s <_{A_y} B_t]`:

* `swRow_flip`: at a sign change `s(x + 1) = -s(x)`,
  `h (a_x + a_{x+1} - 1) = g (b_x + b_{x+1} - 1)`;
* `swRow_keep`: at a kept sign `s(x + 1) = s(x)`,
  `σ(B_{t-1}, A_x) (h (1 + a_x - a_{x+1}) - g (1 + b_x - b_{x+1})) = σ(B_s, A_x) (α_t - α_{t-1})`.

**The grid** (`gridOrd`, `gridSide`, `gridH`, `gridG`, `gridAfterPrv`, `gridAfter`): the index
order of the B-edges along the stations with `s(y) = 1`, the reversed order along the others, and
every crossing of an independent pair of B-edges on the side of the even cups. It meets both
forms at every instance (`grid_flip`, `grid_keep`) while `A_5` and `A_8` carry one order
(`gridOrd_five_eight`): the switch rows alone do not carry a flip from `A_5` to `A_8`.

decide sites: none (no `decide` tactic in this module).
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv)

section General

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- The place of a leg end on the arc after the cross block along `r`, read against `f`. -/
def afterBlock (P : Pattern G) (r f : E) : LegEnd E → ℤ
  | .left u => if P.lt r f u = true then 1 else 0
  | .right u => if P.lt r f u = true then 1 else 0
  | .cornerY _ => 1
  | .cornerX _ => 0

/-- **The left side of the switch row**, in closed form on `Block P S T`. -/
theorem swRow_inv (P : Pattern G) {S T : E → Prop} (hB : Block P S T) {r e₁ e₂ f₁ f₂ : E}
    {z w : V} (he₁ : G.hd e₁ = z) (he₂ : G.tl e₂ = z) (hf₁ : G.hd f₁ = w) (hf₂ : G.tl f₂ = w)
    (sr : S r) (s₁ : S e₁) (s₂ : S e₂) (t₁ : T f₁) (t₂ : T f₂) (j₁ : G.Indep f₁ r)
    (j₂ : G.Indep f₂ r) (i₁₁ : G.Indep e₁ f₁) (i₁₂ : G.Indep e₁ f₂) (i₂₁ : G.Indep e₂ f₁)
    (i₂₂ : G.Indep e₂ f₂) :
    selfInv P r z w e₁ e₂ f₁ f₂ =
      (if ¬ G.Indep e₁ r ∨ P.lt e₁ r f₁ = true then
        (if P.lt f₁ r e₁ = true then P.sgn e₁ f₁ else 0) +
          (if P.lt f₂ e₁ r = true then P.sgn e₁ f₂ else 0) else 0) +
      (if ¬ G.Indep e₂ r ∨ P.lt e₂ f₁ r = true then
        (if P.lt f₁ r e₂ = true then P.sgn e₂ f₁ else 0) +
          (if P.lt f₂ e₂ r = true then P.sgn e₂ f₂ else 0) else 0) := by
  have z₁ : z ≠ G.tl e₁ := fun h => G.tl_ne_hd e₁ (h.symm.trans he₁.symm)
  have z₂ : z ≠ G.hd e₂ := fun h => G.tl_ne_hd e₂ (he₂.trans h)
  have w₁ : w ≠ G.tl f₁ := fun h => G.tl_ne_hd f₁ (h.symm.trans hf₁.symm)
  have w₂ : w ≠ G.hd f₂ := fun h => G.tl_ne_hd f₂ (hf₂.trans h)
  have ε₁ : epsIn G e₁ z = 1 := by unfold epsIn; rw [if_pos he₁]
  have ε₂ : epsOut G e₂ z = 1 := by unfold epsOut; rw [if_pos he₂]
  have δ₁ : epsIn G f₁ w = 1 := by unfold epsIn; rw [if_pos hf₁]
  have δ₂ : epsOut G f₂ w = 1 := by unfold epsOut; rw [if_pos hf₂]
  have m₁ : ∀ f, MeetsLeg P r e₁ z f ↔ (¬ G.Indep e₁ r ∨ P.lt e₁ r f = true) := by
    intro f
    unfold MeetsLeg
    simp [z₁, he₁]
  have m₂ : ∀ f, MeetsLeg P r e₂ z f ↔ (¬ G.Indep e₂ r ∨ P.lt e₂ f r = true) := by
    intro f
    unfold MeetsLeg
    simp [z₂, he₂]
  have n₁ : ∀ e, MeetsLeg P r f₁ w e ↔ P.lt f₁ r e = true := by
    intro e
    unfold MeetsLeg
    simp [j₁, w₁, hf₁]
  have n₂ : ∀ e, MeetsLeg P r f₂ w e ↔ P.lt f₂ e r = true := by
    intro e
    unfold MeetsLeg
    simp [j₂, w₂, hf₂]
  have b₁ : (¬ G.Indep e₁ r ∨ P.lt e₁ r f₂ = true) ↔ (¬ G.Indep e₁ r ∨ P.lt e₁ r f₁ = true) := by
    by_cases h : G.Indep e₁ r
    · rw [block_side' P hB s₁ t₁ t₂ sr i₁₁ i₁₂ h j₁.1 j₂.1]
    · simp [h]
  have b₂ : (¬ G.Indep e₂ r ∨ P.lt e₂ f₂ r = true) ↔ (¬ G.Indep e₂ r ∨ P.lt e₂ f₁ r = true) := by
    by_cases h : G.Indep e₂ r
    · rw [block_side P hB s₂ t₁ t₂ sr i₂₁ i₂₂ h j₁.1 j₂.1]
    · simp [h]
  unfold selfInv term
  rw [ε₁, ε₂, δ₁, δ₂]
  simp only [one_mul, i₁₁, i₁₂, i₂₁, i₂₂, true_and, m₁, m₂, n₁, n₂, b₁, b₂]
  by_cases a : ¬ G.Indep e₁ r ∨ P.lt e₁ r f₁ = true <;>
    by_cases c : ¬ G.Indep e₂ r ∨ P.lt e₂ f₁ r = true <;>
    simp only [a, c, true_and, false_and, if_true, if_false] <;> (try split_ifs) <;> ring

/-- A leg end of a self edge, read against two cross edges `f`, `g`. -/
def SelfEnd (S : E → Prop) (r f g : E) (X : LegEnd E) : Prop :=
  ∀ u, (X = .left u ∨ X = .right u) → S u ∧ G.Indep r u ∧ f ≠ u ∧ g ≠ u

theorem selfEnd_legEnd (P : Pattern G) {S : E → Prop} {r f g e : E} (z : V) (se : S e)
    (hfg : G.Indep e r → f ≠ e ∧ g ≠ e) : SelfEnd (G := G) S r f g (legEnd P r e z) := by
  intro u hu
  unfold legEnd at hu
  by_cases h : G.Indep e r
  · rw [if_pos h] at hu
    have hue : u = e := by
      split_ifs at hu <;> rcases hu with hu | hu <;> cases hu <;> rfl
    subst hue
    exact ⟨se, indep_comm.mp h, (hfg h).1, (hfg h).2⟩
  · rw [if_neg h] at hu
    split_ifs at hu <;> rcases hu with hu | hu <;> cases hu

omit [DecidableEq V] [DecidableEq E] in
/-- On the block, a leg end of a self edge does not separate two cross leg ends of one side. -/
theorem prec_side_eq (P : Pattern G) {S T : E → Prop} (hB : Block P S T) {r f g : E} (sr : S r)
    (tf : T f) (tg : T g) (jf : G.Indep r f) (jg : G.Indep r g) (q : Bool) (X : LegEnd E)
    (hX : SelfEnd (G := G) S r f g X) :
    prec P r X (sideEnd q f) = prec P r X (sideEnd q g) ∧
      prec P r (sideEnd q f) X = prec P r (sideEnd q g) X := by
  cases X with
  | left u =>
    obtain ⟨su, iu, fu, gu⟩ := hX u (Or.inl rfl)
    have e1 := block_side P hB sr tf tg su jf jg iu fu gu
    have e2 := block_side' P hB sr tf tg su jf jg iu fu gu
    cases q <;> simp [prec, sideEnd, block, e1, e2]
  | right u =>
    obtain ⟨su, iu, fu, gu⟩ := hX u (Or.inr rfl)
    have e1 := block_side P hB sr tf tg su jf jg iu fu gu
    have e2 := block_side' P hB sr tf tg su jf jg iu fu gu
    cases q <;> simp [prec, sideEnd, block, e1, e2]
  | cornerY u => cases q <;> simp [prec, sideEnd, block]
  | cornerX u => cases q <;> simp [prec, sideEnd, block]

omit [DecidableEq V] [DecidableEq E] in
theorem between_side_eq (P : Pattern G) {S T : E → Prop} (hB : Block P S T) {r f g : E}
    (sr : S r) (tf : T f) (tg : T g) (jf : G.Indep r f) (jg : G.Indep r g) (q : Bool)
    (P₁ P₂ : LegEnd E) (h₁ : SelfEnd (G := G) S r f g P₁) (h₂ : SelfEnd (G := G) S r f g P₂) :
    between P r (sideEnd q f) P₁ P₂ = between P r (sideEnd q g) P₁ P₂ := by
  have a1 := (prec_side_eq P hB sr tf tg jf jg q P₁ h₁).1
  have a2 := (prec_side_eq P hB sr tf tg jf jg q P₂ h₂).2
  unfold between
  rw [a1, a2]

/-- **The right side across one side**: two cross leg ends on one side of the cut give `0`. -/
theorem k2Rhs_same (P : Pattern G) {S T : E → Prop} (hB : Block P S T) {r e₁ e₂ f₁ f₂ : E}
    {z w : V} (sr : S r) (t₁ : T f₁) (t₂ : T f₂) (j₁ : G.Indep r f₁) (j₂ : G.Indep r f₂)
    (q : Bool) (hq₁ : legEnd P r f₁ w = sideEnd q f₁) (hq₂ : legEnd P r f₂ w = sideEnd q f₂)
    (h₁ : SelfEnd (G := G) S r f₁ f₂ (legEnd P r e₁ z))
    (h₂ : SelfEnd (G := G) S r f₁ f₂ (legEnd P r e₂ z)) :
    k2Rhs P r z w e₁ e₂ f₁ f₂ = 0 := by
  unfold k2Rhs
  rw [hq₁, hq₂, between_side_eq P hB sr t₁ t₂ j₁ j₂ q _ _ h₁ h₂]
  ring

omit [DecidableEq V] [DecidableEq E] in
/-- A side end of a cross edge differs from every self leg end. -/
theorem sideEnd_ne {S : E → Prop} {r f g : E} (q : Bool) {X : LegEnd E}
    (hX : SelfEnd (G := G) S r f g X) : sideEnd q f ≠ X ∧ sideEnd q g ≠ X := by
  cases X with
  | left u =>
    obtain ⟨-, -, fu, gu⟩ := hX u (Or.inl rfl)
    cases q <;> simp [sideEnd, fu, gu]
  | right u =>
    obtain ⟨-, -, fu, gu⟩ := hX u (Or.inr rfl)
    cases q <;> simp [sideEnd, fu, gu]
  | cornerY u => cases q <;> simp [sideEnd]
  | cornerX u => cases q <;> simp [sideEnd]

omit [DecidableEq V] [DecidableEq E] in
theorem sideEnd_valid {r f : E} (q : Bool) (j : G.Indep r f) : Valid G r (sideEnd q f) := by
  cases q <;> exact j

omit [DecidableEq V] [DecidableEq E] in
/-- The three zones of a leg end against two leg ends `Q₁ ≺ Q₂`. -/
theorem prec_zone (P : Pattern G) (r : E) {Q₁ Q₂ X : LegEnd E} (hQ : prec P r Q₁ Q₂ = true)
    (a : prec P r Q₁ X = true ∨ prec P r X Q₁ = true)
    (b : prec P r Q₂ X = true ∨ prec P r X Q₂ = true) :
    (prec P r X Q₁ = true ∧ prec P r Q₁ X = false ∧ prec P r X Q₂ = true ∧
        prec P r Q₂ X = false) ∨
      (prec P r Q₁ X = true ∧ prec P r X Q₁ = false ∧ prec P r X Q₂ = true ∧
        prec P r Q₂ X = false) ∨
      (prec P r Q₁ X = true ∧ prec P r X Q₁ = false ∧ prec P r Q₂ X = true ∧
        prec P r X Q₂ = false) := by
  rcases a with h | h <;> rcases b with k | k
  · exact Or.inr (Or.inr ⟨h, prec_asymm P r h, k, prec_asymm P r k⟩)
  · exact Or.inr (Or.inl ⟨h, prec_asymm P r h, k, prec_asymm P r k⟩)
  · have := prec_trans P r k h
    rw [prec_asymm P r hQ] at this
    exact absurd this Bool.false_ne_true
  · exact Or.inl ⟨h, prec_asymm P r h, k, prec_asymm P r k⟩

omit [DecidableEq V] [DecidableEq E] in
/-- **The arc law of the right side.** Two leg ends `Q₁ ≺ Q₂` cut the cyclic order into the arc
`(Q₁, Q₂)` and its complement; for two leg ends `P₁, P₂` comparable with them,
`[Q₁ ∈ (P₁, P₂)] - [Q₂ ∈ (P₁, P₂)] = [P₂ ∈ (Q₁, Q₂)] - [P₁ ∈ (Q₁, Q₂)]`. -/
theorem arc_diff (P : Pattern G) (r : E) {Q₁ Q₂ P₁ P₂ : LegEnd E} (hQ : prec P r Q₁ Q₂ = true)
    (a₁ : prec P r Q₁ P₁ = true ∨ prec P r P₁ Q₁ = true)
    (b₁ : prec P r Q₂ P₁ = true ∨ prec P r P₁ Q₂ = true)
    (a₂ : prec P r Q₁ P₂ = true ∨ prec P r P₂ Q₁ = true)
    (b₂ : prec P r Q₂ P₂ = true ∨ prec P r P₂ Q₂ = true)
    (c : P₁ = P₂ ∨ prec P r P₁ P₂ = true ∨ prec P r P₂ P₁ = true) :
    (if between P r Q₁ P₁ P₂ = true then (1 : ℤ) else 0)
      - (if between P r Q₂ P₁ P₂ = true then 1 else 0) =
      (if (prec P r Q₁ P₂ && prec P r P₂ Q₂) = true then 1 else 0)
        - (if (prec P r Q₁ P₁ && prec P r P₁ Q₂) = true then 1 else 0) := by
  rcases c with c | c
  · subst c
    unfold between
    rw [prec_irrefl]
    rcases a₁ with h | h <;> rcases b₁ with k | k <;> simp [h, k]
  · have i₁ : prec P r P₁ P₂ = true → prec P r P₂ Q₁ = true → prec P r P₁ Q₁ = true :=
      fun u v => prec_trans P r u v
    have i₂ : prec P r P₁ P₂ = true → prec P r P₂ Q₂ = true → prec P r P₁ Q₂ = true :=
      fun u v => prec_trans P r u v
    have i₃ : prec P r Q₁ P₁ = true → prec P r P₁ P₂ = true → prec P r Q₁ P₂ = true :=
      fun u v => prec_trans P r u v
    have i₄ : prec P r Q₂ P₁ = true → prec P r P₁ P₂ = true → prec P r Q₂ P₂ = true :=
      fun u v => prec_trans P r u v
    have i₅ : prec P r P₂ P₁ = true → prec P r P₁ Q₁ = true → prec P r P₂ Q₁ = true :=
      fun u v => prec_trans P r u v
    have i₆ : prec P r P₂ P₁ = true → prec P r P₁ Q₂ = true → prec P r P₂ Q₂ = true :=
      fun u v => prec_trans P r u v
    have i₇ : prec P r Q₁ P₂ = true → prec P r P₂ P₁ = true → prec P r Q₁ P₁ = true :=
      fun u v => prec_trans P r u v
    have i₈ : prec P r Q₂ P₂ = true → prec P r P₂ P₁ = true → prec P r Q₂ P₁ = true :=
      fun u v => prec_trans P r u v
    have d : (prec P r P₁ P₂ = true ∧ prec P r P₂ P₁ = false) ∨
        (prec P r P₂ P₁ = true ∧ prec P r P₁ P₂ = false) := by
      rcases c with c | c
      · exact Or.inl ⟨c, prec_asymm P r c⟩
      · exact Or.inr ⟨c, prec_asymm P r c⟩
    unfold between
    rcases prec_zone P r hQ a₁ b₁ with ⟨x₁, x₂, x₃, x₄⟩ | ⟨x₁, x₂, x₃, x₄⟩ | ⟨x₁, x₂, x₃, x₄⟩ <;>
      rcases prec_zone P r hQ a₂ b₂ with ⟨y₁, y₂, y₃, y₄⟩ | ⟨y₁, y₂, y₃, y₄⟩ |
        ⟨y₁, y₂, y₃, y₄⟩ <;>
      rcases d with ⟨d₁, d₂⟩ | ⟨d₁, d₂⟩ <;>
      simp_all

omit [DecidableEq V] [DecidableEq E] in
/-- The two arcs cut by the block of `f₁, f₂` along `r` both read `afterBlock`. -/
theorem afterBlock_arc (P : Pattern G) {S T : E → Prop} (hB : Block P S T) {r f₁ f₂ : E}
    (sr : S r) (t₁ : T f₁) (t₂ : T f₂) (j₁ : G.Indep r f₁) (j₂ : G.Indep r f₂) (X : LegEnd E)
    (hX : SelfEnd (G := G) S r f₁ f₂ X) :
    afterBlock P r f₁ X =
        (if (prec P r (.left f₁) X && prec P r X (.right f₂)) = true then 1 else 0) ∧
      afterBlock P r f₁ X =
        (if (prec P r (.left f₂) X && prec P r X (.right f₁)) = true then 1 else 0) := by
  cases X with
  | left u =>
    obtain ⟨su, iu, fu, gu⟩ := hX u (Or.inl rfl)
    have e := block_side P hB sr t₁ t₂ su j₁ j₂ iu fu gu
    simp [afterBlock, prec, block, e]
  | right u =>
    obtain ⟨su, iu, fu, gu⟩ := hX u (Or.inr rfl)
    have e := block_side P hB sr t₁ t₂ su j₁ j₂ iu fu gu
    simp [afterBlock, prec, block, e]
  | cornerY u => simp [afterBlock, prec, block]
  | cornerX u => simp [afterBlock, prec, block]

/-- **The right side across the cut**: when the leg ends of `f₁`, `f₂` at `w` lie on the two
sides of `r`, the right side of (K2) is `± (α(P₂) - α(P₁))`, `+` when the end of `f₁` is on the
left. -/
theorem k2Rhs_turn (P : Pattern G) {S T : E → Prop} (hB : Block P S T) {r e₁ e₂ f₁ f₂ : E}
    {z w : V} (sr : S r) (t₁ : T f₁) (t₂ : T f₂) (j₁ : G.Indep r f₁) (j₂ : G.Indep r f₂)
    (q : Bool) (hq₁ : legEnd P r f₁ w = sideEnd q f₁) (hq₂ : legEnd P r f₂ w = sideEnd (!q) f₂)
    (h₁ : SelfEnd (G := G) S r f₁ f₂ (legEnd P r e₁ z))
    (h₂ : SelfEnd (G := G) S r f₁ f₂ (legEnd P r e₂ z))
    (v₁ : Valid G r (legEnd P r e₁ z)) (v₂ : Valid G r (legEnd P r e₂ z)) :
    k2Rhs P r z w e₁ e₂ f₁ f₂ = (if q then 1 else -1) *
      (afterBlock P r f₁ (legEnd P r e₂ z) - afterBlock P r f₁ (legEnd P r e₁ z)) := by
  have tot : ∀ (p : Bool) (f : E), G.Indep r f → ∀ X, Valid G r X → sideEnd p f ≠ X →
      prec P r (sideEnd p f) X = true ∨ prec P r X (sideEnd p f) = true :=
    fun p f j X vX ne => prec_total P r (sideEnd_valid p j) vX ne
  have c : legEnd P r e₁ z = legEnd P r e₂ z ∨ prec P r (legEnd P r e₁ z) (legEnd P r e₂ z) = true
      ∨ prec P r (legEnd P r e₂ z) (legEnd P r e₁ z) = true := by
    by_cases h : legEnd P r e₁ z = legEnd P r e₂ z
    · exact Or.inl h
    · exact Or.inr (prec_total P r v₁ v₂ h)
  have A₁ := afterBlock_arc P hB sr t₁ t₂ j₁ j₂ _ h₁
  have A₂ := afterBlock_arc P hB sr t₁ t₂ j₁ j₂ _ h₂
  unfold k2Rhs
  rw [hq₁, hq₂]
  cases q with
  | true =>
    have L := arc_diff P r (Q₁ := .left f₁) (Q₂ := .right f₂) rfl
      (tot true f₁ j₁ _ v₁ (sideEnd_ne true h₁).1) (tot false f₂ j₂ _ v₁ (sideEnd_ne false h₁).2)
      (tot true f₁ j₁ _ v₂ (sideEnd_ne true h₂).1) (tot false f₂ j₂ _ v₂ (sideEnd_ne false h₂).2)
      c
    simp only [sideEnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [L, ← A₁.1, ← A₂.1]
  | false =>
    have L := arc_diff P r (Q₁ := .left f₂) (Q₂ := .right f₁) rfl
      (tot true f₂ j₂ _ v₁ (sideEnd_ne true h₁).2) (tot false f₁ j₁ _ v₁ (sideEnd_ne false h₁).1)
      (tot true f₂ j₂ _ v₂ (sideEnd_ne true h₂).2) (tot false f₁ j₁ _ v₂ (sideEnd_ne false h₂).1)
      c
    simp only [sideEnd, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [← A₁.2, ← A₂.2] at L
    linarith

end General

section Eight

variable {m n : ℕ}

theorem lt_not_station {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (y : Fin m)
    (a b : Fin n) (hab : a ≠ b) (ia : (eight hm hn).Indep (.inl y) (.inr a))
    (ib : (eight hm hn).Indep (.inl y) (.inr b)) :
    P.lt (.inl y) (.inr b) (.inr a) = !P.lt (.inl y) (.inr a) (.inr b) := by
  rcases P.lt_total _ _ _ ia ib (fun h => hab (Sum.inr.inj h)) with h | h
  · rw [h, lt_asymm P h]
    rfl
  · rw [h, lt_asymm P h]
    rfl

/-- The vertex `b_t` is off `B_s` for `t ∉ {s, s + 1}`. -/
theorem tlB_off {hm : 3 ≤ m} {hn : 3 ≤ n} (s t : Fin n) (hts : t ≠ s) (hts' : t ≠ nxt s) :
    Off (eight hm hn) (.inr s) ((eight hm hn).tl (.inr t)) := by
  constructor
  · change vB _ t ≠ vB _ s
    exact (vB_injective _).ne hts
  · change vB _ t ≠ vB _ (nxt s)
    exact (vB_injective _).ne hts'

/-- **The switch row on the figure-eight.** Cut `B_s`, vertex `b_t` (`t ∉ {s, s + 1}`, the hub
included), vertex `a_{x+1}` between the stations `A_x`, `A_{x+1}` off the hub: the closed left
side of (K2) equals its right side. -/
theorem swRow_frame {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_S xfc_T) (x : Fin m) (hx : ¬ AtHub x) (hx' : ¬ AtHub (nxt x))
    (s t : Fin n) (hts : t ≠ s) (hts' : t ≠ nxt s) :
    (if ¬ (eight hm hn).Indep (.inr (prv t)) (.inr s) ∨
          P.lt (.inr (prv t)) (.inr s) (.inl x) = true then
        (if P.lt (.inl x) (.inr s) (.inr (prv t)) = true then P.sgn (.inr (prv t)) (.inl x)
          else 0) +
        (if P.lt (.inl (nxt x)) (.inr (prv t)) (.inr s) = true then
          P.sgn (.inr (prv t)) (.inl (nxt x)) else 0) else 0) +
      (if ¬ (eight hm hn).Indep (.inr t) (.inr s) ∨ P.lt (.inr t) (.inl x) (.inr s) = true then
        (if P.lt (.inl x) (.inr s) (.inr t) = true then P.sgn (.inr t) (.inl x) else 0) +
        (if P.lt (.inl (nxt x)) (.inr t) (.inr s) = true then P.sgn (.inr t) (.inl (nxt x))
          else 0) else 0) =
      k2Rhs P (.inr s) ((eight hm hn).tl (.inr t)) (.inl (nxt x)) (.inr (prv t)) (.inr t)
        (.inl x) (.inl (nxt x)) := by
  have he₁ : (eight hm hn).hd (.inr (prv t)) = (eight hm hn).tl (.inr t) := by
    change vB _ (nxt (prv t)) = vB _ t
    rw [nxt_prv]
  have ix : ∀ v : Fin n, (eight hm hn).Indep (.inl x) (.inr v) :=
    fun v => (indep_lr x v).mpr (fun h => hx h.1)
  have ix' : ∀ v : Fin n, (eight hm hn).Indep (.inl (nxt x)) (.inr v) :=
    fun v => (indep_lr _ v).mpr (fun h => hx' h.1)
  have L := swRow_inv P hB (r := .inr s) (w := .inl (nxt x)) he₁ rfl rfl rfl
    ⟨s, rfl⟩ ⟨prv t, rfl⟩ ⟨t, rfl⟩
    ⟨x, rfl⟩ ⟨nxt x, rfl⟩ (ix s) (ix' s) (indep_comm.mp (ix _)) (indep_comm.mp (ix' _))
    (indep_comm.mp (ix _)) (indep_comm.mp (ix' _))
  have hzw : (eight hm hn).tl (.inr t) ≠ (.inl (nxt x)) := by
    change vB _ t ≠ _
    intro h
    exact hx' (Or.inl ((inl_eq_vB _ _ _).mp h.symm).1)
  have hz := tlB_off (hm := hm) (hn := hn) s t hts hts'
  have hw : Off (eight hm hn) (.inr s) (.inl (nxt x)) := by
    constructor
    · change (Sum.inl (nxt x) : Fin m ⊕ Fin n) ≠ vB _ s
      intro h
      exact hx' (Or.inl ((inl_eq_vB _ _ _).mp h).1)
    · change (Sum.inl (nxt x) : Fin m ⊕ Fin n) ≠ vB _ (nxt s)
      intro h
      exact hx' (Or.inl ((inl_eq_vB _ _ _).mp h).1)
  have h12 : (Sum.inr (prv t) : Fin m ⊕ Fin n) ≠ .inr t :=
    fun h => RankParity.prv_ne_self (by omega) t (Sum.inr.inj h)
  have k12 : (Sum.inl x : Fin m ⊕ Fin n) ≠ .inl (nxt x) :=
    fun h => Gen.nxt_ne_self (by omega) x (Sum.inl.inj h).symm
  have R := selfInv_eq_rhs P hK hzw hz hw h12 (Or.inr he₁.symm) (Or.inl rfl) k12 (Or.inr rfl)
    (Or.inl rfl)
  rw [L] at R
  exact R

end Eight

section Zigzag

local notation "G₁₀" => eight (m := 10) (n := 10) (by norm_num) (by norm_num)

theorem zigSgn_prv (t y : Fin 10) : zigSgn (prv t) y = -zigSgn t y := by
  rw [zigSgn_eq, zigSgn_eq, RankParity.prv_val]
  have := t.isLt
  split_ifs <;> first | ring1 | omega | simp_all

theorem ite_row (p : Prop) [Decidable p] (c c' : Bool) (u v : ℤ) :
    (if p then (if c = true then u else 0) + (if (!c') = true then v else 0) else 0) =
      (if p then 1 else 0) * (u * (if c = true then 1 else 0) +
        v * (1 - (if c' = true then 1 else 0))) := by
  by_cases hp : p <;> cases c <;> cases c' <;> simp [hp]

/-- **The switch row at a sign change of the stations** (zigzag class). When
`s(x + 1) = -s(x)` the leg ends of `A_x`, `A_{x+1}` at `a_{x+1}` lie on one side of `B_s`, and
the row reads `h (a_x + a_{x+1} - 1) = g (b_x + b_{x+1} - 1)` with `a_y = [B_s <_{A_y} B_{t-1}]`,
`b_y = [B_s <_{A_y} B_t]`, `h = [B_{t-1} ∦ B_s or B_s <_{B_{t-1}} A_x]`,
`g = [B_t ∦ B_s or A_x <_{B_t} B_s]`. -/
theorem swRow_flip (P : Pattern G₁₀)
    (hK : CondK2 P) (hB : Block P xfc_S xfc_T) (hZ : ZigClass P) (x : Fin 10)
    (hx : ¬ AtHub x) (hx' : ¬ AtHub (nxt x)) (hc : besideLastSgn (nxt x) = -besideLastSgn x)
    (s t : Fin 10) (hts : t ≠ s) (hts' : t ≠ nxt s) :
    (if ¬ (G₁₀).Indep (.inr (prv t)) (.inr s) ∨
        P.lt (.inr (prv t)) (.inr s) (.inl x) = true then (1 : ℤ) else 0) *
      ((if P.lt (.inl x) (.inr s) (.inr (prv t)) = true then 1 else 0) +
        (if P.lt (.inl (nxt x)) (.inr s) (.inr (prv t)) = true then 1 else 0) - 1) =
    (if ¬ (G₁₀).Indep (.inr t) (.inr s) ∨
        P.lt (.inr t) (.inl x) (.inr s) = true then (1 : ℤ) else 0) *
      ((if P.lt (.inl x) (.inr s) (.inr t) = true then 1 else 0) +
        (if P.lt (.inl (nxt x)) (.inr s) (.inr t) = true then 1 else 0) - 1) := by
  have F := swRow_frame P hK hB x hx hx' s t hts hts'
  have ix : ∀ v : Fin 10, (G₁₀).Indep (.inl x) (.inr v) :=
    fun v => (indep_lr x v).mpr (fun h => hx h.1)
  have ix' : ∀ v : Fin 10, (G₁₀).Indep (.inl (nxt x)) (.inr v) :=
    fun v => (indep_lr _ v).mpr (fun h => hx' h.1)
  have hps : prv t ≠ s := fun h => hts' (by rw [← h, nxt_prv])
  have zflip : ∀ v, zigSgn v (nxt x) = -zigSgn v x := by
    intro v
    rw [zigSgn_eq, zigSgn_eq, hc]
    ring
  have u : zigSgn s x = 1 ∨ zigSgn s x = -1 := by
    rw [← hZ.1 s x hx]
    exact P.sgn_unit _ _ (indep_comm.mp (ix s))
  have a₁ : P.sgn (.inl x) (.inr s) = -zigSgn s x := by
    rw [P.sgn_anti _ _ (indep_comm.mp (ix s)), hZ.1 s x hx]
  have a₂ : P.sgn (.inl (nxt x)) (.inr s) = zigSgn s x := by
    rw [P.sgn_anti _ _ (indep_comm.mp (ix' s)), hZ.1 s _ hx', zflip, neg_neg]
  have l₁ := legEnd_head P (r := .inr s)
    (show (G₁₀).hd (.inl x) = .inl (nxt x) from rfl) (ix s)
  have l₂ := legEnd_tail P (r := .inr s)
    (show (G₁₀).tl (.inl (nxt x)) = .inl (nxt x) from rfl) (ix' s)
  have se : ∀ e : Fin 10, SelfEnd (G := G₁₀) xfc_S (.inr s) (.inl x) (.inl (nxt x))
      (legEnd P (.inr s) (.inr e) ((G₁₀).tl (.inr t))) :=
    fun e => selfEnd_legEnd P _ ⟨e, rfl⟩ (fun _ => ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩)
  have R0 : k2Rhs P (.inr s) ((G₁₀).tl (.inr t)) (.inl (nxt x)) (.inr (prv t)) (.inr t)
      (.inl x) (.inl (nxt x)) = 0 := by
    rcases u with u | u
    · refine k2Rhs_same P hB ⟨s, rfl⟩ ⟨x, rfl⟩ ⟨nxt x, rfl⟩ (indep_comm.mp (ix s))
        (indep_comm.mp (ix' s)) true ?_ ?_ (se _) (se _)
      · rw [l₁, a₁, u]
        simp [sideEnd]
      · rw [l₂, a₂, u]
        simp [sideEnd]
    · refine k2Rhs_same P hB ⟨s, rfl⟩ ⟨x, rfl⟩ ⟨nxt x, rfl⟩ (indep_comm.mp (ix s))
        (indep_comm.mp (ix' s)) false ?_ ?_ (se _) (se _)
      · rw [l₁, a₁, u]
        simp [sideEnd]
      · rw [l₂, a₂, u]
        simp [sideEnd]
  rw [R0, hZ.1 (prv t) x hx, hZ.1 (prv t) _ hx', hZ.1 t x hx, hZ.1 t _ hx', zigSgn_prv,
    zigSgn_prv, zflip t, lt_not_station P (nxt x) s (prv t) (Ne.symm hps) (ix' s) (ix' _),
    lt_not_station P (nxt x) s t (Ne.symm hts) (ix' s) (ix' _), ite_row, ite_row] at F
  have w : zigSgn t x = 1 ∨ zigSgn t x = -1 := by
    rw [← hZ.1 t x hx]
    exact P.sgn_unit _ _ (indep_comm.mp (ix t))
  rcases w with w | w <;> rw [w] at F <;> linarith

/-- **The switch row at a kept sign of the stations** (zigzag class). When `s(x + 1) = s(x)` the
leg ends of `A_x`, `A_{x+1}` at `a_{x+1}` lie on the two sides of `B_s`, and the row reads
`σ(B_{t-1}, A_x) (h (1 + a_x - a_{x+1}) - g (1 + b_x - b_{x+1})) = σ(B_s, A_x) (α_t - α_{t-1})`,
`α` the place of the leg ends of `B_{t-1}`, `B_t` at `b_t` after the A-block along `B_s`. -/
theorem swRow_keep (P : Pattern G₁₀)
    (hK : CondK2 P) (hB : Block P xfc_S xfc_T) (hZ : ZigClass P) (x : Fin 10)
    (hx : ¬ AtHub x) (hx' : ¬ AtHub (nxt x)) (hc : besideLastSgn (nxt x) = besideLastSgn x)
    (s t : Fin 10) (hts : t ≠ s) (hts' : t ≠ nxt s) :
    zigSgn (prv t) x *
      ((if ¬ (G₁₀).Indep (.inr (prv t)) (.inr s) ∨
          P.lt (.inr (prv t)) (.inr s) (.inl x) = true then (1 : ℤ) else 0) *
        (1 + (if P.lt (.inl x) (.inr s) (.inr (prv t)) = true then 1 else 0) -
          (if P.lt (.inl (nxt x)) (.inr s) (.inr (prv t)) = true then 1 else 0)) -
      (if ¬ (G₁₀).Indep (.inr t) (.inr s) ∨
          P.lt (.inr t) (.inl x) (.inr s) = true then (1 : ℤ) else 0) *
        (1 + (if P.lt (.inl x) (.inr s) (.inr t) = true then 1 else 0) -
          (if P.lt (.inl (nxt x)) (.inr s) (.inr t) = true then 1 else 0))) =
    zigSgn s x * (afterBlock P (.inr s) (.inl x) (legEnd P (.inr s) (.inr t) ((G₁₀).tl (.inr t)))
      - afterBlock P (.inr s) (.inl x)
        (legEnd P (.inr s) (.inr (prv t)) ((G₁₀).tl (.inr t)))) := by
  have F := swRow_frame P hK hB x hx hx' s t hts hts'
  have ix : ∀ v : Fin 10, (G₁₀).Indep (.inl x) (.inr v) :=
    fun v => (indep_lr x v).mpr (fun h => hx h.1)
  have ix' : ∀ v : Fin 10, (G₁₀).Indep (.inl (nxt x)) (.inr v) :=
    fun v => (indep_lr _ v).mpr (fun h => hx' h.1)
  have hps : prv t ≠ s := fun h => hts' (by rw [← h, nxt_prv])
  have zkeep : ∀ v, zigSgn v (nxt x) = zigSgn v x := by
    intro v
    rw [zigSgn_eq, zigSgn_eq, hc]
  have u : zigSgn s x = 1 ∨ zigSgn s x = -1 := by
    rw [← hZ.1 s x hx]
    exact P.sgn_unit _ _ (indep_comm.mp (ix s))
  have a₁ : P.sgn (.inl x) (.inr s) = -zigSgn s x := by
    rw [P.sgn_anti _ _ (indep_comm.mp (ix s)), hZ.1 s x hx]
  have a₂ : P.sgn (.inl (nxt x)) (.inr s) = -zigSgn s x := by
    rw [P.sgn_anti _ _ (indep_comm.mp (ix' s)), hZ.1 s _ hx', zkeep]
  have l₁ := legEnd_head P (r := .inr s)
    (show (G₁₀).hd (.inl x) = .inl (nxt x) from rfl) (ix s)
  have l₂ := legEnd_tail P (r := .inr s)
    (show (G₁₀).tl (.inl (nxt x)) = .inl (nxt x) from rfl) (ix' s)
  have se : ∀ e : Fin 10, SelfEnd (G := G₁₀) xfc_S (.inr s) (.inl x) (.inl (nxt x))
      (legEnd P (.inr s) (.inr e) ((G₁₀).tl (.inr t))) :=
    fun e => selfEnd_legEnd P _ ⟨e, rfl⟩ (fun _ => ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩)
  have hz := tlB_off (hm := (by norm_num : 3 ≤ 10)) (hn := (by norm_num : 3 ≤ 10)) s t hts hts'
  have he₁ : (G₁₀).hd (.inr (prv t)) = (G₁₀).tl (.inr t) := by
    change vB _ (nxt (prv t)) = vB _ t
    rw [nxt_prv]
  have v₁ := legEnd_valid P (r := .inr s) (Or.inr he₁.symm) hz
  have v₂ := legEnd_valid P (r := .inr s) (e := .inr t) (Or.inl rfl) hz
  have R : k2Rhs P (.inr s) ((G₁₀).tl (.inr t)) (.inl (nxt x)) (.inr (prv t)) (.inr t)
      (.inl x) (.inl (nxt x)) = zigSgn s x *
        (afterBlock P (.inr s) (.inl x) (legEnd P (.inr s) (.inr t) ((G₁₀).tl (.inr t)))
          - afterBlock P (.inr s) (.inl x)
            (legEnd P (.inr s) (.inr (prv t)) ((G₁₀).tl (.inr t)))) := by
    rcases u with u | u
    · rw [k2Rhs_turn P hB ⟨s, rfl⟩ ⟨x, rfl⟩ ⟨nxt x, rfl⟩ (indep_comm.mp (ix s))
        (indep_comm.mp (ix' s)) true ?_ ?_ (se _) (se _) v₁ v₂, u]
      · simp
      · rw [l₁, a₁, u]
        simp [sideEnd]
      · rw [l₂, a₂, u]
        simp [sideEnd]
    · rw [k2Rhs_turn P hB ⟨s, rfl⟩ ⟨x, rfl⟩ ⟨nxt x, rfl⟩ (indep_comm.mp (ix s))
        (indep_comm.mp (ix' s)) false ?_ ?_ (se _) (se _) v₁ v₂, u]
      · simp
      · rw [l₁, a₁, u]
        simp [sideEnd]
      · rw [l₂, a₂, u]
        simp [sideEnd]
  rw [R, hZ.1 (prv t) x hx, hZ.1 (prv t) _ hx', hZ.1 t x hx, hZ.1 t _ hx', zkeep, zkeep,
    lt_not_station P (nxt x) s (prv t) (Ne.symm hps) (ix' s) (ix' _),
    lt_not_station P (nxt x) s t (Ne.symm hts) (ix' s) (ix' _), ite_row, ite_row] at F
  rw [zigSgn_prv] at F ⊢
  have w : zigSgn t x = 1 ∨ zigSgn t x = -1 := by
    rw [← hZ.1 t x hx]
    exact P.sgn_unit _ _ (indep_comm.mp (ix t))
  rcases w with w | w <;> rw [w] at F ⊢ <;> linarith

end Zigzag

section Grid

/-- The grid order along the station `A_y`: `[B_s <_{A_y} B_u]` in the index order of the B-edges
where `s(y) = 1` and in the reversed order elsewhere. -/
def gridOrd (y s u : Fin 10) : ℤ :=
  if besideLastSgn y = 1 then (if s < u then 1 else 0) else (if u < s then 1 else 0)

/-- The grid side of an independent pair `(B_u, B_s)`: `[B_s before the A-block along B_u]`, the
crossing on the side of the even cups, `[u even]`. -/
def gridSide (u : Fin 10) : ℤ := if u.val % 2 = 0 then 1 else 0

/-- The grid value of `h = [B_{t-1} ∦ B_s or B_s <_{B_{t-1}} A_x]` (`B_{t-1}` meets `B_s` only for
`t - 1 = s + 1`, as `t ∉ {s, s + 1}`). -/
def gridH (s t : Fin 10) : ℤ := if prv t = nxt s then 1 else gridSide (prv t)

/-- The grid value of `g = [B_t ∦ B_s or A_x <_{B_t} B_s]` (`B_t` meets `B_s` only for
`t + 1 = s`). -/
def gridG (s t : Fin 10) : ℤ := if nxt t = s then 1 else 1 - gridSide t

/-- The grid value of `α` at the leg end of `B_{t-1}`: the corner `y` of `B_s` (value `1`) or
`[A_x <_{B_s} B_{t-1}] = 1 - [s even]`. -/
def gridAfterPrv (s t : Fin 10) : ℤ := if prv t = nxt s then 1 else 1 - gridSide s

/-- The grid value of `α` at the leg end of `B_t`: the corner `x` of `B_s` (value `0`) or
`[A_x <_{B_s} B_t] = 1 - [s even]`. -/
def gridAfter (s t : Fin 10) : ℤ := if nxt t = s then 0 else 1 - gridSide s

/-- **The grid meets the switch row at every sign change** (the form of `swRow_flip`). -/
theorem grid_flip (x s t : Fin 10) (hσ : besideLastSgn x = 1 ∨ besideLastSgn x = -1)
    (hc : besideLastSgn (nxt x) = -besideLastSgn x) (hts : t ≠ s) (hts' : t ≠ nxt s) :
    gridH s t * (gridOrd x s (prv t) + gridOrd (nxt x) s (prv t) - 1) =
      gridG s t * (gridOrd x s t + gridOrd (nxt x) s t - 1) := by
  have f : ∀ u, u ≠ s → gridOrd x s u + gridOrd (nxt x) s u = 1 := by
    intro u hu
    have hu' : u.val ≠ s.val := fun e => hu (Fin.ext e)
    unfold gridOrd
    rw [hc]
    rcases hσ with h | h <;> rw [h] <;> simp only [Fin.lt_def] <;> split_ifs <;>
      first | omega | simp_all
  have hps : prv t ≠ s := fun h => hts' (by rw [← h, nxt_prv])
  rw [sub_eq_zero.mpr (f _ hps), sub_eq_zero.mpr (f _ hts), mul_zero, mul_zero]

/-- **The grid meets the switch row at every kept sign** (the form of `swRow_keep`). -/
theorem grid_keep (x s t : Fin 10) (hc : besideLastSgn (nxt x) = besideLastSgn x) (hts : t ≠ s)
    (hts' : t ≠ nxt s) :
    zigSgn (prv t) x * (gridH s t * (1 + gridOrd x s (prv t) - gridOrd (nxt x) s (prv t)) -
      gridG s t * (1 + gridOrd x s t - gridOrd (nxt x) s t)) =
      zigSgn s x * (gridAfter s t - gridAfterPrv s t) := by
  have k : ∀ u, gridOrd (nxt x) s u = gridOrd x s u := fun u => by
    unfold gridOrd
    rw [hc]
  have hn1 : ∀ k : Fin 10, (nxt k).val = (k.val + 1) % 10 := fun _ => rfl
  have ht : t.val ≠ s.val := fun h => hts (Fin.ext h)
  have ht' : t.val ≠ (s.val + 1) % 10 := fun h => hts' (Fin.ext (h.trans (hn1 s).symm))
  have key : (if (prv t).val % 2 = 0 then (1 : ℤ) else -1) * (gridH s t - gridG s t) =
      (if s.val % 2 = 0 then 1 else -1) * (gridAfter s t - gridAfterPrv s t) := by
    have hp := RankParity.prv_val t
    have h1 := t.isLt
    have h2 := s.isLt
    unfold gridH gridG gridAfter gridAfterPrv gridSide
    simp only [Fin.ext_iff, hn1]
    generalize (prv t).val = p at hp ⊢
    split_ifs at hp ⊢ <;> omega
  rw [k, k, zigSgn_eq, zigSgn_eq]
  linear_combination besideLastSgn x * key

/-- On the grid the stations `A_5` and `A_8` carry one order of the B-edges. -/
theorem gridOrd_five_eight (s u : Fin 10) :
    gridOrd ⟨5, by norm_num⟩ s u = gridOrd ⟨8, by norm_num⟩ s u := rfl

end Grid

end ConwayThrackle.Gen.EightHub
