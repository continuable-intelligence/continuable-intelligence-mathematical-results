import ConwayThrackle.RankParityOrder

set_option autoImplicit false

/-!
# Abstract patterns on a general graph with a rotation system

Filković (arXiv:2612.01414v1), Definition 2.1 (abstract pattern: signs, orders `<ₑ` on `I(e)`, and a
rotation system), Definition 2.4 (legs and leg ends after cutting along an edge `r`; the corners
carry several ends, ordered against `rot`), and condition (K) = (K1) + (K2), for an arbitrary graph
with directed edges.

A rotation `rot(u)` is a cyclic order of the edges at `u`, written as the ternary relation `rot u a
b c` ("the edges `a, b, c` at `u` occur in this counterclockwise cyclic order"), with the axioms of
a cyclic order (cyclic, asymmetric, transitive, total on distinct edges at `u`). At a vertex with at
most two edges the relation is empty.

The cycle patterns of `ConwayThrackle.RankParity` are the special case of the graph `Cₙ` (module
`GenBridge`).
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (bz bet_core zmod2_add_self)

/-- A simple graph with directed edges: every edge `e` goes from its tail `tl e` to its head
`hd e`, there are no loops, and no two edges have the same pair of ends. -/
structure DGraph (V E : Type) where
  /-- The tail of an edge -/
  tl : E → V
  /-- The head of an edge -/
  hd : E → V
  tl_ne_hd : ∀ e, tl e ≠ hd e
  simple : ∀ e f, ((tl e = tl f ∧ hd e = hd f) ∨ (tl e = hd f ∧ hd e = tl f)) → e = f

variable {V E : Type}

namespace DGraph

variable (G : DGraph V E)

/-- The edge `e` has the vertex `z` as an end. -/
def Incident (e : E) (z : V) : Prop := z = G.tl e ∨ z = G.hd e

/-- Two edges are independent: they are different and have no common end. -/
def Indep (e f : E) : Prop :=
  e ≠ f ∧ G.tl e ≠ G.tl f ∧ G.tl e ≠ G.hd f ∧ G.hd e ≠ G.tl f ∧ G.hd e ≠ G.hd f

instance [DecidableEq V] (e : E) (z : V) : Decidable (G.Incident e z) := by
  unfold Incident; infer_instance

instance [DecidableEq V] [DecidableEq E] (e f : E) : Decidable (G.Indep e f) := by
  unfold Indep; infer_instance

end DGraph

/-- An abstract pattern on `G` (Filković, Definition 2.1): a sign `sgn(e, f) = -sgn(f, e) ∈ {±1}`
for independent edges, a linear order `<ₑ` on `I(e)` for every edge `e` (`lt e f g` says
`f <ₑ g`), and a rotation system (`rot u a b c`: the edges `a, b, c` at `u` occur in this
counterclockwise cyclic order of `rot(u)`). -/
structure Pattern (G : DGraph V E) where
  /-- The sign `sgn(e, f)` of two independent edges -/
  sgn : E → E → ℤ
  /-- `lt e f g`: `f <ₑ g` in the linear order of `I(e)` -/
  lt : E → E → E → Bool
  /-- `rot u a b c`: `a, b, c` occur in this cyclic order in `rot(u)` -/
  rot : V → E → E → E → Bool
  sgn_unit : ∀ e f, G.Indep e f → sgn e f = 1 ∨ sgn e f = -1
  sgn_anti : ∀ e f, G.Indep e f → sgn f e = -sgn e f
  lt_dom : ∀ e f g, lt e f g = true → G.Indep e f ∧ G.Indep e g
  lt_irrefl : ∀ e f, lt e f f = false
  lt_trans : ∀ e f g h, lt e f g = true → lt e g h = true → lt e f h = true
  lt_total : ∀ e f g, G.Indep e f → G.Indep e g → f ≠ g → lt e f g = true ∨ lt e g f = true
  rot_dom : ∀ u a b c, rot u a b c = true →
    G.Incident a u ∧ G.Incident b u ∧ G.Incident c u ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c
  rot_cyc : ∀ u a b c, rot u a b c = true → rot u b c a = true
  rot_asymm : ∀ u a b c, rot u a b c = true → rot u c b a = false
  rot_trans : ∀ u a b c d, rot u a b c = true → rot u a c d = true → rot u a b d = true
  rot_total : ∀ u a b c, G.Incident a u → G.Incident b u → G.Incident c u → a ≠ b → b ≠ c →
    a ≠ c → rot u a b c = true ∨ rot u c b a = true

variable {G : DGraph V E}

/-- The end of a leg after cutting along an edge `r` (Definition 2.4), labelled by the edge of the
leg: on the left side of `r`, at the corner `y = hd r`, on the right side, at the corner
`x = tl r`. -/
inductive LegEnd (E : Type)
  | left (e : E)
  | cornerY (e : E)
  | right (e : E)
  | cornerX (e : E)

/-- The item of a leg end in the list of Definition 2.4. -/
def block : LegEnd E → ℕ
  | .left _ => 0
  | .cornerY _ => 1
  | .right _ => 2
  | .cornerX _ => 3

/-- The edge of a leg end. -/
def lab : LegEnd E → E
  | .left e => e
  | .cornerY e => e
  | .right e => e
  | .cornerX e => e

/-- The linear reading, starting on the left side, of the cyclic order of leg ends of
Definition 2.4: the left side in the order `<ᵣ`; the corner `y` with its edges in the order
opposite to `rot(y)`, beginning with the edge that precedes `r` (so `e` before `f` iff `r, f, e`
occur in this order in `rot(y)`); the right side in the order opposite to `<ᵣ`; the corner `x`
likewise against `rot(x)`. -/
def prec (P : Pattern G) (r : E) : LegEnd E → LegEnd E → Bool
  | .left e, .left f => P.lt r e f
  | .cornerY e, .cornerY f => P.rot (G.hd r) r f e
  | .right e, .right f => P.lt r f e
  | .cornerX e, .cornerX f => P.rot (G.tl r) r f e
  | X, Y => decide (block X < block Y)

/-- `X ∈ (P₁, P₂)`: `X` comes strictly between `P₁` and `P₂` on the way from `P₁` to `P₂` in the
cyclic order of leg ends. -/
def between (P : Pattern G) (r : E) (X P₁ P₂ : LegEnd E) : Bool :=
  if prec P r P₁ P₂ then prec P r P₁ X && prec P r X P₂
  else prec P r P₁ X || prec P r X P₂

/-! ## The order of leg ends -/

/-- A leg end that occurs after cutting along `r`. -/
def Valid (G : DGraph V E) (r : E) : LegEnd E → Prop
  | .left e => G.Indep r e
  | .cornerY e => G.Incident e (G.hd r) ∧ e ≠ r
  | .right e => G.Indep r e
  | .cornerX e => G.Incident e (G.tl r) ∧ e ≠ r

theorem rot_irrefl (P : Pattern G) (u : V) (a b : E) : P.rot u a b b = false := by
  cases h : P.rot u a b b
  · rfl
  · exact absurd rfl (P.rot_dom u a b b h).2.2.2.2.1

theorem block_lt_prec (P : Pattern G) (r : E) {X Y : LegEnd E} (h : block X < block Y) :
    prec P r X Y = true := by
  cases X <;> cases Y <;> simp_all [prec, block]

theorem block_le_of_prec (P : Pattern G) (r : E) {X Y : LegEnd E}
    (h : prec P r X Y = true) : block X ≤ block Y := by
  cases X <;> cases Y <;> simp_all [prec, block]

theorem prec_irrefl (P : Pattern G) (r : E) (X : LegEnd E) : prec P r X X = false := by
  cases X <;> simp [prec, P.lt_irrefl, rot_irrefl]

theorem prec_trans (P : Pattern G) (r : E) {X Y Z : LegEnd E} (h1 : prec P r X Y = true)
    (h2 : prec P r Y Z = true) : prec P r X Z = true := by
  have b1 := block_le_of_prec P r h1
  have b2 := block_le_of_prec P r h2
  rcases Nat.lt_or_ge (block X) (block Z) with h | h
  · exact block_lt_prec P r h
  · cases X <;> cases Y <;> cases Z <;> simp only [prec, block] at h1 h2 h b1 b2 ⊢ <;>
      first
      | omega
      | exact P.lt_trans _ _ _ _ h1 h2
      | exact P.lt_trans _ _ _ _ h2 h1
      | exact P.rot_trans _ _ _ _ _ h2 h1

theorem prec_asymm (P : Pattern G) (r : E) {X Y : LegEnd E} (h : prec P r X Y = true) :
    prec P r Y X = false := by
  cases h' : prec P r Y X
  · rfl
  · have := prec_trans P r h h'
    rw [prec_irrefl] at this
    exact absurd this Bool.false_ne_true

/-- The corner order is total: for different edges `a, b ≠ r` at an end `u` of `r`,
`r, b, a` or `r, a, b` occur in this order in `rot(u)`. -/
theorem corner_total (P : Pattern G) {r a b : E} {u : V} (hr : G.Incident r u)
    (ha : G.Incident a u) (hb : G.Incident b u) (har : a ≠ r) (hbr : b ≠ r) (hab : a ≠ b) :
    P.rot u r b a = true ∨ P.rot u r a b = true := by
  rcases P.rot_total u r a b hr ha hb (Ne.symm har) hab (Ne.symm hbr) with h | h
  · exact Or.inr h
  · exact Or.inl (P.rot_cyc _ _ _ _ (P.rot_cyc _ _ _ _ h))

theorem prec_total (P : Pattern G) (r : E) {X Y : LegEnd E} (hX : Valid G r X)
    (hY : Valid G r Y) (hXY : X ≠ Y) : prec P r X Y = true ∨ prec P r Y X = true := by
  cases X with
  | left a =>
    cases Y with
    | left b => exact P.lt_total r a b hX hY (fun h => hXY (by rw [h]))
    | cornerY b => exact Or.inl rfl
    | right b => exact Or.inl rfl
    | cornerX b => exact Or.inl rfl
  | cornerY a =>
    cases Y with
    | left b => exact Or.inr rfl
    | cornerY b =>
      exact corner_total P (Or.inr rfl) hX.1 hY.1 hX.2 hY.2 (fun h => hXY (by rw [h]))
    | right b => exact Or.inl rfl
    | cornerX b => exact Or.inl rfl
  | right a =>
    cases Y with
    | left b => exact Or.inr rfl
    | cornerY b => exact Or.inr rfl
    | right b => exact (P.lt_total r a b hX hY (fun h => hXY (by rw [h]))).symm
    | cornerX b => exact Or.inl rfl
  | cornerX a =>
    cases Y with
    | left b => exact Or.inr rfl
    | cornerY b => exact Or.inr rfl
    | right b => exact Or.inr rfl
    | cornerX b =>
      exact corner_total P (Or.inl rfl) hX.1 hY.1 hX.2 hY.2 (fun h => hXY (by rw [h]))

/-- **The arc indicator in `ZMod 2`.** For pairwise different valid leg ends `X, P₁, P₂`:
`[X ∈ (P₁, P₂)] = [P₁ ≺ X] + [P₂ ≺ X] + [P₂ ≺ P₁]`. -/
theorem between_bz (P : Pattern G) (r : E) {X P₁ P₂ : LegEnd E} (hX : Valid G r X)
    (h₁ : Valid G r P₁) (h₂ : Valid G r P₂) (hX1 : X ≠ P₁) (hX2 : X ≠ P₂) (h12 : P₁ ≠ P₂) :
    bz (between P r X P₁ P₂) =
      bz (prec P r P₁ X) + bz (prec P r P₂ X) + bz (prec P r P₂ P₁) := by
  unfold between
  exact bet_core (prec P r X P₁) (prec P r P₁ X) (prec P r P₂ X) (prec P r X P₂)
    (prec P r P₁ P₂) (prec P r P₂ P₁) (prec_total P r hX h₁ hX1)
    (prec_total P r h₂ hX (Ne.symm hX2)) (prec_total P r h₁ h₂ h12)
    (prec_asymm P r) (prec_asymm P r) (prec_asymm P r)
    (fun h1 h2 => prec_trans P r h1 h2) (fun h1 h2 => prec_trans P r h1 h2)
    (fun h1 h2 => prec_trans P r h1 h2) (fun h1 h2 => prec_trans P r h1 h2)
    (fun h1 h2 => prec_trans P r h1 h2) (fun h1 h2 => prec_trans P r h1 h2)

/-- The two arcs between two leg ends partition the other leg ends:
`[X ∈ (P₁, P₂)] + [X ∈ (P₂, P₁)] = 1` in `ZMod 2`. -/
theorem between_flip (P : Pattern G) (r : E) {X P₁ P₂ : LegEnd E} (hX : Valid G r X)
    (h₁ : Valid G r P₁) (h₂ : Valid G r P₂) (hX1 : X ≠ P₁) (hX2 : X ≠ P₂) (h12 : P₁ ≠ P₂) :
    bz (between P r X P₁ P₂) + bz (between P r X P₂ P₁) = 1 := by
  rw [between_bz P r hX h₁ h₂ hX1 hX2 h12, between_bz P r hX h₂ h₁ hX2 hX1 (Ne.symm h12)]
  rcases prec_total P r h₁ h₂ h12 with h | h
  · rw [h, prec_asymm P r h, RankParity.bz_true, RankParity.bz_false]
    linear_combination zmod2_add_self (bz (prec P r P₁ X)) + zmod2_add_self (bz (prec P r P₂ X))
  · rw [h, prec_asymm P r h, RankParity.bz_true, RankParity.bz_false]
    linear_combination zmod2_add_self (bz (prec P r P₁ X)) + zmod2_add_self (bz (prec P r P₂ X))

/-! ## Leg ends and condition (K) -/

section Dec

variable [DecidableEq V] [DecidableEq E]

/-- `E(e, z)` after cutting along `r` (Definition 2.4): an edge adjacent to `r` has one leg, which
ends at the corner that is the common end of `e` and `r`; an edge independent of `r` has two legs,
and if `sgn(e, r) = +1` the leg attached to the tail of `e` ends on the left side of `r` and the leg
attached to the head on the right side, if `sgn(e, r) = -1` the other way round. -/
def legEnd (P : Pattern G) (r e : E) (z : V) : LegEnd E :=
  if G.Indep e r then
    (if decide (z = G.tl e) = decide (P.sgn e r = 1) then .left e else .right e)
  else if G.Incident e (G.hd r) then .cornerY e else .cornerX e

/-- An edge `f ∈ I(e)` meets the leg of `e` attached to `z` (cut along `r`): `e` is adjacent to `r`,
or `z` is the tail of `e` and `f <ₑ r`, or `z` is the head of `e` and `r <ₑ f`. -/
def MeetsLeg (P : Pattern G) (r e : E) (z : V) (f : E) : Prop :=
  ¬ G.Indep e r ∨ (z = G.tl e ∧ P.lt e f r = true) ∨ (z = G.hd e ∧ P.lt e r f = true)

instance (P : Pattern G) (r e : E) (z : V) (f : E) : Decidable (MeetsLeg P r e z f) := by
  unfold MeetsLeg; infer_instance

/-- `ε = +1` if `e` is directed towards `z`, `-1` otherwise. -/
def epsIn (G : DGraph V E) (e : E) (z : V) : ℤ := if G.hd e = z then 1 else -1

/-- `ε = +1` if `e` is directed away from `z`, `-1` otherwise. -/
def epsOut (G : DGraph V E) (e : E) (z : V) : ℤ := if G.tl e = z then 1 else -1

/-- One term of the left-hand side of (1). -/
def term (P : Pattern G) (r : E) (z w : V) (e f : E) (εe εf : ℤ) : ℤ :=
  if G.Indep e f ∧ MeetsLeg P r e z f ∧ MeetsLeg P r f w e then εe * εf * P.sgn e f else 0

/-- Condition (K1): for an edge `r`, a vertex `z` off `r` and edges `a, b, c` at `z` in this order
in `rot(z)`: `E(b, z) ∈ (E(a, z), E(c, z))`. -/
def CondK1 (P : Pattern G) : Prop :=
  ∀ (r : E) (z : V), z ≠ G.tl r → z ≠ G.hd r → ∀ a b c : E, P.rot z a b c = true →
    between P r (legEnd P r b z) (legEnd P r a z) (legEnd P r c z) = true

/-- Condition (K2): for an edge `r`, vertices `z ≠ w` off `r`, edges `e₁ ≠ e₂` at `z` and
`f₁ ≠ f₂` at `w`, with `Pᵢ = E(eᵢ, z)`, `Qᵢ = E(fᵢ, w)`:
`Σ_{(e,f)} ε_z(e) ε_w(f) sgn(e, f) = [Q₁ ∈ (P₁, P₂)] - [Q₂ ∈ (P₁, P₂)]`. -/
def CondK2 (P : Pattern G) : Prop :=
  ∀ (r : E) (z w : V), z ≠ w → z ≠ G.tl r → z ≠ G.hd r → w ≠ G.tl r → w ≠ G.hd r →
    ∀ e₁ e₂ f₁ f₂ : E, e₁ ≠ e₂ → G.Incident e₁ z → G.Incident e₂ z →
      f₁ ≠ f₂ → G.Incident f₁ w → G.Incident f₂ w →
      term P r z w e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ w)
        + term P r z w e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ w)
        + term P r z w e₂ f₁ (epsOut G e₂ z) (epsIn G f₁ w)
        + term P r z w e₂ f₂ (epsOut G e₂ z) (epsOut G f₂ w)
      = (if between P r (legEnd P r f₁ w) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)
        - (if between P r (legEnd P r f₂ w) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)

/-- Condition (K) (Filković): (K1) and (K2). -/
def CondK (P : Pattern G) : Prop := CondK1 P ∧ CondK2 P

end Dec

end ConwayThrackle.Gen
