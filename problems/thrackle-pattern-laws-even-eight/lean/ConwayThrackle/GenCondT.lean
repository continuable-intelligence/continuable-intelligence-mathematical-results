import ConwayThrackle.GenGlue

set_option autoImplicit false

/-!
# Condition (T) on abstract patterns, and the figure-eight form of Sec. 5 item 2

Filković, arXiv:2612.01414v1, Definition 2.2 and Condition (T): for a triangle `τ = (u; e₁, e₂; r)`
(a vertex `u`, two different edges `e₁, e₂` at `u`, an edge `r` independent of both) the vertices
other than `u` and the crossings of the edges other than `e₁, e₂, r` get colours in `ZMod 2` such
that along every edge `e ∉ {e₁, e₂, r}` the colour changes exactly where `e` meets a side of `τ`. An
edge `f` meets the side `r` if it is crossed between `e₁` and `e₂` along `r`, and the side `eᵢ` if
it is crossed between `u` and `r` along `eᵢ` (`MeetsSide`). Coloured points of `e` are compared by
`<ₑ` extended to the ends (tail first, head last, `ext`); the equation is required for every ordered
pair, which is equivalent to neighbouring pairs.

`EightQuestion p q` is the figure-eight case of the question of Sec. 5 item 2: no abstract pattern
with (T) and (K) on the eight `C_{2p} ∨ C_{2q}`. `eightQuestion_of_noK`: a proof that no (K)-pattern
exists answers it.
-/

namespace ConwayThrackle.Gen

variable {V E : Type} {G : DGraph V E}

/-- A coloured point of an edge for (T): an end `z`, or the crossing with an edge `f`. -/
inductive CPt (V E : Type)
  | vtx (z : V)
  | crs (f : E)

/-- The coloured points of `e` for the triangle `(u; e₁, e₂; r)`: the ends of `e` other than `u`
and the crossings with edges `f ∈ I(e) \ {e₁, e₂, r}`. -/
def Coloured (G : DGraph V E) (u : V) (e₁ e₂ r e : E) : CPt V E → Prop
  | .vtx z => G.Incident e z ∧ z ≠ u
  | .crs f => G.Indep e f ∧ f ≠ e₁ ∧ f ≠ e₂ ∧ f ≠ r

/-- `<ₑ` extended to the ends of `e`: the tail before, the head after all crossings. -/
def ext (P : Pattern G) (e : E) : CPt V E → CPt V E → Prop
  | .vtx z, .vtx z' => z = G.tl e ∧ z' = G.hd e
  | .vtx z, .crs _ => z = G.tl e
  | .crs _, .vtx z => z = G.hd e
  | .crs f, .crs g => P.lt e f g = true

/-- `f` meets the side `s` of the triangle `(u; e₁, e₂; r)` (Definition 2.2). -/
def MeetsSide (P : Pattern G) (u : V) (e₁ e₂ r s f : E) : Prop :=
  (s = r ∧ ((P.lt r e₁ f = true ∧ P.lt r f e₂ = true) ∨
      (P.lt r e₂ f = true ∧ P.lt r f e₁ = true))) ∨
    ((s = e₁ ∨ s = e₂) ∧ ((u = G.tl s ∧ P.lt s f r = true) ∨ (u = G.hd s ∧ P.lt s r f = true)))

/-- The colour of a coloured point of `e`. -/
def col (cv : V → ZMod 2) (ce : E → E → ZMod 2) (e : E) : CPt V E → ZMod 2
  | .vtx z => cv z
  | .crs f => ce e f

open Classical in
/-- **Condition (T)** (Filković, Definition 2.2 and Condition (T)). -/
def CondT [DecidableEq E] (P : Pattern G) : Prop :=
  ∀ (u : V) (e₁ e₂ r : E), e₁ ≠ e₂ → G.Incident e₁ u → G.Incident e₂ u → G.Indep r e₁ →
    G.Indep r e₂ → ∃ (cv : V → ZMod 2) (ce : E → E → ZMod 2), (∀ e f, ce e f = ce f e) ∧
      ∀ e, e ≠ e₁ → e ≠ e₂ → e ≠ r → ∀ p q, Coloured G u e₁ e₂ r e p →
        Coloured G u e₁ e₂ r e q → ext P e p q →
        col cv ce e p + col cv ce e q =
          ∑ s ∈ ({e₁, e₂, r} : Finset E),
            (if G.Indep e s ∧ ext P e p (.crs s) ∧ ext P e (.crs s) q ∧
                MeetsSide P u e₁ e₂ r s e then 1 else 0)

/-- No (K)-pattern implies no pattern with (T) and (K). -/
theorem not_condTK_of_not_condK [DecidableEq V] [DecidableEq E] (h : ¬ ∃ P : Pattern G, CondK P) :
    ¬ ∃ P : Pattern G, CondT P ∧ CondK P :=
  fun ⟨P, _, hK⟩ => h ⟨P, hK⟩

/-- **Sec. 5 item 2, figure-eight case** (arXiv:2612.01414v1): no abstract pattern with (T) and (K) on
 the even-even figure-eight `C_{2p} ∨ C_{2q}`. -/
def EightQuestion (p q : ℕ) (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q) : Prop :=
  ¬ ∃ P : Pattern (Glue.eight hp hq), CondT P ∧ CondK P

/-- A proof that the eight carries no (K)-pattern answers `EightQuestion`. -/
theorem eightQuestion_of_noK (p q : ℕ) (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q)
    (h : ¬ ∃ P : Pattern (Glue.eight hp hq), CondK P) : EightQuestion p q hp hq :=
  not_condTK_of_not_condK h

end ConwayThrackle.Gen
