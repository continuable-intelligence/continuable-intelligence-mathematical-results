import RouteSearch.BuildTree

/-!
# A route between token configurations, with the number of ticks of a program

`cfind n adj k X Y` is a counted program: it returns a value and a number of ticks (`T`,
`Tick.lean`). The definitions of the programs are part of this statement; what one tick covers is
described in the README. The monad does not enforce the count.
-/

set_option autoImplicit false

namespace RouteSearch

/-- For every tree on `n` vertices, given by its table of adjacencies, every `k ≥ 2` and any two
duplicate-free lists `X`, `Y` of vertices, the program `cfind` uses at most `14100 * (n + 1) ^ 9`
ticks, finds out whether `Y` is reachable from `X` by slides of `k`-path vertex covers, and, if
so, returns a list of slides of length at most `18 * n ^ 3` that leads from `X` to `Y`. -/
def Statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree → ∀ adj : Fin n → Fin n → Bool,
    (∀ a b, adj a b = true ↔ G.Adj a b) → ∀ k : ℕ, 2 ≤ k → ∀ X Y : List (Fin n),
      X.Nodup → Y.Nodup →
        (cfind n adj k X Y).cost ≤ 14100 * (n + 1) ^ 9 ∧
        ((cfind n adj k X Y).val.isSome ↔ Reachable G k X.toFinset Y.toFinset) ∧
        ∀ l, (cfind n adj k X Y).val = some l →
          RouteList G k l X.toFinset Y.toFinset ∧ l.length ≤ 18 * n ^ 3

end RouteSearch
