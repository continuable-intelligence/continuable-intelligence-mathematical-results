import ConwayThrackle.DrawCross
import ConwayThrackle.GenRestrict

set_option autoImplicit false

/-!
# Restriction of a thrackle to a subgraph

* `inclEdge`, `restrict`: a thrackle of `G` restricts to a thrackle of every `G' ≤ G` (same vertex
  points, the arcs of the edges of `G'`).
* `noTriple_restrict`: without triple points the restriction has none.
* `inclEmb`: the inclusion is an embedding `dgraphOf G' → dgraphOf G` of graphs with directed edges
  (the orientation `etl`, `ehd` reads only the unordered pair of ends).
* `crossParam_restrict`, `sgnOf_restrict`: crossing parameters and crossing signs of the restriction
  are those of the drawing.
-/

namespace ConwayThrackle.Draw.O6Restrict

open Set

variable {V : Type} {G' G : SimpleGraph V}

/-- An edge of a subgraph as an edge of the graph. -/
def inclEdge (h : G' ≤ G) (e : G'.edgeSet) : G.edgeSet :=
  ⟨e.1, SimpleGraph.edgeSet_subset_edgeSet.mpr h e.2⟩

theorem inclEdge_injective (h : G' ≤ G) : Function.Injective (inclEdge h) := by
  intro e f hef
  have hv : (inclEdge h e).1 = (inclEdge h f).1 := congrArg Subtype.val hef
  exact Subtype.ext hv

/-- **The restriction of a thrackle to a subgraph.** -/
def restrict (h : G' ≤ G) (T : Thrackle G) : Thrackle G' where
  pos := T.pos
  arc e := T.arc (inclEdge h e)
  pos_injective := T.pos_injective
  arc_smooth e := T.arc_smooth (inclEdge h e)
  arc_injOn e := T.arc_injOn (inclEdge h e)
  arc_regular e := T.arc_regular (inclEdge h e)
  arc_ends e x := T.arc_ends (inclEdge h e) x
  arc_avoids e x := T.arc_avoids (inclEdge h e) x
  meet_once e f hne := T.meet_once (inclEdge h e) (inclEdge h f)
    (fun h' => hne (inclEdge_injective h h'))

/-- **Without triple points the restriction has none.** -/
theorem noTriple_restrict (h : G' ≤ G) (T : Thrackle G) (hT : NoTriple T) :
    NoTriple (restrict h T) := fun e f g hef hfg heg =>
  hT (inclEdge h e) (inclEdge h f) (inclEdge h g) ((inclEdge_injective h).ne hef)
    ((inclEdge_injective h).ne hfg) ((inclEdge_injective h).ne heg)

/-- **The inclusion of a subgraph as an embedding of graphs with directed edges.** -/
noncomputable def inclEmb (h : G' ≤ G) : Gen.DEmb (dgraphOf G') (dgraphOf G) where
  fv := id
  fe := inclEdge h
  fv_inj := Function.injective_id
  fe_inj := inclEdge_injective h
  tl_map _ := rfl
  hd_map _ := rfl

theorem crossParam_restrict (h : G' ≤ G) (T : Thrackle G) (e f : G'.edgeSet) :
    crossParam (restrict h T) e f = crossParam T (inclEdge h e) (inclEdge h f) := rfl

theorem sgnOf_restrict (h : G' ≤ G) (T : Thrackle G) (e f : G'.edgeSet) :
    sgnOf (restrict h T) e f = sgnOf T (inclEdge h e) (inclEdge h f) := rfl

end ConwayThrackle.Draw.O6Restrict
