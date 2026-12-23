import ConwayThrackle.PatternGenLocal
import ConwayThrackle.GenRestrict

set_option autoImplicit false

/-!
# The law of transport for (K2): equivariance under incidence-preserving relabellings

* `k2Eq_comap`: `K2Eq (φ.comap P) r z w e₁ e₂ f₁ f₂ ↔ K2Eq P (φ r) (φ z) (φ w) (φ e₁) ...`.
* `tieFree_comap`: `TieFree G' r e₁ e₂ f₁ f₂ ↔ TieFree G (φ r) (φ e₁) (φ e₂) (φ f₁) (φ f₂)`.

A renumbering of the edges alone is not such a map: the instance reads the incidence (corner choice
of `legEnd`, `MeetsLeg`, `epsIn`, `epsOut`), so the transport needs the vertex map. With the
inclusion of the subgraph spanned by the five edges of an instance, the law reduces (K2) of a
pattern of any graph to (K2) of its restriction to at most five edges.
-/

namespace ConwayThrackle.Gen.O6Transport

open ConwayThrackle.Gen.PatternGenLoc (K2Eq TieFree)

variable {V E V' E' : Type} {G' : DGraph V' E'} {G : DGraph V E}

/-- **The law of transport for (K2).** The (K2) equation of the pulled-back pattern at an instance
is the (K2) equation of the pattern at the image instance. -/
theorem k2Eq_comap [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E']
    (φ : DEmb G' G) (P : Pattern G) (r : E') (z w : V') (e₁ e₂ f₁ f₂ : E') :
    K2Eq (φ.comap P) r z w e₁ e₂ f₁ f₂ ↔
      K2Eq P (φ.fe r) (φ.fv z) (φ.fv w) (φ.fe e₁) (φ.fe e₂) (φ.fe f₁) (φ.fe f₂) := by
  unfold K2Eq
  simp only [φ.term_comap, φ.map_between, φ.map_legEnd, φ.epsIn_comap, φ.epsOut_comap]

/-- **Corner ties are carried along embeddings.** -/
theorem tieFree_comap (φ : DEmb G' G) (r e₁ e₂ f₁ f₂ : E') :
    TieFree G' r e₁ e₂ f₁ f₂ ↔
      TieFree G (φ.fe r) (φ.fe e₁) (φ.fe e₂) (φ.fe f₁) (φ.fe f₂) := by
  unfold TieFree
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    φ.tl_map, φ.hd_map, φ.incident_iff, φ.fe_inj.ne_iff]

end ConwayThrackle.Gen.O6Transport
