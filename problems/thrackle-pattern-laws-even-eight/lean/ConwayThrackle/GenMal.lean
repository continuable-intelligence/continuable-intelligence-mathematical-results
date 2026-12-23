import ConwayThrackle.GenAltLhs
import ConwayThrackle.GenHub

set_option autoImplicit false

/-!
# The mixed alternating law

Cut along an edge `r`. Let `A` be a directed cycle of even length `n ≥ 3` whose edges are
independent of `r`, `w` a vertex off `r` and `f₁ ≠ f₂` edges at `w` different from every `A_k`.
Condition (K2) at every `(r; a_k, w; A_{k-1}, A_k; f₁, f₂)` with `a_k ≠ w`, and the formal hub
instance at an `a_k = w` where `A_{k-1}, A_k, f₁, f₂` occur in this cyclic order in `rot(w)` (the
rotation `ρ₀`), summed over `k` with the weights `(-1)^k`, give by L4 (`alt_lhs`) and L3 (`alt_rhs`)
the per-vertex law (`mal_vertex`): `Σ_x (-1)^x (ε_w(f₁) legW(A_x, f₁) + ε'_w(f₂) legW(A_x, f₂)) =
-sideAlt(E(f₁, w)) + sideAlt(E(f₂, w))`.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt prv nxt_val nxt_prv)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- **The per-vertex mixed alternating law.** Under (K), for an even directed cycle `A` independent of
 `r`, a vertex `w` off `r` and edges `f₁ ≠ f₂` at `w` off `A`, with the rotation `ρ₀` at every
 vertex of `A` equal to `w`: `Σ_x (-1)^x (ε_w(f₁) legW(A_x, f₁) + ε'_w(f₂) legW(A_x, f₂)) =
 -sideAlt(E(f₁, w)) + sideAlt(E(f₂, w))`. -/
theorem mal_vertex (P : Pattern G) (hK : CondK P) {n : ℕ} (hn : Even n) (h3 : 3 ≤ n)
    (A : GCycle G n) (hA : Directed A) {r : E} (hAr : ∀ k, G.Indep r (A.a k)) {w : V}
    (hw : Off G r w) {f₁ f₂ : E} (hf12 : f₁ ≠ f₂) (hf₁ : G.Incident f₁ w)
    (hf₂ : G.Incident f₂ w) (hA₁ : ∀ k, A.a k ≠ f₁) (hA₂ : ∀ k, A.a k ≠ f₂)
    (hhub : ∀ k, A.v k = w →
      P.rot w (A.a (prv k)) (A.a k) f₁ = true ∧ P.rot w (A.a (prv k)) f₁ f₂ = true) :
    ∑ x : Fin n, (-1 : ℤ) ^ (x : ℕ) *
        (epsIn G f₁ w * legW P r (A.a x) f₁ w + epsOut G f₂ w * legW P r (A.a x) f₂ w) =
      - sideAlt P r A.a (legEnd P r f₁ w) + sideAlt P r A.a (legEnd P r f₂ w) := by
  rw [← alt_lhs P hn A hA hAr w f₁ f₂, ← alt_rhs P hn h3 A hA hAr hw hf₁ hf₂ hA₁ hA₂]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hoff : Off G r (A.v k) := by
    obtain ⟨ht, -⟩ := hA k
    obtain ⟨-, h1, -, h3', -⟩ := hAr k
    exact ⟨fun h => h1 (h.symm.trans ht.symm), fun h => h3' (h.symm.trans ht.symm)⟩
  by_cases hkw : A.v k = w
  · obtain ⟨h1, h2⟩ := hhub k hkw
    subst hkw
    exact hub_formal_rho0 P hK.1 hoff (A.inc_prv k) (A.inc_v k) hf₁ hf₂ (A.a_prv_ne h3 k)
      (hA₁ _) (hA₂ _) (hA₁ _) (hA₂ _) h1 h2
  · obtain ⟨o1, o2⟩ := hoff
    obtain ⟨w1, w2⟩ := hw
    exact hK.2 r (A.v k) w hkw o1 o2 w1 w2 _ _ _ _ (A.a_prv_ne h3 k) (A.inc_prv k) (A.inc_v k)
      hf12 hf₁ hf₂

end ConwayThrackle.Gen
