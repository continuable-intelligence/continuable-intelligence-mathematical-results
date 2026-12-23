import ConwayThrackle.GenThetaAll
import ConwayThrackle.GenRestrict

set_option autoImplicit false

/-!
# The parity laws of a (K)-pattern in one statement

For a pattern satisfying (K) on a graph `G` (`parity_laws`):

* two vertex-disjoint cycles of lengths `p, q ≥ 3` have `pq ≡ 0` (Filković, Lemma 3.3 (b));
* two cycles with exactly one common vertex have `(pq - 4) + [ρ = ρ₁] ≡ 0`, where `ρ = ρ₁` means
  that the hub edges of the second cycle are separated by those of the first in `rot(h)` (Lemma 3.3
  (a));
* every theta graph with paths of lengths `a, b, c` has `ab + bc + ca + [ρ = ρ₀] ≡ 0` (Lemma 3.3
  (c), all `(a, b, c)`);
* there is no 4-cycle.

By `DEmb.condK_comap` the same laws hold for the pull-back of the pattern to every subgraph. These
are the four ways in which (K) excludes a figure-eight, a dumbbell or a theta modulo 2; the cases
they leave are those of Filković, Section 5: figure-eights with `pq` even and `ρ = ρ₀` or `pq` odd
and `ρ = ρ₁`, dumbbells with an even cycle, thetas with `[ρ = ρ₀] ≡ ab + bc + ca`, all without a
4-cycle.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (ind prv)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- **The parity laws of (K)-patterns** (Filković, Lemma 3.3 (a)-(c), and Section 2.3 for `C₄`),
for an abstract pattern on any graph. -/
theorem parity_laws (P : Pattern G) (hK : CondK P) :
    (∀ (p q : ℕ) (C : GCycle G p) (D : GCycle G q), 3 ≤ p → 3 ≤ q → (∀ k m, C.v k ≠ D.v m) →
        ((p * q : ℕ) : ZMod 2) = 0) ∧
    (∀ (p q : ℕ) (C : GCycle G p) (D : GCycle G q) (i₀ : Fin p) (j₀ : Fin q), 3 ≤ p → 3 ≤ q →
        C.v i₀ = D.v j₀ → (∀ k m, C.v k = D.v m → k = i₀ ∧ m = j₀) →
        ((p * q - 4 : ℕ) : ZMod 2) + ind (P.rot (C.v i₀) (C.a (prv i₀)) (D.a (prv j₀)) (C.a i₀) ≠
          P.rot (C.v i₀) (C.a (prv i₀)) (D.a j₀) (C.a i₀)) = 0) ∧
    (∀ (a b c : ℕ) (T : GTheta G a b c),
        ((a * b + b * c + c * a : ℕ) : ZMod 2) +
          ind (P.rot (T.A.v 0) (T.A.a 0) (T.B.a 0) (T.C.a 0) =
            P.rot (T.A.v a) (T.A.a (a - 1)) (T.B.a (b - 1)) (T.C.a (c - 1))) = 0) ∧
    (GCycle G 4 → False) :=
  ⟨fun _ _ C D hp hq hCD => dumbbell_law P hK.2 hp hq C D hCD,
    fun _ _ C D i₀ j₀ hp hq hhub hCD => figureEight_law' P hK hp hq C D i₀ j₀ hhub hCD,
    fun _ _ _ T => theta_all P hK T,
    fun C => no_four_cycle P hK.2 C⟩

/-- **The parity laws hold on every subgraph** of a graph with a (K)-pattern. -/
theorem parity_laws_of_emb {V' E' : Type} {G' : DGraph V' E'}
    (φ : DEmb G' G) (P : Pattern G) (hK : CondK P) :
    (∀ (a b c : ℕ) (T : GTheta G' a b c),
        ((a * b + b * c + c * a : ℕ) : ZMod 2) +
          ind ((φ.comap P).rot (T.A.v 0) (T.A.a 0) (T.B.a 0) (T.C.a 0) =
            (φ.comap P).rot (T.A.v a) (T.A.a (a - 1)) (T.B.a (b - 1)) (T.C.a (c - 1))) = 0) ∧
    (GCycle G' 4 → False) := by
  classical
  exact ⟨fun _ _ _ T => theta_all (φ.comap P) (φ.condK_comap P hK) T,
    fun C => no_four_cycle (φ.comap P) (φ.condK_comap P hK).2 C⟩

end ConwayThrackle.Gen
