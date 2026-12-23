import ConwayThrackle.DrawTieAll
import ConwayThrackle.RankParityProof

/-!
Filković (arXiv:2612.01414v1), condition (K) (on `Cₙ` only (K2)) for the pattern `cyclePattern T` of
a thrackled cycle `Cₙ`, `n ≥ 5`, without triple points: `k2_nonadj` when no edge joins `z` and `w`,
`k2_shared` when one does (`O6cyc`). With `rankParity` (the rank-parity identity for every pattern
with (K)) and `rank_cyclePattern` (the rank of the pattern is the count of crossings met first on
the drawing), `rankParity_drawing` is the identity on the drawing.
-/

namespace ConwayThrackle.Draw

open Set

theorem O6cyc : ∀ (n : ℕ) (hn : 5 ≤ n) (T : Thrackle (SimpleGraph.cycleGraph n))
    (hT : NoTriple T), RankParity.CondK (cyclePattern T (by omega) hT) := by
  intro n hn T hT r z w hzw hz₁ hz₂ hw₁ hw₂ e₁ e₂ f₁ f₂ he he₁ he₂ hf hf₁ hf₂
  by_cases hadj : ∃ g : Fin n, RankParity.Incident g z ∧ RankParity.Incident g w
  · obtain ⟨g, hgz, hgw⟩ := hadj
    exact k2_shared T (by omega) hT hn hzw hz₁ hz₂ hw₁ hw₂ he he₁ he₂ hf hf₁ hf₂ hgz hgw
  · exact k2_nonadj T (by omega) hT hz₁ hz₂ hw₁ hw₂ he he₁ he₂ hf hf₁ hf₂
      fun k h1 h2 => hadj ⟨k, h1, h2⟩

/-- **The rank-parity identity on the drawing.** For a thrackled `Cₙ`, `n ≥ 5`, without triple
points and independent edges `aᵢ, aⱼ`, `i < j`, `d = j - i`: the number of edges crossing `aᵢ`
before `aⱼ` along `aᵢ` plus the number crossing `aⱼ` before `aᵢ` along `aⱼ` is
`(d - 1)(n - d - 1) + n` modulo `2`. -/
theorem rankParity_drawing {n : ℕ} (hn : 5 ≤ n) (T : Thrackle (SimpleGraph.cycleGraph n))
    (hT : NoTriple T) {i j : Fin n} (hij : i < j) (hind : RankParity.Indep i j) :
    (((Finset.univ.filter (fun g : Fin n =>
          RankParity.Indep i g ∧ oparam T (by omega) i g < oparam T (by omega) i j)).card +
        (Finset.univ.filter (fun g : Fin n =>
          RankParity.Indep j g ∧ oparam T (by omega) j g < oparam T (by omega) j i)).card : ℕ) :
        ZMod 2) =
      (((j.val - i.val - 1) * (n - (j.val - i.val) - 1) + n : ℕ) : ZMod 2) := by
  have h := RankParity.rankParity n hn (cyclePattern T (by omega) hT) (O6cyc n hn T hT) i j hij hind
  rwa [rank_cyclePattern T (by omega) hT hind, rank_cyclePattern T (by omega) hT (indep_swap hind)]
    at h

end ConwayThrackle.Draw
