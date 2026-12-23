import HadwigerAndPlane.CapGreedy
import HadwigerAndPlane.SampleCount

set_option autoImplicit false

/-!
# Bridge from translation-invariant holes to cap graphs

If the hole relation of a ZMod 2-module `Ω` depends, for distinct points, only on their sum through
a set `S`, then the hole graph of any enumeration of `Ω` is `capGraph S` read through the
enumeration, so every lower bound on `cm (capGraph S)` (`CapGraph.lean` to `CapGreedy.lean`) holds
for that list.

* `cm_le_of_equiv`: a graph read through an equivalence has at least the same `cm`.
* `cm_capGraph_le_holeGraph`: translation-invariant holes give `cm (capGraph S) ≤ cm (holeGraph)`.
* `two_pow_le_eight_mul_cm_holeGraph`: with `|Ω| = 2 ^ n`, `4 |S| + 4 ≤ 2 ^ n` and
  `|S| * |S| ≤ 2 ^ (n / 2) * 2 ^ (n - 1)` every enumeration has `2 ^ n ≤ 8 cm`.
-/

namespace HadwigerAndPlane

open Finset

/-- A graph read through an equivalence has at least the connected matching number of the
original: touching matchings are carried member by member. -/
theorem cm_le_of_equiv {W V : Type} [Finite W] [Finite V] {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : W ≃ V) (hadj : ∀ p q, G'.Adj p q ↔ G.Adj (e p) (e q)) :
    connectedMatchingNumber G ≤ connectedMatchingNumber G' := by
  classical
  obtain ⟨M, hM, hMc⟩ := exists_isTouchingMatching_card_eq (G := G) le_rfl
  obtain ⟨h1, h2, h3⟩ := hM
  have hadj' : ∀ v w, G'.Adj (e.symm v) (e.symm w) ↔ G.Adj v w := fun v w => by
    rw [hadj, e.apply_symm_apply, e.apply_symm_apply]
  let φ : Finset V ↪ Finset W := ⟨fun f => f.map e.symm.toEmbedding, fun f g hfg => by
    simpa using congrArg (fun s => s.map e.toEmbedding) hfg⟩
  have hφ : ∀ f : Finset V, φ f = f.map e.symm.toEmbedding := fun _ => rfl
  have hM' : IsTouchingMatching G' (M.map φ) := by
    refine ⟨fun f' hf' => ?_, fun f' hf' g' hg' hfg => ?_, fun f' hf' g' hg' hfg => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := mem_map.1 hf'
      refine ⟨by rw [hφ, card_map]; exact (h1 f hf).1, ?_⟩
      intro x hx y hy hxy
      rw [hφ, mem_coe, mem_map] at hx hy
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨w, hw, rfl⟩ := hy
      have hvw : v ≠ w := fun h => hxy (by rw [h])
      exact (hadj' v w).2 ((h1 f hf).2 hv hw hvw)
    · obtain ⟨f, hf, rfl⟩ := mem_map.1 hf'
      obtain ⟨g, hg, rfl⟩ := mem_map.1 hg'
      have hfg' : f ≠ g := fun h => hfg (by rw [h])
      rw [hφ, hφ, disjoint_map]
      exact h2 f hf g hg hfg'
    · obtain ⟨f, hf, rfl⟩ := mem_map.1 hf'
      obtain ⟨g, hg, rfl⟩ := mem_map.1 hg'
      have hfg' : f ≠ g := fun h => hfg (by rw [h])
      obtain ⟨v, hv, w, hw, hvw⟩ := h3 f hf g hg hfg'
      refine ⟨e.symm v, ?_, e.symm w, ?_, (hadj' v w).2 hvw⟩
      · rw [hφ]
        exact mem_map_of_mem _ hv
      · rw [hφ]
        exact mem_map_of_mem _ hw
  have hcard := card_le_connectedMatchingNumber hM'
  rw [card_map, hMc] at hcard
  exact hcard

section Bridge

variable {X V Ω : Type} [AddCommGroup X] [Module (ZMod 2) X] [AddCommGroup V]
  [Module (ZMod 2) V] [AddCommGroup Ω] [Module (ZMod 2) Ω]

omit [Module (ZMod 2) Ω] in
/-- Translation-invariant holes: if distinct points have a hole exactly when their sum lies in
`S`, the hole graph of any enumeration `e` of `Ω` has `cm ≥ cm (capGraph S)`. -/
theorem cm_capGraph_le_holeGraph {a : Module.Dual (ZMod 2) X}
    {T : LinearMap.BilinForm (ZMod 2) X} {U : Ω → X →ₗ[ZMod 2] V} {u : Ω → Module.Dual (ZMod 2) V}
    {S : Finset Ω} (hH : ∀ i j, i ≠ j → (IsHole a T U u i j ↔ i + j ∈ S)) {m : ℕ}
    (e : Fin m ≃ Ω) :
    connectedMatchingNumber (capGraph S) ≤ connectedMatchingNumber (holeGraph a T U u e) := by
  have : Finite Ω := Finite.of_equiv (Fin m) e
  refine cm_le_of_equiv e fun p q => ?_
  change (p ≠ q ∧ ¬ IsHole a T U u (e p) (e q)) ↔ (e p ≠ e q ∧ e p + e q ∉ S)
  constructor
  · rintro ⟨hpq, hh⟩
    have hne : e p ≠ e q := fun h => hpq (e.injective h)
    exact ⟨hne, fun hs => hh ((hH _ _ hne).2 hs)⟩
  · rintro ⟨hne, hs⟩
    exact ⟨fun h => hne (by rw [h]), fun hh => hs ((hH _ _ hne).1 hh)⟩

theorem two_pow_le_eight_mul_cm_holeGraph [Fintype Ω] {a : Module.Dual (ZMod 2) X}
    {T : LinearMap.BilinForm (ZMod 2) X} {U : Ω → X →ₗ[ZMod 2] V} {u : Ω → Module.Dual (ZMod 2) V}
    {S : Finset Ω} (hH : ∀ i j, i ≠ j → (IsHole a T U u i j ↔ i + j ∈ S)) {n m : ℕ}
    (hΩ : Fintype.card Ω = 2 ^ n) (hn : 3 ≤ n) (hS4 : 4 * S.card + 4 ≤ 2 ^ n)
    (hSq : S.card * S.card ≤ 2 ^ (n / 2) * 2 ^ (n - 1)) (e : Fin m ≃ Ω) :
    2 ^ n ≤ 8 * connectedMatchingNumber (holeGraph a T U u e) :=
  (two_pow_le_eight_mul_cm_of_sq_le hΩ hn hS4 hSq).trans
    (Nat.mul_le_mul_left 8 (cm_capGraph_le_holeGraph hH e))

end Bridge

end HadwigerAndPlane
