import Mathlib
import HadwigerNelsonSeven.CircleChordParity
import HadwigerNelsonSeven.BrickSeven

set_option autoImplicit false

/-!
# Two-coloured unit circles: differences, certificates and the disc of radius two

`col_sub_ne_of_circle`: in a proper colouring with the unit circle inside `{a, b}`, the
difference `p - q` of two points of the circle with one colour avoids `a` and `b`; the point
`p - q` is at distance one from `p` and from `-q`, and antipodes of the circle carry different
colours. With `p = q` it is the centre.

`listCert_anti`, `circleThree_of_circleFour`: a list certificate for a set of colours is one for
each subset, so the circle law for triples gives the circle law for pairs.

`discSix_of_halfSix`: the hypothesis of `circleThree_of_halfNeighbour` gives a finite set in the
closed disc of radius two with no proper 5-colouring.

`exists_properColouring_nine_circleTwo`: the side law on the circle and the brick law off it give
a proper 9-colouring of the plane with the unit circle inside two colours.
-/

namespace HadwigerNelsonSeven

/-- **The difference law.** In a proper colouring with the unit circle inside `{a, b}`, the
difference of two points of the circle with one colour avoids `a` and `b`. -/
theorem col_sub_ne_of_circle {k : ℕ} {col : Plane → Fin k} (hcol : IsProperColouring col)
    {a b : Fin k} (hC : ∀ v : Plane, ‖v‖ = 1 → col v = a ∨ col v = b) {p q : Plane}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : col p = col q) :
    col (p - q) ≠ a ∧ col (p - q) ≠ b := by
  have hq' : ‖-q‖ = 1 := by rw [norm_neg]; exact hq
  have hanti : col q ≠ col (-q) := by
    refine col_ne_of_inner_neg_one ⟨fun v w _ _ hvw => hcol v w hvw, hC⟩ hq hq' ?_
    have h1 := sq_add_sq_of_norm hq
    simp only [PiLp.neg_apply]
    linear_combination -h1
  have d1 : dist (p - q) p = 1 := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact hq
  have d2 : dist (p - q) (-q) = 1 := by
    rw [dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
    exact hp
  have c1 := hcol _ _ d1
  have c2 := hcol _ _ d2
  rw [← hpq] at hanti
  rcases hC p hp with h1 | h1 <;> rcases hC (-q) hq' with h2 | h2
  · exact absurd (h1.trans h2.symm) hanti
  · exact ⟨fun h => c1 (h.trans h1.symm), fun h => c2 (h.trans h2.symm)⟩
  · exact ⟨fun h => c2 (h.trans h2.symm), fun h => c1 (h.trans h1.symm)⟩
  · exact absurd (h1.trans h2.symm) hanti

/-- A list certificate for a set of colours is a list certificate for each of its subsets. -/
theorem listCert_anti {T0 T1 : Finset (Fin 6)} (h : T0 ⊆ T1) (h1 : ListCert T1) :
    ListCert T0 := by
  obtain ⟨V, hV⟩ := h1
  refine ⟨V, fun col hcol => ?_⟩
  obtain ⟨v, hv, hv1, hvT⟩ := hV col hcol
  exact ⟨v, hv, hv1, fun hv0 => hvT (h hv0)⟩

/-- **The circle law for triples gives the circle law for pairs.** If every proper 6-colouring
puts a point of the unit circle outside every triple of colours, it puts one outside every pair. -/
theorem circleThree_of_circleFour
    (h : ∀ col : Plane → Fin 6, IsProperColouring col → ∀ T0 : Finset (Fin 6), T0.card = 3 →
      ∃ v : Plane, ‖v‖ = 1 ∧ col v ∉ T0)
    (col : Plane → Fin 6) (hcol : IsProperColouring col) (a b : Fin 6) :
    ∃ v : Plane, ‖v‖ = 1 ∧ col v ≠ a ∧ col v ≠ b := by
  have h2 : ({a, b} : Finset (Fin 6)).card ≤ 3 :=
    (Finset.card_insert_le a {b}).trans (by simp)
  obtain ⟨T0, hsub, hcard⟩ := Finset.exists_superset_card_eq h2 (by simp)
  obtain ⟨v, hv, hvT⟩ := h col hcol T0 hcard
  exact ⟨v, hv, fun e => hvT (hsub (by simp [e])), fun e => hvT (hsub (by simp [e]))⟩

/-- **The disc law of the half-neighbourhood hypothesis.** The hypothesis of
`circleThree_of_halfNeighbour` at a pair `a ≠ b` gives a finite set in the closed disc of
radius two with no proper 5-colouring. -/
theorem discSix_of_halfSix {a b : Fin 6} (hab : a ≠ b)
    (h : ∀ col : Plane → Fin 6, IsCircleTwoColouring col a b → ∃ W : Finset Plane,
      (∀ w ∈ W, ∃ p : Plane, ‖p‖ = 1 ∧ col p = a ∧ dist w p = 1) ∧
        ∀ c : Plane → Fin 5, ∃ v ∈ W, ∃ w ∈ W, dist v w = 1 ∧ c v = c w) :
    ∃ W : Finset Plane, (∀ w ∈ W, ‖w‖ ≤ 2) ∧
      ∀ c : Plane → Fin 5, ∃ v ∈ W, ∃ w ∈ W, dist v w = 1 ∧ c v = c w := by
  obtain ⟨col, hcol⟩ := exists_isCircleTwoColouring hab
  obtain ⟨W, hW, hW5⟩ := h col hcol
  refine ⟨W, fun w hw => ?_, hW5⟩
  obtain ⟨p, hp, -, hwp⟩ := hW w hw
  calc ‖w‖ = ‖(w - p) + p‖ := by rw [sub_add_cancel]
    _ ≤ ‖w - p‖ + ‖p‖ := norm_add_le _ _
    _ = 2 := by rw [← dist_eq_norm, hwp, hp]; norm_num

/-- **Nine colours.** The side law on the unit circle and the brick law off it give a proper
9-colouring of the plane with the unit circle inside two colours. -/
theorem exists_properColouring_nine_circleTwo :
    ∃ col : Plane → Fin 9, IsProperColouring col ∧
      ∀ v : Plane, ‖v‖ = 1 → col v = 7 ∨ col v = 8 := by
  classical
  obtain ⟨s, hs⟩ := exists_circle_twoColouring
  obtain ⟨c, hc⟩ := exists_properColouring_seven
  have hlt : ∀ z : Plane, ((c z : Fin 7) : ℕ) < 7 := fun z => (c z).isLt
  have hoff : ∀ (z : Plane) (t : Fin 9), 7 ≤ (t : ℕ) →
      t ≠ Fin.castLE (by norm_num) (c z) := by
    intro z t ht e
    have h' := congrArg Fin.val e
    rw [Fin.val_castLE] at h'
    have := hlt z
    omega
  refine ⟨fun x => if ‖x‖ = 1 then (if s x then 7 else 8) else Fin.castLE (by norm_num) (c x),
    ?_, ?_⟩
  · intro x y hxy
    dsimp only
    by_cases hx : ‖x‖ = 1 <;> by_cases hy : ‖y‖ = 1
    · rw [if_pos hx, if_pos hy]
      have hne := hs x y hx hy hxy
      cases hsx : s x <;> cases hsy : s y <;> simp_all
    · rw [if_pos hx, if_neg hy]
      split_ifs
      · exact hoff y 7 (by simp)
      · exact hoff y 8 (by simp)
    · rw [if_neg hx, if_pos hy]
      split_ifs
      · exact fun e => hoff x 7 (by simp) e.symm
      · exact fun e => hoff x 8 (by simp) e.symm
    · rw [if_neg hx, if_neg hy]
      exact fun e => hc x y hxy (Fin.castLE_injective _ e)
  · intro v hv
    dsimp only
    rw [if_pos hv]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

end HadwigerNelsonSeven
