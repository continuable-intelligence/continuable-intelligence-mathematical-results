import HadwigerAndPlane.CapFourScalarPoints

set_option autoImplicit false

/-!
# Point conics of `PG(2, 4)` and the index-four law

Points of `PG(5, 4)` are the quadratic forms on `F₄³` up to a nonzero scalar. A form
`q : Fin 6 → ZMod 2 × ZMod 2` has its coefficients at `x², y², z², xy, xz, yz`, with
`F₄ = ZMod 2 × ZMod 2`, `(a, b) ↔ a + b ω`, `ω² = ω + 1` (`fourMul`); multiplication by `ω` is
`fourScalar`. The polar form is `B_q (u, w) = ⟨ρ q, u × w⟩` with the radical vector
`ρ q = (q 5, q 4, q 3)` (`formRadical`). A point conic (`pointConic`) is a form whose zero set in
`PG(2, 4)` is the single point `⟨ρ q⟩`: an imaginary pair of lines, `126` points of `PG(5, 4)`.

* `card_le_eight_mul_cm_of_index_four_avoid` (index-four law): a ZMod 2-linear
  `h : W → ZMod 2 × ZMod 2` with `h d = 0` and `h x ≠ 0` at every `x ∈ X` with `x + d ∈ X` gives
  `|W × U| ≤ 8 cm (capGraph S)` for every `S ⊆ W × U` over `X`, for `d ≠ 0` off `X`.
* `coeff_three_eq_zero_of_pointConic`: a point conic with no `x²` term vanishes at `e₁`, so its
  radical lies on `⟨e₁⟩` and it has no `xy` term.
* `pointConic_scale`: point conics are closed under nonzero scalars.
* `card_le_eight_mul_cm_of_pointConic`: every `S ⊆ W × U` whose first coordinates are `0` or
  point conics has `|W × U| ≤ 8 cm (capGraph S)`; at `d = xy` the `x²` coefficient is nonzero on
  `T_d`.
* `card_le_eight_mul_cm_of_pointBase_pointConic`: the same over `X_P` for every set `P` of point
  conics.
* `pointConic_normForm`: the norm form `x² + xy + ω y²` is a point conic.

The Farkas closure at index eight (`card_le_eight_mul_cm_of_base_dual`) and the radical of a
point conic. `decide` runs only on the multiplication table of `F₄` and on the one fixed binary
form `x² + xy + ω y²`.
-/

namespace HadwigerAndPlane

open Finset

section IndexFour

/-- Index-four law: a ZMod 2-linear map `h : W → ZMod 2 × ZMod 2` with `h d = 0` and `h x ≠ 0` at
every `x ∈ X` with `x + d ∈ X` (the subgroup `ker h ∋ d` of index at most four misses `T_d`) gives
`|W × U| ≤ 8 cm (capGraph S)` for every `S ⊆ W × U` over `X`. -/
theorem card_le_eight_mul_cm_of_index_four_avoid {W U : Type} [AddCommGroup W]
    [Module (ZMod 2) W] [AddCommGroup U] [Fintype W] [Fintype U] {S : Finset (W × U)}
    {X : Finset W} {d : W} (hSX : ∀ p ∈ S, p.1 ∈ X) (hd0 : d ≠ 0) (hdX : d ∉ X)
    (h : W →ₗ[ZMod 2] ZMod 2 × ZMod 2) (hd : h d = 0)
    (hT : ∀ x ∈ X, x + d ∈ X → h x ≠ 0) :
    Fintype.card (W × U) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  refine card_le_eight_mul_cm_of_base_dual (R := X.filter fun x => x + d ∈ X) hSX hd0 hdX
    (fun x hx hxd => Or.inl (mem_filter.2 ⟨hx, hxd⟩))
    ((LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).comp h)
    ((LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)).comp h) ?_ ?_ ?_
  · simp [hd]
  · simp [hd]
  · intro r hr hf
    obtain ⟨hrX, hrd⟩ := mem_filter.1 hr
    have hne := hT r hrX hrd
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply] at hf
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply]
    rcases zmodTwo_cases (h r).2 with h2 | h2
    · exact absurd (Prod.ext hf h2) hne
    · exact h2

end IndexFour

section FourField

/-- Multiplication of `F₄ = ZMod 2 × ZMod 2`: `(a + b ω) (c + d ω)` with `ω² = ω + 1`. -/
def fourMul (x y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

/-- No zero divisors in `F₄` (`decide` on the multiplication table of `F₄`). -/
theorem fourMul_eq_zero : ∀ x y : ZMod 2 × ZMod 2, fourMul x y = 0 ↔ x = 0 ∨ y = 0 := by
  decide

/-- `decide` on the multiplication table of `F₄`. -/
theorem fourMul_zero_left : ∀ x : ZMod 2 × ZMod 2, fourMul 0 x = 0 := by
  decide

/-- `decide` on the multiplication table of `F₄`. -/
theorem fourMul_zero_right : ∀ x : ZMod 2 × ZMod 2, fourMul x 0 = 0 := by
  decide

/-- `decide` on the multiplication table of `F₄`. -/
theorem fourMul_one_left : ∀ x : ZMod 2 × ZMod 2, fourMul (1, 0) x = x := by
  decide

/-- `decide` on the multiplication table of `F₄`. -/
theorem fourMul_one_right : ∀ x : ZMod 2 × ZMod 2, fourMul x (1, 0) = x := by
  decide

/-- Associativity (`decide` on the multiplication table of `F₄`). -/
theorem fourMul_assoc :
    ∀ x y z : ZMod 2 × ZMod 2, fourMul (fourMul x y) z = fourMul x (fourMul y z) := by
  decide

/-- Distributivity (`decide` on the multiplication table of `F₄`). -/
theorem fourMul_add_right :
    ∀ x y z : ZMod 2 × ZMod 2, fourMul x (y + z) = fourMul x y + fourMul x z := by
  decide

/-- Inverses (`decide` on the multiplication table of `F₄`). -/
theorem exists_fourMul_eq_one :
    ∀ c : ZMod 2 × ZMod 2, c ≠ 0 → ∃ c' : ZMod 2 × ZMod 2, fourMul c' c = (1, 0) := by
  decide

/-- `fourScalar` is multiplication by `ω = (0, 1)`. -/
theorem fourScalar_eq_fourMul (y : ZMod 2 × ZMod 2) : fourScalar y = fourMul (0, 1) y := by
  rw [fourScalar_apply]
  revert y
  decide

/-- `y + ω y = ω² y` with `ω² = (1, 1)`. -/
theorem add_fourScalar_eq_fourMul (y : ZMod 2 × ZMod 2) :
    y + fourScalar y = fourMul (1, 1) y := by
  rw [fourScalar_apply]
  revert y
  decide

end FourField

section PointConics

/-- The value at `v` of the form with coefficients `q 0, …, q 5` at `x², y², z², xy, xz, yz`. -/
def formValue (q : Fin 6 → ZMod 2 × ZMod 2) (v : Fin 3 → ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  fourMul (q 0) (fourMul (v 0) (v 0)) + fourMul (q 1) (fourMul (v 1) (v 1)) +
    fourMul (q 2) (fourMul (v 2) (v 2)) + fourMul (q 3) (fourMul (v 0) (v 1)) +
    fourMul (q 4) (fourMul (v 0) (v 2)) + fourMul (q 5) (fourMul (v 1) (v 2))

/-- The radical vector `(q 5, q 4, q 3)` of the polar form `B_q (u, w) = ⟨ρ q, u × w⟩`. -/
def formRadical (q : Fin 6 → ZMod 2 × ZMod 2) : Fin 3 → ZMod 2 × ZMod 2 :=
  ![q 5, q 4, q 3]

/-- A point conic: the zero set of `q` in `PG(2, 4)` is the one point `⟨ρ q⟩`, `ρ q ≠ 0`. -/
def pointConic (q : Fin 6 → ZMod 2 × ZMod 2) : Prop :=
  formRadical q ≠ 0 ∧ ∀ v : Fin 3 → ZMod 2 × ZMod 2,
    formValue q v = 0 ↔ ∃ μ : ZMod 2 × ZMod 2, v = fun i => fourMul μ (formRadical q i)

theorem formValue_unitX (q : Fin 6 → ZMod 2 × ZMod 2) :
    formValue q (![(1, 0), 0, 0] : Fin 3 → ZMod 2 × ZMod 2) = q 0 := by
  change fourMul (q 0) (fourMul (1, 0) (1, 0)) + fourMul (q 1) (fourMul 0 0) +
    fourMul (q 2) (fourMul 0 0) + fourMul (q 3) (fourMul (1, 0) 0) +
    fourMul (q 4) (fourMul (1, 0) 0) + fourMul (q 5) (fourMul 0 0) = q 0
  simp only [fourMul_zero_right, fourMul_one_right, add_zero]

/-- A point conic with no `x²` term has no `xy` term: it vanishes at `e₁`, so its radical lies
on `⟨e₁⟩`. -/
theorem coeff_three_eq_zero_of_pointConic {q : Fin 6 → ZMod 2 × ZMod 2} (hq : pointConic q)
    (h0 : q 0 = 0) : q 3 = 0 := by
  obtain ⟨μ, hμ⟩ := (hq.2 ![(1, 0), 0, 0]).1 (by rw [formValue_unitX, h0])
  have e0 : ((1, 0) : ZMod 2 × ZMod 2) = fourMul μ (q 5) := congrFun hμ 0
  have e2 : (0 : ZMod 2 × ZMod 2) = fourMul μ (q 3) := congrFun hμ 2
  rcases (fourMul_eq_zero μ (q 3)).1 e2.symm with hμ0 | h3
  · rw [hμ0, fourMul_zero_left] at e0
    exact absurd e0 (by decide)
  · exact h3

/-- Point conics are closed under nonzero scalars. -/
theorem pointConic_scale {q : Fin 6 → ZMod 2 × ZMod 2} (hq : pointConic q)
    {c : ZMod 2 × ZMod 2} (hc : c ≠ 0) : pointConic fun i => fourMul c (q i) := by
  obtain ⟨hr, hz⟩ := hq
  obtain ⟨c', hc'⟩ := exists_fourMul_eq_one c hc
  have hval : ∀ v, formValue (fun i => fourMul c (q i)) v = fourMul c (formValue q v) :=
    fun v => by simp only [formValue, fourMul_assoc, fourMul_add_right]
  have hrad : formRadical (fun i => fourMul c (q i)) = fun i => fourMul c (formRadical q i) := by
    funext i
    fin_cases i <;> rfl
  refine ⟨?_, fun v => ?_⟩
  · rw [hrad]
    intro h
    apply hr
    funext i
    exact ((fourMul_eq_zero c _).1 (congrFun h i)).resolve_left hc
  · rw [hval, hrad]
    constructor
    · intro h
      obtain ⟨μ, rfl⟩ := (hz v).1 (((fourMul_eq_zero c _).1 h).resolve_left hc)
      refine ⟨fourMul μ c', funext fun i => ?_⟩
      rw [fourMul_assoc, ← fourMul_assoc c' c, hc', fourMul_one_left]
    · rintro ⟨μ, rfl⟩
      have h0 : formValue q (fun i => fourMul μ (fourMul c (formRadical q i))) = 0 :=
        (hz _).2 ⟨fourMul μ c, funext fun i => (fourMul_assoc μ c _).symm⟩
      rw [h0, fourMul_zero_right]

/-- The form `xy`, a pair of lines. -/
def linePairXY : Fin 6 → ZMod 2 × ZMod 2 :=
  Pi.single 3 (1, 0)

theorem linePairXY_zero : linePairXY 0 = 0 :=
  Pi.single_eq_of_ne (by decide) _

theorem linePairXY_three : linePairXY 3 = (1, 0) :=
  Pi.single_eq_same _ _

theorem not_pointConic_linePairXY : ¬ pointConic linePairXY := fun h => by
  have h3 := coeff_three_eq_zero_of_pointConic h linePairXY_zero
  rw [linePairXY_three] at h3
  exact absurd h3 (by decide)

/-- Every `S ⊆ W × U` whose first coordinates are `0` or point conics has
`|W × U| ≤ 8 cm (capGraph S)`: at `d = xy` the `x²` coefficient vanishes at `d` and is nonzero at
every `x` with `x` and `x + d` in the base. -/
theorem card_le_eight_mul_cm_of_pointConic {U : Type} [AddCommGroup U] [Fintype U]
    {S : Finset ((Fin 6 → ZMod 2 × ZMod 2) × U)} (hS : ∀ s ∈ S, s.1 = 0 ∨ pointConic s.1) :
    Fintype.card ((Fin 6 → ZMod 2 × ZMod 2) × U) ≤
      8 * connectedMatchingNumber (capGraph S) := by
  classical
  have hmem : ∀ q : Fin 6 → ZMod 2 × ZMod 2,
      q ∈ (univ.filter fun q : Fin 6 → ZMod 2 × ZMod 2 => q = 0 ∨ pointConic q) ↔
        q = 0 ∨ pointConic q := fun q => by
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ q, h⟩⟩
  have hne : ((1, 0) : ZMod 2 × ZMod 2) ≠ 0 := by decide
  refine card_le_eight_mul_cm_of_index_four_avoid
    (X := univ.filter fun q : Fin 6 → ZMod 2 × ZMod 2 => q = 0 ∨ pointConic q)
    (d := linePairXY) (fun s hs => (hmem _).2 (hS s hs)) ?_ ?_ (LinearMap.proj 0)
    linePairXY_zero ?_
  · intro h
    have h3 := congrFun h 3
    rw [linePairXY_three] at h3
    exact hne h3
  · rw [hmem]
    rintro (h | h)
    · have h3 := congrFun h 3
      rw [linePairXY_three] at h3
      exact hne h3
    · exact not_pointConic_linePairXY h
  · intro x hx hxd h0
    change x 0 = 0 at h0
    rw [hmem] at hx hxd
    have hd0' : (x + linePairXY) 0 = 0 := by
      rw [Pi.add_apply, h0, linePairXY_zero, add_zero]
    have h3 : (x + linePairXY) 3 = x 3 + (1, 0) := by
      rw [Pi.add_apply, linePairXY_three]
    rcases hx with rfl | hx
    · rw [zero_add] at hxd
      rcases hxd with h | h
      · have h3' := congrFun h 3
        rw [linePairXY_three] at h3'
        exact hne h3'
      · exact not_pointConic_linePairXY h
    · have hx3 := coeff_three_eq_zero_of_pointConic hx h0
      rcases hxd with h | h
      · have h3' := congrFun h 3
        rw [h3, hx3, zero_add] at h3'
        exact hne h3'
      · have h3' := coeff_three_eq_zero_of_pointConic h hd0'
        rw [h3, hx3, zero_add] at h3'
        exact hne h3'

/-- The base `X_P` of a set `P` of point conics consists of `0` and point conics. -/
theorem pointConic_of_mem_pointBase {P : Finset (Fin 6 → ZMod 2 × ZMod 2)}
    (hP : ∀ p ∈ P, pointConic p) {x : Fin 6 → ZMod 2 × ZMod 2}
    (hx : x ∈ pointBase sixScalar P) : x = 0 ∨ pointConic x := by
  rw [pointBase, mem_insert] at hx
  rcases hx with h | hx
  · exact Or.inl h
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 hx
  right
  rw [mem_insert, mem_insert, mem_singleton] at hxp
  rcases hxp with rfl | rfl | rfl
  · exact hP x hp
  · have e : sixScalar p = fun i => fourMul (0, 1) (p i) :=
      funext fun i => fourScalar_eq_fourMul (p i)
    rw [e]
    exact pointConic_scale (hP p hp) (by decide)
  · have e : p + sixScalar p = fun i => fourMul (1, 1) (p i) :=
      funext fun i => add_fourScalar_eq_fourMul (p i)
    rw [e]
    exact pointConic_scale (hP p hp) (by decide)

/-- For every set `P` of point conics, every `S ⊆ W × U` with first coordinates in `X_P` has
`|W × U| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_pointBase_pointConic {U : Type} [AddCommGroup U] [Fintype U]
    {P : Finset (Fin 6 → ZMod 2 × ZMod 2)} (hP : ∀ p ∈ P, pointConic p)
    {S : Finset ((Fin 6 → ZMod 2 × ZMod 2) × U)}
    (hSX : ∀ s ∈ S, s.1 ∈ pointBase sixScalar P) :
    Fintype.card ((Fin 6 → ZMod 2 × ZMod 2) × U) ≤
      8 * connectedMatchingNumber (capGraph S) :=
  card_le_eight_mul_cm_of_pointConic fun s hs => pointConic_of_mem_pointBase hP (hSX s hs)

/-- The norm form `x² + xy + ω y²` of `F₁₆ / F₄`. -/
def normForm : Fin 6 → ZMod 2 × ZMod 2 :=
  ![(1, 0), (0, 1), 0, (1, 0), 0, 0]

/-- `x² + xy + ω y²` vanishes only at `x = y = 0` (`decide` on this one fixed binary form). -/
theorem normForm_binary : ∀ a b : ZMod 2 × ZMod 2,
    fourMul (1, 0) (fourMul a a) + fourMul (0, 1) (fourMul b b) +
        fourMul (1, 0) (fourMul a b) = 0 ↔ a = 0 ∧ b = 0 := by
  decide

/-- The norm form `x² + xy + ω y²` is a point conic with radical `e₃`. -/
theorem pointConic_normForm : pointConic normForm := by
  refine ⟨fun h => absurd (congrFun h 2) (by decide), fun v => ?_⟩
  have hv : formValue normForm v = fourMul (1, 0) (fourMul (v 0) (v 0)) +
      fourMul (0, 1) (fourMul (v 1) (v 1)) + fourMul (1, 0) (fourMul (v 0) (v 1)) := by
    change fourMul (1, 0) (fourMul (v 0) (v 0)) + fourMul (0, 1) (fourMul (v 1) (v 1)) +
      fourMul 0 (fourMul (v 2) (v 2)) + fourMul (1, 0) (fourMul (v 0) (v 1)) +
      fourMul 0 (fourMul (v 0) (v 2)) + fourMul 0 (fourMul (v 1) (v 2)) = _
    simp only [fourMul_zero_left, add_zero]
  rw [hv, normForm_binary]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨v 2, funext fun i => ?_⟩
    fin_cases i
    · change v 0 = fourMul (v 2) 0
      rw [h0, fourMul_zero_right]
    · change v 1 = fourMul (v 2) 0
      rw [h1, fourMul_zero_right]
    · change v 2 = fourMul (v 2) (1, 0)
      rw [fourMul_one_right]
  · rintro ⟨μ, hμ⟩
    have e0 : v 0 = fourMul μ 0 := congrFun hμ 0
    have e1 : v 1 = fourMul μ 0 := congrFun hμ 1
    rw [fourMul_zero_right] at e0 e1
    exact ⟨e0, e1⟩

end PointConics

end HadwigerAndPlane
