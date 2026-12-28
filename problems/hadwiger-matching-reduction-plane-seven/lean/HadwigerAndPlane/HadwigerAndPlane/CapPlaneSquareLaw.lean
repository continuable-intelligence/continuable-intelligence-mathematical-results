import HadwigerAndPlane.CapPlaneBridge

set_option autoImplicit false

/-!
# The solids and the points of a plane of PG(4, 4) as orbits of the scalars of F₄

Let ρ be a ZMod 2-linear map of W with ρ (ρ x) = ρ x + x, P a cap of the projective space of W
over F₄, V a submodule closed under ρ, a = |P ∩ V|, k g = sectionCount ρ P g, and
σ(Q) = |{(p, q) ∈ P.offDiag : Q ∈ ⟨p⟩ + ⟨q⟩}|.

* The nonzero scalars of F₄ act by g ↦ g ∘ ρ on functionals and by Q ↦ ρ Q on vectors; the
  orbits dualOrbit ρ g = {g, g ∘ ρ, g ∘ ρ + g} and vectorOrbit ρ Q = {Q, ρ Q, Q + ρ Q} have three
  elements when g ≠ 0 and Q ≠ 0 (card_dualOrbit, card_vectorOrbit).
* sectionCount_eq_of_mem_dualOrbit: k is constant on the three functionals of one hyperplane;
  card_secantPairs_eq_of_mem_vectorOrbit: σ is constant on the three vectors of one point;
  card_secantPairs_eq_two_mul: σ(Q) = 2 s(Q), s(Q) the number of secant lines through Q.
* sum_eq_three_mul_sum_image: a sum over a union of orbits of size three is three times the sum
  over the orbits.
* At |W| = 1024 and |V| = 64 (a plane of PG(4, 4)): five solids through V (card_planeSolids) and
  21 - a points of V off the cap (card_planePointsOff_add); at |P| = 22, with t(H) the points of
  P on a solid H through V and s(R) the secant lines through a point R of V off the cap,
  ∑ t(H) = 22 + 4 a (sum_solidCount_plane_22) and ∑ t(H) ^ 2 = 106 + 42 a + 2 ε with
  ε = ∑ (s(R) - 2) (sum_sq_solidCount_plane_22).
-/

namespace HadwigerAndPlane

open Finset

section OrbitSums

/-- A sum over a union of orbits of size three, of a function constant on each orbit, is three
times the sum over the orbits. -/
theorem sum_eq_three_mul_sum_image {α : Type} [DecidableEq α] (s : Finset α)
    (orb : α → Finset α) (F : α → ℕ) (G : Finset α → ℕ) (hself : ∀ x ∈ s, x ∈ orb x)
    (hsub : ∀ x ∈ s, orb x ⊆ s) (hcl : ∀ x ∈ s, ∀ y ∈ orb x, orb y = orb x)
    (hcard : ∀ x ∈ s, (orb x).card = 3) (hF : ∀ x ∈ s, ∀ y ∈ orb x, F y = G (orb x)) :
    ∑ x ∈ s, F x = 3 * ∑ O ∈ s.image orb, G O := by
  rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem orb hx) F, mul_sum]
  refine sum_congr rfl fun O hO => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hO
  have hfib : s.filter (fun y => orb y = orb x) = orb x := by
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hy, hyx⟩
      rw [← hyx]
      exact hself y hy
    · intro hy
      exact ⟨hsub x hx hy, hcl x hx y hy⟩
  rw [hfib, sum_congr rfl (hF x hx), sum_const, hcard x hx, smul_eq_mul]

end OrbitSums

section FourOrbits

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- In a ZMod 2-module, x + y + x = y. -/
theorem add_add_self_left_zmod_two {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x + y + x = y := by
  rw [add_comm x y, add_assoc, add_self_zmod_two, add_zero]

/-- In a ZMod 2-module, x + y = 0 gives x = y. -/
theorem eq_of_add_eq_zero_zmod_two {M : Type} [AddCommGroup M] [Module (ZMod 2) M] {x y : M}
    (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [add_self_zmod_two, add_zero]
    _ = (x + y) + y := by rw [add_assoc]
    _ = y := by rw [h, zero_add]

/-- The nonzero F₄-multiples of a functional g: g, g ∘ ρ and g ∘ ρ + g. -/
noncomputable def dualOrbit (ρ : W →ₗ[ZMod 2] W) (g : Module.Dual (ZMod 2) W) :
    Finset (Module.Dual (ZMod 2) W) :=
  open Classical in {g, g.comp ρ, g.comp ρ + g}

theorem comp_comp_eq_add (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (g : Module.Dual (ZMod 2) W) : (g.comp ρ).comp ρ = g.comp ρ + g :=
  LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, hρ, map_add]

theorem comp_add_comp_eq (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (g : Module.Dual (ZMod 2) W) : (g.comp ρ + g).comp ρ = g :=
  LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, hρ, map_add]
    exact add_add_self_left_zmod_two (g (ρ x)) (g x)

/-- g ≠ 0 gives g ∘ ρ ≠ 0. -/
theorem comp_ne_zero (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {g : Module.Dual (ZMod 2) W} (hg : g ≠ 0) : g.comp ρ ≠ 0 := by
  intro h
  apply hg
  refine LinearMap.ext fun x => ?_
  have e : ρ (ρ x + x) = x := by
    rw [map_add, hρ]
    exact add_add_self_left_zmod_two (ρ x) x
  have h1 : (g.comp ρ) (ρ x + x) = 0 := by rw [h, LinearMap.zero_apply]
  rw [LinearMap.comp_apply, e] at h1
  rw [h1, LinearMap.zero_apply]

/-- g ≠ 0 gives g ≠ g ∘ ρ. -/
theorem ne_comp_of_ne_zero (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {g : Module.Dual (ZMod 2) W} (hg : g ≠ 0) : g ≠ g.comp ρ := by
  intro h
  apply hg
  refine LinearMap.ext fun x => ?_
  have h3 : g (ρ x) = g x := by
    have := congrArg (fun f : Module.Dual (ZMod 2) W => f x) h
    simp only [LinearMap.comp_apply] at this
    exact this.symm
  have h4 : g (ρ (ρ x)) = g (ρ x) := by
    have := congrArg (fun f : Module.Dual (ZMod 2) W => f (ρ x)) h
    simp only [LinearMap.comp_apply] at this
    exact this.symm
  rw [hρ, map_add, h3, add_self_zmod_two] at h4
  rw [LinearMap.zero_apply, ← h4]

theorem dualOrbit_ne_zero (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {g g' : Module.Dual (ZMod 2) W} (hg : g ≠ 0) (h : g' ∈ dualOrbit ρ g) : g' ≠ 0 := by
  simp only [dualOrbit, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact hg
  · exact comp_ne_zero ρ hρ hg
  · intro h0
    exact ne_comp_of_ne_zero ρ hρ hg (eq_of_add_eq_zero_zmod_two h0).symm

/-- An orbit has three elements. -/
theorem card_dualOrbit (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {g : Module.Dual (ZMod 2) W} (hg : g ≠ 0) : (dualOrbit ρ g).card = 3 := by
  have h1 := comp_ne_zero ρ hρ hg
  have h2 := ne_comp_of_ne_zero ρ hρ hg
  have h3 : g ≠ g.comp ρ + g := by
    intro h
    apply h1
    have h' : 0 + g = g.comp ρ + g := by rw [zero_add]; exact h
    exact (add_right_cancel h').symm
  have h4 : g.comp ρ ≠ g.comp ρ + g := by
    intro h
    apply hg
    have h' : g.comp ρ + 0 = g.comp ρ + g := by rw [add_zero]; exact h
    exact (add_left_cancel h').symm
  classical
  rw [dualOrbit, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · rw [mem_singleton]
    exact h4
  · rw [mem_insert, mem_singleton]
    rintro (h | h)
    · exact h2 h
    · exact h3 h

/-- Two functionals of one orbit have the same orbit. -/
theorem dualOrbit_eq_of_mem (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {g g' : Module.Dual (ZMod 2) W} (h : g' ∈ dualOrbit ρ g) : dualOrbit ρ g' = dualOrbit ρ g := by
  simp only [dualOrbit, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · rfl
  · have e : g.comp ρ + g + g.comp ρ = g := add_add_self_left_zmod_two _ _
    simp only [dualOrbit, comp_comp_eq_add ρ hρ, e]
    ext f
    simp only [mem_insert, mem_singleton]
    tauto
  · have e : g + (g.comp ρ + g) = g.comp ρ := by
      rw [← add_assoc, add_comm g, add_assoc, add_self_zmod_two, add_zero]
    simp only [dualOrbit, comp_add_comp_eq ρ hρ, e]
    ext f
    simp only [mem_insert, mem_singleton]
    tauto

/-- Vanishing at p and ρ p is the same condition for the three functionals of one orbit. -/
theorem vanish_iff_of_mem_dualOrbit (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {g g' : Module.Dual (ZMod 2) W} (h : g' ∈ dualOrbit ρ g) (p : W) :
    (g' p = 0 ∧ g' (ρ p) = 0) ↔ (g p = 0 ∧ g (ρ p) = 0) := by
  simp only [dualOrbit, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact Iff.rfl
  · simp only [LinearMap.comp_apply, hρ, map_add]
    rcases zmodTwo_cases (g p) with h1 | h1 <;> rcases zmodTwo_cases (g (ρ p)) with h2 | h2 <;>
      rw [h1, h2] <;> decide
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, hρ, map_add]
    rcases zmodTwo_cases (g p) with h1 | h1 <;> rcases zmodTwo_cases (g (ρ p)) with h2 | h2 <;>
      rw [h1, h2] <;> decide

/-- k is constant on the three functionals of one hyperplane. -/
theorem sectionCount_eq_of_mem_dualOrbit (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (P : Finset W) {g g' : Module.Dual (ZMod 2) W} (h : g' ∈ dualOrbit ρ g) :
    sectionCount ρ P g' = sectionCount ρ P g := by
  unfold sectionCount
  rw [filter_congr fun p _ => vanish_iff_of_mem_dualOrbit ρ hρ h p]

/-- Vanishing on V is vanishing on V for the three functionals of one orbit. -/
theorem dualOrbit_vanish (ρ : W →ₗ[ZMod 2] W) {V : Submodule (ZMod 2) W}
    (hV : ∀ v ∈ V, ρ v ∈ V) {g g' : Module.Dual (ZMod 2) W} (hgV : ∀ v ∈ V, g v = 0)
    (h : g' ∈ dualOrbit ρ g) : ∀ v ∈ V, g' v = 0 := by
  simp only [dualOrbit, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact hgV
  · intro v hv
    rw [LinearMap.comp_apply]
    exact hgV _ (hV v hv)
  · intro v hv
    rw [LinearMap.add_apply, LinearMap.comp_apply, hgV _ (hV v hv), hgV v hv, add_zero]

/-- The functional 0 vanishes everywhere: its section holds all of P. -/
theorem sectionCount_zero (ρ : W →ₗ[ZMod 2] W) (P : Finset W) :
    sectionCount ρ P 0 = P.card := by
  unfold sectionCount
  rw [filter_true_of_mem fun p _ => ⟨LinearMap.zero_apply p, LinearMap.zero_apply (ρ p)⟩]

/-- The points of P on the solid of an orbit O of functionals. -/
noncomputable def solidCount (P : Finset W) (O : Finset (Module.Dual (ZMod 2) W)) : ℕ :=
  open Classical in (P.filter fun p => ∀ g ∈ O, g p = 0).card

/-- The solid of the orbit of g holds the points of the section of g. -/
theorem solidCount_dualOrbit (ρ : W →ₗ[ZMod 2] W) (P : Finset W) (g : Module.Dual (ZMod 2) W) :
    solidCount P (dualOrbit ρ g) = sectionCount ρ P g := by
  unfold solidCount sectionCount
  congr 1
  apply filter_congr
  intro p _
  simp only [dualOrbit, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
    LinearMap.comp_apply, LinearMap.add_apply]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, by rw [h1, h2, add_zero]⟩

/-- The solids through V: the orbits of the nonzero functionals vanishing on V. -/
noncomputable def planeSolids [Fintype W] [Fintype (Module.Dual (ZMod 2) W)] (ρ : W →ₗ[ZMod 2] W)
    (V : Submodule (ZMod 2) W) : Finset (Finset (Module.Dual (ZMod 2) W)) :=
  open Classical in
  (univ.filter fun g : Module.Dual (ZMod 2) W => g ≠ 0 ∧ ∀ v ∈ V, g v = 0).image (dualOrbit ρ)

open Classical in
/-- The functionals vanishing on V are 0 and the nonzero ones. -/
theorem filter_dual_vanish_eq_insert [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]
    (V : Submodule (ZMod 2) W) :
    (univ.filter fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0) =
      insert 0 (univ.filter fun g : Module.Dual (ZMod 2) W => g ≠ 0 ∧ ∀ v ∈ V, g v = 0) := by
  ext g
  simp only [mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro h
    by_cases hg : g = 0
    · exact Or.inl hg
    · exact Or.inr ⟨hg, h⟩
  · rintro (rfl | ⟨-, h⟩)
    · intro v _
      exact LinearMap.zero_apply v
    · exact h

open Classical in
/-- At |W| = 1024 and |V| = 64 there are five solids through V. -/
theorem card_planeSolids [Fintype W] [Fintype (Module.Dual (ZMod 2) W)] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V)
    (hW : Fintype.card W = 1024) (hV64 : Nat.card V = 64) : (planeSolids ρ V).card = 5 := by
  have hA := card_filter_dual_mul_natCard (W := W) V
  rw [hV64, hW, filter_dual_vanish_eq_insert V, card_insert_of_notMem (by simp)] at hA
  have horb := sum_eq_three_mul_sum_image
    (univ.filter fun g : Module.Dual (ZMod 2) W => g ≠ 0 ∧ ∀ v ∈ V, g v = 0) (dualOrbit ρ)
    (fun _ => 1) (fun _ => 1)
    (fun g _ => by simp [dualOrbit])
    (fun g hg g' hg' => by
      rw [mem_filter] at hg ⊢
      exact ⟨mem_univ _, dualOrbit_ne_zero ρ hρ hg.2.1 hg', dualOrbit_vanish ρ hV hg.2.2 hg'⟩)
    (fun g _ g' hg' => dualOrbit_eq_of_mem ρ hρ hg')
    (fun g hg => card_dualOrbit ρ hρ (mem_filter.1 hg).2.1)
    (fun _ _ _ _ => rfl)
  simp only [sum_const, smul_eq_mul, mul_one] at horb
  unfold planeSolids
  omega

end FourOrbits

section VectorOrbits

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]

/-- The nonzero F₄-multiples of a vector Q: Q, ρ Q and Q + ρ Q. -/
def vectorOrbit (ρ : W →ₗ[ZMod 2] W) (Q : W) : Finset W :=
  {Q, ρ Q, Q + ρ Q}

theorem pointBase_eq_biUnion (ρ : W →ₗ[ZMod 2] W) (P : Finset W) :
    pointBase ρ P = insert 0 (P.biUnion (vectorOrbit ρ)) :=
  rfl

theorem mem_fourLine_of_mem_vectorOrbit (ρ : W →ₗ[ZMod 2] W) {Q y : W}
    (h : y ∈ vectorOrbit ρ Q) : y ∈ fourLine ρ Q := by
  simp only [vectorOrbit, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact mem_fourLine_self ρ _
  · exact map_mem_fourLine ρ _
  · exact (fourLine ρ _).add_mem (mem_fourLine_self ρ _) (map_mem_fourLine ρ _)

/-- A submodule closed under ρ contains a vector of the orbit of Q exactly when it contains Q. -/
theorem mem_iff_of_mem_vectorOrbit (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {M : Submodule (ZMod 2) W} (hM : ∀ v ∈ M, ρ v ∈ M) {Q y : W} (h : y ∈ vectorOrbit ρ Q) :
    y ∈ M ↔ Q ∈ M := by
  simp only [vectorOrbit, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact Iff.rfl
  · constructor
    · intro hy
      have h1 := M.add_mem (hM _ hy) hy
      rwa [hρ, add_add_self_left_zmod_two] at h1
    · exact hM Q
  · constructor
    · intro hy
      have h1 := hM _ hy
      rwa [map_add, hρ, ← add_assoc, add_self_zmod_two, zero_add] at h1
    · intro hQ
      exact M.add_mem hQ (hM Q hQ)

omit [DecidableEq W] in
theorem map_ne_zero_of_ne_zero (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {Q : W}
    (hQ : Q ≠ 0) : ρ Q ≠ 0 := by
  intro h
  apply hQ
  have := hρ Q
  rwa [h, map_zero, zero_add, eq_comm] at this

omit [DecidableEq W] in
theorem ne_map_of_ne_zero (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {Q : W}
    (hQ : Q ≠ 0) : Q ≠ ρ Q := by
  intro h
  apply hQ
  have e : ρ (ρ Q) = Q := by rw [← h, ← h]
  have := hρ Q
  rw [e, ← h, add_self_zmod_two] at this
  exact this

theorem vectorOrbit_ne_zero (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {Q y : W}
    (hQ : Q ≠ 0) (h : y ∈ vectorOrbit ρ Q) : y ≠ 0 := by
  simp only [vectorOrbit, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact hQ
  · exact map_ne_zero_of_ne_zero ρ hρ hQ
  · intro h0
    exact ne_map_of_ne_zero ρ hρ hQ (eq_of_add_eq_zero_zmod_two h0)

/-- An orbit of a nonzero vector has three elements. -/
theorem card_vectorOrbit (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {Q : W}
    (hQ : Q ≠ 0) : (vectorOrbit ρ Q).card = 3 := by
  have h1 := map_ne_zero_of_ne_zero ρ hρ hQ
  have h2 := ne_map_of_ne_zero ρ hρ hQ
  have h3 : Q ≠ Q + ρ Q := by
    intro h
    apply h1
    have h' : Q + 0 = Q + ρ Q := by rw [add_zero]; exact h
    exact (add_left_cancel h').symm
  have h4 : ρ Q ≠ Q + ρ Q := by
    intro h
    apply hQ
    have h' : 0 + ρ Q = Q + ρ Q := by rw [zero_add]; exact h
    exact (add_right_cancel h').symm
  rw [vectorOrbit, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · rw [mem_singleton]
    exact h4
  · rw [mem_insert, mem_singleton]
    rintro (h | h)
    · exact h2 h
    · exact h3 h

/-- Two vectors of one orbit have the same orbit. -/
theorem vectorOrbit_eq_of_mem (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {Q y : W}
    (h : y ∈ vectorOrbit ρ Q) : vectorOrbit ρ y = vectorOrbit ρ Q := by
  simp only [vectorOrbit, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · rfl
  · have e : ρ Q + (ρ Q + Q) = Q := by rw [← add_assoc, add_self_zmod_two, zero_add]
    simp only [vectorOrbit, hρ, e]
    ext z
    simp only [mem_insert, mem_singleton]
    rw [add_comm (ρ Q) Q]
    tauto
  · have e1 : ρ (Q + ρ Q) = Q := by
      rw [map_add, hρ, ← add_assoc, add_self_zmod_two, zero_add]
    have e2 : Q + ρ Q + Q = ρ Q := add_add_self_left_zmod_two Q (ρ Q)
    simp only [vectorOrbit, e1, e2]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto

open Classical in
/-- σ is constant on the three vectors of one point. -/
theorem card_secantPairs_eq_of_mem_vectorOrbit (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) (P : Finset W) {Q y : W} (h : y ∈ vectorOrbit ρ Q) :
    (P.offDiag.filter fun pq => y ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card =
      (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card := by
  rw [filter_congr fun pq _ =>
    mem_iff_of_mem_vectorOrbit ρ hρ (fun _ hv => map_mem_sup_of_mem ρ hρ hv) h]

omit [DecidableEq W] in
open Classical in
/-- σ(Q) = 2 s(Q): the ordered pairs of distinct points of the cap P whose line contains Q are
twice the secant lines through Q, since a line holds at most two points of P. -/
theorem card_secantPairs_eq_two_mul (ρ : W →ₗ[ZMod 2] W) {P : Finset W}
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q) (Q : W) :
    (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card =
      2 * ((P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).image
        fun pq => fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card := by
  rw [card_eq_sum_card_image (fun pq : W × W => fourLine ρ pq.1 ⊔ fourLine ρ pq.2),
    mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun L hL => ?_
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hL
  have hpq' := hpq
  rw [mem_filter, mem_offDiag] at hpq'
  obtain ⟨⟨hp, hq, hne⟩, hQ⟩ := hpq'
  have hfib : ((P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).filter
      fun x => fourLine ρ x.1 ⊔ fourLine ρ x.2 = fourLine ρ p ⊔ fourLine ρ q) =
      {(p, q), (q, p)} := by
    ext ⟨p', q'⟩
    simp only [mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hp', hq', hne'⟩, -⟩, hL'⟩
      have hp'L : p' ∈ fourLine ρ p ⊔ fourLine ρ q := by
        rw [← hL']
        exact Submodule.mem_sup_left (mem_fourLine_self ρ p')
      have hq'L : q' ∈ fourLine ρ p ⊔ fourLine ρ q := by
        rw [← hL']
        exact Submodule.mem_sup_right (mem_fourLine_self ρ q')
      have h1 : p' = p ∨ p' = q := by
        by_cases e1 : p' = p
        · exact Or.inl e1
        by_cases e2 : p' = q
        · exact Or.inr e2
        exact absurd hp'L (hPcap p hp q hq p' hp' hne (Ne.symm e1) (Ne.symm e2))
      have h2 : q' = p ∨ q' = q := by
        by_cases e1 : q' = p
        · exact Or.inl e1
        by_cases e2 : q' = q
        · exact Or.inr e2
        exact absurd hq'L (hPcap p hp q hq q' hq' hne (Ne.symm e1) (Ne.symm e2))
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne'
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne'
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨hp, hq, hne⟩, hQ⟩, rfl⟩
      · refine ⟨⟨⟨hq, hp, Ne.symm hne⟩, ?_⟩, sup_comm _ _⟩
        rw [sup_comm]
        exact hQ
  rw [hfib, card_pair]
  intro h
  exact hne (Prod.mk.injEq _ _ _ _ ▸ h).1

/-- The secant lines of P through the point of an orbit R of vectors. -/
noncomputable def secantLineCount (ρ : W →ₗ[ZMod 2] W) (P : Finset W) (R : Finset W) : ℕ :=
  open Classical in
  ((P.offDiag.filter fun pq => ∀ Q ∈ R, Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).image
    fun pq => fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card

open Classical in
/-- σ(y) = 2 s(R) for every vector y of a point R = vectorOrbit ρ Q. -/
theorem card_secantPairs_eq_two_mul_secantLineCount (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q) {Q y : W} (h : y ∈ vectorOrbit ρ Q) :
    (P.offDiag.filter fun pq => y ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card =
      2 * secantLineCount ρ P (vectorOrbit ρ Q) := by
  rw [card_secantPairs_eq_of_mem_vectorOrbit ρ hρ P h, card_secantPairs_eq_two_mul ρ hPcap Q,
    secantLineCount]
  congr 3
  apply filter_congr
  intro pq _
  constructor
  · intro hQ Q' hQ'
    exact (mem_iff_of_mem_vectorOrbit ρ hρ (fun _ hv => map_mem_sup_of_mem ρ hρ hv) hQ').2 hQ
  · intro hall
    exact hall Q (by simp [vectorOrbit])

/-- The points of V off the cap: the orbits of the vectors of V off X_P. -/
noncomputable def planePointsOff [Fintype W] (ρ : W →ₗ[ZMod 2] W) (P : Finset W)
    (V : Submodule (ZMod 2) W) : Finset (Finset W) :=
  open Classical in
  (univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P).image (vectorOrbit ρ)

open Classical in
/-- The orbit of a vector of V off X_P consists of vectors of V off X_P. -/
theorem vectorOrbit_subset_off [Fintype W] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) {Q : W}
    (hQ : Q ∈ univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P) :
    vectorOrbit ρ Q ⊆ univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P := by
  rw [mem_filter] at hQ
  obtain ⟨-, hQV, hQX⟩ := hQ
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact hQX (mem_insert_self 0 _)
  intro y hy
  rw [mem_filter]
  refine ⟨mem_univ _, (mem_iff_of_mem_vectorOrbit ρ hρ hV hy).2 hQV, fun hyX => ?_⟩
  obtain ⟨r, hr, hyr⟩ := exists_of_mem_pointBase ρ hyX (vectorOrbit_ne_zero ρ hρ hQ0 hy)
  exact hQX (mem_pointBase_of_mem ρ hr
    ((mem_iff_of_mem_vectorOrbit ρ hρ (fun _ hv => map_mem_fourLine_of_mem ρ hρ hv) hy).1 hyr))

open Classical in
theorem ne_zero_of_mem_off [Fintype W] (ρ : W →ₗ[ZMod 2] W) {P : Finset W}
    {V : Submodule (ZMod 2) W} {Q : W}
    (hQ : Q ∈ univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P) : Q ≠ 0 := by
  rintro rfl
  exact (mem_filter.1 hQ).2.2 (mem_insert_self 0 _)

open Classical in
/-- The vectors of V in X_P: 0 and the three vectors of each point of P in V. -/
theorem card_filter_mem_pointBase_plane [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p) {V : Submodule (ZMod 2) W}
    (hV : ∀ v ∈ V, ρ v ∈ V) :
    (univ.filter fun Q : W => Q ∈ V ∧ Q ∈ pointBase ρ P).card =
      1 + 3 * (P.filter fun p => p ∈ V).card := by
  have hset : (univ.filter fun Q : W => Q ∈ V ∧ Q ∈ pointBase ρ P) =
      insert 0 ((P.filter fun p => p ∈ V).biUnion (vectorOrbit ρ)) := by
    ext Q
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_biUnion]
    constructor
    · rintro ⟨hQV, hQX⟩
      by_cases hQ0 : Q = 0
      · exact Or.inl hQ0
      rw [pointBase_eq_biUnion, mem_insert, mem_biUnion] at hQX
      rcases hQX with h | ⟨p, hp, hQp⟩
      · exact absurd h hQ0
      exact Or.inr ⟨p, ⟨hp, fourLine_le ρ hV hQV
        (mem_fourLine_of_mem ρ hρ (mem_fourLine_of_mem_vectorOrbit ρ hQp) hQ0)⟩, hQp⟩
    · rintro (rfl | ⟨p, ⟨hpP, hpV⟩, hQp⟩)
      · exact ⟨V.zero_mem, mem_insert_self 0 _⟩
      · have hQl := mem_fourLine_of_mem_vectorOrbit ρ hQp
        exact ⟨fourLine_le ρ hV hpV hQl, mem_pointBase_of_mem ρ hpP hQl⟩
  have hp0 : ∀ p ∈ P.filter fun p => p ∈ V, p ≠ 0 := fun p hp h =>
    hP0 (h ▸ (mem_filter.1 hp).1)
  have h0 : (0 : W) ∉ (P.filter fun p => p ∈ V).biUnion (vectorOrbit ρ) := by
    rw [mem_biUnion]
    rintro ⟨p, hp, h⟩
    exact vectorOrbit_ne_zero ρ hρ (hp0 p hp) h rfl
  have hdisj : ((P.filter fun p => p ∈ V : Finset W) : Set W).PairwiseDisjoint
      (vectorOrbit ρ) := by
    intro p hp q hq hpq
    rw [Function.onFun, disjoint_left]
    intro z hzp hzq
    rw [mem_coe] at hp hq
    exact hpq (eq_of_mem_fourLine ρ hρ hPdist (mem_filter.1 hp).1 (mem_filter.1 hq).1
      (mem_fourLine_of_mem_vectorOrbit ρ hzp) (mem_fourLine_of_mem_vectorOrbit ρ hzq)
      (vectorOrbit_ne_zero ρ hρ (hp0 p hp) hzp))
  rw [hset, card_insert_of_notMem h0, card_biUnion hdisj,
    sum_congr rfl fun p hp => card_vectorOrbit ρ hρ (hp0 p hp), sum_const, smul_eq_mul]
  ring

open Classical in
/-- At |V| = 64 the plane V has 21 - a points off the cap. -/
theorem card_planePointsOff_add [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p) {V : Submodule (ZMod 2) W}
    (hV : ∀ v ∈ V, ρ v ∈ V) (hV64 : Nat.card V = 64) :
    (planePointsOff ρ P V).card + (P.filter fun p => p ∈ V).card = 21 := by
  have hX := card_filter_mem_pointBase_plane ρ hρ hP0 hPdist hV
  have hsplit := card_filter_add_card_filter_not (s := univ.filter fun Q : W => Q ∈ V)
    (fun Q => Q ∈ pointBase ρ P)
  rw [filter_filter, filter_filter, card_filter_mem_eq_natCard, hV64, hX] at hsplit
  have horb := sum_eq_three_mul_sum_image
    (univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P) (vectorOrbit ρ) (fun _ => 1)
    (fun _ => 1) (fun Q _ => by simp [vectorOrbit])
    (fun Q hQ => vectorOrbit_subset_off ρ hρ hV hQ)
    (fun Q _ y hy => vectorOrbit_eq_of_mem ρ hρ hy)
    (fun Q hQ => card_vectorOrbit ρ hρ (ne_zero_of_mem_off ρ hQ)) (fun _ _ _ _ => rfl)
  simp only [sum_const, smul_eq_mul, mul_one] at horb
  unfold planePointsOff
  omega

open Classical in
/-- At |W| = 1024, |V| = 64 and |P| = 22, the first and second moments of the solid counts t
over the solids through V: ∑ t = 22 + 4 a and ∑ t (t - 1) = 42 a + 2 ∑ s(R), the last sum over
the points R of V off the cap. -/
theorem sum_solidCount_moments_22 [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]
    (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) (hW : Fintype.card W = 1024)
    (hV64 : Nat.card V = 64) (hP22 : P.card = 22) :
    ∑ O ∈ planeSolids ρ V, solidCount P O = 22 + 4 * (P.filter fun p => p ∈ V).card ∧
      ∑ O ∈ planeSolids ρ V, solidCount P O * (solidCount P O - 1) =
        42 * (P.filter fun p => p ∈ V).card +
          2 * ∑ R ∈ planePointsOff ρ P V, secantLineCount ρ P R := by
  have h1 := sum_sectionCount_plane (P := P) ρ hρ V hV hW hV64
  have h2 := sum_sectionCount_pair_plane_secant_22 ρ hρ hP0 hPdist hPcap V hV hW hV64 hP22
  have h0S : (0 : Module.Dual (ZMod 2) W) ∉
      univ.filter fun g : Module.Dual (ZMod 2) W => g ≠ 0 ∧ ∀ v ∈ V, g v = 0 := by simp
  rw [filter_dual_vanish_eq_insert V, sum_insert h0S, sectionCount_zero, hP22] at h1 h2
  have hsub : ∀ g ∈ univ.filter (fun g : Module.Dual (ZMod 2) W => g ≠ 0 ∧ ∀ v ∈ V, g v = 0),
      dualOrbit ρ g ⊆
        univ.filter fun g : Module.Dual (ZMod 2) W => g ≠ 0 ∧ ∀ v ∈ V, g v = 0 := by
    intro g hg g' hg'
    rw [mem_filter] at hg ⊢
    exact ⟨mem_univ _, dualOrbit_ne_zero ρ hρ hg.2.1 hg', dualOrbit_vanish ρ hV hg.2.2 hg'⟩
  have o1 := sum_eq_three_mul_sum_image
    (univ.filter fun g : Module.Dual (ZMod 2) W => g ≠ 0 ∧ ∀ v ∈ V, g v = 0) (dualOrbit ρ)
    (sectionCount ρ P) (solidCount P) (fun g _ => by simp [dualOrbit]) hsub
    (fun g _ g' hg' => dualOrbit_eq_of_mem ρ hρ hg')
    (fun g hg => card_dualOrbit ρ hρ (mem_filter.1 hg).2.1)
    (fun g _ g' hg' => by
      rw [solidCount_dualOrbit, sectionCount_eq_of_mem_dualOrbit ρ hρ P hg'])
  have o2 := sum_eq_three_mul_sum_image
    (univ.filter fun g : Module.Dual (ZMod 2) W => g ≠ 0 ∧ ∀ v ∈ V, g v = 0) (dualOrbit ρ)
    (fun g => sectionCount ρ P g * (sectionCount ρ P g - 1))
    (fun O => solidCount P O * (solidCount P O - 1)) (fun g _ => by simp [dualOrbit]) hsub
    (fun g _ g' hg' => dualOrbit_eq_of_mem ρ hρ hg')
    (fun g hg => card_dualOrbit ρ hρ (mem_filter.1 hg).2.1)
    (fun g _ g' hg' => by
      rw [solidCount_dualOrbit, sectionCount_eq_of_mem_dualOrbit ρ hρ P hg'])
  have o3 := sum_eq_three_mul_sum_image
    (univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P) (vectorOrbit ρ)
    (fun Q => (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card)
    (fun R => 2 * secantLineCount ρ P R) (fun Q _ => by simp [vectorOrbit])
    (fun Q hQ => vectorOrbit_subset_off ρ hρ hV hQ)
    (fun Q _ y hy => vectorOrbit_eq_of_mem ρ hρ hy)
    (fun Q hQ => card_vectorOrbit ρ hρ (ne_zero_of_mem_off ρ hQ))
    (fun Q _ y hy => card_secantPairs_eq_two_mul_secantLineCount ρ hρ hPcap hy)
  beta_reduce at o2 o3
  rw [← mul_sum] at o3
  unfold planeSolids planePointsOff
  constructor <;> omega

omit [DecidableEq W] in
open Classical in
/-- At |W| = 1024, |V| = 64 and |P| = 22 the solids through V carry ∑ t = 22 + 4 a points of
the cap. -/
theorem sum_solidCount_plane_22 [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]
    (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) (hW : Fintype.card W = 1024)
    (hV64 : Nat.card V = 64) (hP22 : P.card = 22) :
    ∑ O ∈ planeSolids ρ V, solidCount P O = 22 + 4 * (P.filter fun p => p ∈ V).card := by
  classical
  exact (sum_solidCount_moments_22 ρ hρ hP0 hPdist hPcap V hV hW hV64 hP22).1

open Classical in
/-- The plane law of a 22-cap of PG(4, 4): over the five solids through a plane V with a points
of the cap, ∑ t ^ 2 = 106 + 42 a + 2 ε, where ε = ∑ (s(R) - 2) over the 21 - a points R of V
off the cap and s(R) is the number of secant lines through R. -/
theorem sum_sq_solidCount_plane_22 [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]
    (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) (hW : Fintype.card W = 1024)
    (hV64 : Nat.card V = 64) (hP22 : P.card = 22) :
    ((∑ O ∈ planeSolids ρ V, solidCount P O ^ 2 : ℕ) : ℤ) =
      106 + 42 * ((P.filter fun p => p ∈ V).card : ℤ) +
        2 * ∑ R ∈ planePointsOff ρ P V, ((secantLineCount ρ P R : ℤ) - 2) := by
  obtain ⟨m1, m2⟩ := sum_solidCount_moments_22 ρ hρ hP0 hPdist hPcap V hV hW hV64 hP22
  have hcnt := card_planePointsOff_add ρ hρ hP0 hPdist hV hV64
  have hsq : ∀ n : ℕ, n ^ 2 = n * (n - 1) + n := by
    intro n
    rcases n with _ | m
    · rfl
    · rw [Nat.add_sub_cancel]
      ring
  rw [sum_congr rfl fun O _ => hsq (solidCount P O), sum_add_distrib, m1, m2, sum_sub_distrib,
    sum_const, nsmul_eq_mul]
  push_cast
  have hc : ((planePointsOff ρ P V).card : ℤ) = 21 - ((P.filter fun p => p ∈ V).card : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hcnt
    push_cast at this
    linarith
  rw [hc]
  ring

end VectorOrbits

end HadwigerAndPlane
