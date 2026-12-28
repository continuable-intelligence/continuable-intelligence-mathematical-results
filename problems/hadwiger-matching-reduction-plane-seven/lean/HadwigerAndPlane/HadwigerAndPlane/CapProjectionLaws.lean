import HadwigerAndPlane.CapPlaneSquareLaw
import HadwigerAndPlane.CapPlaneMoments

set_option autoImplicit false

/-!
# The line laws of the quotient plane and the projection split of a cap

Let ρ be a ZMod 2-linear map of W with ρ (ρ x) = ρ x + x, which makes W an F₄-space, and V a
submodule closed under ρ. The lines of the quotient W / V through the point V are the
F₄-hyperplanes of W containing V, carried by the orbits of functionals planeSolids ρ V. For finsets
D and E of vectors with p ∉ V, and p' ∉ V + ⟨p⟩ for distinct p, p' of D, of E and for p ∈ D,
p' ∈ E (pairwise distinct points of W / V, D and E disjoint), σ(O) = solidCount D O and
λ(O) = solidCount E O count the points of D and of E on a line O.

* sum_vanish_eq_add_three_mul_sum_planeSolids: a sum over the functionals vanishing on V of a
  function of the two section counts is its value at the functional 0 plus three times the sum
  over the lines.
* card_planeSolids_mul_natCard, sum_solidCount_planeSolids, sum_solidCount_pair_planeSolids,
  sum_solidCount_mul_planeSolids: (1 + 3 |Π|) |V| = |W|, (d + 3 ∑ σ) 4 |V| = |W| d,
  (d (d - 1) + 3 ∑ σ (σ - 1)) 16 |V| = |W| d (d - 1), (d e + 3 ∑ σ λ) 16 |V| = |W| d e.
* quotientPlane_lineLaws: at |W| = 256 and V = ⟨q⟩, q ≠ 0 (a solid of PG(4, 4) through a point
  Q, whose lines through Q are the points of a projective plane of order 4), the five line laws
  21 lines, ∑ σ = 5 d, ∑ C(σ, 2) = C(d, 2), ∑ σ λ = d e, ∑ C(λ, 2) = C(e, 2).
* quotientPlane_lineLaws_fixed: the laws on the fixed space Fin 4 → ZMod 2 × ZMod 2 with
  q = e₀, D = {e₁, e₂}, E = {e₃}, every premise checked.
* card_eq_two_mul_secantLines_add_tangents: for a cap P and a vector q on no line ⟨p⟩, p ∈ P,
  |P| = 2 s + e with s the lines ⟨p⟩ + ⟨p'⟩ of P through q and e the points of P on no such
  line.
* card_filter_mem_eq_two_mul_secantLines_add_tangents (projection split): for a submodule M
  closed under ρ with q ∈ M, |P ∩ M| = 2 d(M) + e(M), d(M) the secant lines through q inside M
  and e(M) the points of P ∩ M on no secant through q.
* card_eq_two_mul_secantLineCount_add_tangents: the case M = W with s = secantLineCount.

Double counting over the functionals vanishing on V (CapSectionPencil, CapPlaneMoments), three
functionals for each hyperplane (CapPlaneSquareLaw), and the cap property on the line through q.
-/

namespace HadwigerAndPlane

open Finset

section QuotientPlane

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- With p off V and p' off V + ⟨p⟩, the line ⟨p⟩ + ⟨p'⟩ meets V in 0. -/
theorem inf_eq_bot_of_notMem_sup_fourLine (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) {p p' : W} (hp : p ∉ V)
    (hp' : p' ∉ V ⊔ fourLine ρ p) : (fourLine ρ p ⊔ fourLine ρ p') ⊓ V = ⊥ := by
  by_contra hne
  exact hp' (mem_sup_fourLine_of_inf_ne_bot ρ hρ hV hp hne)

/-- A vector off V + ⟨p⟩ is off ⟨p⟩. -/
theorem notMem_fourLine_of_notMem_sup {ρ : W →ₗ[ZMod 2] W} {V : Submodule (ZMod 2) W}
    {p p' : W} (hp' : p' ∉ V ⊔ fourLine ρ p) : p' ∉ fourLine ρ p :=
  fun h => hp' (Submodule.mem_sup_right h)

variable [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]

open Classical in
/-- A pair (p, p') with p off V and p' off V + ⟨p⟩ is seen by |W| / (16 |V|) functionals
vanishing on V. -/
theorem card_filter_vanish_pair_of_notMem (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) {p p' : W} (hp : p ∉ V)
    (hp' : p' ∉ V ⊔ fourLine ρ p) :
    ((univ.filter fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0).filter fun f =>
        (f p = 0 ∧ f (ρ p) = 0) ∧ (f p' = 0 ∧ f (ρ p') = 0)).card * (16 * Nat.card V) =
      Fintype.card W := by
  have hp0 : p ≠ 0 := fun h => hp (h ▸ V.zero_mem)
  have h := card_filter_vanish_pair_annihilator ρ hρ hV hp0 (notMem_fourLine_of_notMem_sup hp')
  rw [if_neg (not_not.2 (inf_eq_bot_of_notMem_sup_fourLine ρ hρ hV hp hp')),
    if_neg (fun h' : p ∈ V ∧ p' ∈ V => hp h'.1), mul_zero, mul_zero, add_zero, add_zero,
    mul_one] at h
  exact h

open Classical in
/-- Mixed moment: 16 |V| ∑_(f ∈ V^⊥) k_D f k_E f = |W| |D| |E| when D lies off V and every
p' ∈ E lies off V + ⟨p⟩ for p ∈ D. -/
theorem sum_sectionCount_mul_annihilator (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) {D E : Finset W}
    (hD : ∀ p ∈ D, p ∉ V) (hDE : ∀ p ∈ D, ∀ p' ∈ E, p' ∉ V ⊔ fourLine ρ p) :
    (∑ f ∈ univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0),
        sectionCount ρ D f * sectionCount ρ E f) * (16 * Nat.card V) =
      Fintype.card W * (D.card * E.card) := by
  set A := univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0) with hA
  have e : ∀ f : Module.Dual (ZMod 2) W, sectionCount ρ D f * sectionCount ρ E f =
      ((D ×ˢ E).filter fun pq =>
        (f pq.1 = 0 ∧ f (ρ pq.1) = 0) ∧ (f pq.2 = 0 ∧ f (ρ pq.2) = 0)).card := by
    intro f
    rw [sectionCount, sectionCount, ← card_product]
    congr 1
    ext ⟨p, p'⟩
    simp only [mem_product, mem_filter]
    tauto
  have hswap : ∑ f ∈ A, ((D ×ˢ E).filter fun pq =>
        (f pq.1 = 0 ∧ f (ρ pq.1) = 0) ∧ (f pq.2 = 0 ∧ f (ρ pq.2) = 0)).card =
      ∑ pq ∈ D ×ˢ E, (A.filter fun f =>
        (f pq.1 = 0 ∧ f (ρ pq.1) = 0) ∧ (f pq.2 = 0 ∧ f (ρ pq.2) = 0)).card := by
    simp only [card_filter]
    exact sum_comm
  have hterm : ∀ pq ∈ D ×ˢ E, (A.filter fun f =>
        (f pq.1 = 0 ∧ f (ρ pq.1) = 0) ∧ (f pq.2 = 0 ∧ f (ρ pq.2) = 0)).card * (16 * Nat.card V) =
      Fintype.card W := by
    rintro ⟨p, p'⟩ h
    rw [mem_product] at h
    exact card_filter_vanish_pair_of_notMem ρ hρ hV (hD p h.1) (hDE p h.1 p' h.2)
  rw [sum_congr rfl fun f _ => e f, hswap, sum_mul, sum_congr rfl hterm, sum_const, smul_eq_mul,
    card_product, mul_comm]

open Classical in
/-- A sum over the functionals vanishing on V of a function of the counts of D and E is the
value at the functional 0 plus three times the sum over the lines planeSolids ρ V. -/
theorem sum_vanish_eq_add_three_mul_sum_planeSolids (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V)
    (D E : Finset W) (F : ℕ → ℕ → ℕ) :
    ∑ f ∈ univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0),
        F (sectionCount ρ D f) (sectionCount ρ E f) =
      F D.card E.card + 3 * ∑ O ∈ planeSolids ρ V, F (solidCount D O) (solidCount E O) := by
  rw [filter_dual_vanish_eq_insert V, sum_insert (by simp), sectionCount_zero, sectionCount_zero]
  congr 1
  unfold planeSolids
  exact sum_eq_three_mul_sum_image
    (univ.filter fun g : Module.Dual (ZMod 2) W => g ≠ 0 ∧ ∀ v ∈ V, g v = 0) (dualOrbit ρ)
    (fun g => F (sectionCount ρ D g) (sectionCount ρ E g))
    (fun O => F (solidCount D O) (solidCount E O))
    (fun g _ => by simp [dualOrbit])
    (fun g hg g' hg' => by
      rw [mem_filter] at hg ⊢
      exact ⟨mem_univ _, dualOrbit_ne_zero ρ hρ hg.2.1 hg', dualOrbit_vanish ρ hV hg.2.2 hg'⟩)
    (fun g _ g' hg' => dualOrbit_eq_of_mem ρ hρ hg')
    (fun g hg => card_dualOrbit ρ hρ (mem_filter.1 hg).2.1)
    (fun g _ g' hg' => by
      simp only [solidCount_dualOrbit]
      rw [sectionCount_eq_of_mem_dualOrbit ρ hρ D hg', sectionCount_eq_of_mem_dualOrbit ρ hρ E hg'])

/-- The lines through V: (1 + 3 |Π|) |V| = |W|. -/
theorem card_planeSolids_mul_natCard (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) :
    (1 + 3 * (planeSolids ρ V).card) * Nat.card V = Fintype.card W := by
  classical
  have h := card_filter_dual_mul_natCard (W := W) V
  have e : (univ.filter fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0).card =
      1 + 3 * (planeSolids ρ V).card := by
    have e0 := sum_vanish_eq_add_three_mul_sum_planeSolids ρ hρ hV ∅ ∅ (fun _ _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at e0
    exact e0
  rw [← e]
  convert h

open Classical in
/-- First line law: (d + 3 ∑ σ) 4 |V| = |W| d for D off V. -/
theorem sum_solidCount_planeSolids (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) {D : Finset W} (hD : ∀ p ∈ D, p ∉ V) :
    (D.card + 3 * ∑ O ∈ planeSolids ρ V, solidCount D O) * (4 * Nat.card V) =
      Fintype.card W * D.card := by
  have h := sum_sectionCount_annihilator (P := D) ρ hρ V hV
  rw [filter_false_of_mem fun p hp => hD p hp, card_empty, mul_zero, add_zero] at h
  have e : ∑ f ∈ univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0),
      sectionCount ρ D f = D.card + 3 * ∑ O ∈ planeSolids ρ V, solidCount D O :=
    sum_vanish_eq_add_three_mul_sum_planeSolids ρ hρ hV D D (fun a _ => a)
  rw [← e]
  exact h

open Classical in
/-- Second line law: (d (d - 1) + 3 ∑ σ (σ - 1)) 16 |V| = |W| d (d - 1) for pairwise distinct
points of W / V. -/
theorem sum_solidCount_pair_planeSolids (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) {D : Finset W} (hD : ∀ p ∈ D, p ∉ V)
    (hDD : ∀ p ∈ D, ∀ p' ∈ D, p ≠ p' → p' ∉ V ⊔ fourLine ρ p) :
    (D.card * (D.card - 1) +
        3 * ∑ O ∈ planeSolids ρ V, solidCount D O * (solidCount D O - 1)) * (16 * Nat.card V) =
      Fintype.card W * (D.card * (D.card - 1)) := by
  have hD0 : (0 : W) ∉ D := fun h0 => hD 0 h0 V.zero_mem
  have hDdist : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → q ∉ fourLine ρ p :=
    fun p hp q hq hpq => notMem_fourLine_of_notMem_sup (hDD p hp q hq hpq)
  have h := sum_sectionCount_pair_annihilator ρ hρ hD0 hDdist V hV
  have hτ : (D.offDiag.filter fun pq =>
      (fourLine ρ pq.1 ⊔ fourLine ρ pq.2) ⊓ V ≠ ⊥).card = 0 := by
    refine card_eq_zero.2 (filter_false_of_mem fun pq hpq => ?_)
    rw [mem_offDiag] at hpq
    exact not_not.2 (inf_eq_bot_of_notMem_sup_fourLine ρ hρ hV (hD _ hpq.1)
      (hDD _ hpq.1 _ hpq.2.1 hpq.2.2))
  have hα : (D.offDiag.filter fun pq => pq.1 ∈ V ∧ pq.2 ∈ V).card = 0 :=
    card_eq_zero.2 (filter_false_of_mem fun pq hpq h' => hD _ (mem_offDiag.1 hpq).1 h'.1)
  rw [hτ, hα, mul_zero, mul_zero, add_zero, add_zero] at h
  have e : ∑ f ∈ univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0),
      sectionCount ρ D f * (sectionCount ρ D f - 1) =
      D.card * (D.card - 1) + 3 * ∑ O ∈ planeSolids ρ V, solidCount D O * (solidCount D O - 1) :=
    sum_vanish_eq_add_three_mul_sum_planeSolids ρ hρ hV D D (fun a _ => a * (a - 1))
  rw [← e]
  exact h

open Classical in
/-- Mixed line law: (d e + 3 ∑ σ λ) 16 |V| = |W| d e. -/
theorem sum_solidCount_mul_planeSolids (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) {D E : Finset W} (hD : ∀ p ∈ D, p ∉ V)
    (hDE : ∀ p ∈ D, ∀ p' ∈ E, p' ∉ V ⊔ fourLine ρ p) :
    (D.card * E.card + 3 * ∑ O ∈ planeSolids ρ V, solidCount D O * solidCount E O) *
        (16 * Nat.card V) = Fintype.card W * (D.card * E.card) := by
  have h := sum_sectionCount_mul_annihilator ρ hρ hV hD hDE
  have e : ∑ f ∈ univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0),
      sectionCount ρ D f * sectionCount ρ E f =
      D.card * E.card + 3 * ∑ O ∈ planeSolids ρ V, solidCount D O * solidCount E O :=
    sum_vanish_eq_add_three_mul_sum_planeSolids ρ hρ hV D E (fun a b => a * b)
  rw [← e]
  exact h

omit [Fintype W] [Fintype (Module.Dual (ZMod 2) W)] in
/-- 2 C(n, 2) = n (n - 1). -/
theorem two_mul_choose_two_eq (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

open Classical in
/-- The five line laws of the plane of order 4: at |W| = 256 the lines through the point
⟨q⟩ of a space over F₄ of dimension 4 are the 21 lines of the quotient plane, and two sets D, E
of pairwise distinct points of the quotient give ∑ σ = 5 d, ∑ C(σ, 2) = C(d, 2), ∑ σ λ = d e,
∑ C(λ, 2) = C(e, 2). -/
theorem quotientPlane_lineLaws (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {q : W}
    (hq : q ≠ 0) (hW : Fintype.card W = 256) {D E : Finset W}
    (hD : ∀ p ∈ D, p ∉ fourLine ρ q)
    (hDD : ∀ p ∈ D, ∀ p' ∈ D, p ≠ p' → p' ∉ fourLine ρ q ⊔ fourLine ρ p)
    (hE : ∀ p ∈ E, p ∉ fourLine ρ q)
    (hEE : ∀ p ∈ E, ∀ p' ∈ E, p ≠ p' → p' ∉ fourLine ρ q ⊔ fourLine ρ p)
    (hDE : ∀ p ∈ D, ∀ p' ∈ E, p' ∉ fourLine ρ q ⊔ fourLine ρ p) :
    (planeSolids ρ (fourLine ρ q)).card = 21 ∧
      ∑ O ∈ planeSolids ρ (fourLine ρ q), solidCount D O = 5 * D.card ∧
      ∑ O ∈ planeSolids ρ (fourLine ρ q), (solidCount D O).choose 2 = D.card.choose 2 ∧
      ∑ O ∈ planeSolids ρ (fourLine ρ q), solidCount D O * solidCount E O = D.card * E.card ∧
      ∑ O ∈ planeSolids ρ (fourLine ρ q), (solidCount E O).choose 2 = E.card.choose 2 := by
  have hV : ∀ v ∈ fourLine ρ q, ρ v ∈ fourLine ρ q := fun _ hv => map_mem_fourLine_of_mem ρ hρ hv
  have h4 : Nat.card (fourLine ρ q) = 4 := natCard_fourLine_eq_four ρ hρ hq
  have h0 := card_planeSolids_mul_natCard ρ hρ hV
  have h1 := sum_solidCount_planeSolids ρ hρ hV hD
  have h2 := sum_solidCount_pair_planeSolids ρ hρ hV hD hDD
  have h2E := sum_solidCount_pair_planeSolids ρ hρ hV hE hEE
  have h3 := sum_solidCount_mul_planeSolids ρ hρ hV hD hDE
  rw [h4, hW] at h0 h1 h2 h2E h3
  have hch : ∀ S : Finset W, 2 * ∑ O ∈ planeSolids ρ (fourLine ρ q), (solidCount S O).choose 2 =
      ∑ O ∈ planeSolids ρ (fourLine ρ q), solidCount S O * (solidCount S O - 1) := by
    intro S
    rw [mul_sum]
    exact sum_congr rfl fun O _ => two_mul_choose_two_eq _
  have cD := two_mul_choose_two_eq D.card
  have cE := two_mul_choose_two_eq E.card
  have hchD := hch D
  have hchE := hch E
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · generalize ∑ O ∈ planeSolids ρ (fourLine ρ q), (solidCount D O).choose 2 = x at hchD ⊢
    generalize ∑ O ∈ planeSolids ρ (fourLine ρ q), solidCount D O * (solidCount D O - 1) = y
      at hchD h2
    generalize D.card * (D.card - 1) = m at cD h2
    omega
  · generalize ∑ O ∈ planeSolids ρ (fourLine ρ q), solidCount D O * solidCount E O = x at h3 ⊢
    generalize D.card * E.card = m at h3 ⊢
    omega
  · generalize ∑ O ∈ planeSolids ρ (fourLine ρ q), (solidCount E O).choose 2 = x at hchE ⊢
    generalize ∑ O ∈ planeSolids ρ (fourLine ρ q), solidCount E O * (solidCount E O - 1) = y
      at hchE h2E
    generalize E.card * (E.card - 1) = m at cE h2E
    omega

end QuotientPlane

section FixedPlane

/-- fourScalar in each of four coordinates: the 256 vectors of a solid of PG(4, 4). -/
def fourScalarFour : (Fin 4 → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2 × ZMod 2) :=
  LinearMap.pi fun i => fourScalar.comp (LinearMap.proj i)

theorem fourScalarFour_sq (x : Fin 4 → ZMod 2 × ZMod 2) :
    fourScalarFour (fourScalarFour x) = fourScalarFour x + x := by
  funext i
  exact fourScalar_sq (x i)

/-- The point (1, 0) in coordinate i. -/
def fourUnit (i : Fin 4) : Fin 4 → ZMod 2 × ZMod 2 := Pi.single i (1, 0)

/-- e_i lies off the line ⟨e_a⟩ + ⟨e_b⟩ for i ∉ {a, b}: the first entry of coordinate i
vanishes on the line and not at e_i. -/
theorem fourUnit_notMem_sup {i a b : Fin 4} (ha : i ≠ a) (hb : i ≠ b) :
    fourUnit i ∉ fourLine fourScalarFour (fourUnit a) ⊔ fourLine fourScalarFour (fourUnit b) := by
  intro hmem
  let φ : Module.Dual (ZMod 2) (Fin 4 → ZMod 2 × ZMod 2) :=
    (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).comp (LinearMap.proj i)
  have hv : ∀ v ∈ fourLine fourScalarFour (fourUnit a) ⊔ fourLine fourScalarFour (fourUnit b),
      φ v = 0 := by
    rw [forall_sup_iff, forall_fourLine_iff, forall_fourLine_iff]
    simp [φ, fourUnit, fourScalarFour, fourScalar_apply, ha, hb]
  have h1 := hv _ hmem
  simp [φ, fourUnit] at h1

theorem fourUnit_notMem_fourLine {i a : Fin 4} (ha : i ≠ a) :
    fourUnit i ∉ fourLine fourScalarFour (fourUnit a) :=
  fun h => fourUnit_notMem_sup ha ha (Submodule.mem_sup_left h)

open Classical in
/-- The five line laws on the fixed space Fin 4 → ZMod 2 × ZMod 2 with q = e₀, D = {e₁, e₂} and
E = {e₃}: 21 lines, ∑ σ = 10, ∑ C(σ, 2) = 1, ∑ σ λ = 2, ∑ C(λ, 2) = 0; every premise of
quotientPlane_lineLaws holds there. -/
theorem quotientPlane_lineLaws_fixed [Fintype (Module.Dual (ZMod 2) (Fin 4 → ZMod 2 × ZMod 2))] :
    (planeSolids fourScalarFour (fourLine fourScalarFour (fourUnit 0))).card = 21 ∧
      ∑ O ∈ planeSolids fourScalarFour (fourLine fourScalarFour (fourUnit 0)),
        solidCount {fourUnit 1, fourUnit 2} O = 10 ∧
      ∑ O ∈ planeSolids fourScalarFour (fourLine fourScalarFour (fourUnit 0)),
        (solidCount {fourUnit 1, fourUnit 2} O).choose 2 = 1 ∧
      ∑ O ∈ planeSolids fourScalarFour (fourLine fourScalarFour (fourUnit 0)),
        solidCount {fourUnit 1, fourUnit 2} O * solidCount {fourUnit 3} O = 2 ∧
      ∑ O ∈ planeSolids fourScalarFour (fourLine fourScalarFour (fourUnit 0)),
        (solidCount {fourUnit 3} O).choose 2 = 0 := by
  have h12 : fourUnit 1 ≠ fourUnit 2 := fun h =>
    fourUnit_notMem_fourLine (i := 1) (a := 2) (by decide) (h ▸ mem_fourLine_self _ _)
  have hcD : ({fourUnit 1, fourUnit 2} : Finset (Fin 4 → ZMod 2 × ZMod 2)).card = 2 :=
    card_pair h12
  have h := quotientPlane_lineLaws fourScalarFour fourScalarFour_sq (q := fourUnit 0)
    (by simp [fourUnit]) (by simp) (D := {fourUnit 1, fourUnit 2}) (E := {fourUnit 3})
    (by
      simp only [mem_insert, mem_singleton]
      rintro p (rfl | rfl)
      · exact fourUnit_notMem_fourLine (by decide)
      · exact fourUnit_notMem_fourLine (by decide))
    (by
      simp only [mem_insert, mem_singleton]
      rintro p (rfl | rfl) p' (rfl | rfl) hne
      · exact absurd rfl hne
      · exact fourUnit_notMem_sup (by decide) (by decide)
      · exact fourUnit_notMem_sup (by decide) (by decide)
      · exact absurd rfl hne)
    (by
      simp only [mem_singleton]
      rintro p rfl
      exact fourUnit_notMem_fourLine (by decide))
    (by
      simp only [mem_singleton]
      rintro p rfl p' rfl hne
      exact absurd rfl hne)
    (by
      simp only [mem_insert, mem_singleton]
      rintro p (rfl | rfl) p' rfl
      · exact fourUnit_notMem_sup (by decide) (by decide)
      · exact fourUnit_notMem_sup (by decide) (by decide))
  rw [hcD, card_singleton] at h
  exact h

end FixedPlane

section ProjectionSplit

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- Two partners p', p'' of a point p of a cap P on lines through q, q on no line ⟨r⟩ of P,
coincide: otherwise p'' lies on the line ⟨p⟩ + ⟨p'⟩. -/
theorem eq_of_mem_sup_of_mem_sup (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W}
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {q : W} (hq : ∀ p ∈ P, q ∉ fourLine ρ p) {p p' p'' : W} (hp : p ∈ P) (hp' : p' ∈ P)
    (hp'' : p'' ∈ P) (h1 : p ≠ p') (h2 : p ≠ p'') (hq' : q ∈ fourLine ρ p ⊔ fourLine ρ p')
    (hq'' : q ∈ fourLine ρ p ⊔ fourLine ρ p'') : p' = p'' := by
  by_contra hne
  apply hPcap p hp p' hp' p'' hp'' h1 h2 hne
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hq''
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [add_zero] at hxy
    exact hq p hp (hxy ▸ hx)
  have hyS : y ∈ fourLine ρ p ⊔ fourLine ρ p' := by
    have e : y = q + x := by
      rw [← hxy]
      exact (add_add_self_left_zmod_two x y).symm
    rw [e]
    exact Submodule.add_mem _ hq' (Submodule.mem_sup_left hx)
  exact mem_sup_of_mem_fourLine ρ hρ hy hy0 hyS

open Classical in
/-- Projection of a cap P from a vector q on no line ⟨p⟩, p ∈ P: |P| = 2 s + e, s the secant
lines ⟨p⟩ + ⟨p'⟩ of P through q and e the points of P on no secant through q. -/
theorem card_eq_two_mul_secantLines_add_tangents (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {q : W} (hq : ∀ p ∈ P, q ∉ fourLine ρ p) :
    P.card = 2 * ((P.offDiag.filter fun pq => q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).image
        fun pq => fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card +
      (P.filter fun p => ∀ p' ∈ P, p' ≠ p → q ∉ fourLine ρ p ⊔ fourLine ρ p').card := by
  rw [← card_secantPairs_eq_two_mul ρ hPcap q]
  have hpairs : (P.offDiag.filter fun pq => q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card =
      (P.filter fun p => ¬ ∀ p' ∈ P, p' ≠ p → q ∉ fourLine ρ p ⊔ fourLine ρ p').card := by
    refine card_bij (fun pq _ => pq.1) ?_ ?_ ?_
    · rintro ⟨p, p'⟩ h
      rw [mem_filter, mem_offDiag] at h
      rw [mem_filter]
      exact ⟨h.1.1, fun hall => hall p' h.1.2.1 (Ne.symm h.1.2.2) h.2⟩
    · rintro ⟨p, p'⟩ h ⟨r, r'⟩ h' (e : p = r)
      subst e
      rw [mem_filter, mem_offDiag] at h h'
      exact Prod.ext rfl
        (eq_of_mem_sup_of_mem_sup ρ hρ hPcap hq h.1.1 h.1.2.1 h'.1.2.1 h.1.2.2 h'.1.2.2 h.2 h'.2)
    · intro p hp
      obtain ⟨hpP, hnot⟩ := mem_filter.1 hp
      by_contra hno
      apply hnot
      intro p' hp' hne hqm
      exact hno ⟨(p, p'), mem_filter.2 ⟨mem_offDiag.2 ⟨hpP, hp', Ne.symm hne⟩, hqm⟩, rfl⟩
  rw [hpairs, add_comm]
  exact (card_filter_add_card_filter_not _).symm

open Classical in
/-- Projection split on a submodule M closed under ρ through q (a solid H through the point Q):
|P ∩ M| = 2 d(M) + e(M), d(M) the secant lines of P through q contained in M and e(M) the points
of P ∩ M on no secant of P through q. -/
theorem card_filter_mem_eq_two_mul_secantLines_add_tangents (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {q : W} (hq : ∀ p ∈ P, q ∉ fourLine ρ p) {M : Submodule (ZMod 2) W}
    (hM : ∀ v ∈ M, ρ v ∈ M) (hqM : q ∈ M) :
    (P.filter fun p => p ∈ M).card =
      2 * (((P.offDiag.filter fun pq => q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).image
        fun pq => fourLine ρ pq.1 ⊔ fourLine ρ pq.2).filter fun L => L ≤ M).card +
      (P.filter fun p => p ∈ M ∧ ∀ p' ∈ P, p' ≠ p → q ∉ fourLine ρ p ⊔ fourLine ρ p').card := by
  have hcapM : ∀ p ∈ P.filter (fun p => p ∈ M), ∀ q ∈ P.filter (fun p => p ∈ M),
      ∀ r ∈ P.filter (fun p => p ∈ M), p ≠ q → p ≠ r → q ≠ r →
        r ∉ fourLine ρ p ⊔ fourLine ρ q :=
    fun p hp q hq r hr => hPcap p (mem_filter.1 hp).1 q (mem_filter.1 hq).1 r (mem_filter.1 hr).1
  have h := card_eq_two_mul_secantLines_add_tangents ρ hρ hcapM
    (fun p hp => hq p (mem_filter.1 hp).1)
  have hpartner : ∀ p ∈ P, ∀ p' ∈ P, p ∈ M → q ∈ fourLine ρ p ⊔ fourLine ρ p' → p' ∈ M := by
    intro p hp p' _ hpM hqpp'
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hqpp'
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [add_zero] at hxy
      exact hq p hp (hxy ▸ hx)
    have hyM : y ∈ M := by
      have e : y = q + x := by
        rw [← hxy]
        exact (add_add_self_left_zmod_two x y).symm
      rw [e]
      exact M.add_mem hqM (fourLine_le ρ hM hpM hx)
    exact fourLine_le ρ hM hyM (mem_fourLine_of_mem ρ hρ hy hy0)
  have hlines : ((P.filter fun p => p ∈ M).offDiag.filter
        fun pq => q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).image
        (fun pq => fourLine ρ pq.1 ⊔ fourLine ρ pq.2) =
      ((P.offDiag.filter fun pq => q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).image
        fun pq => fourLine ρ pq.1 ⊔ fourLine ρ pq.2).filter fun L => L ≤ M := by
    rw [filter_image]
    congr 1
    ext ⟨p, p'⟩
    simp only [mem_filter, mem_offDiag]
    constructor
    · rintro ⟨⟨⟨hp, hpM⟩, ⟨hp', hp'M⟩, hne⟩, hqm⟩
      exact ⟨⟨⟨hp, hp', hne⟩, hqm⟩, sup_le (fourLine_le ρ hM hpM) (fourLine_le ρ hM hp'M)⟩
    · rintro ⟨⟨⟨hp, hp', hne⟩, hqm⟩, hle⟩
      exact ⟨⟨⟨hp, hle (Submodule.mem_sup_left (mem_fourLine_self ρ p))⟩,
        ⟨hp', hle (Submodule.mem_sup_right (mem_fourLine_self ρ p'))⟩, hne⟩, hqm⟩
  have htan : ((P.filter fun p => p ∈ M).filter fun p =>
        ∀ p' ∈ P.filter (fun p => p ∈ M), p' ≠ p → q ∉ fourLine ρ p ⊔ fourLine ρ p') =
      P.filter fun p => p ∈ M ∧ ∀ p' ∈ P, p' ≠ p → q ∉ fourLine ρ p ⊔ fourLine ρ p' := by
    ext p
    constructor
    · intro hmem
      obtain ⟨hpPM, hall⟩ := mem_filter.1 hmem
      obtain ⟨hp, hpM⟩ := mem_filter.1 hpPM
      exact mem_filter.2 ⟨hp, hpM, fun p' hp' hne hqm =>
        hall p' (mem_filter.2 ⟨hp', hpartner p hp p' hp' hpM hqm⟩) hne hqm⟩
    · intro hmem
      obtain ⟨hp, hpM, hall⟩ := mem_filter.1 hmem
      exact mem_filter.2 ⟨mem_filter.2 ⟨hp, hpM⟩,
        fun p' hp' hne => hall p' (mem_filter.1 hp').1 hne⟩
  rw [hlines, htan] at h
  exact h

variable [DecidableEq W]

open Classical in
/-- The case M = W: |P| = 2 s + e with s = secantLineCount ρ P (vectorOrbit ρ q), the secant
lines through the point of q, and e the points of P on no secant through q. -/
theorem card_eq_two_mul_secantLineCount_add_tangents (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {q : W} (hq : ∀ p ∈ P, q ∉ fourLine ρ p) :
    P.card = 2 * secantLineCount ρ P (vectorOrbit ρ q) +
      (P.filter fun p => ∀ p' ∈ P, p' ≠ p → q ∉ fourLine ρ p ⊔ fourLine ρ p').card := by
  have hs : secantLineCount ρ P (vectorOrbit ρ q) =
      ((P.offDiag.filter fun pq => q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).image
        fun pq => fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card := by
    unfold secantLineCount
    congr 2
    apply filter_congr
    intro pq _
    constructor
    · intro hall
      exact hall q (by simp [vectorOrbit])
    · intro hqm Q' hQ'
      exact (mem_iff_of_mem_vectorOrbit ρ hρ (fun _ hv => map_mem_sup_of_mem ρ hρ hv) hQ').2 hqm
  rw [hs]
  convert card_eq_two_mul_secantLines_add_tangents ρ hρ hPcap hq using 3
  ext p
  simp only [mem_filter]

end ProjectionSplit

end HadwigerAndPlane
