import HadwigerAndPlane.CapPlaneSquareLaw
import HadwigerAndPlane.CapOrderThreeExcess

set_option autoImplicit false

/-!
# The plane excess of a 2-saturated cap is nonnegative

Let ρ be a ZMod 2-linear map of W with ρ (ρ x) = ρ x + x, P a cap of the projective space of W
over F₄ and s(R) the number of secant lines of P through a point R off the cap. P is 2-saturated
when every vector off the lines of P lies on two secants given by distinct unordered pairs.

* two_le_secantLineCount_of_twoSaturated: on a 2-saturated cap s(R) ≥ 2 at every point R off the
  cap, since the vectors of R lie on 2 s(R) ordered pairs of P and on at least four.
* zero_le_sum_secantLineCount_sub_two: for every ρ-closed V the excess ε = ∑ (s(R) - 2) over the
  points R of V off the cap is nonnegative.
* le_sum_sq_solidCount_plane_22: at |W| = 1024, |V| = 64 and |P| = 22 the five solids through the
  plane V carry ∑ t ^ 2 ≥ 106 + 42 a points, a = |P ∩ V|.
-/

namespace HadwigerAndPlane

open Finset

section PlaneExcess

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]

open Classical in
/-- On a 2-saturated cap every point R = {Q, ρ Q, Q + ρ Q} off the point base lies on at least
two secant lines. -/
theorem two_le_secantLineCount_of_twoSaturated (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    {Q : W} (hQ : Q ∉ pointBase ρ P) :
    2 ≤ secantLineCount ρ P (vectorOrbit ρ Q) := by
  have h4 := four_le_card_secantPairs_of_twoSaturated ρ hsat hQ
  have h2 := card_secantPairs_eq_two_mul_secantLineCount ρ hρ hPcap
    (show Q ∈ vectorOrbit ρ Q by simp [vectorOrbit])
  omega

open Classical in
/-- The excess ε = ∑ (s(R) - 2) over the points R of a ρ-closed V off a 2-saturated cap is
nonnegative. -/
theorem zero_le_sum_secantLineCount_sub_two [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    (V : Submodule (ZMod 2) W) :
    0 ≤ ∑ R ∈ planePointsOff ρ P V, ((secantLineCount ρ P R : ℤ) - 2) := by
  refine sum_nonneg fun R hR => ?_
  unfold planePointsOff at hR
  obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hR
  have h2 := two_le_secantLineCount_of_twoSaturated ρ hρ hPcap hsat (mem_filter.1 hQ).2.2
  have h2' : (2 : ℤ) ≤ (secantLineCount ρ P (vectorOrbit ρ Q) : ℤ) := by exact_mod_cast h2
  linarith

omit [DecidableEq W] in
open Classical in
/-- At |W| = 1024, |V| = 64 and |P| = 22 a 2-saturated cap gives ∑ t ^ 2 ≥ 106 + 42 a over the
five solids through the plane V, a = |P ∩ V|. -/
theorem le_sum_sq_solidCount_plane_22 [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]
    (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) (hW : Fintype.card W = 1024)
    (hV64 : Nat.card V = 64) (hP22 : P.card = 22) :
    106 + 42 * ((P.filter fun p => p ∈ V).card : ℤ) ≤
      ((∑ O ∈ planeSolids ρ V, solidCount P O ^ 2 : ℕ) : ℤ) := by
  classical
  rw [sum_sq_solidCount_plane_22 ρ hρ hP0 hPdist hPcap V hV hW hV64 hP22]
  have h := zero_le_sum_secantLineCount_sub_two ρ hρ hPcap hsat V
  linarith

end PlaneExcess

end HadwigerAndPlane
