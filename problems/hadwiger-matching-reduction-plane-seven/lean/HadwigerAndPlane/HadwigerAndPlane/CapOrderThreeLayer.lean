import HadwigerAndPlane.CapOrderThreeExcess

set_option autoImplicit false

/-!
# Order-three collineations of a 2-saturated 22-cap: the type (2,2,1)

Setting as in CapOrderThreeSplit: ρ is the scalar ω of F₄ on W (ρ² = ρ + 1), h is ZMod 2-linear
with h ∘ ρ = ρ ∘ h and h³ = 1, with the parts a x = x + h x + h² x (eigenvalue 1) and
c x = x + ρ h x + ρ² h² x (eigenvalue ω²); X_P is the base of the cap P (pointBase), and
N₂(Q) counts the ordered pairs p ≠ q of P with Q ∈ ⟨p⟩ + ⟨q⟩.

* movingBase: the base vectors x with a x ≠ 0 and c x ≠ 0; partClass α γ: those with a x = α and
  c x = γ. With the eigenspace of ω² a line ⟨e⟩, N(α) = |partClass α e| depends only on the point
  ⟨α⟩ (card_partClass_rho, card_partClass_map), and the moved base vectors with a x = α number
  3 N(α) (card_filter_movingBase_eq).
* six_le_card_filter_add_mem_movingBase (layer law): for Q ∉ X_P with h Q = ρ Q, at least six
  moved x have x + Q moved: a secant through Q with an end off the ω-eigenspace E_ω has two moved
  ends, two secants with all ends on the line E_ω coincide, and φ = ρ² h fixes Q, so y, φ y, φ² y
  and their translates by Q are six distinct such vectors.
* sum_card_filter_add_mem_le, sum_movingBase_eq (collision sum): over the 15 - 3 a₂ vectors of
  E_ω off X_P, 6 (15 - 3 a₂) ≤ 3 Σ N(α) (N(α) - 1), the sum over the fifteen α ≠ 0 of E₁.
* card_partClass_bounds_of_solid (solid law): V = ⟨α⟩ + E_ω + E_(ω²) has 256 vectors,
  |P ∩ V| = 3 N(α) + a₂ + a₃ + [α ∈ X_P], and 1 ≤ |P ∩ V| ≤ 10 (one_le_and_le_ten_of_hyperplane).
* three_dvd_card_filter_movingBase: ψ = ρ h acts without fixed points on the moved vectors with
  c x = e, so the number 22 - a₁ - a₂ - a₃ of moved points is divisible by 3.
* eigenCounts_of_twoSaturated: a₁ + a₂ + a₃ ≡ 1 (mod 3), and (a₁, a₂, a₃) is neither (1,0,0)
  nor (2,1,1).
* false_of_solid_excess: (2,2,0) fails at the solid E₁ + E_ω: the hyperplane split gives
  Σ N₂(Q) = 1026 over its 243 vectors off X_P, while N₂ ≥ 4 there and N₂ ≥ 8 on the 18 vectors
  of E₁ ∪ E_ω off X_P (eight_le_card_secantPairs) give at least 1044.
* false_of_twoSaturated_of_eigen_card: at |W| = 1024 and |P| = 22, eigenspaces of 1, ω, ω² with
  16, 16 and 4 vectors exclude a 2-saturated cap preserved by h. The mirror ρ h² exchanges E₁ and
  E_ω, so (0,1,0) and (1,2,1) follow from (1,0,0) and (2,1,1); (0,0,1) fails since the solid
  E₁ + E_ω then misses the cap. false_of_twoSaturated_of_eigen_card_perm: the same with the three
  sizes in any order, through ρ h and ρ² h.
-/

namespace HadwigerAndPlane

open Finset

section OrderThreeLayer

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- A nonzero vector of the line ⟨p⟩ is p, ρ p or ρ² p. -/
theorem eq_or_eq_or_eq_of_mem_fourLine (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {p y : W} (hy : y ∈ fourLine ρ p) (hy0 : y ≠ 0) : y = p ∨ y = ρ p ∨ y = ρ (ρ p) := by
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hy
  rcases zmodTwo_cases s with rfl | rfl <;> rcases zmodTwo_cases t with rfl | rfl
  · simp at hy0
  · simp
  · simp
  · right
    right
    rw [hρ, one_smul, one_smul, add_comm]

/-- The parts a and c commute with ρ. -/
theorem eigenParts_map_rho (ρ h : W →ₗ[ZMod 2] W) (hhρ : ∀ x, h (ρ x) = ρ (h x)) (x : W) :
    ρ x + h (ρ x) + h (h (ρ x)) = ρ (x + h x + h (h x)) ∧
      ρ x + ρ (h (ρ x)) + ρ (ρ (h (h (ρ x)))) = ρ (x + ρ (h x) + ρ (ρ (h (h x)))) := by
  simp only [map_add, hhρ]
  exact ⟨trivial, trivial⟩

/-- The part a is fixed by h and the part c is turned by ρ²: a (h x) = a x, c (h x) = ρ² (c x). -/
theorem eigenParts_map_h (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hh3 : ∀ x, h (h (h x)) = x) (x : W) :
    h x + h (h x) + h (h (h x)) = x + h x + h (h x) ∧
      h x + ρ (h (h x)) + ρ (ρ (h (h (h x)))) = ρ (ρ (x + ρ (h x) + ρ (ρ (h (h x))))) := by
  refine ⟨?_, ?_⟩
  · rw [hh3]
    abel
  · simp only [map_add, hh3, rho_rho_rho ρ hρ]
    abel

/-- The parts of an eigenvector: h y = y gives a y = y, c y = 0; h y = ρ y gives a y = c y = 0;
h y = ρ² y gives a y = 0, c y = y. -/
theorem eigenParts_of_eigen (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) {y : W} :
    (h y = y → y + h y + h (h y) = y ∧ y + ρ (h y) + ρ (ρ (h (h y))) = 0) ∧
      (h y = ρ y → y + h y + h (h y) = 0 ∧ y + ρ (h y) + ρ (ρ (h (h y))) = 0) ∧
      (h y = ρ (ρ y) → y + h y + h (h y) = 0 ∧ y + ρ (h y) + ρ (ρ (h (h y))) = y) := by
  have h3 := rho_rho_rho ρ hρ
  have hs := add_rho_add_rho_rho ρ hρ
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [e, e]
    refine ⟨by rw [add_self_zmod_two, zero_add], hs y⟩
  · rw [e, hhρ, e]
    refine ⟨hs y, ?_⟩
    rw [h3 (ρ y)]
    calc y + ρ (ρ y) + ρ y = y + ρ y + ρ (ρ y) := by abel
      _ = 0 := hs y
  · rw [e, hhρ, hhρ, e]
    refine ⟨?_, ?_⟩
    · rw [h3 (ρ y)]
      calc y + ρ (ρ y) + ρ y = y + ρ y + ρ (ρ y) := by abel
        _ = 0 := hs y
    · rw [h3, h3 y, add_self_zmod_two, zero_add]

/-- A nonzero vector of the base of a cap preserved by h is an eigenvector of h or has both parts
a and c nonzero. -/
theorem eigen_or_eigenParts_ne_zero_of_mem_pointBase [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q) {x : W} (hx : x ∈ pointBase ρ P)
    (hx0 : x ≠ 0) :
    h x = x ∨ h x = ρ x ∨ h x = ρ (ρ x) ∨
      (x + h x + h (h x) ≠ 0 ∧ x + ρ (h x) + ρ (ρ (h (h x))) ≠ 0) := by
  obtain ⟨p, hp, hxp⟩ := exists_of_mem_pointBase ρ hx hx0
  have hp0 : p ≠ 0 := fun h0 => hP0 (h0 ▸ hp)
  have hρ0 : ∀ z : W, z ≠ 0 → ρ z ≠ 0 := fun z hz h0 => hz (eq_zero_of_rho_eq_zero ρ hρ h0)
  rcases map_mem_fourLine_or_eigenParts_ne_zero ρ h hρ hhρ hh3 hP0 hPcap hinv hp with
    hfix | ⟨ha, -, hc⟩
  · have hhp0 : h p ≠ 0 := fun h0 => hp0 (by rw [← hh3 p, h0, map_zero, map_zero])
    have hcase := eq_or_eq_or_eq_of_mem_fourLine ρ hρ hfix hhp0
    rcases eq_or_eq_or_eq_of_mem_fourLine ρ hρ hxp hx0 with rfl | rfl | rfl <;>
      rcases hcase with e | e | e <;> simp [hhρ, e]
  · have hpr := eigenParts_map_rho ρ h hhρ p
    have hpr2 := eigenParts_map_rho ρ h hhρ (ρ p)
    right
    right
    right
    rcases eq_or_eq_or_eq_of_mem_fourLine ρ hρ hxp hx0 with rfl | rfl | rfl
    · exact ⟨ha, hc⟩
    · rw [hpr.1, hpr.2]
      exact ⟨hρ0 _ ha, hρ0 _ hc⟩
    · rw [hpr2.1, hpr2.2, hpr.1, hpr.2]
      exact ⟨hρ0 _ (hρ0 _ ha), hρ0 _ (hρ0 _ hc)⟩

/-- The base of a cap preserved by h is mapped into itself by ρ and by h. -/
theorem map_mem_pointBase [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) {P : Finset W} (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q)
    {x : W} (hx : x ∈ pointBase ρ P) : ρ x ∈ pointBase ρ P ∧ h x ∈ pointBase ρ P := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [map_zero, map_zero]
    exact ⟨hx, hx⟩
  obtain ⟨p, hp, hxp⟩ := exists_of_mem_pointBase ρ hx hx0
  obtain ⟨q, hq, hpq⟩ := hinv p hp
  have hlineM : ∀ y ∈ fourLine ρ q, ρ y ∈ fourLine ρ q :=
    fun y hy => map_mem_fourLine_of_mem ρ hρ hy
  exact ⟨mem_pointBase_of_mem ρ hp (map_mem_fourLine_of_mem ρ hρ hxp),
    mem_pointBase_of_mem ρ hq (fourLine_le ρ hlineM hpq (map_mem_fourLine_map ρ h hhρ hxp))⟩

open Classical in
/-- The base vectors in a ρ-closed V number 3 |P ∩ V| + 1. -/
theorem card_filter_pointBase_mem [DecidableEq W] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P) (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) :
    ((pointBase ρ P).filter fun x => x ∈ V).card = 3 * (P.filter fun p => p ∈ V).card + 1 := by
  have e : (pointBase ρ P).filter (fun x => x ∈ V) = pointBase ρ (P.filter fun p => p ∈ V) := by
    ext x
    rw [mem_filter]
    constructor
    · rintro ⟨hx, hxV⟩
      by_cases hx0 : x = 0
      · rw [hx0, pointBase]
        exact mem_insert_self _ _
      obtain ⟨p, hp, hxp⟩ := exists_of_mem_pointBase ρ hx hx0
      have hpV : p ∈ V := fourLine_le ρ hV hxV (mem_fourLine_of_mem ρ hρ hxp hx0)
      exact mem_pointBase_of_mem ρ (mem_filter.2 ⟨hp, hpV⟩) hxp
    · intro hx
      by_cases hx0 : x = 0
      · rw [hx0]
        exact ⟨by rw [pointBase]; exact mem_insert_self _ _, V.zero_mem⟩
      obtain ⟨p, hp, hxp⟩ := exists_of_mem_pointBase ρ hx hx0
      obtain ⟨hpP, hpV⟩ := mem_filter.1 hp
      exact ⟨mem_pointBase_of_mem ρ hpP hxp, fourLine_le ρ hV hpV hxp⟩
  rw [e]
  exact card_pointBase_eq ρ hρ (fun h0 => hP0 (mem_filter.1 h0).1)
    (fun p hp q hq hpq => hPdist p (mem_filter.1 hp).1 q (mem_filter.1 hq).1 hpq)

/-- The base vectors of P with both parts a and c nonzero (the vectors of the moved points). -/
def movingBase [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W) (P : Finset W) : Finset W :=
  (pointBase ρ P).filter fun x => x + h x + h (h x) ≠ 0 ∧ x + ρ (h x) + ρ (ρ (h (h x))) ≠ 0

/-- The moved base vectors with parts a = α and c = γ. -/
def partClass [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W) (P : Finset W) (α γ : W) : Finset W :=
  ((movingBase ρ h P).filter fun x => x + h x + h (h x) = α).filter
    fun x => x + ρ (h x) + ρ (ρ (h (h x))) = γ

theorem mem_partClass [DecidableEq W] {ρ h : W →ₗ[ZMod 2] W} {P : Finset W} {α γ x : W} :
    x ∈ partClass ρ h P α γ ↔ (x ∈ pointBase ρ P ∧ x + h x + h (h x) ≠ 0 ∧
      x + ρ (h x) + ρ (ρ (h (h x))) ≠ 0) ∧ x + h x + h (h x) = α ∧
        x + ρ (h x) + ρ (ρ (h (h x))) = γ := by
  simp only [partClass, movingBase, mem_filter, and_assoc]

/-- ρ carries the class (α, γ) onto the class (ρ α, ρ γ). -/
theorem card_partClass_rho [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) {P : Finset W} (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q)
    (α γ : W) : (partClass ρ h P (ρ α) (ρ γ)).card = (partClass ρ h P α γ).card := by
  have h3 := rho_rho_rho ρ hρ
  have hρ0 : ∀ z : W, z ≠ 0 → ρ z ≠ 0 := fun z hz h0 => hz (eq_zero_of_rho_eq_zero ρ hρ h0)
  symm
  refine Finset.card_nbij' (fun x => ρ x) (fun x => ρ (ρ x)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_coe, mem_partClass] at hx
    rw [mem_coe, mem_partClass]
    obtain ⟨⟨hxX, ha, hc⟩, rfl, rfl⟩ := hx
    obtain ⟨e1, e2⟩ := eigenParts_map_rho ρ h hhρ x
    exact ⟨⟨(map_mem_pointBase ρ h hρ hhρ hinv hxX).1, by rw [e1]; exact hρ0 _ ha,
      by rw [e2]; exact hρ0 _ hc⟩, e1, e2⟩
  · intro x hx
    rw [mem_coe, mem_partClass] at hx
    rw [mem_coe, mem_partClass]
    obtain ⟨⟨hxX, ha, hc⟩, ea, ec⟩ := hx
    obtain ⟨e1, e2⟩ := eigenParts_map_rho ρ h hhρ x
    obtain ⟨e3, e4⟩ := eigenParts_map_rho ρ h hhρ (ρ x)
    have hX := map_mem_pointBase ρ h hρ hhρ hinv hxX
    have hX2 := map_mem_pointBase ρ h hρ hhρ hinv hX.1
    refine ⟨⟨hX2.1, ?_, ?_⟩, ?_, ?_⟩
    · rw [e3, e1]
      exact hρ0 _ (hρ0 _ ha)
    · rw [e4, e2]
      exact hρ0 _ (hρ0 _ hc)
    · rw [e3, e1, ea, h3]
    · rw [e4, e2, ec, h3]
  · intro x _
    exact h3 x
  · intro x _
    exact h3 x

/-- h carries the class (α, γ) onto the class (α, ρ² γ). -/
theorem card_partClass_map [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x) {P : Finset W}
    (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q) (α γ : W) :
    (partClass ρ h P α (ρ (ρ γ))).card = (partClass ρ h P α γ).card := by
  have h3 := rho_rho_rho ρ hρ
  have hρ0 : ∀ z : W, z ≠ 0 → ρ z ≠ 0 := fun z hz h0 => hz (eq_zero_of_rho_eq_zero ρ hρ h0)
  symm
  refine Finset.card_nbij' (fun x => h x) (fun x => h (h x)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_coe, mem_partClass] at hx
    rw [mem_coe, mem_partClass]
    obtain ⟨⟨hxX, ha, hc⟩, rfl, rfl⟩ := hx
    obtain ⟨e1, e2⟩ := eigenParts_map_h ρ h hρ hh3 x
    exact ⟨⟨(map_mem_pointBase ρ h hρ hhρ hinv hxX).2, by rw [e1]; exact ha,
      by rw [e2]; exact hρ0 _ (hρ0 _ hc)⟩, e1, e2⟩
  · intro x hx
    rw [mem_coe, mem_partClass] at hx
    rw [mem_coe, mem_partClass]
    obtain ⟨⟨hxX, ha, hc⟩, ea, ec⟩ := hx
    obtain ⟨e1, e2⟩ := eigenParts_map_h ρ h hρ hh3 x
    obtain ⟨e3, e4⟩ := eigenParts_map_h ρ h hρ hh3 (h x)
    have hX := map_mem_pointBase ρ h hρ hhρ hinv hxX
    have hX2 := map_mem_pointBase ρ h hρ hhρ hinv hX.2
    refine ⟨⟨hX2.2, ?_, ?_⟩, ?_, ?_⟩
    · rw [e3, e1]
      exact ha
    · rw [e4, e2]
      exact hρ0 _ (hρ0 _ (hρ0 _ (hρ0 _ hc)))
    · rw [e3, e1, ea]
    · rw [e4, e2, ec, h3, h3]
  · intro x _
    exact hh3 x
  · intro x _
    exact hh3 x

/-- With the ω²-eigenspace the point ⟨e⟩, a moved base vector has c-part e, ρ e or ρ² e, and the
class (α, γ) of such a γ has the size of the class (α, e). -/
theorem card_partClass_eq_of_mem [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    {P : Finset W} (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q) {e : W}
    (hE3 : ∀ y, h y = ρ (ρ y) → y ∈ fourLine ρ e) {x : W} (hx : x ∈ movingBase ρ h P) (α : W) :
    (x + ρ (h x) + ρ (ρ (h (h x))) = e ∨ x + ρ (h x) + ρ (ρ (h (h x))) = ρ e ∨
      x + ρ (h x) + ρ (ρ (h (h x))) = ρ (ρ e)) ∧
    (partClass ρ h P α (x + ρ (h x) + ρ (ρ (h (h x))))).card = (partClass ρ h P α e).card := by
  have h3 := rho_rho_rho ρ hρ
  obtain ⟨-, -, hc⟩ := mem_filter.1 hx
  have hcE := hE3 _ (map_eigenPart_rho_sq ρ h hρ hhρ hh3 x)
  have hcases := eq_or_eq_or_eq_of_mem_fourLine ρ hρ hcE hc
  refine ⟨hcases, ?_⟩
  have k1 := card_partClass_map ρ h hρ hhρ hh3 hinv α e
  have k2 := card_partClass_map ρ h hρ hhρ hh3 hinv α (ρ (ρ e))
  rw [h3] at k2
  rcases hcases with e' | e' | e' <;> rw [e']
  · rw [k2, k1]
  · exact k1

open Classical in
/-- The moved base vectors with a-part α number 3 |class (α, e)|. -/
theorem card_filter_movingBase_eq [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    {P : Finset W} (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q) {e : W} (he0 : e ≠ 0)
    (hE3 : ∀ y, h y = ρ (ρ y) → y ∈ fourLine ρ e) (α : W) :
    ((movingBase ρ h P).filter fun x => x + h x + h (h x) = α).card =
      3 * (partClass ρ h P α e).card := by
  have h3 := rho_rho_rho ρ hρ
  have hmaps : ∀ x ∈ (movingBase ρ h P).filter (fun x => x + h x + h (h x) = α),
      x + ρ (h x) + ρ (ρ (h (h x))) ∈ ({e, ρ e, ρ (ρ e)} : Finset W) := by
    intro x hx
    have := (card_partClass_eq_of_mem ρ h hρ hhρ hh3 hinv hE3 (mem_filter.1 hx).1 α).1
    simp only [mem_insert, mem_singleton]
    exact this
  rw [card_eq_sum_card_fiberwise hmaps]
  have n1 : e ≠ ρ e := fun h0 => he0 (eq_zero_of_rho_eq_self ρ hρ h0.symm)
  have n2 : e ≠ ρ (ρ e) := by
    intro h0
    apply he0
    apply eq_zero_of_rho_eq_self ρ hρ
    calc ρ e = ρ (ρ (ρ e)) := by rw [← h0]
      _ = e := h3 e
  have n3 : ρ e ≠ ρ (ρ e) := fun h0 => n1 (eq_of_rho_eq ρ hρ h0)
  rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1, n2⟩),
    sum_insert (by simp only [mem_singleton]; exact n3), sum_singleton]
  have k1 := card_partClass_map ρ h hρ hhρ hh3 hinv α e
  have k2 := card_partClass_map ρ h hρ hhρ hh3 hinv α (ρ (ρ e))
  rw [h3] at k2
  change (partClass ρ h P α e).card + ((partClass ρ h P α (ρ e)).card +
    (partClass ρ h P α (ρ (ρ e))).card) = _
  rw [k2, k1]
  ring

/-- Two distinct points p, q of a cap in a ρ-closed V with 16 vectors span V. -/
theorem sup_fourLine_eq_of_natCard [Finite W] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) (hV16 : Nat.card V = 16) {p q : W}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hpV : p ∈ V) (hqV : q ∈ V) (hqp : q ∉ fourLine ρ p) :
    fourLine ρ p ⊔ fourLine ρ q = V := by
  have hle : fourLine ρ p ⊔ fourLine ρ q ≤ V := sup_le (fourLine_le ρ hV hpV) (fourLine_le ρ hV hqV)
  have hcard := natCard_sup_fourLine_pair ρ hρ hp0 hq0 hqp
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h1 := natCard_submodule_eq_two_pow (fourLine ρ p ⊔ fourLine ρ q)
  have h2 := natCard_submodule_eq_two_pow V
  rw [hcard] at h1
  rw [hV16] at h2
  exact Nat.pow_right_injective le_rfl (h1.symm.trans h2)

/-- Three points of a cap in a ρ-closed V with 16 vectors (a line) are not distinct. -/
theorem eq_or_eq_of_mem_line [Finite W] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P) (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) (hV16 : Nat.card V = 16) {p q r : W}
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (hpV : p ∈ V) (hqV : q ∈ V) (hrV : r ∈ V)
    (hpq : p ≠ q) : r = p ∨ r = q := by
  by_contra hne
  push Not at hne
  have hp0 : p ≠ 0 := fun h0 => hP0 (h0 ▸ hp)
  have hq0 : q ≠ 0 := fun h0 => hP0 (h0 ▸ hq)
  have heq := sup_fourLine_eq_of_natCard ρ hρ V hV hV16 hp0 hq0 hpV hqV (hPdist p hp q hq hpq)
  exact hPcap p hp q hq r hr hpq (Ne.symm hne.1) (Ne.symm hne.2) (heq ▸ hrV)

/-- The parts a and c are additive. -/
theorem eigenParts_add (ρ h : W →ₗ[ZMod 2] W) (u v : W) :
    (u + v) + h (u + v) + h (h (u + v)) = (u + h u + h (h u)) + (v + h v + h (h v)) ∧
      (u + v) + ρ (h (u + v)) + ρ (ρ (h (h (u + v)))) =
        (u + ρ (h u) + ρ (ρ (h (h u)))) + (v + ρ (h v) + ρ (ρ (h (h v)))) := by
  simp only [map_add]
  constructor <;> abel

/-- u ≠ u + Q for Q ≠ 0. -/
theorem ne_add_self_of_ne_zero {Q : W} (hQ0 : Q ≠ 0) (u : W) : u ≠ u + Q := by
  intro e
  apply hQ0
  calc Q = u + (u + Q) := by rw [← add_assoc, add_self_zmod_two, zero_add]
    _ = u + u := by rw [← e]
    _ = 0 := add_self_zmod_two u

open Classical in
/-- Layer law at one point: for Q with h Q = ρ Q off X_P on a 2-saturated cap preserved by h,
at least six moved base vectors x have x + Q moved. A secant through Q with an end off the
ω-eigenspace has two moved ends, two secants with ends in the ω-line coincide, and φ = ρ² h fixes
Q, so y, φ y, φ² y and their translates by Q are six distinct such vectors. -/
theorem six_le_card_filter_add_mem_movingBase [Finite W] [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    {P : Finset W} (hP0 : (0 : W) ∉ P) (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    (E2 : Submodule (ZMod 2) W) (hE2 : ∀ y, y ∈ E2 ↔ h y = ρ y) (hE2c : Nat.card E2 = 16)
    {Q : W} (hQ : h Q = ρ Q) (hQX : Q ∉ pointBase ρ P) :
    6 ≤ ((movingBase ρ h P).filter fun x => x + Q ∈ movingBase ρ h P).card := by
  have h3 := rho_rho_rho ρ hρ
  have hρ0 : ∀ z : W, z ≠ 0 → ρ z ≠ 0 := fun z hz h0 => hz (eq_zero_of_rho_eq_zero ρ hρ h0)
  have hX0 : (0 : W) ∈ pointBase ρ P := by
    rw [pointBase]
    exact mem_insert_self _ _
  have hQ0 : Q ≠ 0 := fun h0 => hQX (h0 ▸ hX0)
  have hQl : ∀ p ∈ P, Q ∉ fourLine ρ p := fun p hp hm => hQX (mem_pointBase_of_mem ρ hp hm)
  have hE2ρ : ∀ v ∈ E2, ρ v ∈ E2 := fun v hv => (hE2 _).2 (by rw [hhρ, (hE2 v).1 hv])
  obtain ⟨haQ, hcQ⟩ := (eigenParts_of_eigen ρ h hρ hhρ).2.1 hQ
  have key : ∀ p ∈ P, ∀ q ∈ P, Q ∈ fourLine ρ p ⊔ fourLine ρ q →
      (∃ y ∈ movingBase ρ h P, y + Q ∈ movingBase ρ h P) ∨ (p ∈ E2 ∧ q ∈ E2) := by
    intro p hp q hq hx
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_add] at hyz
      exact hQl q hq (hyz ▸ hz)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [add_zero] at hyz
      exact hQl p hp (hyz ▸ hy)
    have hyX := mem_pointBase_of_mem ρ hp hy
    have hzX := mem_pointBase_of_mem ρ hq hz
    have hzQ : z = y + Q := by rw [← hyz, ← add_assoc, add_self_zmod_two, zero_add]
    obtain ⟨la, lc⟩ := eigenParts_add ρ h y Q
    rw [haQ, add_zero, ← hzQ] at la
    rw [hcQ, add_zero, ← hzQ] at lc
    rcases eigen_or_eigenParts_ne_zero_of_mem_pointBase ρ h hρ hhρ hh3 hP0 hPcap hinv hyX hy0
      with ey | ey | ey | ⟨ha, hc⟩
    · exfalso
      obtain ⟨ay, cy⟩ := (eigenParts_of_eigen ρ h hρ hhρ).1 ey
      rcases eigen_or_eigenParts_ne_zero_of_mem_pointBase ρ h hρ hhρ hh3 hP0 hPcap hinv hzX hz0
        with ez | ez | ez | ⟨ha', hc'⟩
      · apply hQ0
        apply eq_zero_of_rho_eq_self ρ hρ
        rw [← hQ, ← hyz, map_add, ey, ez]
      · rw [((eigenParts_of_eigen ρ h hρ hhρ).2.1 ez).1, ay] at la
        exact hy0 la.symm
      · rw [((eigenParts_of_eigen ρ h hρ hhρ).2.2 ez).1, ay] at la
        exact hy0 la.symm
      · exact hc' (by rw [lc, cy])
    · right
      have hzE : h z = ρ z := by simp only [hzQ, map_add, ey, hQ]
      exact ⟨fourLine_le ρ hE2ρ ((hE2 y).2 ey) (mem_fourLine_of_mem ρ hρ hy hy0),
        fourLine_le ρ hE2ρ ((hE2 z).2 hzE) (mem_fourLine_of_mem ρ hρ hz hz0)⟩
    · exfalso
      obtain ⟨ay, cy⟩ := (eigenParts_of_eigen ρ h hρ hhρ).2.2 ey
      rcases eigen_or_eigenParts_ne_zero_of_mem_pointBase ρ h hρ hhρ hh3 hP0 hPcap hinv hzX hz0
        with ez | ez | ez | ⟨ha', hc'⟩
      · rw [((eigenParts_of_eigen ρ h hρ hhρ).1 ez).2, cy] at lc
        exact hy0 lc.symm
      · rw [((eigenParts_of_eigen ρ h hρ hhρ).2.1 ez).2, cy] at lc
        exact hy0 lc.symm
      · apply hQ0
        apply eq_zero_of_rho_eq_self ρ hρ
        apply eq_of_rho_eq ρ hρ
        calc ρ (ρ Q) = ρ (ρ y) + ρ (ρ z) := by rw [← hyz, map_add, map_add]
          _ = h Q := by rw [← ey, ← ez, ← map_add, hyz]
          _ = ρ Q := hQ
      · exact ha' (by rw [la, ay])
    · left
      refine ⟨y, mem_filter.2 ⟨hyX, ha, hc⟩, ?_⟩
      rw [← hzQ]
      exact mem_filter.2 ⟨hzX, by rw [la]; exact ha, by rw [lc]; exact hc⟩
  obtain ⟨p, hp, q, hq, p', hp', q', hq', hpq, hpq', hne1, hne2, hx, hx'⟩ := hsat Q hQ0 hQl
  obtain ⟨y, hyM, hyQ⟩ : ∃ y ∈ movingBase ρ h P, y + Q ∈ movingBase ρ h P := by
    rcases key p hp q hq hx with hy | ⟨hpE, hqE⟩
    · exact hy
    rcases key p' hp' q' hq' hx' with hy | ⟨hpE', hqE'⟩
    · exact hy
    exfalso
    rcases eq_or_eq_of_mem_line ρ hρ hP0 hPdist hPcap E2 hE2ρ hE2c hp hq hp' hpE hqE hpE' hpq
      with e1 | e1 <;>
    rcases eq_or_eq_of_mem_line ρ hρ hP0 hPdist hPcap E2 hE2ρ hE2c hp hq hq' hpE hqE hqE' hpq
      with e2 | e2
    · exact hpq' (e1.trans e2.symm)
    · exact hne1 ⟨e1.symm, e2.symm⟩
    · exact hne2 ⟨e2.symm, e1.symm⟩
    · exact hpq' (e1.trans e2.symm)
  have hφM : ∀ x ∈ movingBase ρ h P, ρ (ρ (h x)) ∈ movingBase ρ h P := by
    intro x hx
    obtain ⟨hxX, ha, hc⟩ := mem_filter.1 hx
    obtain ⟨e1, e2⟩ := eigenParts_map_h ρ h hρ hh3 x
    obtain ⟨r1, r2⟩ := eigenParts_map_rho ρ h hhρ (h x)
    obtain ⟨s1, s2⟩ := eigenParts_map_rho ρ h hhρ (ρ (h x))
    have hX := map_mem_pointBase ρ h hρ hhρ hinv hxX
    have hX2 := map_mem_pointBase ρ h hρ hhρ hinv hX.2
    have hX3 := map_mem_pointBase ρ h hρ hhρ hinv hX2.1
    refine mem_filter.2 ⟨hX3.1, ?_, ?_⟩
    · rw [s1, r1, e1]
      exact hρ0 _ (hρ0 _ ha)
    · rw [s2, r2, e2]
      exact hρ0 _ (hρ0 _ (hρ0 _ (hρ0 _ hc)))
  have hφa : ∀ x : W, ρ (ρ (h x)) + h (ρ (ρ (h x))) + h (h (ρ (ρ (h x)))) =
      ρ (ρ (x + h x + h (h x))) := by
    intro x
    rw [(eigenParts_map_rho ρ h hhρ (ρ (h x))).1, (eigenParts_map_rho ρ h hhρ (h x)).1,
      (eigenParts_map_h ρ h hρ hh3 x).1]
  have hφQ : ∀ x : W, ρ (ρ (h (x + Q))) = ρ (ρ (h x)) + Q := by
    intro x
    rw [map_add, map_add, map_add, hQ, h3]
  have hQQ : ∀ x : W, x + Q + Q = x := fun x => by rw [add_assoc, add_self_zmod_two, add_zero]
  have haQ' : ∀ x : W, (x + Q) + h (x + Q) + h (h (x + Q)) = x + h x + h (h x) := by
    intro x
    rw [(eigenParts_add ρ h x Q).1, haQ, add_zero]
  set y1 := ρ (ρ (h y)) with hy1
  set y2 := ρ (ρ (h y1)) with hy2
  have hy1M := hφM y hyM
  have hy2M := hφM y1 hy1M
  have hy1Q : y1 + Q ∈ movingBase ρ h P := by
    rw [hy1, ← hφQ]
    exact hφM _ hyQ
  have hy2Q : y2 + Q ∈ movingBase ρ h P := by
    rw [hy2, ← hφQ]
    exact hφM _ hy1Q
  set A := y + h y + h (h y) with hA
  have hA0 : A ≠ 0 := (mem_filter.1 hyM).2.1
  have ha1 : y1 + h y1 + h (h y1) = ρ (ρ A) := hφa y
  have ha2 : y2 + h y2 + h (h y2) = ρ A := by rw [hy2, hφa, ha1, h3]
  have n12 : A ≠ ρ (ρ A) := by
    intro e
    apply hA0
    apply eq_zero_of_rho_eq_self ρ hρ
    calc ρ A = ρ (ρ (ρ A)) := by rw [← e]
      _ = A := h3 A
  have n13 : A ≠ ρ A := fun e => hA0 (eq_zero_of_rho_eq_self ρ hρ e.symm)
  have n23 : ρ (ρ A) ≠ ρ A := fun e => n13 (eq_of_rho_eq ρ hρ e).symm
  have dist : ∀ u v : W, u + h u + h (h u) ≠ v + h v + h (h v) → u ≠ v := by
    rintro u v hne rfl
    exact hne rfl
  have hne := ne_add_self_of_ne_zero hQ0
  have d1 : y ≠ y1 := dist _ _ (by rw [ha1]; exact n12)
  have d2 : y ≠ y1 + Q := dist _ _ (by rw [haQ', ha1]; exact n12)
  have d3 : y ≠ y2 := dist _ _ (by rw [ha2]; exact n13)
  have d4 : y ≠ y2 + Q := dist _ _ (by rw [haQ', ha2]; exact n13)
  have d5 : y + Q ≠ y1 := dist _ _ (by rw [haQ', ha1]; exact n12)
  have d6 : y + Q ≠ y1 + Q := dist _ _ (by rw [haQ', haQ', ha1]; exact n12)
  have d7 : y + Q ≠ y2 := dist _ _ (by rw [haQ', ha2]; exact n13)
  have d8 : y + Q ≠ y2 + Q := dist _ _ (by rw [haQ', haQ', ha2]; exact n13)
  have d9 : y1 ≠ y2 := dist _ _ (by rw [ha1, ha2]; exact n23)
  have d10 : y1 ≠ y2 + Q := dist _ _ (by rw [ha1, haQ', ha2]; exact n23)
  have d11 : y1 + Q ≠ y2 := dist _ _ (by rw [haQ', ha1, ha2]; exact n23)
  have d12 : y1 + Q ≠ y2 + Q := dist _ _ (by rw [haQ', haQ', ha1, ha2]; exact n23)
  have hsub : ({y, y + Q, y1, y1 + Q, y2, y2 + Q} : Finset W) ⊆
      (movingBase ρ h P).filter fun x => x + Q ∈ movingBase ρ h P := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_filter]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hyM, hyQ⟩
    · exact ⟨hyQ, by rw [hQQ]; exact hyM⟩
    · exact ⟨hy1M, hy1Q⟩
    · exact ⟨hy1Q, by rw [hQQ]; exact hy1M⟩
    · exact ⟨hy2M, hy2Q⟩
    · exact ⟨hy2Q, by rw [hQQ]; exact hy2M⟩
  have i1 : y ∉ ({y + Q, y1, y1 + Q, y2, y2 + Q} : Finset W) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hne y, d1, d2, d3, d4⟩
  have i2 : y + Q ∉ ({y1, y1 + Q, y2, y2 + Q} : Finset W) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨d5, d6, d7, d8⟩
  have i3 : y1 ∉ ({y1 + Q, y2, y2 + Q} : Finset W) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hne y1, d9, d10⟩
  have i4 : y1 + Q ∉ ({y2, y2 + Q} : Finset W) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨d11, d12⟩
  have hcard : ({y, y + Q, y1, y1 + Q, y2, y2 + Q} : Finset W).card = 6 := by
    rw [card_insert_of_notMem i1, card_insert_of_notMem i2, card_insert_of_notMem i3,
      card_insert_of_notMem i4, card_pair (hne y2)]
  calc 6 = ({y, y + Q, y1, y1 + Q, y2, y2 + Q} : Finset W).card := hcard.symm
    _ ≤ _ := card_le_card hsub

open Classical in
/-- Collision sum: summing over vectors Q of the ω-eigenspace, the moved x with x + Q moved number
at most Σ_(x moved) (|class (a x, c x)| - 1), since x + Q has the parts of x. -/
theorem sum_card_filter_add_mem_le [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) (hhρ : ∀ x, h (ρ x) = ρ (h x)) {P : Finset W} (S : Finset W)
    (hS : ∀ Q ∈ S, h Q = ρ Q ∧ Q ≠ 0) :
    ∑ Q ∈ S, ((movingBase ρ h P).filter fun x => x + Q ∈ movingBase ρ h P).card ≤
      ∑ x ∈ movingBase ρ h P,
        ((partClass ρ h P (x + h x + h (h x)) (x + ρ (h x) + ρ (ρ (h (h x))))).card - 1) := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  rw [← card_filter]
  obtain ⟨hxX, ha, hc⟩ := mem_filter.1 hx
  have hxC : x ∈ partClass ρ h P (x + h x + h (h x)) (x + ρ (h x) + ρ (ρ (h (h x)))) :=
    mem_partClass.2 ⟨⟨hxX, ha, hc⟩, rfl, rfl⟩
  rw [← card_erase_of_mem hxC]
  refine card_le_card_of_injOn (fun Q => x + Q) ?_ ?_
  · intro Q hQ
    rw [mem_coe, mem_filter] at hQ
    obtain ⟨hQS, hxQ⟩ := hQ
    obtain ⟨hQe, hQ0⟩ := hS Q hQS
    obtain ⟨haQ, hcQ⟩ := (eigenParts_of_eigen ρ h hρ hhρ).2.1 hQe
    obtain ⟨la, lc⟩ := eigenParts_add ρ h x Q
    rw [haQ, add_zero] at la
    rw [hcQ, add_zero] at lc
    rw [mem_coe, mem_erase, mem_partClass]
    obtain ⟨hX', ha', hc'⟩ := mem_filter.1 hxQ
    exact ⟨fun e => ne_add_self_of_ne_zero hQ0 x e.symm, ⟨hX', ha', hc'⟩, la, lc⟩
  · intro Q _ Q' _ e
    exact add_left_cancel e

open Classical in
/-- Fibres over the a-part: Σ_(x moved) G (a x) = Σ_(α ∈ E₁ \ 0) 3 |class (α, e)| G α. -/
theorem sum_movingBase_eq [Fintype W] [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    {P : Finset W} (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q) {e : W} (he0 : e ≠ 0)
    (hE3 : ∀ y, h y = ρ (ρ y) → y ∈ fourLine ρ e) (G : W → ℕ) :
    ∑ x ∈ movingBase ρ h P, G (x + h x + h (h x)) =
      ∑ α ∈ univ.filter (fun y : W => h y = y ∧ y ≠ 0), 3 * (partClass ρ h P α e).card * G α := by
  have hmaps : ∀ x ∈ movingBase ρ h P,
      x + h x + h (h x) ∈ univ.filter (fun y : W => h y = y ∧ y ≠ 0) := by
    intro x hx
    exact mem_filter.2 ⟨mem_univ _, map_eigenPart_one h hh3 x, (mem_filter.1 hx).2.1⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun α _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, smul_eq_mul]
  rw [card_filter_movingBase_eq ρ h hρ hhρ hh3 hinv he0 hE3 α]

/-- A moved point has moved multiples: the parts of ρ z vanish exactly when those of z do. -/
theorem eigenParts_ne_zero_rho_iff (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (z : W) :
    (ρ z + h (ρ z) + h (h (ρ z)) ≠ 0 ∧ ρ z + ρ (h (ρ z)) + ρ (ρ (h (h (ρ z)))) ≠ 0) ↔
      (z + h z + h (h z) ≠ 0 ∧ z + ρ (h z) + ρ (ρ (h (h z))) ≠ 0) := by
  obtain ⟨e1, e2⟩ := eigenParts_map_rho ρ h hhρ z
  rw [e1, e2]
  have hρ0 : ∀ w : W, ρ w ≠ 0 ↔ w ≠ 0 := fun w =>
    ⟨fun hw h0 => hw (by rw [h0, map_zero]), fun hw h0 => hw (eq_zero_of_rho_eq_zero ρ hρ h0)⟩
  rw [hρ0, hρ0]

open Classical in
/-- The moved base vectors are the nonzero base vectors of the moved points. -/
theorem movingBase_eq_erase [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (P : Finset W) :
    movingBase ρ h P = (pointBase ρ (P.filter fun p => p + h p + h (h p) ≠ 0 ∧
      p + ρ (h p) + ρ (ρ (h (h p))) ≠ 0)).erase 0 := by
  have hmov : ∀ p z : W, p ≠ 0 → z ∈ fourLine ρ p → z ≠ 0 →
      ((z + h z + h (h z) ≠ 0 ∧ z + ρ (h z) + ρ (ρ (h (h z))) ≠ 0) ↔
        (p + h p + h (h p) ≠ 0 ∧ p + ρ (h p) + ρ (ρ (h (h p))) ≠ 0)) := by
    intro p z _ hz hz0
    rcases eq_or_eq_or_eq_of_mem_fourLine ρ hρ hz hz0 with rfl | rfl | rfl
    · exact Iff.rfl
    · exact eigenParts_ne_zero_rho_iff ρ h hρ hhρ p
    · rw [eigenParts_ne_zero_rho_iff ρ h hρ hhρ (ρ p), eigenParts_ne_zero_rho_iff ρ h hρ hhρ p]
  ext x
  rw [mem_erase, movingBase, mem_filter]
  constructor
  · rintro ⟨hxX, ha, hc⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply ha
      simp
    obtain ⟨p, hp, hxp⟩ := exists_of_mem_pointBase ρ hxX hx0
    have hp0 : p ≠ 0 := by
      rintro rfl
      apply hx0
      have := Submodule.mem_span_pair.1 hxp
      obtain ⟨s, t, hst⟩ := this
      rw [← hst, map_zero, smul_zero, smul_zero, add_zero]
    refine ⟨hx0, mem_pointBase_of_mem ρ (mem_filter.2 ⟨hp, (hmov p x hp0 hxp hx0).1 ⟨ha, hc⟩⟩)
      hxp⟩
  · rintro ⟨hx0, hx⟩
    obtain ⟨p, hp, hxp⟩ := exists_of_mem_pointBase ρ hx hx0
    obtain ⟨hpP, hpm⟩ := mem_filter.1 hp
    have hp0 : p ≠ 0 := by
      rintro rfl
      apply hpm.1
      simp
    exact ⟨mem_pointBase_of_mem ρ hpP hxp, (hmov p x hp0 hxp hx0).2 hpm⟩

open Classical in
/-- The moved base vectors in a ρ-closed V number 3 |moved points in V|. -/
theorem card_filter_movingBase_mem [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) (hhρ : ∀ x, h (ρ x) = ρ (h x)) {P : Finset W}
    (hP0 : (0 : W) ∉ P) (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) :
    ((movingBase ρ h P).filter fun x => x ∈ V).card =
      3 * ((P.filter fun p => p + h p + h (h p) ≠ 0 ∧
        p + ρ (h p) + ρ (ρ (h (h p))) ≠ 0).filter fun p => p ∈ V).card := by
  rw [movingBase_eq_erase ρ h hρ hhρ P, filter_erase, card_erase_of_mem
    (mem_filter.2 ⟨by rw [pointBase]; exact mem_insert_self _ _, V.zero_mem⟩),
    card_filter_pointBase_mem ρ hρ (fun h0 => hP0 (mem_filter.1 h0).1)
      (fun p hp q hq hpq => hPdist p (mem_filter.1 hp).1 q (mem_filter.1 hq).1 hpq) V hV]
  simp

/-- A finite set with a fixed-point-free map g of order three has size divisible by three. -/
theorem three_dvd_card_of_free {α : Type*} (g : α → α)
    (hg3 : ∀ x, g (g (g x)) = x) (S : Finset α) (hS : ∀ x ∈ S, g x ∈ S)
    (hfree : ∀ x ∈ S, g x ≠ x) : 3 ∣ S.card := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have hgx := hS x hx
    have hggx := hS _ hgx
    have n1 : g x ≠ x := hfree x hx
    have n2 : g (g x) ≠ g x := hfree _ hgx
    have n3 : x ≠ g (g x) := by
      have := hfree _ hggx
      rwa [hg3] at this
    set T := S \ {x, g x, g (g x)} with hT
    have hsub : ({x, g x, g (g x)} : Finset α) ⊆ S := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hx
      · exact hgx
      · exact hggx
    have hc3 : ({x, g x, g (g x)} : Finset α).card = 3 := by
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact
        ⟨n1.symm, n3⟩), card_pair n2.symm]
    have hTc : T.card + 3 = S.card := by
      rw [hT, card_sdiff_of_subset hsub, hc3]
      have := card_le_card hsub
      rw [hc3] at this
      omega
    have hTS : T ⊂ S := by
      refine ssubset_of_subset_of_ne sdiff_subset fun e => ?_
      have hxT : x ∈ T := e ▸ hx
      rw [hT, mem_sdiff] at hxT
      exact hxT.2 (mem_insert_self _ _)
    have hTg : ∀ z ∈ T, g z ∈ T := by
      intro z hz
      rw [hT, mem_sdiff] at hz ⊢
      refine ⟨hS z hz.1, fun hm => hz.2 ?_⟩
      simp only [mem_insert, mem_singleton] at hm ⊢
      rcases hm with e | e | e
      · right
        right
        rw [← hg3 z, e]
      · left
        rw [← hg3 z, e, hg3]
      · right
        left
        rw [← hg3 z, e, hg3]
    have := ih T hTS hTg fun z hz => hfree z (sdiff_subset hz)
    omega

/-- A ρ-closed V with 4 vectors is the line of any of its nonzero vectors. -/
theorem fourLine_eq_of_natCard [Finite W] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) (hV4 : Nat.card V = 4) {e : W}
    (he0 : e ≠ 0) (heV : e ∈ V) : fourLine ρ e = V := by
  apply Submodule.eq_of_le_of_finrank_eq (fourLine_le ρ hV heV)
  have h1 := natCard_submodule_eq_two_pow (fourLine ρ e)
  have h2 := natCard_submodule_eq_two_pow V
  rw [natCard_fourLine_eq_four ρ hρ he0] at h1
  rw [hV4] at h2
  exact Nat.pow_right_injective le_rfl (h1.symm.trans h2)

open Classical in
/-- Every point of a cap preserved by h is moved or an eigenvector of exactly one eigenvalue, so
|P ∩ V| splits into four counts. -/
theorem card_filter_split [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x) {P : Finset W}
    (hP0 : (0 : W) ∉ P)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q) (V : Submodule (ZMod 2) W) :
    (P.filter fun p => p ∈ V).card =
      ((P.filter fun p => p + h p + h (h p) ≠ 0 ∧ p + ρ (h p) + ρ (ρ (h (h p))) ≠ 0).filter
        fun p => p ∈ V).card + ((P.filter fun p => h p = p).filter fun p => p ∈ V).card +
        ((P.filter fun p => h p = ρ p).filter fun p => p ∈ V).card +
        ((P.filter fun p => h p = ρ (ρ p)).filter fun p => p ∈ V).card := by
  have h3 := rho_rho_rho ρ hρ
  have one : ∀ p ∈ P, ((if p + h p + h (h p) ≠ 0 ∧ p + ρ (h p) + ρ (ρ (h (h p))) ≠ 0 then 1
      else 0) + (if h p = p then 1 else 0) + (if h p = ρ p then 1 else 0) +
      (if h p = ρ (ρ p) then 1 else 0) : ℕ) = 1 := by
    intro p hp
    have hp0 : p ≠ 0 := fun h0 => hP0 (h0 ▸ hp)
    have x12 : h p = p → h p ≠ ρ p := fun e1 e2 =>
      hp0 (eq_zero_of_rho_eq_self ρ hρ (e2.symm.trans e1))
    have x13 : h p = p → h p ≠ ρ (ρ p) := by
      intro e1 e3
      apply hp0
      apply eq_zero_of_rho_eq_self ρ hρ
      have e : ρ (ρ p) = p := e3.symm.trans e1
      calc ρ p = ρ (ρ (ρ p)) := by rw [e]
        _ = p := h3 p
    have x23 : h p = ρ p → h p ≠ ρ (ρ p) := fun e2 e3 =>
      hp0 (eq_zero_of_rho_eq_self ρ hρ (eq_of_rho_eq ρ hρ (e3.symm.trans e2)))
    have m1 : h p = p → ¬ (p + h p + h (h p) ≠ 0 ∧ p + ρ (h p) + ρ (ρ (h (h p))) ≠ 0) :=
      fun e m => m.2 ((eigenParts_of_eigen ρ h hρ hhρ).1 e).2
    have m2 : h p = ρ p → ¬ (p + h p + h (h p) ≠ 0 ∧ p + ρ (h p) + ρ (ρ (h (h p))) ≠ 0) :=
      fun e m => m.1 ((eigenParts_of_eigen ρ h hρ hhρ).2.1 e).1
    have m3 : h p = ρ (ρ p) →
        ¬ (p + h p + h (h p) ≠ 0 ∧ p + ρ (h p) + ρ (ρ (h (h p))) ≠ 0) :=
      fun e m => m.1 ((eigenParts_of_eigen ρ h hρ hhρ).2.2 e).1
    rcases eigen_or_eigenParts_ne_zero_of_mem_pointBase ρ h hρ hhρ hh3 hP0 hPcap hinv
      (mem_pointBase_of_mem ρ hp (mem_fourLine_self ρ p)) hp0 with e | e | e | m
    · rw [if_neg (m1 e), if_pos e, if_neg (x12 e), if_neg (x13 e)]
    · rw [if_neg (m2 e), if_neg (fun e1 => x12 e1 e), if_pos e, if_neg (x23 e)]
    · rw [if_neg (m3 e), if_neg (fun e1 => x13 e1 e), if_neg (fun e2 => x23 e2 e), if_pos e]
    · rw [if_pos m, if_neg (fun e1 => m1 e1 m), if_neg (fun e2 => m2 e2 m),
        if_neg (fun e3 => m3 e3 m)]
  simp only [filter_filter, card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  by_cases hV : p ∈ V
  · simp only [hV, and_true, if_true]
    exact (one p hp).symm
  · simp only [hV, and_false, if_false]

open Classical in
/-- Representations bound secant pairs: vectors x of X_P \ 0 with x + Q ∈ X_P \ 0 inject into the
ordered secant pairs through Q ∉ X_P. -/
theorem card_le_card_secantPairs [DecidableEq W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p) {Q : W} (hQX : Q ∉ pointBase ρ P)
    (T : Finset W)
    (hT : ∀ x ∈ T, x ∈ pointBase ρ P ∧ x ≠ 0 ∧ x + Q ∈ pointBase ρ P ∧ x + Q ≠ 0) :
    T.card ≤ (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card := by
  have hsum : ∀ x : W, x + (x + Q) = Q := fun x => by
    rw [← add_assoc, add_self_zmod_two, zero_add]
  choose! f hf using fun x (hx : x ∈ T) =>
    exists_of_mem_pointBase ρ (hT x hx).1 (hT x hx).2.1
  choose! g hg using fun x (hx : x ∈ T) =>
    exists_of_mem_pointBase ρ (hT x hx).2.2.1 (hT x hx).2.2.2
  have hne : ∀ x ∈ T, f x ≠ g x := by
    intro x hx e
    apply hQX
    have h1 := (fourLine ρ (f x)).add_mem (hf x hx).2 (e ▸ (hg x hx).2)
    rw [hsum] at h1
    exact mem_pointBase_of_mem ρ (hf x hx).1 h1
  refine card_le_card_of_injOn (fun x => (f x, g x)) ?_ ?_
  · intro x hx
    refine mem_filter.2 ⟨mem_offDiag.2 ⟨(hf x hx).1, (hg x hx).1, hne x hx⟩, ?_⟩
    have := Submodule.add_mem_sup (hf x hx).2 (hg x hx).2
    rwa [hsum] at this
  · intro x hx x' hx' e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have hxf' := (hf x' hx').2
    have hxg' := (hg x' hx').2
    rw [← e1] at hxf'
    rw [← e2] at hxg'
    have hbot := fourLine_inf_eq_bot ρ hρ (hPdist _ (hf x hx).1 _ (hg x hx).1 (hne x hx))
    have h1 : x + x' ∈ fourLine ρ (f x) := (fourLine ρ (f x)).add_mem (hf x hx).2 hxf'
    have h2 : x + x' ∈ fourLine ρ (g x) := by
      have := (fourLine ρ (g x)).add_mem (hg x hx).2 hxg'
      rwa [add_add_add_comm, add_self_zmod_two, add_zero] at this
    have hm : x + x' ∈ fourLine ρ (f x) ⊓ fourLine ρ (g x) := Submodule.mem_inf.2 ⟨h1, h2⟩
    rw [hbot, Submodule.mem_bot] at hm
    exact eq_of_add_eq_zero_of_two hm

/-- Submodules meeting in 0: |A ⊔ B| = |A| |B|. -/
theorem natCard_sup_of_inf_eq_bot [Finite W] {A B : Submodule (ZMod 2) W} (hAB : A ⊓ B = ⊥) :
    Nat.card ↥(A ⊔ B) = Nat.card A * Nat.card B := by
  rw [natCard_submodule_eq_two_pow, natCard_submodule_eq_two_pow A,
    natCard_submodule_eq_two_pow B, finrank_sup_of_inf_eq_bot hAB, pow_add]

open Classical in
/-- A cap meets a ρ-closed V with 16 vectors (a line) in at most two points. -/
theorem card_filter_mem_le_two [Finite W] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) (hV16 : Nat.card V = 16) :
    (P.filter fun p => p ∈ V).card ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.1 hlt
  obtain ⟨hpP, hpV⟩ := mem_filter.1 hp
  obtain ⟨hqP, hqV⟩ := mem_filter.1 hq
  obtain ⟨hrP, hrV⟩ := mem_filter.1 hr
  rcases eq_or_eq_of_mem_line ρ hρ hP0 hPdist hPcap V hV hV16 hpP hqP hrP hpV hqV hrV hpq
    with k | k
  · exact hpr k.symm
  · exact hqr k.symm

open Classical in
/-- A cap meets a ρ-closed V with 4 vectors (a point) at most once. -/
theorem card_filter_mem_le_one [Finite W] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P) (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) (hV4 : Nat.card V = 4) :
    (P.filter fun p => p ∈ V).card ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 hlt
  obtain ⟨hpP, hpV⟩ := mem_filter.1 hp
  obtain ⟨hqP, hqV⟩ := mem_filter.1 hq
  have hp0 : p ≠ 0 := fun h0 => hP0 (h0 ▸ hpP)
  have k := fourLine_eq_of_natCard ρ hρ V hV hV4 hp0 hpV
  apply hPdist p hpP q hqP hpq
  rw [k]
  exact hqV

open Classical in
/-- The vectors of a ρ-closed V off X_P: |V \ X_P| + 3 |P ∩ V| + 1 = |V|. -/
theorem card_filter_not_mem_pointBase [Fintype W] [DecidableEq W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) :
    (univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P).card +
      (3 * (P.filter fun p => p ∈ V).card + 1) = Nat.card V := by
  have k1 : (univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P) =
      (univ.filter fun Q : W => Q ∈ V).filter fun Q => Q ∉ pointBase ρ P := by
    rw [filter_filter]
  have k2 : (pointBase ρ P).filter (fun x => x ∈ V) =
      (univ.filter fun Q : W => Q ∈ V).filter fun Q => ¬ (Q ∉ pointBase ρ P) := by
    ext Q
    simp only [mem_filter, mem_univ, true_and, not_not]
    exact and_comm
  rw [← card_filter_pointBase_mem ρ hρ hP0 hPdist V hV, ← card_filter_mem_eq_natCard V, k1, k2,
    card_filter_add_card_filter_not]

open Classical in
/-- The base vectors in E₁ + E_ω are those of the fixed points and of the points of E_ω. -/
theorem card_filter_mem_sup_eigen (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q)
    (E1 E2 : Submodule (ZMod 2) W) (hE1 : ∀ y, y ∈ E1 ↔ h y = y)
    (hE2 : ∀ y, y ∈ E2 ↔ h y = ρ y) :
    (P.filter fun p => p ∈ E1 ⊔ E2).card =
      (P.filter fun p => p ∈ E1).card + (P.filter fun p => p ∈ E2).card := by
  classical
  have hc : ∀ y ∈ E1 ⊔ E2, y + ρ (h y) + ρ (ρ (h (h y))) = 0 := by
    intro y hy
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hy
    rw [(eigenParts_add ρ h u w).2, ((eigenParts_of_eigen ρ h hρ hhρ).1 ((hE1 u).1 hu)).2,
      ((eigenParts_of_eigen ρ h hρ hhρ).2.1 ((hE2 w).1 hw)).2, add_zero]
  have hsplit := card_filter_split ρ h hρ hhρ hh3 hP0 hPcap hinv (E1 ⊔ E2)
  have k0 : ((P.filter fun p => p + h p + h (h p) ≠ 0 ∧ p + ρ (h p) + ρ (ρ (h (h p))) ≠ 0).filter
      fun p => p ∈ E1 ⊔ E2) = ∅ :=
    filter_eq_empty_iff.2 fun p hp hpV => (mem_filter.1 hp).2.2 (hc p hpV)
  have k1 : ((P.filter fun p => h p = p).filter fun p => p ∈ E1 ⊔ E2) =
      P.filter fun p => p ∈ E1 := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hp, hpe⟩, -⟩
      exact ⟨hp, (hE1 p).2 hpe⟩
    · rintro ⟨hp, hpE⟩
      exact ⟨⟨hp, (hE1 p).1 hpE⟩, Submodule.mem_sup_left hpE⟩
  have k2 : ((P.filter fun p => h p = ρ p).filter fun p => p ∈ E1 ⊔ E2) =
      P.filter fun p => p ∈ E2 := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hp, hpe⟩, -⟩
      exact ⟨hp, (hE2 p).2 hpe⟩
    · rintro ⟨hp, hpE⟩
      exact ⟨⟨hp, (hE2 p).1 hpE⟩, Submodule.mem_sup_right hpE⟩
  have k3 : ((P.filter fun p => h p = ρ (ρ p)).filter fun p => p ∈ E1 ⊔ E2) = ∅ := by
    refine filter_eq_empty_iff.2 fun p hp hpV => ?_
    obtain ⟨hpP, hpe⟩ := mem_filter.1 hp
    have k := hc p hpV
    rw [((eigenParts_of_eigen ρ h hρ hhρ).2.2 hpe).2] at k
    exact hP0 (k ▸ hpP)
  rw [hsplit, k0, k1, k2, k3, card_empty, zero_add, add_zero]

open Classical in
/-- Moved base vectors with a-part on the line of α: their number is 9 |class (α, e)|. -/
theorem card_filter_movingBase_fourLine [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    {P : Finset W} (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q) {e : W} (he0 : e ≠ 0)
    (hE3 : ∀ y, h y = ρ (ρ y) → y ∈ fourLine ρ e) {α : W} (hα0 : α ≠ 0) :
    ((movingBase ρ h P).filter fun x => x + h x + h (h x) ∈ fourLine ρ α).card =
      9 * (partClass ρ h P α e).card := by
  have h3 := rho_rho_rho ρ hρ
  have hN : ∀ β, (partClass ρ h P (ρ β) e).card = (partClass ρ h P β e).card := by
    intro β
    have k1 := card_partClass_rho ρ h hρ hhρ hinv β e
    have k2 := card_partClass_map ρ h hρ hhρ hh3 hinv (ρ β) (ρ e)
    rw [h3] at k2
    rw [k2, k1]
  have hfib : ∀ β ∈ fourLine ρ α, (((movingBase ρ h P).filter
      fun x => x + h x + h (h x) ∈ fourLine ρ α).filter
        fun x => x + h x + h (h x) = β).card = 3 * (partClass ρ h P β e).card := by
    intro β hβ
    rw [← card_filter_movingBase_eq ρ h hρ hhρ hh3 hinv he0 hE3 β, filter_filter]
    congr 1
    refine filter_congr fun x _ => ⟨fun k => k.2, fun k => ⟨?_, k⟩⟩
    rw [k]
    exact hβ
  have hmaps : ∀ x ∈ (movingBase ρ h P).filter (fun x => x + h x + h (h x) ∈ fourLine ρ α),
      x + h x + h (h x) ∈ ({α, ρ α, ρ (ρ α)} : Finset W) := by
    intro x hx
    obtain ⟨hxM, hxa⟩ := mem_filter.1 hx
    have ha := (mem_filter.1 hxM).2.1
    simp only [mem_insert, mem_singleton]
    exact eq_or_eq_or_eq_of_mem_fourLine ρ hρ hxa ha
  have n1 : α ≠ ρ α := fun h0 => hα0 (eq_zero_of_rho_eq_self ρ hρ h0.symm)
  have n2 : α ≠ ρ (ρ α) := by
    intro h0
    apply hα0
    apply eq_zero_of_rho_eq_self ρ hρ
    calc ρ α = ρ (ρ (ρ α)) := by rw [← h0]
      _ = α := h3 α
  have n3 : ρ α ≠ ρ (ρ α) := fun h0 => n1 (eq_of_rho_eq ρ hρ h0)
  rw [card_eq_sum_card_fiberwise hmaps,
    sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1, n2⟩),
    sum_insert (by simp only [mem_singleton]; exact n3), sum_singleton]
  change (((movingBase ρ h P).filter fun x => x + h x + h (h x) ∈ fourLine ρ α).filter
      fun x => x + h x + h (h x) = α).card +
    ((((movingBase ρ h P).filter fun x => x + h x + h (h x) ∈ fourLine ρ α).filter
      fun x => x + h x + h (h x) = ρ α).card +
    (((movingBase ρ h P).filter fun x => x + h x + h (h x) ∈ fourLine ρ α).filter
      fun x => x + h x + h (h x) = ρ (ρ α)).card) = _
  rw [hfib α (mem_fourLine_self ρ α), hfib (ρ α) (map_mem_fourLine ρ α),
    hfib (ρ (ρ α)) (map_mem_fourLine_of_mem ρ hρ (map_mem_fourLine ρ α))]
  simp only [hN]
  ring

/-- ρ and h preserve the moved base vectors. -/
theorem map_mem_movingBase [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    {P : Finset W} (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q) {x : W}
    (hx : x ∈ movingBase ρ h P) : ρ x ∈ movingBase ρ h P ∧ h x ∈ movingBase ρ h P := by
  obtain ⟨hxX, ha, hc⟩ := mem_filter.1 hx
  have hX := map_mem_pointBase ρ h hρ hhρ hinv hxX
  have hρ0 : ∀ z : W, z ≠ 0 → ρ z ≠ 0 := fun z hz h0 => hz (eq_zero_of_rho_eq_zero ρ hρ h0)
  obtain ⟨e1, e2⟩ := eigenParts_map_h ρ h hρ hh3 x
  refine ⟨mem_filter.2 ⟨hX.1, (eigenParts_ne_zero_rho_iff ρ h hρ hhρ x).2 ⟨ha, hc⟩⟩,
    mem_filter.2 ⟨hX.2, ?_, ?_⟩⟩
  · rw [e1]
    exact ha
  · rw [e2]
    exact hρ0 _ (hρ0 _ hc)

open Classical in
/-- ψ = ρ h acts without fixed points on the moved base vectors with c-part e, so their number is
divisible by 3. -/
theorem three_dvd_card_filter_movingBase [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    {P : Finset W} (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q) (e : W) :
    3 ∣ ((movingBase ρ h P).filter fun x => x + ρ (h x) + ρ (ρ (h (h x))) = e).card := by
  have h3 := rho_rho_rho ρ hρ
  refine three_dvd_card_of_free (fun x => ρ (h x)) (fun x => by simp only [hhρ, hh3, h3]) _
    ?_ ?_
  · intro x hx
    obtain ⟨hxM, hxe⟩ := mem_filter.1 hx
    show ρ (h x) ∈ _
    refine mem_filter.2 ⟨(map_mem_movingBase ρ h hρ hhρ hh3 hinv
      (map_mem_movingBase ρ h hρ hhρ hh3 hinv hxM).2).1, ?_⟩
    rw [(eigenParts_map_rho ρ h hhρ (h x)).2, (eigenParts_map_h ρ h hρ hh3 x).2, h3]
    exact hxe
  · intro x hx heq
    have heq' : ρ (h x) = x := heq
    obtain ⟨hxM, -⟩ := mem_filter.1 hx
    have ha := (mem_filter.1 hxM).2.1
    have k : ρ (h x) + h (ρ (h x)) + h (h (ρ (h x))) = x + h x + h (h x) := by rw [heq']
    rw [(eigenParts_map_rho ρ h hhρ (h x)).1, (eigenParts_map_h ρ h hρ hh3 x).1] at k
    exact ha (eq_zero_of_rho_eq_self ρ hρ k)

open Classical in
/-- Eight secant pairs: on a 2-saturated cap preserved by h with two points p ≠ q on the ω-line
E_ω, a vector Q of E_ω off X_P has the six moved representations and the two from p and q. -/
theorem eight_le_card_secantPairs [Finite W] [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    (E2 : Submodule (ZMod 2) W) (hE2 : ∀ y, y ∈ E2 ↔ h y = ρ y) (hE2c : Nat.card E2 = 16)
    {p q : W} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) (hpE : p ∈ E2) (hqE : q ∈ E2)
    {Q : W} (hQ : h Q = ρ Q) (hQX : Q ∉ pointBase ρ P) :
    8 ≤ (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card := by
  have hE2ρ : ∀ v ∈ E2, ρ v ∈ E2 := fun v hv => (hE2 _).2 (by rw [hhρ, (hE2 v).1 hv])
  have hX0 : (0 : W) ∈ pointBase ρ P := by
    rw [pointBase]
    exact mem_insert_self _ _
  have hQ0 : Q ≠ 0 := fun h0 => hQX (h0 ▸ hX0)
  have hp0 : p ≠ 0 := fun h0 => hP0 (h0 ▸ hp)
  have hq0 : q ≠ 0 := fun h0 => hP0 (h0 ▸ hq)
  have hline := sup_fourLine_eq_of_natCard ρ hρ E2 hE2ρ hE2c hp0 hq0 hpE hqE
    (hPdist p hp q hq hpq)
  have hQE : Q ∈ fourLine ρ p ⊔ fourLine ρ q := by
    rw [hline]
    exact (hE2 Q).2 hQ
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hQE
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_add] at huv
    exact hQX (mem_pointBase_of_mem ρ hq (huv ▸ hv))
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [add_zero] at huv
    exact hQX (mem_pointBase_of_mem ρ hp (huv ▸ hu))
  have huX := mem_pointBase_of_mem ρ hp hu
  have hvX := mem_pointBase_of_mem ρ hq hv
  have huQ : u + Q = v := by rw [← huv, ← add_assoc, add_self_zmod_two, zero_add]
  have hvQ : v + Q = u := by rw [← huv, add_comm u v, ← add_assoc, add_self_zmod_two, zero_add]
  have huM : u ∉ movingBase ρ h P := fun hm => (mem_filter.1 hm).2.1
    ((eigenParts_of_eigen ρ h hρ hhρ).2.1 ((hE2 u).1 (fourLine_le ρ hE2ρ hpE hu))).1
  have hvM : v ∉ movingBase ρ h P := fun hm => (mem_filter.1 hm).2.1
    ((eigenParts_of_eigen ρ h hρ hhρ).2.1 ((hE2 v).1 (fourLine_le ρ hE2ρ hqE hv))).1
  have huv' : u ≠ v := by
    intro k
    apply hQ0
    rw [← huv, k, add_self_zmod_two]
  have h6 := six_le_card_filter_add_mem_movingBase ρ h hρ hhρ hh3 hP0 hPdist hPcap hinv hsat
    E2 hE2 hE2c hQ hQX
  have hMX : ∀ x ∈ movingBase ρ h P, x ∈ pointBase ρ P ∧ x ≠ 0 := by
    intro x hx
    refine ⟨(mem_filter.1 hx).1, ?_⟩
    rintro rfl
    apply (mem_filter.1 hx).2.1
    simp
  have hvT : v ∉ (movingBase ρ h P).filter fun x => x + Q ∈ movingBase ρ h P :=
    fun hm => hvM (mem_filter.1 hm).1
  have huT : u ∉ insert v ((movingBase ρ h P).filter fun x => x + Q ∈ movingBase ρ h P) := by
    rw [mem_insert, not_or]
    exact ⟨huv', fun hm => huM (mem_filter.1 hm).1⟩
  refine le_trans ?_ (card_le_card_secantPairs ρ hρ hPdist hQX (insert u (insert v
    ((movingBase ρ h P).filter fun x => x + Q ∈ movingBase ρ h P))) ?_)
  · rw [card_insert_of_notMem huT, card_insert_of_notMem hvT]
    omega
  · intro x hx
    rw [mem_insert, mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨huX, hu0, by rw [huQ]; exact hvX, by rw [huQ]; exact hv0⟩
    · exact ⟨hvX, hv0, by rw [hvQ]; exact huX, by rw [hvQ]; exact hu0⟩
    · obtain ⟨hxM, hxQ⟩ := mem_filter.1 hx
      exact ⟨(hMX x hxM).1, (hMX x hxM).2, (hMX _ hxQ).1, (hMX _ hxQ).2⟩

open Classical in
/-- Solid count: for α ≠ 0 fixed by h, V = ⟨α⟩ + E_ω + E_(ω²) is ρ-closed with 256 vectors, x ∈ V
exactly when a x ∈ ⟨α⟩, and |P ∩ V| = 3 |class (α, e)| + |P ∩ E_ω| + |P ∩ E_(ω²)| + [α ∈ X_P];
so 1 ≤ |P ∩ V| ≤ 10 bounds the class. -/
theorem card_partClass_bounds_of_solid [Fintype W] [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    (hW : Fintype.card W = 1024) (hP22 : P.card = 22)
    (E1 E2 E3 : Submodule (ZMod 2) W) (hE1 : ∀ y, y ∈ E1 ↔ h y = y)
    (hE2 : ∀ y, y ∈ E2 ↔ h y = ρ y) (hE3 : ∀ y, y ∈ E3 ↔ h y = ρ (ρ y))
    (hE2c : Nat.card E2 = 16) (hE3c : Nat.card E3 = 4) {e : W} (he0 : e ≠ 0)
    (hE3' : ∀ y, h y = ρ (ρ y) → y ∈ fourLine ρ e) {α : W} (hα : h α = α) (hα0 : α ≠ 0) :
    3 * (partClass ρ h P α e).card + (P.filter fun p => p ∈ E2).card +
        (P.filter fun p => p ∈ E3).card ≤ 10 ∧
      (α ∉ pointBase ρ P → 1 ≤ 3 * (partClass ρ h P α e).card +
        (P.filter fun p => p ∈ E2).card + (P.filter fun p => p ∈ E3).card) := by
  have : Finite W := Finite.of_fintype W
  have hE1ρ : ∀ v ∈ E1, ρ v ∈ E1 := fun v hv => (hE1 _).2 (by rw [hhρ, (hE1 v).1 hv])
  have hαE1 : fourLine ρ α ≤ E1 := fourLine_le ρ hE1ρ ((hE1 α).2 hα)
  have ha0 : ∀ y ∈ E2 ⊔ E3, y + h y + h (h y) = 0 := by
    intro y hy
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hy
    rw [(eigenParts_add ρ h u w).1, ((eigenParts_of_eigen ρ h hρ hhρ).2.1 ((hE2 u).1 hu)).1,
      ((eigenParts_of_eigen ρ h hρ hhρ).2.2 ((hE3 w).1 hw)).1, add_zero]
  have hau : ∀ u ∈ fourLine ρ α, u + h u + h (h u) = u := fun u hu =>
    ((eigenParts_of_eigen ρ h hρ hhρ).1 ((hE1 u).1 (hαE1 hu))).1
  obtain ⟨V, hVdef⟩ : ∃ V : Submodule (ZMod 2) W, V = fourLine ρ α ⊔ (E2 ⊔ E3) := ⟨_, rfl⟩
  have hmemV : ∀ x, x ∈ V ↔ x + h x + h (h x) ∈ fourLine ρ α := by
    intro x
    rw [hVdef]
    constructor
    · intro hx
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
      rw [(eigenParts_add ρ h u w).1, ha0 w hw, add_zero, hau u hu]
      exact hu
    · intro hx
      have hsum := eigenPart_sum ρ h hρ x
      rw [← hsum]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left hx) ?_) ?_
      · exact Submodule.mem_sup_right (Submodule.mem_sup_left
          ((hE2 _).2 (map_eigenPart_rho ρ h hρ hhρ hh3 x)))
      · exact Submodule.mem_sup_right (Submodule.mem_sup_right
          ((hE3 _).2 (map_eigenPart_rho_sq ρ h hρ hhρ hh3 x)))
  have hVρ : ∀ v ∈ V, ρ v ∈ V := by
    intro v hv
    rw [hmemV] at hv ⊢
    rw [(eigenParts_map_rho ρ h hhρ v).1]
    exact map_mem_fourLine_of_mem ρ hρ hv
  have hinf1 : E2 ⊓ E3 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_inf, hE2, hE3] at hy
    have k : ρ y = ρ (ρ y) := hy.1.symm.trans hy.2
    exact eq_zero_of_rho_eq_self ρ hρ (eq_of_rho_eq ρ hρ k).symm
  have hinf2 : fourLine ρ α ⊓ (E2 ⊔ E3) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_inf] at hy
    have k := ha0 y hy.2
    rwa [hau y hy.1] at k
  have hVc : Nat.card V = 256 := by
    rw [hVdef, natCard_sup_of_inf_eq_bot hinf2, natCard_sup_of_inf_eq_bot hinf1,
      natCard_fourLine_eq_four ρ hρ hα0, hE2c, hE3c]
  have hVW : 4 * Nat.card V = Fintype.card W := by rw [hVc, hW]
  obtain ⟨t1, t10⟩ := one_le_and_le_ten_of_hyperplane ρ hρ hP0 hPdist hPcap hsat hW hP22 V hVρ hVW
  have hsplit := card_filter_split ρ h hρ hhρ hh3 hP0 hPcap hinv V
  have k2 : ((P.filter fun p => h p = ρ p).filter fun p => p ∈ V) =
      P.filter fun p => p ∈ E2 := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hp, hpe⟩, -⟩
      exact ⟨hp, (hE2 p).2 hpe⟩
    · rintro ⟨hp, hpE⟩
      refine ⟨⟨hp, (hE2 p).1 hpE⟩, (hmemV p).2 ?_⟩
      rw [((eigenParts_of_eigen ρ h hρ hhρ).2.1 ((hE2 p).1 hpE)).1]
      exact (fourLine ρ α).zero_mem
  have k3 : ((P.filter fun p => h p = ρ (ρ p)).filter fun p => p ∈ V) =
      P.filter fun p => p ∈ E3 := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hp, hpe⟩, -⟩
      exact ⟨hp, (hE3 p).2 hpe⟩
    · rintro ⟨hp, hpE⟩
      refine ⟨⟨hp, (hE3 p).1 hpE⟩, (hmemV p).2 ?_⟩
      rw [((eigenParts_of_eigen ρ h hρ hhρ).2.2 ((hE3 p).1 hpE)).1]
      exact (fourLine ρ α).zero_mem
  have hM := card_filter_movingBase_mem ρ h hρ hhρ hP0 hPdist V hVρ
  have hMV : ((movingBase ρ h P).filter fun x => x ∈ V) =
      (movingBase ρ h P).filter fun x => x + h x + h (h x) ∈ fourLine ρ α :=
    filter_congr fun x _ => hmemV x
  rw [hMV, card_filter_movingBase_fourLine ρ h hρ hhρ hh3 hinv he0 hE3' hα0] at hM
  rw [k2, k3] at hsplit
  refine ⟨by omega, fun hαX => ?_⟩
  have k1 : ((P.filter fun p => h p = p).filter fun p => p ∈ V) = ∅ := by
    refine filter_eq_empty_iff.2 fun p hp hpV => hαX ?_
    obtain ⟨hpP, hpe⟩ := mem_filter.1 hp
    have hp0 : p ≠ 0 := fun h0 => hP0 (h0 ▸ hpP)
    rw [hmemV, ((eigenParts_of_eigen ρ h hρ hhρ).1 hpe).1] at hpV
    exact mem_pointBase_of_mem ρ hpP (mem_fourLine_of_mem ρ hρ hpV hp0)
  rw [k1, card_empty] at hsplit
  omega

open Classical in
/-- Eigen-point counts: for a 2-saturated 22-cap of PG(4,4) preserved by h of type (2,2,1), with
a_i = |P ∩ E_i|: a₁ + a₂ + a₃ ≡ 1 (mod 3), and (a₁, a₂, a₃) is neither (1,0,0) nor (2,1,1). The
layer law at the 15 - 3 a₂ vectors of E_ω off X_P gives 6 (15 - 3 a₂) ≤ 3 Σ N (N - 1) over the
fifteen α ∈ E₁ \ 0, and the solids ⟨α⟩ + E_ω + E_(ω²) cap N(α). -/
theorem eigenCounts_of_twoSaturated [Fintype W] (ρ h : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    (hW : Fintype.card W = 1024) (hP22 : P.card = 22)
    (E1 E2 E3 : Submodule (ZMod 2) W) (hE1 : ∀ y, y ∈ E1 ↔ h y = y)
    (hE2 : ∀ y, y ∈ E2 ↔ h y = ρ y) (hE3 : ∀ y, y ∈ E3 ↔ h y = ρ (ρ y))
    (hE1c : Nat.card E1 = 16) (hE2c : Nat.card E2 = 16) (hE3c : Nat.card E3 = 4) :
    ((P.filter fun p => p ∈ E1).card + (P.filter fun p => p ∈ E2).card +
        (P.filter fun p => p ∈ E3).card) % 3 = 1 ∧
      ¬ ((P.filter fun p => p ∈ E1).card = 1 ∧ (P.filter fun p => p ∈ E2).card = 0 ∧
        (P.filter fun p => p ∈ E3).card = 0) ∧
      ¬ ((P.filter fun p => p ∈ E1).card = 2 ∧ (P.filter fun p => p ∈ E2).card = 1 ∧
        (P.filter fun p => p ∈ E3).card = 1) := by
  classical
  have : Finite W := Finite.of_fintype W
  have hE1ρ : ∀ v ∈ E1, ρ v ∈ E1 := fun v hv => (hE1 _).2 (by rw [hhρ, (hE1 v).1 hv])
  have hE2ρ : ∀ v ∈ E2, ρ v ∈ E2 := fun v hv => (hE2 _).2 (by rw [hhρ, (hE2 v).1 hv])
  have hE3ρ : ∀ v ∈ E3, ρ v ∈ E3 := fun v hv => (hE3 _).2 (by rw [hhρ, (hE3 v).1 hv])
  obtain ⟨e, heE, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := E3) (by
    intro hb
    rw [hb, natCard_submodule_eq_two_pow, finrank_bot] at hE3c
    norm_num at hE3c)
  have hE3l := fourLine_eq_of_natCard ρ hρ E3 hE3ρ hE3c he0 heE
  have hE3' : ∀ y, h y = ρ (ρ y) → y ∈ fourLine ρ e := fun y hy => by
    rw [hE3l]
    exact (hE3 y).2 hy
  have hX0 : (0 : W) ∈ pointBase ρ P := by
    rw [pointBase]
    exact mem_insert_self _ _
  have htop : ∀ s : Finset W, (s.filter fun p => p ∈ (⊤ : Submodule (ZMod 2) W)) = s :=
    fun s => filter_true_of_mem fun _ _ => Submodule.mem_top
  have hP1 : (P.filter fun p => h p = p) = P.filter fun p => p ∈ E1 :=
    filter_congr fun p _ => (hE1 p).symm
  have hP2 : (P.filter fun p => h p = ρ p) = P.filter fun p => p ∈ E2 :=
    filter_congr fun p _ => (hE2 p).symm
  have hP3 : (P.filter fun p => h p = ρ (ρ p)) = P.filter fun p => p ∈ E3 :=
    filter_congr fun p _ => (hE3 p).symm
  have hsplit := card_filter_split ρ h hρ hhρ hh3 hP0 hPcap hinv ⊤
  simp only [htop] at hsplit
  rw [hP1, hP2, hP3] at hsplit
  have hM3 := card_filter_movingBase_mem ρ h hρ hhρ hP0 hPdist ⊤ (fun _ _ => Submodule.mem_top)
  simp only [htop] at hM3
  have hMN := sum_movingBase_eq ρ h hρ hhρ hh3 hinv he0 hE3' (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at hMN
  rw [← mul_sum] at hMN
  have hfmaps : ∀ x ∈ (movingBase ρ h P).filter (fun x => x + ρ (h x) + ρ (ρ (h (h x))) = e),
      x + h x + h (h x) ∈ univ.filter (fun y : W => h y = y ∧ y ≠ 0) := by
    intro x hx
    exact mem_filter.2 ⟨mem_univ _, map_eigenPart_one h hh3 x,
      (mem_filter.1 (mem_filter.1 hx).1).2.1⟩
  have hMe : ((movingBase ρ h P).filter fun x => x + ρ (h x) + ρ (ρ (h (h x))) = e).card =
      ∑ α ∈ univ.filter (fun y : W => h y = y ∧ y ≠ 0), (partClass ρ h P α e).card := by
    rw [card_eq_sum_card_fiberwise hfmaps]
    refine sum_congr rfl fun α _ => congrArg card ?_
    ext x
    rw [mem_partClass]
    simp only [mem_filter, movingBase]
    tauto
  have hdiv := three_dvd_card_filter_movingBase ρ h hρ hhρ hh3 hinv (P := P) e
  rw [hMe] at hdiv
  have hS6 : ∀ Q ∈ univ.filter (fun Q : W => h Q = ρ Q ∧ Q ∉ pointBase ρ P),
      6 ≤ ((movingBase ρ h P).filter fun x => x + Q ∈ movingBase ρ h P).card :=
    fun Q hQ => six_le_card_filter_add_mem_movingBase ρ h hρ hhρ hh3 hP0 hPdist hPcap hinv hsat
      E2 hE2 hE2c (mem_filter.1 hQ).2.1 (mem_filter.1 hQ).2.2
  have hlow := card_nsmul_le_sum _ _ 6 hS6
  have hup := sum_card_filter_add_mem_le ρ h hρ hhρ (P := P)
    (univ.filter fun Q : W => h Q = ρ Q ∧ Q ∉ pointBase ρ P)
    (fun Q hQ => ⟨(mem_filter.1 hQ).2.1, fun h0 => (mem_filter.1 hQ).2.2 (h0 ▸ hX0)⟩)
  have e1 : ∑ x ∈ movingBase ρ h P, ((partClass ρ h P (x + h x + h (h x))
      (x + ρ (h x) + ρ (ρ (h (h x))))).card - 1) =
      ∑ x ∈ movingBase ρ h P, ((partClass ρ h P (x + h x + h (h x)) e).card - 1) :=
    sum_congr rfl fun x hx => by
      rw [(card_partClass_eq_of_mem ρ h hρ hhρ hh3 hinv hE3' hx (x + h x + h (h x))).2]
  have e2 := sum_movingBase_eq ρ h hρ hhρ hh3 hinv he0 hE3'
    (fun α => (partClass ρ h P α e).card - 1)
  have hcoll := le_trans hlow (le_trans hup (le_of_eq (e1.trans e2)))
  simp only [smul_eq_mul] at hcoll
  have e3 : ∑ α ∈ univ.filter (fun y : W => h y = y ∧ y ≠ 0),
      3 * (partClass ρ h P α e).card * ((partClass ρ h P α e).card - 1) =
      3 * ∑ α ∈ univ.filter (fun y : W => h y = y ∧ y ≠ 0),
        (partClass ρ h P α e).card * ((partClass ρ h P α e).card - 1) := by
    rw [mul_sum]
    exact sum_congr rfl fun α _ => mul_assoc _ _ _
  rw [e3] at hcoll
  have hSeq : (univ.filter fun Q : W => h Q = ρ Q ∧ Q ∉ pointBase ρ P) =
      univ.filter fun Q : W => Q ∈ E2 ∧ Q ∉ pointBase ρ P :=
    filter_congr fun Q _ => by rw [hE2]
  rw [hSeq] at hcoll
  have hScard := card_filter_not_mem_pointBase ρ hρ hP0 hPdist E2 hE2ρ
  rw [hE2c] at hScard
  have hS1 : (univ.filter fun y : W => h y = y ∧ y ≠ 0) =
      (univ.filter fun y => y ∈ E1).erase 0 := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_erase, hE1]
    tauto
  have hS1c : (univ.filter fun y : W => h y = y ∧ y ≠ 0).card = 15 := by
    rw [hS1, card_erase_of_mem (mem_filter.2 ⟨mem_univ _, E1.zero_mem⟩),
      card_filter_mem_eq_natCard, hE1c]
  have hS1X : ((univ.filter fun y : W => h y = y ∧ y ≠ 0).filter fun y => y ∈ pointBase ρ P) =
      ((pointBase ρ P).filter fun x => x ∈ E1).erase 0 := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_erase, hE1]
    tauto
  have hS1Xc : (((univ.filter fun y : W => h y = y ∧ y ≠ 0).filter
      fun y => y ∈ pointBase ρ P)).card = 3 * (P.filter fun p => p ∈ E1).card := by
    rw [hS1X, card_erase_of_mem (mem_filter.2 ⟨hX0, E1.zero_mem⟩),
      card_filter_pointBase_mem ρ hρ hP0 hPdist E1 hE1ρ]
    omega
  have hsol : ∀ α ∈ univ.filter (fun y : W => h y = y ∧ y ≠ 0),
      3 * (partClass ρ h P α e).card + (P.filter fun p => p ∈ E2).card +
          (P.filter fun p => p ∈ E3).card ≤ 10 ∧
        (α ∉ pointBase ρ P → 1 ≤ 3 * (partClass ρ h P α e).card +
          (P.filter fun p => p ∈ E2).card + (P.filter fun p => p ∈ E3).card) :=
    fun α hα => card_partClass_bounds_of_solid ρ h hρ hhρ hh3 hP0 hPdist hPcap hinv hsat hW hP22
      E1 E2 E3 hE1 hE2 hE3 hE2c hE3c he0 hE3' (mem_filter.1 hα).2.1 (mem_filter.1 hα).2.2
  refine ⟨by omega, ?_, ?_⟩
  · rintro ⟨k1, k2, k3⟩
    have hineq : ∑ α ∈ univ.filter (fun y : W => h y = y ∧ y ≠ 0),
        ((partClass ρ h P α e).card * ((partClass ρ h P α e).card - 1) + 3) ≤
        ∑ α ∈ univ.filter (fun y : W => h y = y ∧ y ≠ 0),
          (3 * (partClass ρ h P α e).card + if α ∈ pointBase ρ P then 3 else 0) := by
      refine sum_le_sum fun α hα => ?_
      obtain ⟨b1, b2⟩ := hsol α hα
      rw [k2, k3] at b1 b2
      split_ifs with hX
      · generalize (partClass ρ h P α e).card = n at b1 ⊢
        have : n ≤ 3 := by omega
        interval_cases n <;> omega
      · have b3 := b2 hX
        generalize (partClass ρ h P α e).card = n at b1 b3 ⊢
        have : n ≤ 3 := by omega
        have : 1 ≤ n := by omega
        interval_cases n <;> omega
    simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_ite, ← mul_sum] at hineq
    rw [hS1c, hS1Xc, k1] at hineq
    omega
  · rintro ⟨k1, k2, k3⟩
    have hineq : ∑ α ∈ univ.filter (fun y : W => h y = y ∧ y ≠ 0),
        (partClass ρ h P α e).card * ((partClass ρ h P α e).card - 1) ≤
        ∑ α ∈ univ.filter (fun y : W => h y = y ∧ y ≠ 0), (partClass ρ h P α e).card := by
      refine sum_le_sum fun α hα => ?_
      obtain ⟨b1, -⟩ := hsol α hα
      rw [k2, k3] at b1
      generalize (partClass ρ h P α e).card = n at b1 ⊢
      have : n ≤ 2 := by omega
      interval_cases n <;> omega
    omega

open Classical in
/-- Excess at a solid V ⊇ E₁ + E₂: if V is ρ-closed with 4 |V| = |W| = 1024 and meets the 22-cap
in four points, two on each of the lines E₁, E₂ (meeting in 0), and every vector of E₁ ∪ E₂ off X_P
lies on eight ordered secant pairs, then 2-saturation fails: Σ_(Q ∈ V \ X_P) N₂(Q) = 1026 by the
hyperplane split, while the 243 vectors of V \ X_P carry 4 each and the 18 of E₁ ∪ E₂ four more. -/
theorem false_of_solid_excess [Fintype W] [DecidableEq W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    (hP22 : P.card = 22) (V E1 E2 : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V)
    (hVW : 4 * Nat.card V = Fintype.card W) (hW : Fintype.card W = 1024)
    (hE1ρ : ∀ v ∈ E1, ρ v ∈ E1) (hE2ρ : ∀ v ∈ E2, ρ v ∈ E2) (hE1V : E1 ≤ V) (hE2V : E2 ≤ V)
    (hE12 : E1 ⊓ E2 = ⊥) (hE1c : Nat.card E1 = 16) (hE2c : Nat.card E2 = 16)
    (hPV : (P.filter fun p => p ∈ V).card = 4) (hP1 : (P.filter fun p => p ∈ E1).card = 2)
    (hP2 : (P.filter fun p => p ∈ E2).card = 2)
    (h8 : ∀ Q, Q ∉ pointBase ρ P → (Q ∈ E1 ∨ Q ∈ E2) →
      8 ≤ (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card) : False := by
  have hX0 : (0 : W) ∈ pointBase ρ P := by
    rw [pointBase]
    exact mem_insert_self _ _
  have hall := sum_card_secantPairs_univ ρ hρ hP0 hPdist hPcap
  have hhyp := sum_card_secantPairs_hyperplane ρ hρ hP0 hPdist hPcap V hV hVW
  rw [hP22] at hall
  rw [hP22, hPV] at hhyp
  have f1 : ((univ.filter fun Q : W => Q ∉ pointBase ρ P).filter fun Q => Q ∈ V) =
      univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P := by
    rw [filter_filter]
    exact filter_congr fun Q _ => and_comm
  have f2 : ((univ.filter fun Q : W => Q ∉ pointBase ρ P).filter fun Q => ¬ Q ∈ V) =
      univ.filter fun Q : W => Q ∉ V ∧ Q ∉ pointBase ρ P := by
    rw [filter_filter]
    exact filter_congr fun Q _ => and_comm
  rw [← sum_filter_add_sum_filter_not (univ.filter fun Q : W => Q ∉ pointBase ρ P)
    (fun Q => Q ∈ V), f1, f2] at hall
  have hT := card_filter_not_mem_pointBase ρ hρ hP0 hPdist V hV
  have hT1 := card_filter_not_mem_pointBase ρ hρ hP0 hPdist E1 hE1ρ
  have hT2 := card_filter_not_mem_pointBase ρ hρ hP0 hPdist E2 hE2ρ
  rw [hPV] at hT
  rw [hP1, hE1c] at hT1
  rw [hP2, hE2c] at hT2
  have hsum4 : ∑ Q ∈ univ.filter (fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P),
      (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card =
      ∑ Q ∈ univ.filter (fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P), 4 +
      ∑ Q ∈ univ.filter (fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P),
        ((P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card - 4) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun Q hQ => ?_
    have := four_le_card_secantPairs_of_twoSaturated ρ hsat (mem_filter.1 hQ).2.2
    omega
  have hsub : (univ.filter fun Q : W => Q ∈ E1 ∧ Q ∉ pointBase ρ P) ∪
      (univ.filter fun Q : W => Q ∈ E2 ∧ Q ∉ pointBase ρ P) ⊆
      univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P := by
    intro Q hQ
    rw [mem_union, mem_filter, mem_filter] at hQ
    rw [mem_filter]
    rcases hQ with ⟨-, hQ1, hQX⟩ | ⟨-, hQ2, hQX⟩
    · exact ⟨mem_univ _, hE1V hQ1, hQX⟩
    · exact ⟨mem_univ _, hE2V hQ2, hQX⟩
  have hdisj : Disjoint (univ.filter fun Q : W => Q ∈ E1 ∧ Q ∉ pointBase ρ P)
      (univ.filter fun Q : W => Q ∈ E2 ∧ Q ∉ pointBase ρ P) := by
    rw [disjoint_left]
    intro Q hQ1 hQ2
    obtain ⟨-, hQ1, hQX⟩ := mem_filter.1 hQ1
    obtain ⟨-, hQ2, -⟩ := mem_filter.1 hQ2
    have hm : Q ∈ E1 ⊓ E2 := Submodule.mem_inf.2 ⟨hQ1, hQ2⟩
    rw [hE12, Submodule.mem_bot] at hm
    exact hQX (hm ▸ hX0)
  have hge := sum_le_sum_of_subset (f := fun Q =>
    (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card - 4) hsub
  rw [sum_union hdisj] at hge
  have hs1 := card_nsmul_le_sum (univ.filter fun Q : W => Q ∈ E1 ∧ Q ∉ pointBase ρ P)
    (fun Q => (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card - 4) 4
    (fun Q hQ => by
      have := h8 Q (mem_filter.1 hQ).2.2 (Or.inl (mem_filter.1 hQ).2.1)
      omega)
  have hs2 := card_nsmul_le_sum (univ.filter fun Q : W => Q ∈ E2 ∧ Q ∉ pointBase ρ P)
    (fun Q => (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card - 4) 4
    (fun Q hQ => by
      have := h8 Q (mem_filter.1 hQ).2.2 (Or.inr (mem_filter.1 hQ).2.1)
      omega)
  rw [sum_const, smul_eq_mul] at hsum4
  rw [smul_eq_mul] at hs1 hs2
  omega

open Classical in
/-- Type (2,2,1) is excluded: an F₄-linear h of order three of PG(4,4) whose eigenspaces of 1, ω,
ω² have 16, 16 and 4 vectors preserves no 2-saturated 22-cap. The mirror ρ h² exchanges E₁ and
E_ω, the counts a₁ + a₂ + a₃ ≡ 1 (mod 3) leave six triples, four fall to the layer law, (0,0,1)
to the empty solid E₁ + E_ω, and (2,2,0) to its excess. -/
theorem false_of_twoSaturated_of_eigen_card [Fintype W] [DecidableEq W] (ρ h : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    (hW : Fintype.card W = 1024) (hP22 : P.card = 22)
    (h1 : (univ.filter fun y : W => h y = y).card = 16)
    (h2 : (univ.filter fun y : W => h y = ρ y).card = 16)
    (h3 : (univ.filter fun y : W => h y = ρ (ρ y)).card = 4) : False := by
  have : Finite W := Finite.of_fintype W
  have hr3 := rho_rho_rho ρ hρ
  obtain ⟨E1, hE1⟩ : ∃ E : Submodule (ZMod 2) W, ∀ y, y ∈ E ↔ h y = y :=
    ⟨LinearMap.ker (h - LinearMap.id), fun y => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]⟩
  obtain ⟨E2, hE2⟩ : ∃ E : Submodule (ZMod 2) W, ∀ y, y ∈ E ↔ h y = ρ y :=
    ⟨LinearMap.ker (h - ρ), fun y => by rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]⟩
  obtain ⟨E3, hE3⟩ : ∃ E : Submodule (ZMod 2) W, ∀ y, y ∈ E ↔ h y = ρ (ρ y) :=
    ⟨LinearMap.ker (h - ρ ∘ₗ ρ), fun y => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]⟩
  have hE1c : Nat.card E1 = 16 := by
    rw [← card_filter_mem_eq_natCard, ← h1]
    exact congrArg card (filter_congr fun y _ => hE1 y)
  have hE2c : Nat.card E2 = 16 := by
    rw [← card_filter_mem_eq_natCard, ← h2]
    exact congrArg card (filter_congr fun y _ => hE2 y)
  have hE3c : Nat.card E3 = 4 := by
    rw [← card_filter_mem_eq_natCard, ← h3]
    exact congrArg card (filter_congr fun y _ => hE3 y)
  have hE1ρ : ∀ v ∈ E1, ρ v ∈ E1 := fun v hv => (hE1 _).2 (by rw [hhρ, (hE1 v).1 hv])
  have hE2ρ : ∀ v ∈ E2, ρ v ∈ E2 := fun v hv => (hE2 _).2 (by rw [hhρ, (hE2 v).1 hv])
  have hE3ρ : ∀ v ∈ E3, ρ v ∈ E3 := fun v hv => (hE3 _).2 (by rw [hhρ, (hE3 v).1 hv])
  have hh'ρ : ∀ x, (ρ ∘ₗ h ∘ₗ h) (ρ x) = ρ ((ρ ∘ₗ h ∘ₗ h) x) := by
    intro x
    simp only [LinearMap.comp_apply, hhρ]
  have hh'3 : ∀ x, (ρ ∘ₗ h ∘ₗ h) ((ρ ∘ₗ h ∘ₗ h) ((ρ ∘ₗ h ∘ₗ h) x)) = x := by
    intro x
    simp only [LinearMap.comp_apply, hhρ, hh3, hr3]
  have hinv' : ∀ p ∈ P, ∃ q ∈ P, (ρ ∘ₗ h ∘ₗ h) p ∈ fourLine ρ q := by
    intro p hp
    obtain ⟨q1, hq1, hpq1⟩ := hinv p hp
    obtain ⟨q2, hq2, hq12⟩ := hinv q1 hq1
    refine ⟨q2, hq2, ?_⟩
    simp only [LinearMap.comp_apply]
    exact map_mem_fourLine_of_mem ρ hρ (fourLine_le ρ (fun _ hy => map_mem_fourLine_of_mem ρ hρ hy)
      hq12 (map_mem_fourLine_map ρ h hhρ hpq1))
  have hE1' : ∀ y, y ∈ E2 ↔ (ρ ∘ₗ h ∘ₗ h) y = y := by
    intro y
    rw [hE2, LinearMap.comp_apply, LinearMap.comp_apply]
    constructor
    · intro hy
      rw [hy, hhρ, hy, hr3]
    · intro hy
      have k := congrArg h hy
      rw [hhρ, hh3] at k
      exact k.symm
  have hE2' : ∀ y, y ∈ E1 ↔ (ρ ∘ₗ h ∘ₗ h) y = ρ y := by
    intro y
    rw [hE1, LinearMap.comp_apply, LinearMap.comp_apply]
    constructor
    · intro hy
      rw [hy, hy]
    · intro hy
      have k := congrArg h (eq_of_rho_eq ρ hρ hy)
      rw [hh3] at k
      exact k.symm
  have hE3' : ∀ y, y ∈ E3 ↔ (ρ ∘ₗ h ∘ₗ h) y = ρ (ρ y) := by
    intro y
    rw [hE3, LinearMap.comp_apply, LinearMap.comp_apply]
    constructor
    · intro hy
      simp only [hy, hhρ, hr3]
    · intro hy
      have k := congrArg h (eq_of_rho_eq ρ hρ hy)
      rw [hh3, hhρ] at k
      have k2 := congrArg (fun z => ρ (ρ z)) k
      simp only [hr3] at k2
      exact k2.symm
  obtain ⟨c1, c2, c3⟩ := eigenCounts_of_twoSaturated ρ h hρ hhρ hh3 hP0 hPdist hPcap hinv hsat
    hW hP22 E1 E2 E3 hE1 hE2 hE3 hE1c hE2c hE3c
  obtain ⟨d1, d2, d3⟩ := eigenCounts_of_twoSaturated ρ (ρ ∘ₗ h ∘ₗ h) hρ hh'ρ hh'3 hP0 hPdist
    hPcap hinv' hsat hW hP22 E2 E1 E3 hE1' hE2' hE3' hE2c hE1c hE3c
  have b1 := card_filter_mem_le_two ρ hρ hP0 hPdist hPcap E1 hE1ρ hE1c
  have b2 := card_filter_mem_le_two ρ hρ hP0 hPdist hPcap E2 hE2ρ hE2c
  have b3 := card_filter_mem_le_one ρ hρ hP0 hPdist E3 hE3ρ hE3c
  have hE12 : E1 ⊓ E2 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_inf, hE1, hE2] at hy
    exact eq_zero_of_rho_eq_self ρ hρ (hy.2.symm.trans hy.1)
  have hV0c : Nat.card ↥(E1 ⊔ E2) = 256 := by
    rw [natCard_sup_of_inf_eq_bot hE12, hE1c, hE2c]
  have hV0ρ : ∀ v ∈ E1 ⊔ E2, ρ v ∈ E1 ⊔ E2 := by
    intro v hv
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact Submodule.add_mem_sup (hE1ρ u hu) (hE2ρ w hw)
  have hV0W : 4 * Nat.card ↥(E1 ⊔ E2) = Fintype.card W := by rw [hV0c, hW]
  have ht := one_le_and_le_ten_of_hyperplane ρ hρ hP0 hPdist hPcap hsat hW hP22 (E1 ⊔ E2) hV0ρ
    hV0W
  have hV0P := card_filter_mem_sup_eigen ρ h hρ hhρ hh3 hP0 hPcap hinv E1 E2 hE1 hE2
  rw [hV0P] at ht
  have h220 : ¬ ((P.filter fun p => p ∈ E1).card = 2 ∧ (P.filter fun p => p ∈ E2).card = 2) := by
    rintro ⟨k1, k2⟩
    refine false_of_solid_excess ρ hρ hP0 hPdist hPcap hsat hP22 (E1 ⊔ E2) E1 E2 hV0ρ hV0W hW
      hE1ρ hE2ρ le_sup_left le_sup_right hE12 hE1c hE2c (by rw [hV0P, k1, k2]) k1 k2 ?_
    intro Q hQX hQ
    obtain ⟨p1, q1, hpq1, hs1⟩ := card_eq_two.1 k1
    obtain ⟨p2, q2, hpq2, hs2⟩ := card_eq_two.1 k2
    have hp1 : p1 ∈ P.filter fun p => p ∈ E1 := by
      rw [hs1]
      exact mem_insert_self _ _
    have hq1 : q1 ∈ P.filter fun p => p ∈ E1 := by
      rw [hs1]
      exact mem_insert_of_mem (mem_singleton_self _)
    have hp2 : p2 ∈ P.filter fun p => p ∈ E2 := by
      rw [hs2]
      exact mem_insert_self _ _
    have hq2 : q2 ∈ P.filter fun p => p ∈ E2 := by
      rw [hs2]
      exact mem_insert_of_mem (mem_singleton_self _)
    rcases hQ with hQ | hQ
    · exact eight_le_card_secantPairs ρ (ρ ∘ₗ h ∘ₗ h) hρ hh'ρ hh'3 hP0 hPdist hPcap hinv' hsat
        E1 hE2' hE1c (mem_filter.1 hp1).1 (mem_filter.1 hq1).1 hpq1 (mem_filter.1 hp1).2
        (mem_filter.1 hq1).2 ((hE2' Q).1 hQ) hQX
    · exact eight_le_card_secantPairs ρ h hρ hhρ hh3 hP0 hPdist hPcap hinv hsat
        E2 hE2 hE2c (mem_filter.1 hp2).1 (mem_filter.1 hq2).1 hpq2 (mem_filter.1 hp2).2
        (mem_filter.1 hq2).2 ((hE2 Q).1 hQ) hQX
  omega

open Classical in
/-- Type (2,2,1) in any order: an F₄-linear h of order three of PG(4,4) with eigenspaces of
dimensions 2, 2, 1 over F₄ in some order preserves no 2-saturated 22-cap; ρ h and ρ² h rotate the
eigenvalues 1 → ω → ω² → 1 and its inverse. -/
theorem false_of_twoSaturated_of_eigen_card_perm [Fintype W] [DecidableEq W]
    (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    (hW : Fintype.card W = 1024) (hP22 : P.card = 22)
    (htype : ((univ.filter fun y : W => h y = y).card = 16 ∧
        (univ.filter fun y : W => h y = ρ y).card = 16 ∧
        (univ.filter fun y : W => h y = ρ (ρ y)).card = 4) ∨
      ((univ.filter fun y : W => h y = y).card = 16 ∧
        (univ.filter fun y : W => h y = ρ y).card = 4 ∧
        (univ.filter fun y : W => h y = ρ (ρ y)).card = 16) ∨
      ((univ.filter fun y : W => h y = y).card = 4 ∧
        (univ.filter fun y : W => h y = ρ y).card = 16 ∧
        (univ.filter fun y : W => h y = ρ (ρ y)).card = 16)) : False := by
  have hr3 := rho_rho_rho ρ hρ
  have hline : ∀ {r : W}, ∀ y ∈ fourLine ρ r, ρ y ∈ fourLine ρ r :=
    fun y hy => map_mem_fourLine_of_mem ρ hρ hy
  rcases htype with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
  · exact false_of_twoSaturated_of_eigen_card ρ h hρ hhρ hh3 hP0 hPdist hPcap hinv hsat hW hP22
      k1 k2 k3
  · refine false_of_twoSaturated_of_eigen_card ρ (ρ ∘ₗ h) hρ ?_ ?_ hP0 hPdist hPcap ?_ hsat hW
      hP22 ?_ ?_ ?_
    · intro x
      simp only [LinearMap.comp_apply, hhρ]
    · intro x
      simp only [LinearMap.comp_apply, hhρ, hh3, hr3]
    · intro p hp
      obtain ⟨q, hq, hpq⟩ := hinv p hp
      exact ⟨q, hq, hline _ hpq⟩
    · rw [← k3]
      refine congrArg card (filter_congr fun y _ => ?_)
      simp only [LinearMap.comp_apply]
      constructor
      · intro e
        have k := congrArg (fun z => ρ (ρ z)) e
        simp only [hr3] at k
        exact k
      · intro e
        rw [e, hr3]
    · rw [← k1]
      refine congrArg card (filter_congr fun y _ => ?_)
      simp only [LinearMap.comp_apply]
      exact ⟨fun e => eq_of_rho_eq ρ hρ e, fun e => by rw [e]⟩
    · rw [← k2]
      refine congrArg card (filter_congr fun y _ => ?_)
      simp only [LinearMap.comp_apply]
      constructor
      · intro e
        exact eq_of_rho_eq ρ hρ e
      · intro e
        rw [e]
  · refine false_of_twoSaturated_of_eigen_card ρ (ρ ∘ₗ ρ ∘ₗ h) hρ ?_ ?_ hP0 hPdist hPcap ?_ hsat
      hW hP22 ?_ ?_ ?_
    · intro x
      simp only [LinearMap.comp_apply, hhρ]
    · intro x
      simp only [LinearMap.comp_apply, hhρ, hh3, hr3]
    · intro p hp
      obtain ⟨q, hq, hpq⟩ := hinv p hp
      exact ⟨q, hq, hline _ (hline _ hpq)⟩
    · rw [← k2]
      refine congrArg card (filter_congr fun y _ => ?_)
      simp only [LinearMap.comp_apply]
      constructor
      · intro e
        have k := congrArg ρ e
        rwa [hr3] at k
      · intro e
        rw [e, hr3]
    · rw [← k3]
      refine congrArg card (filter_congr fun y _ => ?_)
      simp only [LinearMap.comp_apply]
      constructor
      · intro e
        have k := congrArg ρ e
        rwa [hr3] at k
      · intro e
        rw [e, hr3]
    · rw [← k1]
      refine congrArg card (filter_congr fun y _ => ?_)
      simp only [LinearMap.comp_apply]
      constructor
      · intro e
        exact eq_of_rho_eq ρ hρ (eq_of_rho_eq ρ hρ e)
      · intro e
        rw [e]

end OrderThreeLayer

end HadwigerAndPlane
