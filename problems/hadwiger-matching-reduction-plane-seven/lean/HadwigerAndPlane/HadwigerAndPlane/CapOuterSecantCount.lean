import HadwigerAndPlane.CapBaseSecantCount
import HadwigerAndPlane.CapLightDirections

set_option autoImplicit false

/-!
# Outer secant counts at index eight

For `X ⊆ W` (`W` a finite ZMod 2-module) and an outer direction `d` of `X` (`d ≠ 0`, `d ∉ X`)
write `T_d = {x ∈ X | x + d ∈ X}`. When no three distinct points of `T_d` sum to `0`, the half
`R = T_d ∩ {φ = 0}` (`φ d = 1`) meets the hypotheses of the moment law
`exists_dual_card_filter_le_four`, and `2 |R| ≤ |T_d|`.

* `exists_avoid_of_secant_count`: `|T_d| ≤ 27` gives a subgroup `K` with `d ∉ K`,
  `K ∩ T_d = ∅` and `|W| ≤ 8 |K|`, namely `K = ker φ ∩ ker f ∩ ker g` with `f` from the moment
  law and `g` from Farkas over ZMod 2.
* `card_le_eight_mul_cm_of_outer_secant_count`, `twenty_eight_le_card_filter_of_eight_mul_cm_lt`:
  a cap with an outer direction of `|T_d| ≤ 27` has `|W| ≤ 8 cm (capGraph A)`; a cap with
  `8 cm (capGraph A) < |W|` has `|T_d| ≥ 28` at every outer direction.
* `card_le_eight_mul_cm_of_sq_add_lt`, `twenty_eight_mul_le_of_eight_mul_cm_lt`: the count form
  `|A|² + 27 |A| < 28 (|W| - 1)` for caps.
* `exists_outer_of_sq_add_lt`: for every `X`, `|X|² + t |X| < (t + 1) (|W| - 1)` gives an
  outer direction with `|T_d| ≤ t`, from `∑_d |T_d| = |X|²` and `|T_0| = |X|`.
* `card_le_eight_mul_cm_of_base_outer_secant_count`, `card_le_eight_mul_cm_of_base_sq_add_lt`:
  the same laws at the base `X` of a set `S ⊆ W × U` with first coordinates in `X`.
* `card_le_eight_mul_cm_ovoidFour_of_sq_add_lt`, `card_le_eight_mul_cm_nineCap_of_outer_secant`:
  the hypotheses hold on the fixed cap `ovoidFour` and on the fixed set `nineImage` at
  `d = e₂`, which is not a cap.

Moment law and Farkas over ZMod 2 from `CapBaseSecantCount`, the halving by a functional, the
double count of sums, the coset law; `decide` only on the fixed sets `ovoidFour` and
`nineImage`.
-/

namespace HadwigerAndPlane

open Finset

section OuterSecants

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- Index-eight law at an outer direction: if no three distinct points of `T_d` sum to `0` and
`|T_d| ≤ 27`, some subgroup `K` has `d ∉ K`, `K ∩ T_d = ∅` and `|W| ≤ 8 |K|`. -/
theorem exists_avoid_of_secant_count [Fintype W] [DecidableEq W] {X : Finset W} {d : W}
    (hd0 : d ≠ 0) (hdX : d ∉ X)
    (h3 : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a + d ∈ X → b + d ∈ X → c + d ∈ X →
      a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0)
    (h27 : (X.filter fun x => x + d ∈ X).card ≤ 27) :
    ∃ K : Finset W, (0 : W) ∈ K ∧ (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) ∧ d ∉ K ∧
      (∀ k ∈ K, ¬ (k ∈ X ∧ k + d ∈ X)) ∧ Fintype.card W ≤ 8 * K.card := by
  obtain ⟨φ, hφd⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hd0
  have hhalf := two_mul_card_half_le (A := X) hφd
  set R := (X.filter fun x => x + d ∈ X).filter fun x => φ x = 0 with hRdef
  have hmemR : ∀ r, r ∈ R ↔ (r ∈ X ∧ r + d ∈ X) ∧ φ r = 0 := fun r => by
    rw [hRdef, mem_filter, mem_filter]
  have hR13 : R.card ≤ 13 := by omega
  have hR1 : ∀ r ∈ R, r ≠ 0 ∧ r ≠ d := fun r hr => by
    rw [hmemR] at hr
    refine ⟨fun h => hdX ?_, fun h => hdX (h ▸ hr.1.1)⟩
    have h2 := hr.1.2
    rwa [h, zero_add] at h2
  have hR2 : ∀ a ∈ R, ∀ b ∈ R, a + b ≠ d := fun a ha b hb h => by
    rw [hmemR] at ha hb
    have e := congrArg φ h
    rw [map_add, ha.2, hb.2, hφd, add_zero] at e
    exact zero_ne_one e
  have hR3 : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a ≠ b → a ≠ c → b ≠ c →
      a + b + c ≠ 0 ∧ a + b + c ≠ d := by
    intro a ha b hb c hc hab hac hbc
    rw [hmemR] at ha hb hc
    refine ⟨h3 a ha.1.1 b hb.1.1 c hc.1.1 ha.1.2 hb.1.2 hc.1.2 hab hac hbc, fun h => ?_⟩
    have hc' : c + d + d ∈ X := by
      rw [add_assoc, add_self_zmod_two, add_zero]
      exact hc.1.1
    have hφc : φ (c + d) = 1 := by rw [map_add, hc.2, hφd, zero_add]
    have hac' : a ≠ c + d := fun e => by
      have e' := congrArg φ e
      rw [ha.2, hφc] at e'
      exact zero_ne_one e'
    have hbc' : b ≠ c + d := fun e => by
      have e' := congrArg φ e
      rw [hb.2, hφc] at e'
      exact zero_ne_one e'
    refine h3 a ha.1.1 b hb.1.1 (c + d) hc.1.2 ha.1.2 hb.1.2 hc' hab hac' hbc' ?_
    rw [← add_assoc, h, add_self_zmod_two]
  obtain ⟨f, hfd, hf4⟩ := exists_dual_card_filter_le_four hR1 hR2 hR3 hR13
  obtain ⟨g, -, hg⟩ := exists_dual_eq_one_of_odd_sum d (R.filter fun r => f r = 0)
    fun A hA hodd => by
      have hA4 : A.card ≤ 4 := (card_le_card hA).trans hf4
      have hAR : ∀ x ∈ A, x ∈ R := fun x hx => (mem_filter.1 (hA hx)).1
      obtain ⟨k, hk⟩ := hodd
      rcases (by omega : A.card = 1 ∨ A.card = 3) with h1 | h3'
      · obtain ⟨a, rfl⟩ := card_eq_one.1 h1
        rw [sum_singleton]
        exact hR1 a (hAR a (mem_singleton_self a))
      · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h3'
        rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton,
          ← add_assoc]
        exact hR3 a (hAR a (by simp)) b (hAR b (by simp)) c (hAR c (by simp)) hab hac hbc
  set U₁ := (univ : Finset W).filter fun x => φ x = 0 with hU₁
  set U₂ := U₁.filter fun x => f x = 0 with hU₂
  set K := U₂.filter fun x => g x = 0 with hK
  have hmem₁ : ∀ x, x ∈ U₁ ↔ φ x = 0 := fun x => by
    rw [hU₁, mem_filter, and_iff_right (mem_univ x)]
  have hmem₂ : ∀ x, x ∈ U₂ ↔ φ x = 0 ∧ f x = 0 := fun x => by
    rw [hU₂, mem_filter, hmem₁]
  have hmemK : ∀ x, x ∈ K ↔ (φ x = 0 ∧ f x = 0) ∧ g x = 0 := fun x => by
    rw [hK, mem_filter, hmem₂]
  have hU₁add : ∀ x ∈ U₁, ∀ y ∈ U₁, x + y ∈ U₁ := fun x hx y hy => by
    rw [hmem₁] at hx hy ⊢
    rw [map_add, hx, hy, add_zero]
  have hU₂add : ∀ x ∈ U₂, ∀ y ∈ U₂, x + y ∈ U₂ := fun x hx y hy => by
    rw [hmem₂] at hx hy ⊢
    exact ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2, hy.2, add_zero]⟩
  have hKadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := fun x hx y hy => by
    rw [hmemK] at hx hy ⊢
    exact ⟨⟨by rw [map_add, hx.1.1, hy.1.1, add_zero], by rw [map_add, hx.1.2, hy.1.2, add_zero]⟩,
      by rw [map_add, hx.2, hy.2, add_zero]⟩
  refine ⟨K, (hmemK 0).2 ⟨⟨map_zero φ, map_zero f⟩, map_zero g⟩, hKadd, fun h => ?_,
    fun k hk hkT => ?_, ?_⟩
  · rw [hmemK, hφd] at h
    exact one_ne_zero h.1.1
  · rw [hmemK] at hk
    have hv := hg k (mem_filter.2 ⟨(hmemR k).2 ⟨hkT, hk.1.1⟩, hk.1.2⟩)
    rw [hk.2] at hv
    exact zero_ne_one hv
  · have h1 := card_le_two_mul_card_filter (U := (univ : Finset W)) (fun x _ y _ => mem_univ _) φ
    have h2 := card_le_two_mul_card_filter hU₁add f
    have h3' := card_le_two_mul_card_filter hU₂add g
    rw [card_univ, ← hU₁] at h1
    rw [← hU₂] at h2
    rw [← hK] at h3'
    omega

/-- The index-eight law for a cap at an outer direction with `|T_d| ≤ 27`. -/
theorem exists_avoid_of_card_le_twenty_seven [Fintype W] [DecidableEq W] {A : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A) {d : W} (hd0 : d ≠ 0) (hdA : d ∉ A)
    (h27 : (A.filter fun a => a + d ∈ A).card ≤ 27) :
    ∃ K : Finset W, (0 : W) ∈ K ∧ (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) ∧ d ∉ K ∧
      (∀ k ∈ K, ¬ (k ∈ A ∧ k + d ∈ A)) ∧ Fintype.card W ≤ 8 * K.card :=
  exists_avoid_of_secant_count hd0 hdA
    (fun a ha b hb c hc _ _ _ _ _ _ => add_add_ne_zero_of_cap hA a ha b hb c hc) h27

/-- A cap with an outer direction `d` and `|T_d| ≤ 27` has `|W| ≤ 8 cm (capGraph A)`. -/
theorem card_le_eight_mul_cm_of_outer_secant_count [Fintype W] [DecidableEq W] {A : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A) {d : W} (hd0 : d ≠ 0) (hdA : d ∉ A)
    (h27 : (A.filter fun a => a + d ∈ A).card ≤ 27) :
    Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph A) := by
  obtain ⟨K, hK0, hKadd, hdK, hKT, h8⟩ := exists_avoid_of_card_le_twenty_seven hA hd0 hdA h27
  have hle := card_le_cm_of_coset hK0 hKadd hdA hdK hKT
  omega

/-- A cap with `8 cm (capGraph A) < |W|` has `|T_d| ≥ 28` at every outer direction `d`. -/
theorem twenty_eight_le_card_filter_of_eight_mul_cm_lt [Fintype W] [DecidableEq W]
    {A : Finset W} (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A)
    (hcm : 8 * connectedMatchingNumber (capGraph A) < Fintype.card W) {d : W} (hd0 : d ≠ 0)
    (hdA : d ∉ A) : 28 ≤ (A.filter fun a => a + d ∈ A).card := by
  by_contra h
  have hle := card_le_eight_mul_cm_of_outer_secant_count hA hd0 hdA (by omega)
  omega

/-- Count form for caps: `|A|² + 27 |A| < 28 (|W| - 1)` gives `|W| ≤ 8 cm (capGraph A)`. -/
theorem card_le_eight_mul_cm_of_sq_add_lt [Fintype W] {A : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A)
    (h : A.card * A.card + 27 * A.card < 28 * (Fintype.card W - 1)) :
    Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph A) := by
  classical
  obtain ⟨d, hd0, hdA, hd⟩ := exists_light_of_sq_lt hA 27 (by omega)
  exact card_le_eight_mul_cm_of_outer_secant_count hA hd0 hdA hd

/-- A cap with `8 cm (capGraph A) < |W|` has `28 (|W| - 1) ≤ |A|² + 27 |A|`. -/
theorem twenty_eight_mul_le_of_eight_mul_cm_lt [Fintype W] {A : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A)
    (hcm : 8 * connectedMatchingNumber (capGraph A) < Fintype.card W) :
    28 * (Fintype.card W - 1) ≤ A.card * A.card + 27 * A.card := by
  by_contra h
  have hle := card_le_eight_mul_cm_of_sq_add_lt hA (by omega)
  omega

/-- Count law for every finset: `|X|² + t |X| < (t + 1) (|W| - 1)` gives an outer direction `d`
of `X` with `|T_d| ≤ t`. -/
theorem exists_outer_of_sq_add_lt [Fintype W] [DecidableEq W] (X : Finset W) (t : ℕ)
    (h : X.card * X.card + t * X.card < (t + 1) * (Fintype.card W - 1)) :
    ∃ d : W, d ≠ 0 ∧ d ∉ X ∧ (X.filter fun x => x + d ∈ X).card ≤ t := by
  by_contra hno
  push Not at hno
  set g : W → ℕ := fun d => (X.filter fun x => x + d ∈ X).card with hg
  have htot : ∑ d : W, g d = X.card * X.card := sum_card_filter_add_mem X
  set O := (univ : Finset W) \ insert 0 X with hO
  have hOcard : O.card + (insert (0 : W) X).card = Fintype.card W := by
    have := card_sdiff_add_card_eq_card (subset_univ (insert (0 : W) X))
    rw [card_univ] at this
    exact this
  have hins_le : (insert (0 : W) X).card ≤ X.card + 1 := card_insert_le 0 X
  have hlow : ∀ d ∈ O, t + 1 ≤ g d := fun d hd => by
    rw [hO, mem_sdiff, mem_insert, not_or] at hd
    exact hno d hd.2.1 hd.2.2
  have hsumO : O.card * (t + 1) ≤ ∑ d ∈ O, g d := by
    calc O.card * (t + 1) = ∑ _d ∈ O, (t + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ d ∈ O, g d := sum_le_sum hlow
  have h0O : (0 : W) ∉ O := by
    rw [hO, mem_sdiff]
    exact fun h0 => h0.2 (mem_insert_self 0 X)
  have hins : ∑ d ∈ insert 0 O, g d = g 0 + ∑ d ∈ O, g d := sum_insert h0O
  have hsub : ∑ d ∈ insert 0 O, g d ≤ ∑ d : W, g d := sum_le_sum_of_subset (subset_univ _)
  have h0T : g 0 = X.card :=
    congrArg card (filter_true_of_mem fun a ha => by rw [add_zero]; exact ha)
  have hW1 : Fintype.card W - 1 ≤ O.card + X.card := by omega
  have hm := Nat.mul_le_mul_left (t + 1) hW1
  have e1 : (t + 1) * (O.card + X.card) = t * O.card + O.card + t * X.card + X.card := by ring
  have e2 : O.card * (t + 1) = t * O.card + O.card := by ring
  omega

/-- Base form of the index-eight law: for `S ⊆ W × U` with first coordinates in `X`, an outer
direction `d` of `X` with no three distinct points of `T_d` summing to `0` and `|T_d| ≤ 27`
gives `|W × U| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_base_outer_secant_count {U : Type} [AddCommGroup U] [Fintype W]
    [Fintype U] [DecidableEq W] {S : Finset (W × U)} {X : Finset W} {d : W}
    (hSX : ∀ p ∈ S, p.1 ∈ X) (hd0 : d ≠ 0) (hdX : d ∉ X)
    (h3 : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a + d ∈ X → b + d ∈ X → c + d ∈ X →
      a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0)
    (h27 : (X.filter fun x => x + d ∈ X).card ≤ 27) :
    Fintype.card (W × U) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  obtain ⟨K, hK0, hKadd, hdK, hKT, h8⟩ := exists_avoid_of_secant_count hd0 hdX h3 h27
  exact card_le_eight_mul_cm_of_base_coset hSX hK0 hKadd hdX hdK hKT h8

/-- Base count law: if no three distinct points of any `T_d` (`d` outer) sum to `0` and
`|X|² + 27 |X| < 28 (|W| - 1)`, every `S ⊆ W × U` over `X` has `|W × U| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_base_sq_add_lt {U : Type} [AddCommGroup U] [Fintype W]
    [Fintype U] {S : Finset (W × U)} {X : Finset W} (hSX : ∀ p ∈ S, p.1 ∈ X)
    (h3 : ∀ d : W, d ≠ 0 → d ∉ X → ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a + d ∈ X → b + d ∈ X →
      c + d ∈ X → a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0)
    (h : X.card * X.card + 27 * X.card < 28 * (Fintype.card W - 1)) :
    Fintype.card (W × U) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  obtain ⟨d, hd0, hdX, hd⟩ := exists_outer_of_sq_add_lt X 27 (by omega)
  exact card_le_eight_mul_cm_of_base_outer_secant_count hSX hd0 hdX (h3 d hd0 hdX) hd

end OuterSecants

section FixedSets

/-- The count form on the fixed cap `ovoidFour`: `5² + 27 · 5 < 28 · 15` (`decide` on the fixed
set `ovoidFour` for its size). -/
theorem card_le_eight_mul_cm_ovoidFour_of_sq_add_lt :
    Fintype.card FourSpace ≤ 8 * connectedMatchingNumber (capGraph ovoidFour) := by
  have hc : ovoidFour.card = 5 := by decide
  have hW : Fintype.card FourSpace = 16 := by
    simp only [FourSpace, Fintype.card_prod, ZMod.card]
  refine card_le_eight_mul_cm_of_sq_add_lt ovoidFour_cap ?_
  rw [hc, hW]
  norm_num

/-- The four points of `T_(e₂)` of the fixed set `nineImage`:
`e₁, e₁ + e₂, e₃ + e₄, e₂ + e₃ + e₄`. -/
def nineSecantPoints : Finset FourSpace := {(1, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (0, 1, 1, 1)}

/-- The base form on the fixed set `nineImage` at `d = e₂`; `nineImage` carries the triple
`e₁ + e₄ + (e₁ + e₄) = 0` and is not a cap (`decide` on the fixed sets `nineImage` and
`nineSecantPoints`). -/
theorem card_le_eight_mul_cm_nineCap_of_outer_secant :
    Fintype.card (FourSpace × ZMod 2) ≤ 8 * connectedMatchingNumber (capGraph nineCap) := by
  have hT : (nineImage.filter fun a => a + ((0, 1, 0, 0) : FourSpace) ∈ nineImage) =
      nineSecantPoints := by
    decide
  have h3 : ∀ a ∈ nineSecantPoints, ∀ b ∈ nineSecantPoints, ∀ c ∈ nineSecantPoints,
      a + b + c ≠ 0 := by
    decide
  have hmem : ∀ a ∈ nineImage, a + ((0, 1, 0, 0) : FourSpace) ∈ nineImage →
      a ∈ nineSecantPoints := fun a ha had => by
    rw [← hT]
    exact mem_filter.2 ⟨ha, had⟩
  exact card_le_eight_mul_cm_of_base_outer_secant_count (d := ((0, 1, 0, 0) : FourSpace))
    fst_mem_nineImage (by decide) (by decide)
    (fun a ha b hb c hc had hbd hcd _ _ _ =>
      h3 a (hmem a ha had) b (hmem b hb hbd) c (hmem c hc hcd))
    (by decide)

end FixedSets

end HadwigerAndPlane
