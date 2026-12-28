import HadwigerAndPlane.CapTwoLayer
import HadwigerAndPlane.CapCount
import HadwigerAndPlane.CapTranslatedStart
import HadwigerAndPlane.CapPeriodQuotient
import HadwigerAndPlane.CapLift

set_option autoImplicit false

/-!
# Light directions of a cap and coset pairs on the two layers

For a cap `A` of a finite ZMod 2-module `W` (no sum of two points of `A` lies in `A`) write
`T_d = {a ∈ A | a + d ∈ A}`; a direction `d` is outer when `d ≠ 0` and `d ∉ A`.

* `exists_dual_eq_one_of_card_le_four` (four-point law): at most four points of a cap lie in
  `{φ = 1}` for a functional `φ`. A functional with value `1` on at most three points `Z`
  of the cap extends to a further point `y`: if `φ y = 0`, then `y` is off the span of `Z`,
  since an element of that span with value `0` is `0` or a sum of two points of `Z`.
* `card_le_four_mul_cm_of_light` (light-direction law): an outer `d` with `|T_d| ≤ 9` gives
  `|W| ≤ 4 cm (capGraph A)`. With `φ d = 1`, the half `T_d ∩ {φ = 0}` has at most four points; a
  functional `ψ` with value `1` on it gives the subgroup `ker φ ∩ ker ψ` of the coset law.
* `exists_light_of_sq_lt` (count law): `|A|² + t |A| < (t + 1) (|W| - 1)` gives an outer `d`
  with `|T_d| ≤ t`, from `∑_d |T_d| = |A|²`.
* `ten_le_card_filter_of_four_mul_cm_lt`, `ten_mul_le_of_four_mul_cm_lt`: a cap with
  `4 cm (capGraph A) < |W|` has `|T_d| ≥ 10` at every outer `d` and
  `10 (|W| - 1) ≤ |A|² + 9 |A|`.
* `capBound_of_four_mul_cm_add_two_of_complete`: the bound `2 ^ m ≤ 4 cm + 2` on all complete
  caps of a space of `2 ^ m` points gives `CapBound m` (every cap lies in a complete cap with no
  larger `cm`).
* `exists_avoid_of_card_le_seventeen`: an outer `d` with `|T_d| ≤ 17` has a subgroup `K` with
  `d ∉ K`, `K ∩ T_d = ∅` and `|W| ≤ 8 |K|`.
* `two_mul_card_le_eight_mul_cm_twoLayer_of_light`: for `B ⊆ {Q = 0}`, `β u v = 1` (`β` the
  polar form of `Q`) and `u, v ∉ A` with `|T_u|, |T_v| ≤ 17`, the two-layer set has
  `2 |W| ≤ 8 cm`.
* `exists_dual_light_pair`, `two_mul_card_le_eight_mul_cm_twoLayer_of_sq_lt`: for a nondegenerate
  `β` and `|A|² + 36 |A| + 18 < 18 |W|` such `u, v` exist: the sum of `|T_v|` over
  `{β u · = 1}` is at most `2 |A₀| |A₁| ≤ |A|² / 2` (`A₀, A₁` the halves of `A` by `β u`),
  and `{β u · = 1}` has `|W| / 2` points.

No enumeration: functionals from the separation of a vector and a submodule, halvings by
functionals, double counts of sums, and the coset and layer laws.
-/

namespace HadwigerAndPlane

open Finset

/-- An element of `ZMod 2` with `a + 1 = 0` is `1`. -/
theorem eq_one_of_add_one_eq_zero_two {a : ZMod 2} (h : a + 1 = 0) : a = 1 := by
  calc a = a + 1 + 1 := by rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
    _ = 1 := by rw [h, zero_add]

/-- An element of `ZMod 2` other than `0` is `1`. -/
theorem eq_one_of_ne_zero_two {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  rcases zmod_two_cases a with h0 | h1
  · exact absurd h0 h
  · exact eq_one_of_add_one_eq_zero_two h1

/-- `4 x y ≤ (x + y)²` in `ℕ`. -/
theorem four_mul_mul_le_add_mul_add (x y : ℕ) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  rcases le_total x y with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le (k * k)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le (k * k)]

section Functionals

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- A vector off the span of a finset `Z` has a functional with value `1` at it and `0` on `Z`. -/
theorem exists_dual_eq_one_of_notMem_span {Z : Finset W} {y : W}
    (hy : y ∉ Submodule.span (ZMod 2) (Z : Set W)) :
    ∃ ψ : W →ₗ[ZMod 2] ZMod 2, ψ y = 1 ∧ ∀ z ∈ Z, ψ z = 0 := by
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
  refine ⟨f, eq_one_of_ne_zero_two hf, fun z hz => ?_⟩
  have hmem : f z ∈ (Submodule.span (ZMod 2) (Z : Set W)).map f :=
    Submodule.mem_map.2 ⟨z, Submodule.subset_span (mem_coe.2 hz), rfl⟩
  rw [hmap, Submodule.mem_bot] at hmem
  exact hmem

/-- Extension step: a functional with value `1` on at most three points `Z` of a cap `A` is
corrected to a functional with value `1` on `Z` and at a further point `y ∈ A`. -/
theorem exists_dual_eq_one_insert [DecidableEq W] {A Z : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A) (hZA : Z ⊆ A) (hZ3 : Z.card ≤ 3) {y : W} (hyA : y ∈ A)
    {φ : W →ₗ[ZMod 2] ZMod 2} (hφ : ∀ z ∈ Z, φ z = 1) :
    ∃ φ' : W →ₗ[ZMod 2] ZMod 2, ∀ z ∈ insert y Z, φ' z = 1 := by
  have hins : ∀ φ' : W →ₗ[ZMod 2] ZMod 2, φ' y = 1 → (∀ z ∈ Z, φ' z = 1) →
      ∀ z ∈ insert y Z, φ' z = 1 := fun φ' h1 h2 z hz => by
    rcases mem_insert.1 hz with rfl | hz
    · exact h1
    · exact h2 z hz
  rcases zmod_two_cases (φ y) with hy0 | hy1
  · have hspan : y ∉ Submodule.span (ZMod 2) (Z : Set W) := by
      intro hmem
      obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hmem
      have hsum : ∑ z ∈ Z, f z • z = ∑ z ∈ Z.filter (fun z => f z = 1), z := by
        rw [sum_filter]
        refine sum_congr rfl fun z _ => ?_
        rcases zmod_two_cases (f z) with h | h
        · have hne : ¬ f z = 1 := by
            rw [h]
            decide
          rw [if_neg hne, h, zero_smul]
        · rw [eq_one_of_add_one_eq_zero_two h, one_smul, if_pos rfl]
      have hφI : ∑ z ∈ Z.filter (fun z => f z = 1), φ z =
          ∑ z ∈ Z.filter (fun z => f z = 1), (1 : ZMod 2) :=
        sum_congr rfl fun z hz => hφ z (mem_filter.1 hz).1
      have hφy : φ y = ((Z.filter fun z => f z = 1).card : ZMod 2) := by
        rw [← hf, hsum, map_sum, hφI, sum_const, nsmul_eq_mul, mul_one]
      rw [hy0, eq_comm, ZMod.natCast_eq_zero_iff] at hφy
      obtain ⟨k, hk⟩ := hφy
      have hle : (Z.filter fun z => f z = 1).card ≤ 3 := (card_filter_le _ _).trans hZ3
      have hyz : y = ∑ z ∈ Z.filter (fun z => f z = 1), z := hf.symm.trans hsum
      rcases (show (Z.filter fun z => f z = 1).card = 0 ∨
          (Z.filter fun z => f z = 1).card = 2 by omega) with h0 | h2
      · rw [card_eq_zero.1 h0, sum_empty] at hyz
        rw [hyz] at hyA
        exact hA 0 hyA 0 hyA (by rw [add_zero]; exact hyA)
      · obtain ⟨a, b, hab, hI⟩ := card_eq_two.1 h2
        have ha : a ∈ Z.filter (fun z => f z = 1) := by
          rw [hI]
          exact mem_insert_self a {b}
        have hb : b ∈ Z.filter (fun z => f z = 1) := by
          rw [hI]
          exact mem_insert_of_mem (mem_singleton_self b)
        rw [hI, sum_pair hab] at hyz
        rw [hyz] at hyA
        exact hA a (hZA (mem_filter.1 ha).1) b (hZA (mem_filter.1 hb).1) hyA
    obtain ⟨ψ, hψy, hψZ⟩ := exists_dual_eq_one_of_notMem_span hspan
    refine ⟨φ + ψ, hins _ ?_ fun z hz => ?_⟩
    · rw [LinearMap.add_apply, hy0, hψy, zero_add]
    · rw [LinearMap.add_apply, hφ z hz, hψZ z hz, add_zero]
  · exact ⟨φ, hins φ (eq_one_of_add_one_eq_zero_two hy1) hφ⟩

/-- Four-point law: every finset of at most four points of a cap lies in `{φ = 1}` for a
functional `φ`. -/
theorem exists_dual_eq_one_of_card_le_four {A Y : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A) (hYA : Y ⊆ A) (hY4 : Y.card ≤ 4) :
    ∃ φ : W →ₗ[ZMod 2] ZMod 2, ∀ y ∈ Y, φ y = 1 := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨0, fun y hy => absurd hy (notMem_empty y)⟩
  | insert y Z hyZ ih =>
    rw [card_insert_of_notMem hyZ] at hY4
    have hZA : Z ⊆ A := (subset_insert y Z).trans hYA
    obtain ⟨φ, hφ⟩ := ih hZA (by omega)
    exact exists_dual_eq_one_insert hA hZA (by omega) (hYA (mem_insert_self y Z)) hφ

/-- For a functional with `φ d = 1`, the half `T_d ∩ {φ = 0}` has at most half of the points of
`T_d`: the translation by `d` carries it into the other half. -/
theorem two_mul_card_half_le [DecidableEq W] {A : Finset W} {d : W}
    {φ : W →ₗ[ZMod 2] ZMod 2} (hφ : φ d = 1) :
    2 * ((A.filter fun a => a + d ∈ A).filter fun a => φ a = 0).card ≤
      (A.filter fun a => a + d ∈ A).card := by
  have hsplit := card_filter_add_card_filter_not (s := A.filter fun a => a + d ∈ A)
    (fun a => φ a = 0)
  have himg : (((A.filter fun a => a + d ∈ A).filter fun a => φ a = 0).image
      fun a => a + d) ⊆ (A.filter fun a => a + d ∈ A).filter fun a => ¬ φ a = 0 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨haT, ha0⟩ := mem_filter.1 ha
    obtain ⟨haA, hadA⟩ := mem_filter.1 haT
    refine mem_filter.2 ⟨mem_filter.2 ⟨hadA, ?_⟩, ?_⟩
    · rw [add_assoc, add_self_zmod_two, add_zero]
      exact haA
    · rw [map_add, ha0, hφ, zero_add]
      exact one_ne_zero
  have hinj := card_image_of_injective ((A.filter fun a => a + d ∈ A).filter fun a => φ a = 0)
    (add_left_injective d)
  have hle := card_le_card himg
  omega

/-- A functional with a value `1` takes it on exactly half of the points. -/
theorem two_mul_card_filter_eq_one [Fintype W] (ψ : W →ₗ[ZMod 2] ZMod 2)
    {z : W} (hz : ψ z = 1) :
    2 * ((univ : Finset W).filter fun x => ψ x = 1).card = Fintype.card W := by
  classical
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset W)) (fun x => ψ x = 1)
  have himg : (((univ : Finset W).filter fun x => ψ x = 1).image fun x => x + z) =
      (univ : Finset W).filter fun x => ¬ ψ x = 1 := by
    ext y
    rw [mem_image, mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨mem_univ _, ?_⟩
      rw [map_add, (mem_filter.1 hx).2, hz]
      decide
    · rintro ⟨-, hy⟩
      refine ⟨y + z, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [map_add, hz]
        rcases zmod_two_cases (ψ y) with h | h
        · rw [h, zero_add]
        · exact absurd (eq_one_of_add_one_eq_zero_two h) hy
      · rw [add_assoc, add_self_zmod_two, add_zero]
  have hinj := card_image_of_injective ((univ : Finset W).filter fun x => ψ x = 1)
    (add_left_injective z)
  rw [himg] at hinj
  rw [card_univ] at hsplit
  omega

/-- The sum of `|T_v|` over `{ψ = 1}` is at most `2 |A₀| |A₁|`, `A₀ = A ∩ {ψ = 0}`,
`A₁ = A ∩ {ψ ≠ 0}`: a point of `T_v` and its translate lie on opposite halves. -/
theorem sum_card_filter_le_of_dual [Fintype W] [DecidableEq W] (A : Finset W)
    (ψ : W →ₗ[ZMod 2] ZMod 2) :
    ∑ v ∈ (univ : Finset W).filter (fun v => ψ v = 1), (A.filter fun a => a + v ∈ A).card ≤
      2 * ((A.filter fun a => ψ a = 0).card * (A.filter fun a => ¬ ψ a = 0).card) := by
  set A₀ := A.filter fun a => ψ a = 0 with hA₀
  set A₁ := A.filter fun a => ¬ ψ a = 0 with hA₁
  have hle : ∀ v ∈ (univ : Finset W).filter (fun v => ψ v = 1),
      (A.filter fun a => a + v ∈ A).card ≤
        (A₀.filter fun a => a + v ∈ A₁).card + (A₁.filter fun a => a + v ∈ A₀).card := by
    intro v hv
    have hv1 : ψ v = 1 := (mem_filter.1 hv).2
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro a ha
    obtain ⟨haA, havA⟩ := mem_filter.1 ha
    rcases zmod_two_cases (ψ a) with h0 | h1
    · refine mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨haA, h0⟩,
        mem_filter.2 ⟨havA, ?_⟩⟩)
      rw [map_add, h0, hv1]
      decide
    · have ha1 : ψ a = 1 := eq_one_of_add_one_eq_zero_two h1
      refine mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨haA, ?_⟩,
        mem_filter.2 ⟨havA, ?_⟩⟩)
      · rw [ha1]
        decide
      · rw [map_add, ha1, hv1]
        decide
  calc ∑ v ∈ (univ : Finset W).filter (fun v => ψ v = 1), (A.filter fun a => a + v ∈ A).card
      ≤ ∑ v ∈ (univ : Finset W).filter (fun v => ψ v = 1),
          ((A₀.filter fun a => a + v ∈ A₁).card + (A₁.filter fun a => a + v ∈ A₀).card) :=
        sum_le_sum hle
    _ ≤ ∑ v : W, ((A₀.filter fun a => a + v ∈ A₁).card + (A₁.filter fun a => a + v ∈ A₀).card) :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = A₀.card * A₁.card + A₁.card * A₀.card := by
        rw [sum_add_distrib, sum_card_filter_add_mem_eq, sum_card_filter_add_mem_eq]
    _ = 2 * (A₀.card * A₁.card) := by ring

end Functionals

section Light

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- Light-direction law: a cap `A` with an outer direction `d` and `|T_d| ≤ 9` has
`|W| ≤ 4 cm (capGraph A)`. -/
theorem card_le_four_mul_cm_of_light [Fintype W] [DecidableEq W] {A : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A) {d : W} (hd0 : d ≠ 0) (hdA : d ∉ A)
    (h9 : (A.filter fun a => a + d ∈ A).card ≤ 9) :
    Fintype.card W ≤ 4 * connectedMatchingNumber (capGraph A) := by
  obtain ⟨φ, hφd⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hd0
  have hhalf := two_mul_card_half_le (A := A) hφd
  obtain ⟨ψ, hψ⟩ := exists_dual_eq_one_of_card_le_four hA
    (Y := (A.filter fun a => a + d ∈ A).filter fun a => φ a = 0)
    (fun y hy => (mem_filter.1 (mem_filter.1 hy).1).1) (by omega)
  set U₁ := (univ : Finset W).filter fun x => φ x = 0 with hU₁
  set U := U₁.filter fun x => ψ x = 0 with hU
  have hmemU : ∀ x, x ∈ U ↔ φ x = 0 ∧ ψ x = 0 := fun x => by
    rw [hU, hU₁, mem_filter, mem_filter, and_iff_right (mem_univ x)]
  have hU₁add : ∀ x ∈ U₁, ∀ y ∈ U₁, x + y ∈ U₁ := fun x hx y hy => by
    rw [hU₁, mem_filter] at hx hy ⊢
    exact ⟨mem_univ _, by rw [map_add, hx.2, hy.2, add_zero]⟩
  have hUadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U := fun x hx y hy => by
    rw [hmemU] at hx hy ⊢
    exact ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2, hy.2, add_zero]⟩
  have hU0 : (0 : W) ∈ U := (hmemU 0).2 ⟨map_zero φ, map_zero ψ⟩
  have hdU : d ∉ U := fun h => by
    rw [hmemU, hφd] at h
    exact one_ne_zero h.1
  have hT : ∀ u ∈ U, ¬ (u ∈ A ∧ u + d ∈ A) := fun u hu h => by
    rw [hmemU] at hu
    have hy := hψ u (mem_filter.2 ⟨mem_filter.2 h, hu.1⟩)
    rw [hu.2] at hy
    exact zero_ne_one hy
  have hcm := card_le_cm_of_coset hU0 hUadd hdA hdU hT
  have h1 := card_le_two_mul_card_filter (U := (univ : Finset W)) (fun x _ y _ => mem_univ _) φ
  have h2 := card_le_two_mul_card_filter hU₁add ψ
  rw [card_univ, ← hU₁] at h1
  rw [← hU] at h2
  omega

/-- Count law: for a cap with `|A|² + t |A| < (t + 1) (|W| - 1)` some outer direction `d` has
`|T_d| ≤ t`. -/
theorem exists_light_of_sq_lt [Fintype W] [DecidableEq W] {A : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A) (t : ℕ)
    (h : A.card * A.card + t * A.card < (t + 1) * (Fintype.card W - 1)) :
    ∃ d : W, d ≠ 0 ∧ d ∉ A ∧ (A.filter fun a => a + d ∈ A).card ≤ t := by
  by_contra hno
  push Not at hno
  have h0A : (0 : W) ∉ A := fun h0 => hA 0 h0 0 h0 (by rw [add_zero]; exact h0)
  set g : W → ℕ := fun d => (A.filter fun a => a + d ∈ A).card with hg
  have htot : ∑ d : W, g d = A.card * A.card := sum_card_filter_add_mem A
  set O := (univ : Finset W) \ insert 0 A with hO
  have hOcard : O.card + (A.card + 1) = Fintype.card W := by
    have := card_sdiff_add_card_eq_card (subset_univ (insert (0 : W) A))
    rw [card_insert_of_notMem h0A, card_univ] at this
    exact this
  have hlow : ∀ d ∈ O, t + 1 ≤ g d := fun d hd => by
    rw [hO, mem_sdiff, mem_insert, not_or] at hd
    exact hno d hd.2.1 hd.2.2
  have hsumO : O.card * (t + 1) ≤ ∑ d ∈ O, g d := by
    calc O.card * (t + 1) = ∑ _d ∈ O, (t + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ d ∈ O, g d := sum_le_sum hlow
  have h0O : (0 : W) ∉ O := by
    rw [hO, mem_sdiff]
    exact fun h => h.2 (mem_insert_self 0 A)
  have hins : ∑ d ∈ insert 0 O, g d = g 0 + ∑ d ∈ O, g d := sum_insert h0O
  have hsub : ∑ d ∈ insert 0 O, g d ≤ ∑ d : W, g d := sum_le_sum_of_subset (subset_univ _)
  have h0T : g 0 = A.card :=
    congrArg card (filter_true_of_mem fun a ha => by rw [add_zero]; exact ha)
  have hW1 : Fintype.card W - 1 = O.card + A.card := by omega
  have e1 : (t + 1) * (O.card + A.card) = t * O.card + O.card + t * A.card + A.card := by ring
  have e2 : O.card * (t + 1) = t * O.card + O.card := by ring
  rw [hW1] at h
  omega

/-- A cap with `4 cm (capGraph A) < |W|` has `|T_d| ≥ 10` at every outer direction `d`. -/
theorem ten_le_card_filter_of_four_mul_cm_lt [Fintype W] [DecidableEq W] {A : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A)
    (hcm : 4 * connectedMatchingNumber (capGraph A) < Fintype.card W) {d : W} (hd0 : d ≠ 0)
    (hdA : d ∉ A) : 10 ≤ (A.filter fun a => a + d ∈ A).card := by
  by_contra h
  have := card_le_four_mul_cm_of_light hA hd0 hdA (by omega)
  omega

/-- A cap with `4 cm (capGraph A) < |W|` has `10 (|W| - 1) ≤ |A|² + 9 |A|`. -/
theorem ten_mul_le_of_four_mul_cm_lt [Fintype W] {A : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A)
    (hcm : 4 * connectedMatchingNumber (capGraph A) < Fintype.card W) :
    10 * (Fintype.card W - 1) ≤ A.card * A.card + 9 * A.card := by
  classical
  by_contra h
  obtain ⟨d, hd0, hdA, h9⟩ := exists_light_of_sq_lt hA 9 (by omega)
  have := card_le_four_mul_cm_of_light hA hd0 hdA h9
  omega

/-- Index-eight law: an outer direction `d` with `|T_d| ≤ 17` has a subgroup `K` with `d ∉ K`,
`K ∩ T_d = ∅` and `|W| ≤ 8 |K|`: the half `T_d ∩ {φ = 0}` splits into two sets of at most four
points, each in `{ψᵢ = 1}`, and `K = ker φ ∩ ker ψ₁ ∩ ker ψ₂`. -/
theorem exists_avoid_of_card_le_seventeen [Fintype W] [DecidableEq W] {A : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A) {d : W} (hd0 : d ≠ 0)
    (h17 : (A.filter fun a => a + d ∈ A).card ≤ 17) :
    ∃ K : Finset W, (0 : W) ∈ K ∧ (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) ∧ d ∉ K ∧
      (∀ w ∈ K, w ∉ A ∨ w + d ∉ A) ∧ Fintype.card W ≤ 8 * K.card := by
  obtain ⟨φ, hφd⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hd0
  have hhalf := two_mul_card_half_le (A := A) hφd
  set Y := (A.filter fun a => a + d ∈ A).filter fun a => φ a = 0 with hY
  have hYA : Y ⊆ A := fun y hy => (mem_filter.1 (mem_filter.1 hy).1).1
  obtain ⟨Y₁, hY₁Y, hY₁⟩ := exists_subset_card_eq (s := Y) (n := min 4 Y.card) (min_le_right _ _)
  have hY₂ : (Y \ Y₁).card ≤ 4 := by
    have := card_sdiff_add_card_eq_card hY₁Y
    omega
  obtain ⟨ψ₁, hψ₁⟩ := exists_dual_eq_one_of_card_le_four hA (hY₁Y.trans hYA) (by omega)
  obtain ⟨ψ₂, hψ₂⟩ := exists_dual_eq_one_of_card_le_four hA (sdiff_subset.trans hYA) hY₂
  set U₁ := (univ : Finset W).filter fun x => φ x = 0 with hU₁
  set U₂ := U₁.filter fun x => ψ₁ x = 0 with hU₂
  set K := U₂.filter fun x => ψ₂ x = 0 with hK
  have hmem₁ : ∀ x, x ∈ U₁ ↔ φ x = 0 := fun x => by
    rw [hU₁, mem_filter, and_iff_right (mem_univ x)]
  have hmem₂ : ∀ x, x ∈ U₂ ↔ φ x = 0 ∧ ψ₁ x = 0 := fun x => by
    rw [hU₂, mem_filter, hmem₁]
  have hmemK : ∀ x, x ∈ K ↔ (φ x = 0 ∧ ψ₁ x = 0) ∧ ψ₂ x = 0 := fun x => by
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
  refine ⟨K, (hmemK 0).2 ⟨⟨map_zero φ, map_zero ψ₁⟩, map_zero ψ₂⟩, hKadd, fun h => ?_,
    fun w hw => ?_, ?_⟩
  · rw [hmemK, hφd] at h
    exact one_ne_zero h.1.1
  · rw [hmemK] at hw
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    have hwY : w ∈ Y := mem_filter.2 ⟨mem_filter.2 hc, hw.1.1⟩
    by_cases h₁ : w ∈ Y₁
    · have hv := hψ₁ w h₁
      rw [hw.1.2] at hv
      exact zero_ne_one hv
    · have hv := hψ₂ w (mem_sdiff.2 ⟨hwY, h₁⟩)
      rw [hw.2] at hv
      exact zero_ne_one hv
  · have h1 := card_le_two_mul_card_filter (U := (univ : Finset W)) (fun x _ y _ => mem_univ _) φ
    have h2 := card_le_two_mul_card_filter hU₁add ψ₁
    have h3 := card_le_two_mul_card_filter hU₂add ψ₂
    rw [card_univ, ← hU₁] at h1
    rw [← hU₂] at h2
    rw [← hK] at h3
    omega

/-- Two light directions in duality: for `B ⊆ {Q = 0}`, `β u v = 1` and outer `u, v` with
`|T_u|, |T_v| ≤ 17`, the two-layer set has `2 |W| ≤ 8 cm` (two coset families, one on each
layer, through the layer law). -/
theorem two_mul_card_le_eight_mul_cm_twoLayer_of_light [Fintype W] [DecidableEq W]
    (Q : W → ZMod 2) (β : LinearMap.BilinForm (ZMod 2) W)
    (hQ : ∀ x y, Q (x + y) = Q x + Q y + β x y) {A B : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A) (hB : ∀ b ∈ B, Q b = 0) {u v : W} (huv : β u v = 1)
    (huA : u ∉ A) (hvA : v ∉ A) (hu : (A.filter fun a => a + u ∈ A).card ≤ 17)
    (hv : (A.filter fun a => a + v ∈ A).card ≤ 17) :
    2 * Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph (twoLayer A B)) := by
  have hu0 : u ≠ 0 := fun h => by
    rw [h, map_zero, LinearMap.zero_apply] at huv
    exact zero_ne_one huv
  have hv0 : v ≠ 0 := fun h => by
    rw [h, map_zero] at huv
    exact zero_ne_one huv
  obtain ⟨K₀, -, hK₀, huK, hA₀, hc₀⟩ := exists_avoid_of_card_le_seventeen hA hu0 hu
  obtain ⟨K₁, -, hK₁, hvK, hA₁, hc₁⟩ := exists_avoid_of_card_le_seventeen hA hv0 hv
  have := card_add_card_le_cm_of_layers Q β hQ hB huv huA hvA hK₀ hK₁ huK hvK hA₀ hA₁
  omega

/-- Choice of the two directions by count: for a nondegenerate `β` and
`|A|² + 36 |A| + 18 < 18 |W|` there are `u, v ∉ A` with `β u v = 1` and `|T_u|, |T_v| ≤ 17`. -/
theorem exists_dual_light_pair [Fintype W] [DecidableEq W] (β : LinearMap.BilinForm (ZMod 2) W)
    (hβ : ∀ w : W, w ≠ 0 → ∃ z, β w z = 1) {A : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A)
    (h : A.card * A.card + 36 * A.card + 18 < 18 * Fintype.card W) :
    ∃ u v : W, β u v = 1 ∧ u ∉ A ∧ v ∉ A ∧ (A.filter fun a => a + u ∈ A).card ≤ 17 ∧
      (A.filter fun a => a + v ∈ A).card ≤ 17 := by
  obtain ⟨u, hu0, huA, hu⟩ := exists_light_of_sq_lt hA 17 (by omega)
  obtain ⟨z, hz⟩ := hβ u hu0
  have hH := two_mul_card_filter_eq_one (β u) hz
  have hsum := sum_card_filter_le_of_dual A (β u)
  have hsplit := card_filter_add_card_filter_not (s := A) (fun a => β u a = 0)
  have hamgm := four_mul_mul_le_add_mul_add (A.filter fun a => β u a = 0).card
    (A.filter fun a => ¬ β u a = 0).card
  rw [hsplit] at hamgm
  by_contra hno
  push Not at hno
  set H := (univ : Finset W).filter fun v => β u v = 1 with hHdef
  set D := H.filter fun v => 17 < (A.filter fun a => a + v ∈ A).card with hD
  have hcover : H ⊆ H.filter (fun v => v ∈ A) ∪ D := by
    intro v hv
    by_cases hvA : v ∈ A
    · exact mem_union_left _ (mem_filter.2 ⟨hv, hvA⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hv, hno u v (mem_filter.1 hv).2 huA hvA hu⟩)
  have hHA : (H.filter fun v => v ∈ A).card ≤ A.card :=
    card_le_card fun v hv => (mem_filter.1 hv).2
  have hDsum : D.card * 18 ≤ ∑ v ∈ H, (A.filter fun a => a + v ∈ A).card := by
    calc D.card * 18 = ∑ _v ∈ D, 18 := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ D, (A.filter fun a => a + v ∈ A).card :=
          sum_le_sum fun v hv => (mem_filter.1 hv).2
      _ ≤ ∑ v ∈ H, (A.filter fun a => a + v ∈ A).card :=
          sum_le_sum_of_subset (filter_subset _ _)
  have hc := (card_le_card hcover).trans (card_union_le _ _)
  omega

/-- For a nondegenerate polar form and `|A|² + 36 |A| + 18 < 18 |W|`, every two-layer set over the
cap `A` with `B ⊆ {Q = 0}` has `2 |W| ≤ 8 cm`. -/
theorem two_mul_card_le_eight_mul_cm_twoLayer_of_sq_lt [Fintype W] [DecidableEq W]
    (Q : W → ZMod 2) (β : LinearMap.BilinForm (ZMod 2) W)
    (hQ : ∀ x y, Q (x + y) = Q x + Q y + β x y) (hβ : ∀ w : W, w ≠ 0 → ∃ z, β w z = 1)
    {A B : Finset W} (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A) (hB : ∀ b ∈ B, Q b = 0)
    (h : A.card * A.card + 36 * A.card + 18 < 18 * Fintype.card W) :
    2 * Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph (twoLayer A B)) := by
  obtain ⟨u, v, huv, huA, hvA, hu, hv⟩ := exists_dual_light_pair β hβ hA h
  exact two_mul_card_le_eight_mul_cm_twoLayer_of_light Q β hQ hA hB huv huA hvA hu hv

end Light

/-- If every complete cap of every space of `2 ^ m` points has `2 ^ m ≤ 4 cm + 2`, then
`CapBound m`: a cap lies in a complete cap, whose graph is a subgraph of its graph. -/
theorem capBound_of_four_mul_cm_add_two_of_complete {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W],
      Fintype.card W = 2 ^ m → ∀ A : Finset W, (∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) →
        (∀ w : W, w ≠ 0 → w ∈ A ∨ ∃ a ∈ A, ∃ a' ∈ A, a + a' = w) →
          2 ^ m ≤ 4 * connectedMatchingNumber (capGraph A) + 2) :
    CapBound m := by
  intro W _ _ _ hW S hcap
  obtain ⟨A, hSA, hAcap, hAcomp⟩ := exists_complete_cap hcap
  have h1 := h W hW A hAcap hAcomp
  have h2 : connectedMatchingNumber (capGraph A) ≤ connectedMatchingNumber (capGraph S) := by
    refine cm_le_cm_of_le ?_
    intro x y hxy
    rw [capGraph_adj] at hxy ⊢
    exact ⟨hxy.1, fun hs => hxy.2 (hSA hs)⟩
  have h4 : 2 ^ m = 4 * 2 ^ (m - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_cancel' hm]
  omega

end HadwigerAndPlane
